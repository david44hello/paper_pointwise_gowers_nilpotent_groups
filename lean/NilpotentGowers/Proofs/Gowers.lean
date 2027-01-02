-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.Gowers

/-! # Proofs of Lemma 11: Gowers norms, L¹ stability, Host–Kra criterion, and weight elimination -/

/-! ## Section 1: Basic algebraic and combinatorial helpers -/

private def finSnocEquiv (q : ℕ) (α : Type*) : (Fin q → α) × α ≃ (Fin (q + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last q))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := Fin.snoc_init_self f

private lemma update_snoc_last {q : ℕ} {α : Type*} (f : Fin q → α) (x y : α) :
    Function.update (@Fin.snoc q (fun _ => α) f x) (Fin.last q) y =
      @Fin.snoc q (fun _ => α) f y := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro k
    rw [Function.update_of_ne (Fin.castSucc_ne_last k)]
    simp

private lemma prod_fin1_bool (F : (Fin 1 → Bool) → ℂ) :
    ∏ ω : Fin 1 → Bool, F ω = F (fun _ => false) * F (fun _ => true) := by
  have h := (Equiv.prod_comp (Equiv.funUnique (Fin 1) Bool).symm F).symm
  rw [h, Fintype.prod_bool, mul_comm]
  rfl

private lemma piFinset_zero {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.piFinset (fun _ : Fin 0 => s) = {default} := by
  ext v
  simp [Subsingleton.elim v default]

lemma bitWeight_eq_sum {q : ℕ} (ω : Fin q → Bool) :
    bitWeight ω = ∑ i : Fin q, if ω i = true then 1 else 0 := by
  unfold bitWeight
  rw [Finset.card_filter]

@[simp]
lemma bitWeight_zero (q : ℕ) : bitWeight (fun _ : Fin q => false) = 0 := by
  simp [bitWeight]

@[simp]
lemma bitDot_zero_left {q : ℕ} (v : Fin q → ℤ) : bitDot (fun _ : Fin q => false) v = 0 := by
  simp [bitDot]

lemma bitWeight_snoc {q : ℕ} (ω' : Fin q → Bool) (b : Bool) :
    bitWeight (Fin.snoc ω' b) = bitWeight ω' + (if b then 1 else 0) := by
  rw [bitWeight_eq_sum, Fin.sum_univ_castSucc, bitWeight_eq_sum]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma bitDot_snoc {q : ℕ} (ω' : Fin q → Bool) (b : Bool) (v' : Fin q → ℤ) (h : ℤ) :
    bitDot (Fin.snoc ω' b) (Fin.snoc v' h) = bitDot ω' v' + (if b then h else 0) := by
  unfold bitDot
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma bitWeight_comp_equiv {q : ℕ} (ω : Fin q → Bool) (σ : Fin q ≃ Fin q) :
    bitWeight (ω ∘ σ) = bitWeight ω := by
  rw [bitWeight_eq_sum, bitWeight_eq_sum]
  exact Equiv.sum_comp σ (fun i => if ω i = true then 1 else 0)

lemma bitDot_comp_equiv {q : ℕ} (ω : Fin q → Bool) (v : Fin q → ℤ) (σ : Fin q ≃ Fin q) :
    bitDot (ω ∘ σ) (v ∘ σ) = bitDot ω v := by
  unfold bitDot
  exact Equiv.sum_comp σ (fun i => if ω i then v i else 0)

@[simp]
lemma conjPow_zero (z : ℂ) : conjPow 0 z = z := by
  simp [conjPow]

@[simp]
lemma conjPow_one (z : ℂ) : conjPow 1 z = starRingEnd ℂ z := by
  simp [conjPow]

@[simp]
lemma conjPow_zero_right (k : ℕ) : conjPow k (0 : ℂ) = 0 := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_add (k : ℕ) (z w : ℂ) : conjPow k (z + w) = conjPow k z + conjPow k w := by
  unfold conjPow
  split_ifs <;> simp [map_add]

lemma conjPow_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    conjPow k (∑ i ∈ s, f i) = ∑ i ∈ s, conjPow k (f i) := by
  unfold conjPow
  split_ifs <;> simp [map_sum]

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow
  split_ifs <;> simp [map_mul]

lemma conjPow_neg (k : ℕ) (z : ℂ) : conjPow k (-z) = -conjPow k z := by
  unfold conjPow
  split_ifs <;> simp [map_neg]

lemma star_conjPow (k : ℕ) (z : ℂ) : starRingEnd ℂ (conjPow k z) = conjPow (k + 1) z := by
  unfold conjPow
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hk1]
  · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hk1]

lemma conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = starRingEnd ℂ (conjPow k z) :=
  (star_conjPow k z).symm

lemma conjPow_mul_conjPow_succ (k : ℕ) (z w : ℂ) :
    conjPow k z * conjPow (k + 1) w = starRingEnd ℂ (conjPow k (w * starRingEnd ℂ z)) := by
  unfold conjPow
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hk1, mul_comm]
  · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hk1, mul_comm]

@[simp]
lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

lemma onInterval_idem (N : ℕ) (a : ℤ → ℂ) (n : ℤ) :
    onInterval N (onInterval N a) n = onInterval N a n := by
  unfold onInterval
  split_ifs <;> rfl

lemma onInterval_of_mem {N : ℕ} (a : ℤ → ℂ) {n : ℤ} (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
    onInterval N a n = a n := by
  rw [Finset.mem_Icc] at hn
  simp [onInterval, hn]

lemma onInterval_of_not_mem {N : ℕ} (a : ℤ → ℂ) {n : ℤ} (hn : n ∉ Finset.Icc (1 : ℤ) (N : ℤ)) :
    onInterval N a n = 0 := by
  rw [Finset.mem_Icc] at hn
  simp [onInterval, hn]

lemma norm_onInterval_le {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) (n : ℤ) :
    ‖onInterval N a n‖ ≤ M := by
  unfold onInterval
  split_ifs with h
  · exact ha n h.1 h.2
  · simpa using hM

lemma card_Icc_one_nat (N : ℕ) : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  simp

lemma card_symBox {N : ℕ} (hN : 1 ≤ N) : (symBox N).card = 2 * N - 1 := by
  unfold symBox
  rw [Int.card_Ioo]
  omega

lemma card_symBox_le (N : ℕ) : (symBox N).card ≤ 2 * N := by
  unfold symBox
  rw [Int.card_Ioo]
  omega

lemma zero_mem_symBox {N : ℕ} (hN : 1 ≤ N) : (0 : ℤ) ∈ symBox N := by
  unfold symBox
  rw [Finset.mem_Ioo]
  omega

lemma sub_mem_symBox {N : ℕ} {n m : ℤ}
    (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)) (hm : m ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
    m - n ∈ symBox N := by
  rw [Finset.mem_Icc] at hn hm
  unfold symBox
  rw [Finset.mem_Ioo]
  omega

private lemma sum_symBox_add_eq_sum_Icc {N : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)) (F : ℤ → ℂ)
    (hF : ∀ m : ℤ, m ∉ Finset.Icc (1 : ℤ) (N : ℤ) → F m = 0) :
    ∑ h ∈ symBox N, F (n + h) = ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), F m := by
  rw [← Finset.sum_filter_of_ne (p := fun h => n + h ∈ Finset.Icc (1 : ℤ) (N : ℤ))
    (fun h _ hne => by by_contra hnot; exact hne (hF (n + h) hnot))]
  refine Finset.sum_bij (fun h _ => n + h) ?_ ?_ ?_ ?_
  · intro h hh
    exact (Finset.mem_filter.mp hh).2
  · intro h₁ _ h₂ _ heq
    linarith
  · intro m hm
    refine ⟨m - n, Finset.mem_filter.mpr ⟨sub_mem_symBox hn hm, ?_⟩, by ring⟩
    simpa [add_sub_cancel] using hm
  · intro h _
    rfl

private lemma sum_piFinset_snoc {q : ℕ} (s : Finset ℤ) (F : (Fin (q + 1) → ℤ) → ℂ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => s), F v =
      ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => s), ∑ h ∈ s, F (Fin.snoc v' h) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v _ => (Fin.init v, v (Fin.last q))) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun i => hv i.castSucc, hv (Fin.last q)⟩
  · intro v₁ _ v₂ _ h
    have h1 : Fin.init v₁ = Fin.init v₂ := congrArg Prod.fst h
    have h2 : v₁ (Fin.last q) = v₂ (Fin.last q) := congrArg Prod.snd h
    rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, h1, h2]
  · rintro ⟨v', h⟩ hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc v' h, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hp.2
      · intro j
        simpa using hp.1 j
    · simp
  · intro v _
    simp [Fin.snoc_init_self]

private lemma prod_boolCube_snoc {q : ℕ} (F : (Fin (q + 1) → Bool) → ℂ) :
    ∏ ω : Fin (q + 1) → Bool, F ω =
      ∏ ω' : Fin q → Bool, (F (Fin.snoc ω' false) * F (Fin.snoc ω' true)) := by
  have h1 : ∏ ω : Fin (q + 1) → Bool, F ω =
      ∏ p : (Fin q → Bool) × Bool, F (finSnocEquiv q Bool p) :=
    (Equiv.prod_comp (finSnocEquiv q Bool) F).symm
  rw [h1, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  simp [finSnocEquiv]

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## Section 2: `q = 1` identity, recursive shift-difference formula, and positivity -/

/-- Multiplicative discrete derivative `Δ_v a(n) = (a · 1_{[1,N]})(n + v) · conj((a · 1_{[1,N]})(n))`. -/
noncomputable def mulDiff (N : ℕ) (v : ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  onInterval N a (n + v) * starRingEnd ℂ (onInterval N a n)

lemma onInterval_mulDiff (N : ℕ) (v : ℤ) (a : ℤ → ℂ) (n : ℤ) :
    onInterval N (mulDiff N v a) n = mulDiff N v a n := by
  by_cases h : 1 ≤ n ∧ n ≤ (N : ℤ) <;> simp [mulDiff, onInterval, h]

/-- Every Gowers norm is non-negative by definition. -/
theorem gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  exact Real.rpow_nonneg (le_max_left 0 _) _

/-- For `q = 1`, `gowersPow 1 N a = ‖ergAvg N a‖²`. -/
theorem gowersPow_one_eq (N : ℕ) (a : ℤ → ℂ) :
    gowersPow 1 N a = ((‖ergAvg N a‖ ^ 2 : ℝ) : ℂ) := by
  unfold gowersPow gowersInner ergAvg
  have hsum_v : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
      a n * starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m) := by
    intro n hn
    have hsum1 :
        ∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
          (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
        ∑ h ∈ symBox N,
          (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (fun _ => h)))) := by
      refine Finset.sum_bij (fun v _ => v 0) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Fintype.mem_piFinset] at hv
        exact hv 0
      · intro v₁ _ v₂ _ heq
        funext i
        rw [Fin.eq_zero i]
        exact heq
      · intro h hh
        refine ⟨fun _ => h, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro _
        exact hh
      · intro v _
        have hv : v = (fun _ : Fin 1 => v 0) := by
          funext i; rw [Fin.eq_zero i]
        conv_lhs => rw [hv]
    rw [hsum1]
    have hprod : ∀ h : ℤ,
        (∏ ω : Fin 1 → Bool,
          conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (fun _ => h)))) =
        a n * starRingEnd ℂ (onInterval N a (n + h)) := by
      intro h
      rw [prod_fin1_bool]
      have hw0 : bitWeight (fun _ : Fin 1 => false) = 0 := by simp [bitWeight]
      have hw1 : bitWeight (fun _ : Fin 1 => true) = 1 := by simp [bitWeight]
      have hd0 : bitDot (fun _ : Fin 1 => false) (fun _ : Fin 1 => h) = 0 := by simp [bitDot]
      have hd1 : bitDot (fun _ : Fin 1 => true) (fun _ : Fin 1 => h) = h := by simp [bitDot]
      rw [hw0, hw1, hd0, hd1]
      simp [onInterval_of_mem a hn]
    simp_rw [hprod, ← Finset.mul_sum, ← map_sum]
    congr 2
    exact (sum_symBox_add_eq_sum_Icc hn (onInterval N a)
      (fun m hm => onInterval_of_not_mem a hm)).trans
      (Finset.sum_congr rfl fun m hm => onInterval_of_mem a hm)
  rw [Finset.sum_congr rfl hsum_v, ← Finset.sum_mul, ← mul_star_self_eq_norm_sq]
  simp only [map_mul, map_inv₀, Complex.conj_natCast]
  ring

/-- For `q = 1`, `‖a‖_{U¹([1,N])} = ‖ergAvg N a‖`. -/
theorem gowersNorm_one_eq (N : ℕ) (a : ℤ → ℂ) :
    gowersNorm 1 N a = ‖ergAvg N a‖ := by
  unfold gowersNorm
  rw [gowersPow_one_eq, Complex.ofReal_re, max_eq_right (sq_nonneg _)]
  have hpow : (((‖ergAvg N a‖ : ℝ) ^ (2 : ℕ)) : ℝ) ^ ((1 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) = ‖ergAvg N a‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  exact hpow

/-- Recursive expansion of `gowersPow (q + 1) N a` into the conjugated shift average of
`gowersPow q N (mulDiff N v a)` over `v ∈ symBox N`. -/
theorem gowersPow_succ_eq_sum_conj (q N : ℕ) (a : ℤ → ℂ) :
    gowersPow (q + 1) N a =
      ((N : ℂ))⁻¹ * ∑ v ∈ symBox N, starRingEnd ℂ (gowersPow q N (mulDiff N v a)) := by
  unfold gowersPow gowersInner
  have hswap :
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => symBox N),
          (∏ ω : Fin (q + 1) → Bool,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
      ∑ h ∈ symBox N,
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
            (∏ ω : Fin (q + 1) → Bool,
              conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (Fin.snoc v' h)))) := by
    calc
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => symBox N),
            (∏ ω : Fin (q + 1) → Bool,
              conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)))
        = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h ∈ symBox N,
              ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                (∏ ω : Fin (q + 1) → Bool,
                  conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (Fin.snoc v' h)))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sum_piFinset_snoc (q := q) (symBox N), Finset.sum_comm]
      _ = ∑ h ∈ symBox N,
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                (∏ ω : Fin (q + 1) → Bool,
                  conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (Fin.snoc v' h)))) :=
          Finset.sum_comm
  rw [hswap]
  have hterm : ∀ h ∈ symBox N,
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
          (∏ ω : Fin (q + 1) → Bool,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (Fin.snoc v' h)))) =
      starRingEnd ℂ
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
            ∏ ω' : Fin q → Bool,
              conjPow (bitWeight ω') (onInterval N (mulDiff N h a) (n + bitDot ω' v'))) := by
    intro h _
    simp only [map_sum, map_prod]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [prod_boolCube_snoc]
    refine Finset.prod_congr rfl fun ω' _ => ?_
    have hw0 : bitWeight (Fin.snoc ω' false) = bitWeight ω' := by simp [bitWeight_snoc]
    have hw1 : bitWeight (Fin.snoc ω' true) = bitWeight ω' + 1 := by simp [bitWeight_snoc]
    have hd0 : bitDot (Fin.snoc ω' false) (Fin.snoc v' h) = bitDot ω' v' := by simp [bitDot_snoc]
    have hd1 : bitDot (Fin.snoc ω' true) (Fin.snoc v' h) = bitDot ω' v' + h := by simp [bitDot_snoc]
    rw [hw0, hw1, hd0, hd1, conjPow_mul_conjPow_succ, onInterval_mulDiff]
    unfold mulDiff
    rw [add_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, map_inv₀, map_pow, Complex.conj_natCast, ← mul_assoc, ← mul_inv, pow_succ']

/-- For every `q ≥ 1`, `gowersPow q N a` is real and non-negative. -/
theorem gowersPow_im_zero_and_re_nonneg {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re := by
  induction q, hq using Nat.le_induction generalizing a with
  | base =>
    rw [gowersPow_one_eq]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact sq_nonneg ‖ergAvg N a‖
  | succ k hk ih =>
    rw [gowersPow_succ_eq_sum_conj]
    have hinv : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv]
    constructor
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
      rw [Complex.conj_im, (ih (mulDiff N v a)).1, neg_zero]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun v _ => ?_)
      rw [Complex.conj_re]
      exact (ih (mulDiff N v a)).2

theorem gowersPow_im_eq_zero {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersPow q N a).im = 0 :=
  (gowersPow_im_zero_and_re_nonneg hq N a).1

theorem gowersPow_re_nonneg {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    0 ≤ (gowersPow q N a).re :=
  (gowersPow_im_zero_and_re_nonneg hq N a).2

theorem gowersPow_eq_re {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    gowersPow q N a = ((gowersPow q N a).re : ℂ) := by
  rw [← Complex.re_add_im (gowersPow q N a), gowersPow_im_eq_zero hq N a]
  simp

theorem norm_gowersPow_eq_re {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    ‖gowersPow q N a‖ = (gowersPow q N a).re := by
  conv_lhs => rw [gowersPow_eq_re hq N a]
  rw [Complex.norm_real, Real.norm_of_nonneg (gowersPow_re_nonneg hq N a)]

/-- For every `q ≥ 1`, `(gowersNorm q N a) ^ (2 ^ q) = (gowersPow q N a).re`. -/
theorem gowersNorm_pow_eq_re {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersNorm q N a) ^ (2 ^ q) = (gowersPow q N a).re := by
  unfold gowersNorm
  rw [max_eq_right (gowersPow_re_nonneg hq N a), ← Real.rpow_natCast,
    ← Real.rpow_mul (gowersPow_re_nonneg hq N a)]
  have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, Real.rpow_one]

/-- Inductive discrete-derivative identity `gowersPow (q + 1) N a = N⁻¹ ∑_{|v|<N} gowersPow q N (Δ_v a)`
for `q ≥ 1` (where the conjugation drops because `gowersPow q N` is real). -/
theorem gowersPow_eq_avg_diff {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    gowersPow (q + 1) N a =
      ((N : ℂ))⁻¹ * ∑ v ∈ symBox N, gowersPow q N (mulDiff N v a) := by
  rw [gowersPow_succ_eq_sum_conj]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [gowersPow_eq_re hq N (mulDiff N v a), Complex.conj_ofReal]

lemma gowersPow_onInterval (q N : ℕ) (a : ℤ → ℂ) :
    gowersPow q N (onInterval N a) = gowersPow q N a := by
  unfold gowersPow gowersInner
  simp_rw [onInterval_idem]

lemma gowersNorm_onInterval (q N : ℕ) (a : ℤ → ℂ) :
    gowersNorm q N (onInterval N a) = gowersNorm q N a := by
  unfold gowersNorm
  rw [gowersPow_onInterval]

lemma gowersPow_neg {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    gowersPow q N (fun n => -a n) = gowersPow q N a := by
  unfold gowersPow gowersInner
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v _ => ?_
  have hon : ∀ m : ℤ, onInterval N (fun k => -a k) m = -onInterval N a m := by
    intro m; unfold onInterval; split_ifs <;> simp
  simp_rw [hon, conjPow_neg]
  rw [Finset.prod_neg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hcard : (Finset.univ : Finset (Fin (m + 1) → Bool)).card = 2 * 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp [pow_succ']
  rw [hcard, pow_mul]
  norm_num

lemma gowersNorm_neg {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => -a n) = gowersNorm q N a := by
  unfold gowersNorm
  rw [gowersPow_neg hq N a]

/-! ## Section 3: Polynomial phase invariance -/

lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma star_ePhase (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp [mul_assoc]

lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma natDegree_sub_taylor_lt {q : ℕ} (hq : 1 ≤ q) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ q) (r : ℝ) :
    (P.comp (Polynomial.X + Polynomial.C r) - P).natDegree < q := by
  rw [← Polynomial.taylor_apply]
  rw [Nat.lt_iff_le_pred hq, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [Polynomial.coeff_sub]
  by_cases hmq : m = P.natDegree
  · subst hmq
    rw [Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree, sub_self]
  · have hmP : P.natDegree < m := by omega
    have hmt : (Polynomial.taylor r P).natDegree < m := by simpa using hmP
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hmP, sub_self]

/-- Multiplying `a` by a polynomial phase `e(P(n))` of degree `< q` leaves `gowersPow q N` invariant. -/
theorem gowersPow_mul_polyPhase {q N : ℕ} (P : Polynomial ℝ) (hP : P.natDegree < q)
    (a : ℤ → ℂ) :
    gowersPow q N (fun n => ePhase (P.eval (n : ℝ)) * a n) = gowersPow q N a := by
  have hq : 1 ≤ q := by omega
  induction q, hq using Nat.le_induction generalizing P a with
  | base =>
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    simp only [Polynomial.eval_C, gowersPow_one_eq]
    have herg : ergAvg N (fun n => ePhase (P.coeff 0) * a n) = ePhase (P.coeff 0) * ergAvg N a := by
      unfold ergAvg
      rw [← Finset.mul_sum, mul_left_comm]
    rw [herg, norm_mul, norm_ePhase, one_mul]
  | succ k hk ih =>
    rw [gowersPow_eq_avg_diff hk, gowersPow_eq_avg_diff hk]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C (v : ℝ)) - P
    have hQ : Q.natDegree < k := natDegree_sub_taylor_lt hk P (by omega) (v : ℝ)
    have hdiff : mulDiff N v (fun (n : ℤ) => ePhase (P.eval (n : ℝ)) * a n) =
        fun (n : ℤ) => ePhase (Q.eval (n : ℝ)) * mulDiff N v a n := by
      funext n
      unfold mulDiff onInterval
      by_cases h1 : 1 ≤ n + v ∧ n + v ≤ (N : ℤ) <;> by_cases h2 : 1 ≤ n ∧ n ≤ (N : ℤ)
      · simp only [h1, h2, and_self, ↓reduceIte, map_mul, star_ePhase]
        have hQeval : Q.eval (n : ℝ) = P.eval (((n + v : ℤ) : ℝ)) + (-P.eval (n : ℝ)) := by
          simp [Q, Polynomial.eval_comp, sub_eq_add_neg, Int.cast_add]
        rw [hQeval, ePhase_add]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hdiff, ih Q hQ]

/-- Multiplying `a` by a polynomial phase `e(P(n))` of degree `< q` leaves `gowersNorm q N` invariant. -/
theorem gowersNorm_mul_polyPhase {q N : ℕ} (P : Polynomial ℝ) (hP : P.natDegree < q)
    (a : ℤ → ℂ) :
    gowersNorm q N (fun n => ePhase (P.eval (n : ℝ)) * a n) = gowersNorm q N a := by
  unfold gowersNorm
  rw [gowersPow_mul_polyPhase P hP a]

/-! ## Section 4: Gowers–Cauchy–Schwarz, triangle inequality, monotonicity, definiteness (Lemma 11(a)) -/

private noncomputable def sliceSum {q : ℕ} (N : ℕ) (b : (Fin q → Bool) → ℤ → ℂ)
    (v' : Fin q → ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    ∏ ω' : Fin q → Bool, conjPow (bitWeight ω') (onInterval N (b ω') (n + bitDot ω' v'))

private lemma gowersInner_succ_eq_sliceSum {q : ℕ} (N : ℕ)
    (a : (Fin (q + 1) → Bool) → ℤ → ℂ) :
    gowersInner (q + 1) N a =
      ((N : ℂ) ^ (q + 2))⁻¹ *
        ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
          sliceSum N (fun ω' => a (Fin.snoc ω' false)) v' *
            starRingEnd ℂ (sliceSum N (fun ω' => a (Fin.snoc ω' true)) v') := by
  unfold gowersInner sliceSum
  simp_rw [sum_piFinset_snoc (q := q) (symBox N)]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v' _ => ?_
  simp only [map_sum, map_prod, star_conjPow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₀ hn₀ => ?_
  let F₀ : ℂ :=
    ∏ ω' : Fin q → Bool,
      conjPow (bitWeight ω') (onInterval N (a (Fin.snoc ω' false)) (n₀ + bitDot ω' v'))
  let F₁ : ℤ → ℂ := fun m =>
    ∏ ω' : Fin q → Bool,
      conjPow (bitWeight ω' + 1) (onInterval N (a (Fin.snoc ω' true)) (m + bitDot ω' v'))
  have hF₁ : ∀ m : ℤ, m ∉ Finset.Icc (1 : ℤ) (N : ℤ) → F₁ m = 0 := by
    intro m hm
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin q => false)) ?_
    simp [bitDot_zero_left, onInterval_of_not_mem _ hm]
  have hconv : ∑ h ∈ symBox N, F₁ (n₀ + h) = ∑ n₁ ∈ Finset.Icc (1 : ℤ) (N : ℤ), F₁ n₁ :=
    sum_symBox_add_eq_sum_Icc hn₀ F₁ hF₁
  change ∑ h ∈ symBox N,
      (∏ ω : Fin (q + 1) → Bool,
        conjPow (bitWeight ω) (onInterval N (a ω) (n₀ + bitDot ω (Fin.snoc v' h)))) =
    F₀ * ∑ n₁ ∈ Finset.Icc (1 : ℤ) (N : ℤ), F₁ n₁
  rw [← hconv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold F₀ F₁
  rw [prod_boolCube_snoc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  have hw0 : bitWeight (Fin.snoc ω' false) = bitWeight ω' := by simp [bitWeight_snoc]
  have hw1 : bitWeight (Fin.snoc ω' true) = bitWeight ω' + 1 := by simp [bitWeight_snoc]
  have hd0 : bitDot (Fin.snoc ω' false) (Fin.snoc v' h) = bitDot ω' v' := by simp [bitDot_snoc]
  have hd1 : bitDot (Fin.snoc ω' true) (Fin.snoc v' h) = h + bitDot ω' v' := by
    rw [bitDot_snoc]
    simp [add_comm]
  rw [hw0, hw1, hd0, hd1, add_assoc]

private lemma gowersInner_comp_equiv {q : ℕ} (N : ℕ) (σ : Fin q ≃ Fin q)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    gowersInner q N (fun ω => a (ω ∘ σ)) = gowersInner q N a := by
  unfold gowersInner
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Fintype.mem_piFinset] at hv ⊢
    intro i
    exact hv (σ i)
  · intro v₁ _ v₂ _ heq
    funext i
    have := congrFun heq (σ.symm i)
    simpa using this
  · intro v hv
    refine ⟨v ∘ σ.symm, ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hv ⊢
      intro i
      exact hv (σ.symm i)
    · funext i
      simp
  · intro v _
    let eBool : (Fin q → Bool) ≃ (Fin q → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
    have hprod := Equiv.prod_comp eBool
      (fun ω : Fin q → Bool => conjPow (bitWeight ω) (onInterval N (a ω) (n + bitDot ω (v ∘ σ))))
    rw [← hprod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have he : eBool ω = ω ∘ σ := by
      funext i
      simp [eBool, Equiv.arrowCongr]
    rw [he, bitWeight_comp_equiv ω σ, bitDot_comp_equiv ω v σ]

private lemma gowersInner_cs_last {q : ℕ} (N : ℕ)
    (a : (Fin (q + 1) → Bool) → ℤ → ℂ) :
    ‖gowersInner (q + 1) N a‖ ^ 2 ≤
      ‖gowersInner (q + 1) N (fun ω => a (Function.update ω (Fin.last q) false))‖ *
        ‖gowersInner (q + 1) N (fun ω => a (Function.update ω (Fin.last q) true))‖ := by
  let B := Fintype.piFinset (fun _ : Fin q => symBox N)
  let S₀ : (Fin q → ℤ) → ℂ := sliceSum N (fun ω' => a (Fin.snoc ω' false))
  let S₁ : (Fin q → ℤ) → ℂ := sliceSum N (fun ω' => a (Fin.snoc ω' true))
  have hself : ∀ (b : Bool),
      ‖gowersInner (q + 1) N (fun ω => a (Function.update ω (Fin.last q) b))‖ =
        ((N : ℝ) ^ (q + 2))⁻¹ *
          ∑ v' ∈ B, ‖sliceSum N (fun ω' => a (Fin.snoc ω' b)) v'‖ ^ 2 := by
    intro b
    rw [gowersInner_succ_eq_sliceSum]
    simp_rw [update_snoc_last _ false b, update_snoc_last _ true b, mul_star_self_eq_norm_sq]
    have hcast : ((N : ℂ) ^ (q + 2))⁻¹ *
        (∑ v' ∈ B, ((‖sliceSum N (fun ω' => a (Fin.snoc ω' b)) v'‖ ^ 2 : ℝ) : ℂ)) =
        (((((N : ℝ) ^ (q + 2))⁻¹ *
          ∑ v' ∈ B, ‖sliceSum N (fun ω' => a (Fin.snoc ω' b)) v'‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hself false, hself true, gowersInner_succ_eq_sliceSum]
  have hnorm_lhs : ‖((N : ℂ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, S₀ v' * starRingEnd ℂ (S₁ v')‖ ≤
      ((N : ℝ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, ‖S₀ v'‖ * ‖S₁ v'‖ := by
    rw [norm_mul]
    have hinv : ‖((N : ℂ) ^ (q + 2))⁻¹‖ = ((N : ℝ) ^ (q + 2))⁻¹ := by
      simp
    rw [hinv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) _))
    refine (norm_sum_le B _).trans (Finset.sum_le_sum fun v' _ => ?_)
    rw [norm_mul, Complex.norm_conj]
  have hsq : ‖((N : ℂ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, S₀ v' * starRingEnd ℂ (S₁ v')‖ ^ 2 ≤
      (((N : ℝ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, ‖S₀ v'‖ * ‖S₁ v'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_lhs 2
  refine hsq.trans ?_
  have hcs : (∑ v' ∈ B, ‖S₀ v'‖ * ‖S₁ v'‖) ^ 2 ≤
      (∑ v' ∈ B, ‖S₀ v'‖ ^ 2) * (∑ v' ∈ B, ‖S₁ v'‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq B (fun v' => ‖S₀ v'‖) (fun v' => ‖S₁ v'‖)
  calc
    (((N : ℝ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, ‖S₀ v'‖ * ‖S₁ v'‖) ^ 2
      = (((N : ℝ) ^ (q + 2))⁻¹) ^ 2 * (∑ v' ∈ B, ‖S₀ v'‖ * ‖S₁ v'‖) ^ 2 := by ring
    _ ≤ (((N : ℝ) ^ (q + 2))⁻¹) ^ 2 * ((∑ v' ∈ B, ‖S₀ v'‖ ^ 2) * (∑ v' ∈ B, ‖S₁ v'‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (((N : ℝ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, ‖S₀ v'‖ ^ 2) *
          (((N : ℝ) ^ (q + 2))⁻¹ * ∑ v' ∈ B, ‖S₁ v'‖ ^ 2) := by ring

private lemma gowersInner_cs_coord {q : ℕ} (hpos : 1 ≤ q) (i : Fin q) (N : ℕ)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖gowersInner q N a‖ ^ 2 ≤
      ‖gowersInner q N (fun ω => a (Function.update ω i false))‖ *
        ‖gowersInner q N (fun ω => a (Function.update ω i true))‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i (Fin.last m)
  let a' : (Fin (m + 1) → Bool) → ℤ → ℂ := fun ω => a (ω ∘ σ)
  have h0 : gowersInner (m + 1) N a' = gowersInner (m + 1) N a :=
    gowersInner_comp_equiv N σ a
  have hupd : ∀ b : Bool,
      gowersInner (m + 1) N (fun ω => a' (Function.update ω (Fin.last m) b)) =
        gowersInner (m + 1) N (fun ω => a (Function.update ω i b)) := by
    intro b
    rw [← gowersInner_comp_equiv N σ (fun ω => a' (Function.update ω (Fin.last m) b))]
    congr 1
    funext ω
    show a ((Function.update (ω ∘ σ) (Fin.last m) b) ∘ σ) = a (Function.update ω i b)
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp [σ]
    · have hne : σ j ≠ Fin.last m := by
        intro h
        apply hji
        have := congrArg σ h
        simpa [σ] using this
      simp [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne hji, σ]
  have hcs := gowersInner_cs_last N a'
  rw [h0, hupd false, hupd true] at hcs
  exact hcs

private def prefixOverride {q k : ℕ} (τ : Fin k → Bool) (ω : Fin q → Bool) : Fin q → Bool :=
  fun j => if h : (j : ℕ) < k then τ ⟨(j : ℕ), h⟩ else ω j

private lemma prod_boolCube_snoc_real {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∏ τ : Fin (k + 1) → Bool, F τ =
      ∏ τ' : Fin k → Bool, (F (Fin.snoc τ' false) * F (Fin.snoc τ' true)) := by
  have h1 : ∏ τ : Fin (k + 1) → Bool, F τ =
      ∏ p : (Fin k → Bool) × Bool, F (finSnocEquiv k Bool p) :=
    (Equiv.prod_comp (finSnocEquiv k Bool) F).symm
  rw [h1, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun τ' _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  simp [finSnocEquiv]

private lemma gowersInner_cs_prefix {q : ℕ} (hq : 1 ≤ q) (N : ℕ)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ∀ (k : ℕ), k ≤ q →
      ‖gowersInner q N a‖ ^ (2 ^ k) ≤
        ∏ τ : Fin k → Bool, ‖gowersInner q N (fun ω => a (prefixOverride τ ω))‖ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, pow_one, Finset.univ_unique, Finset.prod_singleton]
    have hid : ∀ (τ : Fin 0 → Bool) (ω : Fin q → Bool), prefixOverride τ ω = ω := by
      intro τ ω
      funext j
      unfold prefixOverride
      split_ifs with h
      · exact (Nat.not_lt_zero j.1 h).elim
      · rfl
    simp_rw [hid]
    exact le_rfl
  | succ k ih =>
    intro hk1
    have hk : k ≤ q := Nat.le_of_succ_le hk1
    have hstep := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (ih hk) 2
    rw [← pow_mul, ← pow_succ, ← Finset.prod_pow] at hstep
    refine hstep.trans ?_
    rw [prod_boolCube_snoc_real]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun τ _ => ?_
    let idx : Fin q := ⟨k, hk1⟩
    have hcs := gowersInner_cs_coord hq idx N (fun ω => a (prefixOverride τ ω))
    have hrew : ∀ b : Bool,
        (fun ω => a (prefixOverride τ (Function.update ω idx b))) =
          (fun ω => a (prefixOverride (Fin.snoc τ b) ω)) := by
      intro b
      funext ω
      congr 1
      funext j
      unfold prefixOverride
      by_cases hlt : (j : ℕ) < k
      · have hlt1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
        split_ifs
        exact (@Fin.snoc_castSucc k (fun _ => Bool) b τ ⟨(j : ℕ), hlt⟩).symm
      · by_cases heq : (j : ℕ) = k
        · have hjidx : j = idx := Fin.ext heq
          subst hjidx
          have hlt1 : k < k + 1 := Nat.lt_succ_self k
          change (if h : k < k then τ ⟨k, h⟩ else Function.update ω idx b idx) =
            (if h : k < k + 1 then @Fin.snoc k (fun _ => Bool) τ b ⟨k, h⟩ else ω idx)
          rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl k)),
            dite_eq_left_of_eq_true (eq_true hlt1), Function.update_self]
          exact (@Fin.snoc_last k (fun _ => Bool) b τ).symm
        · have hnot1 : ¬ ((j : ℕ) < k + 1) := by omega
          have hjne : j ≠ idx := fun h => heq (congrArg Fin.val h)
          split_ifs
          exact Function.update_of_ne hjne b ω
    rw [hrew false, hrew true] at hcs
    exact hcs

/-- Gowers–Cauchy–Schwarz inequality on `[1, N]` for every `q ≥ 1`. -/
theorem gowersCauchySchwarz {q : ℕ} (hq : 1 ≤ q) (N : ℕ)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω) := by
  have hpref := gowersInner_cs_prefix hq N a q le_rfl
  have hfull : ∀ (τ ω : Fin q → Bool), prefixOverride τ ω = τ := by
    intro τ ω
    funext j
    simp [prefixOverride, j.isLt]
  simp_rw [hfull] at hpref
  have hrhs : (∏ τ : Fin q → Bool, ‖gowersInner q N (fun _ => a τ)‖) =
      (∏ τ : Fin q → Bool, gowersNorm q N (a τ)) ^ (2 ^ q) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    change ‖gowersPow q N (a τ)‖ = (gowersNorm q N (a τ)) ^ (2 ^ q)
    rw [norm_gowersPow_eq_re hq N (a τ), gowersNorm_pow_eq_re hq N (a τ)]
  rw [hrhs] at hpref
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => gowersNorm_nonneg _ _ _) (by positivity)).mp hpref

/-- Triangle inequality for `gowersNorm q N` for every `q ≥ 1`. -/
theorem gowersNorm_add_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a b : ℤ → ℂ) :
    gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b := by
  let c : Bool → ℤ → ℂ := fun s => if s then a else b
  have hexp : gowersPow q N (fun n => a n + b n) =
      ∑ choice : (Fin q → Bool) → Bool, gowersInner q N (fun ω => c (choice ω)) := by
    have hinner : ∀ (n : ℤ) (v : Fin q → ℤ),
        (∏ ω : Fin q → Bool,
          conjPow (bitWeight ω) (onInterval N (fun m => a m + b m) (n + bitDot ω v))) =
        ∑ choice : (Fin q → Bool) → Bool,
          ∏ ω : Fin q → Bool,
            conjPow (bitWeight ω) (onInterval N (c (choice ω)) (n + bitDot ω v)) := by
      intro n v
      have hpt : ∀ (ω : Fin q → Bool),
          conjPow (bitWeight ω) (onInterval N (fun m => a m + b m) (n + bitDot ω v)) =
            ∑ s : Bool, conjPow (bitWeight ω) (onInterval N (c s) (n + bitDot ω v)) := by
        intro ω
        rw [Fintype.sum_bool, ← conjPow_add]
        congr 1
        dsimp [c]
        unfold onInterval
        split_ifs <;> simp
      simp_rw [hpt]
      rw [Fintype.prod_sum]
    unfold gowersPow gowersInner
    simp_rw [hinner]
    calc
      ((N : ℂ) ^ (q + 1))⁻¹ *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
              ∑ choice : (Fin q → Bool) → Bool,
                ∏ ω : Fin q → Bool,
                  conjPow (bitWeight ω) (onInterval N (c (choice ω)) (n + bitDot ω v))
        = ((N : ℂ) ^ (q + 1))⁻¹ *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ choice : (Fin q → Bool) → Bool,
                ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                  ∏ ω : Fin q → Bool,
                    conjPow (bitWeight ω) (onInterval N (c (choice ω)) (n + bitDot ω v)) := by
            congr 1
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ((N : ℂ) ^ (q + 1))⁻¹ *
            ∑ choice : (Fin q → Bool) → Bool,
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                  ∏ ω : Fin q → Bool,
                    conjPow (bitWeight ω) (onInterval N (c (choice ω)) (n + bitDot ω v)) := by
            congr 1
            exact Finset.sum_comm
      _ = ∑ choice : (Fin q → Bool) → Bool,
            ((N : ℂ) ^ (q + 1))⁻¹ *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                  ∏ ω : Fin q → Bool,
                    conjPow (bitWeight ω) (onInterval N (c (choice ω)) (n + bitDot ω v)) := by
            rw [Finset.mul_sum]
  have hpow : (gowersNorm q N (fun n => a n + b n)) ^ (2 ^ q) ≤
      (gowersNorm q N a + gowersNorm q N b) ^ (2 ^ q) := by
    rw [gowersNorm_pow_eq_re hq N _, ← norm_gowersPow_eq_re hq N _, hexp]
    calc
      ‖∑ choice : (Fin q → Bool) → Bool, gowersInner q N (fun ω => c (choice ω))‖
        ≤ ∑ choice : (Fin q → Bool) → Bool, ‖gowersInner q N (fun ω => c (choice ω))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ choice : (Fin q → Bool) → Bool, ∏ ω : Fin q → Bool, gowersNorm q N (c (choice ω)) :=
          Finset.sum_le_sum fun choice _ => gowersCauchySchwarz hq N _
      _ = ∏ _ : Fin q → Bool, ∑ s : Bool, gowersNorm q N (c s) :=
          (Fintype.prod_sum (fun (_ : Fin q → Bool) (s : Bool) => gowersNorm q N (c s))).symm
      _ = (gowersNorm q N a + gowersNorm q N b) ^ (2 ^ q) := by
          rw [Fintype.sum_bool]
          simp [c, Finset.prod_const, Fintype.card_pi]
  exact (pow_le_pow_iff_left₀ (gowersNorm_nonneg _ _ _)
    (add_nonneg (gowersNorm_nonneg _ _ _) (gowersNorm_nonneg _ _ _)) (by positivity)).mp hpow

private lemma gowersPow_zero_eq (N : ℕ) (f : ℤ → ℂ) :
    gowersPow 0 N f = ergAvg N (onInterval N f) := by
  unfold gowersPow gowersInner ergAvg
  rw [piFinset_zero]
  simp only [zero_add, pow_one, Finset.sum_singleton, Finset.univ_unique, Finset.prod_singleton]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hw : ∀ ω : Fin 0 → Bool, bitWeight ω = 0 := fun _ => by simp [bitWeight]
  have hd : ∀ (ω : Fin 0 → Bool) (v : Fin 0 → ℤ), bitDot ω v = 0 := fun _ _ => by simp [bitDot]
  rw [hw, hd, add_zero, conjPow_zero]

private lemma gowersPow_re_succ {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersPow (q + 1) N a).re =
      (N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm q N (mulDiff N v a)) ^ (2 ^ q) := by
  rw [gowersPow_eq_avg_diff hq N a]
  have hinv : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← gowersNorm_pow_eq_re hq N (mulDiff N v a)]

private lemma gowersNorm_pow_four_mono {N : ℕ} (hN : 1 ≤ N) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ),
      (gowersNorm q N a) ^ 4 ≤ 2 * (gowersNorm (q + 1) N a) ^ 4 := by
  intro q hq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcard : ((symBox N).card : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast card_symBox_le N
  induction q, hq using Nat.le_induction with
  | base =>
    intro a
    have hnorm1 : (gowersNorm 1 N a) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ v ∈ symBox N, gowersNorm 1 N (mulDiff N v a) := by
      change (gowersNorm 1 N a) ^ (2 ^ 1) ≤ _
      rw [gowersNorm_pow_eq_re le_rfl N a, ← norm_gowersPow_eq_re le_rfl N a,
        gowersPow_succ_eq_sum_conj 0 N a, norm_mul]
      have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
      rw [hinv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [Complex.norm_conj, gowersPow_zero_eq, gowersNorm_one_eq]
      have heq : ergAvg N (onInterval N (mulDiff N v a)) = ergAvg N (mulDiff N v a) := by
        congr 1; funext n; exact onInterval_mulDiff N v a n
      rw [heq]
    have hsq : ((gowersNorm 1 N a) ^ 2) ^ 2 ≤
        ((N : ℝ)⁻¹ * ∑ v ∈ symBox N, (1 : ℝ) * gowersNorm 1 N (mulDiff N v a)) ^ 2 := by
      simpa using pow_le_pow_left₀ (sq_nonneg _) hnorm1 2
    have hcs : (∑ v ∈ symBox N, (1 : ℝ) * gowersNorm 1 N (mulDiff N v a)) ^ 2 ≤
        (∑ _ ∈ symBox N, (1 : ℝ) ^ 2) *
          (∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (symBox N) _ _
    have h2 : (gowersNorm 2 N a) ^ 4 =
        (N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ 2 := by
      have := gowersNorm_pow_eq_re (by decide : 1 ≤ 2) N a
      simpa [gowersPow_re_succ (by decide : 1 ≤ 1) N a] using this
    calc
      (gowersNorm 1 N a) ^ 4 = ((gowersNorm 1 N a) ^ 2) ^ 2 := by ring
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * (∑ v ∈ symBox N, (1 : ℝ) * gowersNorm 1 N (mulDiff N v a)) ^ 2 := by
          nlinarith [hsq]
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * (((symBox N).card : ℝ) *
            ∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ 2) := by
          have hc1 : (∑ _ ∈ symBox N, (1 : ℝ) ^ 2) = ((symBox N).card : ℝ) := by simp
          rw [← hc1]
          exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * (N : ℝ)) *
            ∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = 2 * ((N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ 2) := by
          field_simp [hNne]
      _ = 2 * (gowersNorm 2 N a) ^ 4 := by rw [h2]
  | succ k hk ih =>
    intro a
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm1 : 1 ≤ m + 1 := by omega
    have hm2 : 1 ≤ m + 2 := by omega
    have hm3 : 1 ≤ m + 3 := by omega
    have hrec1 : (gowersNorm (m + 2) N a) ^ (2 ^ (m + 2)) =
        (N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1)) := by
      rw [gowersNorm_pow_eq_re hm2 N a, gowersPow_re_succ hm1 N a]
    have hrec2 : (gowersNorm (m + 3) N a) ^ (2 ^ (m + 3)) =
        (N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2)) := by
      rw [gowersNorm_pow_eq_re hm3 N a, gowersPow_re_succ hm2 N a]
    have hcs : (∑ v ∈ symBox N, (1 : ℝ) *
        (gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 ≤
        ((symBox N).card : ℝ) *
          ∑ v ∈ symBox N, ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (symBox N) (fun _ => (1 : ℝ))
        (fun v => (gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1)))
      simpa using h
    have hterm_le : ∀ v ∈ symBox N,
        ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 ≤
          (2 : ℝ) ^ (2 ^ m) * (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2)) := by
      intro v _
      have hexp1 : ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 =
          ((gowersNorm (m + 1) N (mulDiff N v a)) ^ 4) ^ (2 ^ m) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      have hexp2 : (2 : ℝ) ^ (2 ^ m) * (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2)) =
          (2 * (gowersNorm (m + 2) N (mulDiff N v a)) ^ 4) ^ (2 ^ m) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        ring
      rw [hexp1, hexp2]
      exact pow_le_pow_left₀ (pow_nonneg (gowersNorm_nonneg _ _ _) 4) (ih (mulDiff N v a)) (2 ^ m)
    have hpow2m : ((gowersNorm (m + 2) N a) ^ 4) ^ (2 ^ (m + 1)) ≤
        (2 * (gowersNorm (m + 3) N a) ^ 4) ^ (2 ^ (m + 1)) := by
      have hlhs : ((gowersNorm (m + 2) N a) ^ 4) ^ (2 ^ (m + 1)) =
          ((gowersNorm (m + 2) N a) ^ (2 ^ (m + 2))) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      have hrhs : (2 * (gowersNorm (m + 3) N a) ^ 4) ^ (2 ^ (m + 1)) =
          (2 : ℝ) ^ (2 ^ (m + 1)) * (gowersNorm (m + 3) N a) ^ (2 ^ (m + 3)) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        ring
      rw [hlhs, hrhs, hrec1, hrec2]
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ (2 ^ (m + 1)) := by
        rw [← pow_succ']
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      calc
        ((N : ℝ)⁻¹ * ∑ v ∈ symBox N, (gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2
          = ((N : ℝ)⁻¹) ^ 2 *
              (∑ v ∈ symBox N, (1 : ℝ) *
                (gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 := by simp [mul_pow]
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * (((symBox N).card : ℝ) *
              ∑ v ∈ symBox N, ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * (N : ℝ)) *
              ∑ v ∈ symBox N, ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = 2 * (N : ℝ)⁻¹ *
              ∑ v ∈ symBox N, ((gowersNorm (m + 1) N (mulDiff N v a)) ^ (2 ^ (m + 1))) ^ 2 := by
          field_simp [hNne]
        _ ≤ 2 * (N : ℝ)⁻¹ *
              ∑ v ∈ symBox N,
                (2 : ℝ) ^ (2 ^ m) * (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) ?_
          positivity
        _ = (2 * (2 : ℝ) ^ (2 ^ m)) *
              ((N : ℝ)⁻¹ *
                ∑ v ∈ symBox N, (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2))) := by
          rw [← Finset.mul_sum]
          ring
        _ ≤ (2 : ℝ) ^ (2 ^ (m + 1)) *
              ((N : ℝ)⁻¹ *
                ∑ v ∈ symBox N, (gowersNorm (m + 2) N (mulDiff N v a)) ^ (2 ^ (m + 2))) := by
          refine mul_le_mul_of_nonneg_right h2pow ?_
          exact mul_nonneg (inv_nonneg.mpr hNpos.le)
            (Finset.sum_nonneg fun _ _ => pow_nonneg (gowersNorm_nonneg _ _ _) _)
    exact (pow_le_pow_iff_left₀ (pow_nonneg (gowersNorm_nonneg _ _ _) 4)
      (by positivity) (by positivity)).mp hpow2m

/-- Monotonicity of finite-interval Gowers norms: `‖a‖_{U^q} ≤ 2^{1/4} ‖a‖_{U^{q+1}}` (`q ≥ 1`). -/
theorem gowersNorm_mono {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (a : ℤ → ℂ) :
    gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a := by
  have h4 := gowersNorm_pow_four_mono hN hq a
  have hrpow4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs : ((2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a) ^ 4 =
      2 * (gowersNorm (q + 1) N a) ^ 4 := by
    rw [mul_pow, hrpow4]
  rw [← hrhs] at h4
  exact (pow_le_pow_iff_left₀ (gowersNorm_nonneg _ _ _)
    (mul_nonneg (by positivity) (gowersNorm_nonneg _ _ _)) (by decide)).mp h4

/-- Definiteness of `gowersNorm q N` on `[1, N]` for `q ≥ 2` and `N ≥ 1`. -/
theorem gowersNorm_eq_zero_iff {N q : ℕ} (hN : 1 ≤ N) (hq : 2 ≤ q) (a : ℤ → ℂ) :
    gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0 := by
  constructor
  · intro hzero
    have h2zero : gowersNorm 2 N a = 0 := by
      induction q, hq using Nat.le_induction with
      | base => exact hzero
      | succ k hk ih =>
        refine ih (le_antisymm ?_ (gowersNorm_nonneg k N a))
        have hm := gowersNorm_mono (q := k) hN (by omega) a
        rw [hzero, mul_zero] at hm
        exact hm
    have hpow2 : (gowersPow 2 N a).re = 0 := by
      have := gowersNorm_pow_eq_re (by decide : 1 ≤ 2) N a
      rw [h2zero] at this
      simpa using this.symm
    rw [gowersPow_re_succ (by decide : 1 ≤ 1) N a] at hpow2
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum0 : ∑ v ∈ symBox N, (gowersNorm 1 N (mulDiff N v a)) ^ (2 ^ 1) = 0 := by
      have hinv_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero hNpos.ne'
      exact (mul_eq_zero.mp hpow2).resolve_left hinv_ne
    have hv0 : (gowersNorm 1 N (mulDiff N 0 a)) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsum0 0 (zero_mem_symBox hN)
    have herg0 : ergAvg N (mulDiff N 0 a) = 0 := by
      have hn0 : ‖ergAvg N (mulDiff N 0 a)‖ = 0 := by
        rw [← gowersNorm_one_eq]
        exact sq_eq_zero_iff.mp hv0
      exact norm_eq_zero.mp hn0
    unfold ergAvg at herg0
    have hNc_ne : ((N : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hsum_c : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), mulDiff N 0 a n = 0 :=
      (mul_eq_zero.mp herg0).resolve_left hNc_ne
    have hsum_re : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hsum_c
      rw [Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun n hn => ?_
      unfold mulDiff
      rw [add_zero, onInterval_of_mem a hn, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    intro n hn1 hn2
    have hmem : n ∈ Finset.Icc (1 : ℤ) (N : ℤ) := Finset.mem_Icc.mpr ⟨hn1, hn2⟩
    have han : ‖a n‖ ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsum_re n hmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp han)
  · intro hvanish
    have hon : ∀ m : ℤ, onInterval N a m = 0 := by
      intro m
      unfold onInterval
      split_ifs with hm
      · exact hvanish m hm.1 hm.2
      · rfl
    have hpow0 : gowersPow q N a = 0 := by
      unfold gowersPow gowersInner
      simp_rw [hon, conjPow_zero_right]
      have hprod0 : (∏ _ : Fin q → Bool, (0 : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) rfl
      simp [hprod0]
    unfold gowersNorm
    rw [hpow0, Complex.zero_re, max_self, Real.zero_rpow]
    positivity

/-- Lemma 11(a): For `N ≥ 1` and `q ≥ 2`, `‖a‖_{U^q([1,N])}^{2^q}` is real and non-negative,
Gowers–Cauchy–Schwarz, the triangle inequality, and definiteness on `[1, N]` hold,
and for every `q ≥ 1`, `‖a‖_{U^q([1,N])} ≤ 2^{1/4} ‖a‖_{U^{q+1}([1,N])}`. -/
theorem lem_gowers_a {N : ℕ} (hN : 1 ≤ N) :
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : (Fin q → Bool) → ℤ → ℂ),
      ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω)) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a b : ℤ → ℂ),
      gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq a
    exact gowersPow_im_zero_and_re_nonneg (by omega) N a
  · intro q hq a
    exact gowersCauchySchwarz (by omega) N a
  · intro q hq a b
    exact gowersNorm_add_le (by omega) N a b
  · intro q hq a
    exact gowersNorm_eq_zero_iff hN hq a
  · intro q hq a
    exact gowersNorm_mono hN hq a

/-! ## Section 5: `L^∞` bound and asymmetric `L¹` stability (Lemma 11(b)) -/

/-- Lemma 11(b): For `N ≥ 1`, `q ≥ 1`, `M ≥ 0`, and `|a(n)| ≤ M` on `[1, N]`
(with no `L^∞` bound assumed on `b`), `‖a‖_{U^q} ≤ 2^{q/2^q} M` and asymmetric `L¹` stability holds. -/
theorem lem_gowers_b {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (a b : ℤ → ℂ) (ha : ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
    (gowersNorm q N a) ^ (2 ^ q) ≤
      gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
        ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
          (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let B := Fintype.piFinset (fun _ : Fin q => symBox N)
  have hBcard : (B.card : ℝ) ≤ (2 : ℝ) ^ q * (N : ℝ) ^ q := by
    have h1 : B.card = (symBox N).card ^ q := by
      simp [B, Fintype.card_piFinset]
    have h2 : (symBox N).card ^ q ≤ (2 * N) ^ q :=
      Nat.pow_le_pow_left (card_symBox_le N) q
    have h3 : ((2 * N) ^ q : ℕ) = 2 ^ q * N ^ q := Nat.mul_pow 2 N q
    exact_mod_cast (h1.trans_le (h2.trans_eq h3))
  have honM : ∀ m : ℤ, ‖onInterval N a m‖ ≤ M := norm_onInterval_le hM a ha
  constructor
  · have hpow_le : (gowersNorm q N a) ^ (2 ^ q) ≤
        ((2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M) ^ (2 ^ q) := by
      rw [gowersNorm_pow_eq_re hq N a, ← norm_gowersPow_eq_re hq N a]
      have hrhs : ((2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M) ^ (2 ^ q) =
          (2 : ℝ) ^ q * M ^ (2 ^ q) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        have h2ne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ h2ne, Real.rpow_natCast]
      rw [hrhs]
      unfold gowersPow gowersInner
      rw [norm_mul]
      have hinv : ‖((N : ℂ) ^ (q + 1))⁻¹‖ = ((N : ℝ) ^ (q + 1))⁻¹ := by simp
      rw [hinv]
      have hprod_le : ∀ (n : ℤ) (v : Fin q → ℤ),
          ‖∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖ ≤
            M ^ (2 ^ q) := by
        intro n v
        rw [norm_prod]
        calc
          ∏ ω : Fin q → Bool, ‖conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖
            ≤ ∏ _ : Fin q → Bool, M := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
              rw [norm_conjPow]
              exact honM _
          _ = M ^ (2 ^ q) := by simp [Finset.prod_const, Fintype.card_pi]
      calc
        ((N : ℝ) ^ (q + 1))⁻¹ *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ v ∈ B,
              ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖
          ≤ ((N : ℝ) ^ (q + 1))⁻¹ *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ v ∈ B, M ^ (2 ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hprod_le n v)
        _ = ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * (B.card : ℝ) * M ^ (2 ^ q)) := by
            simp [mul_assoc]
        _ ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * ((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM _)
            exact mul_le_mul_of_nonneg_left hBcard hNpos.le
        _ = (2 : ℝ) ^ q * M ^ (2 ^ q) := by
            rw [pow_succ']
            field_simp [hNne]
    exact (pow_le_pow_iff_left₀ (gowersNorm_nonneg _ _ _)
      (mul_nonneg (by positivity) hM) (by positivity)).mp hpow_le
  · let ω₀ : Fin q → Bool := fun _ => false
    let c₁ : (Fin q → Bool) → ℤ → ℂ := fun ω => if ω = ω₀ then b else a
    let c₂ : (Fin q → Bool) → ℤ → ℂ := fun ω => if ω = ω₀ then (fun m => a m - b m) else a
    have hsplit : gowersPow q N a = gowersInner q N c₁ + gowersInner q N c₂ := by
      unfold gowersPow gowersInner
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have herase : ∀ (c : (Fin q → Bool) → ℤ → ℂ),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (c ω) (n + bitDot ω v))) =
            onInterval N (c ω₀) n *
              ∏ ω ∈ Finset.univ.erase ω₀,
                conjPow (bitWeight ω) (onInterval N (c ω) (n + bitDot ω v)) := by
        intro c
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀)]
        simp [ω₀]
      rw [herase (fun _ => a), herase c₁, herase c₂]
      have hrest1 : (∏ ω ∈ Finset.univ.erase ω₀,
          conjPow (bitWeight ω) (onInterval N (c₁ ω) (n + bitDot ω v))) =
          ∏ ω ∈ Finset.univ.erase ω₀,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)) := by
        refine Finset.prod_congr rfl fun ω hω => ?_
        have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
        simp [c₁, hne]
      have hrest2 : (∏ ω ∈ Finset.univ.erase ω₀,
          conjPow (bitWeight ω) (onInterval N (c₂ ω) (n + bitDot ω v))) =
          ∏ ω ∈ Finset.univ.erase ω₀,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)) := by
        refine Finset.prod_congr rfl fun ω hω => ?_
        have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
        simp [c₂, hne]
      rw [hrest1, hrest2, ← add_mul]
      congr 1
      simp [c₁, c₂, onInterval_of_mem _ hn]
    have hcard_erase : (Finset.univ.erase ω₀).card = 2 ^ q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ω₀)]
      simp [Fintype.card_pi]
    have hterm1 : ‖gowersInner q N c₁‖ ≤ gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) := by
      refine (gowersCauchySchwarz hq N c₁).trans_eq ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀)]
      have h0 : gowersNorm q N (c₁ ω₀) = gowersNorm q N b := by simp [c₁]
      have hr : (∏ ω ∈ Finset.univ.erase ω₀, gowersNorm q N (c₁ ω)) =
          (gowersNorm q N a) ^ (2 ^ q - 1) := by
        calc
          ∏ ω ∈ Finset.univ.erase ω₀, gowersNorm q N (c₁ ω)
            = ∏ _ ∈ Finset.univ.erase ω₀, gowersNorm q N a := by
              refine Finset.prod_congr rfl fun ω hω => ?_
              simp [c₁, Finset.ne_of_mem_erase hω]
          _ = (gowersNorm q N a) ^ (2 ^ q - 1) := by
              rw [Finset.prod_const, hcard_erase]
      rw [h0, hr]
    have hterm2 : ‖gowersInner q N c₂‖ ≤
        ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
          (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
      unfold gowersInner
      rw [norm_mul]
      have hinv : ‖((N : ℂ) ^ (q + 1))⁻¹‖ = ((N : ℝ) ^ (q + 1))⁻¹ := by simp
      rw [hinv]
      have hpt : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ v ∈ B,
          ‖∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (c₂ ω) (n + bitDot ω v))‖ ≤
            ‖a n - b n‖ * M ^ (2 ^ q - 1) := by
        intro n hn v _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀), norm_mul, norm_prod]
        have h0 : ‖conjPow (bitWeight ω₀) (onInterval N (c₂ ω₀) (n + bitDot ω₀ v))‖ =
            ‖a n - b n‖ := by
          simp [ω₀, c₂, onInterval_of_mem _ hn]
        rw [h0]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc
          ∏ ω ∈ Finset.univ.erase ω₀, ‖conjPow (bitWeight ω) (onInterval N (c₂ ω) (n + bitDot ω v))‖
            ≤ ∏ _ ∈ Finset.univ.erase ω₀, M := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω hω => ?_
              rw [norm_conjPow]
              have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
              simpa [c₂, hne] using honM (n + bitDot ω v)
          _ = M ^ (2 ^ q - 1) := by rw [Finset.prod_const, hcard_erase]
      calc
        ((N : ℝ) ^ (q + 1))⁻¹ *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ v ∈ B,
              ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (c₂ ω) (n + bitDot ω v))‖
          ≤ ((N : ℝ) ^ (q + 1))⁻¹ *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ _ ∈ B, ‖a n - b n‖ * M ^ (2 ^ q - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => hpt n hn v hv)
        _ = ((N : ℝ) ^ (q + 1))⁻¹ *
              ((B.card : ℝ) * M ^ (2 ^ q - 1) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hpull :
                ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), (B.card : ℝ) * (‖a x - b x‖ * M ^ (2 ^ q - 1)) =
                  (B.card : ℝ) * M ^ (2 ^ q - 1) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hpull]
        _ ≤ ((N : ℝ) ^ (q + 1))⁻¹ *
              (((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q - 1) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            exact mul_le_mul_of_nonneg_right hBcard (pow_nonneg hM _)
        _ = ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
              (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            push_cast
            rw [pow_succ']
            field_simp [hNne]
    calc
      (gowersNorm q N a) ^ (2 ^ q) = ‖gowersPow q N a‖ := by
        rw [gowersNorm_pow_eq_re hq N a, norm_gowersPow_eq_re hq N a]
      _ ≤ ‖gowersInner q N c₁‖ + ‖gowersInner q N c₂‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
            ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
              (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) :=
        add_le_add hterm1 hterm2

/-! ## Section 6: Lacunary interpolation and lacunary convergence (Lemma 11(c)) -/

private lemma gowersNorm_shift_subinterval {q A K M : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hAKM : A + K ≤ M) (b : ℤ → ℂ) :
    gowersNorm q M (fun n => onInterval K b (n - (A : ℤ))) =
      ((K : ℝ) / (M : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q K b := by
  have hM : 1 ≤ M := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f : ℤ → ℂ := fun n => onInterval K b (n - (A : ℤ))
  have honM : ∀ m : ℤ, onInterval M f m = f m := by
    intro m
    change (if 1 ≤ m ∧ m ≤ (M : ℤ) then onInterval K b (m - (A : ℤ)) else 0) =
      onInterval K b (m - (A : ℤ))
    unfold onInterval
    split_ifs <;> first | (exfalso; omega) | rfl
  have hsum_eq :
      ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox M),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval M f (n + bitDot ω v))) =
      ∑ m ∈ Finset.Icc (1 : ℤ) (K : ℤ),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox K),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval K b (m + bitDot ω v))) := by
    simp_rw [honM]
    have hsub_n : Finset.Icc ((A : ℤ) + 1) ((A : ℤ) + (K : ℤ)) ⊆ Finset.Icc (1 : ℤ) (M : ℤ) := by
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    have hsub_v : Fintype.piFinset (fun _ : Fin q => symBox K) ⊆
        Fintype.piFinset (fun _ : Fin q => symBox M) := by
      intro v hv
      rw [Fintype.mem_piFinset] at hv ⊢
      intro i
      have hvi := hv i
      unfold symBox at hvi ⊢
      rw [Finset.mem_Ioo] at hvi ⊢
      omega
    have hvanish_n : ∀ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        n ∉ Finset.Icc ((A : ℤ) + 1) ((A : ℤ) + (K : ℤ)) →
          ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox M),
            (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (f (n + bitDot ω v))) = 0 := by
      intro n _ hn_not
      refine Finset.sum_eq_zero fun v _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin q => false)) ?_
      rw [bitDot_zero_left, add_zero]
      have hnotK : n - (A : ℤ) ∉ Finset.Icc (1 : ℤ) (K : ℤ) := by
        rw [Finset.mem_Icc] at hn_not ⊢
        omega
      simp [f, onInterval_of_not_mem b hnotK]
    rw [← Finset.sum_subset hsub_n hvanish_n]
    have hvanish_v : ∀ n ∈ Finset.Icc ((A : ℤ) + 1) ((A : ℤ) + (K : ℤ)),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox M),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (f (n + bitDot ω v))) =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox K),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (f (n + bitDot ω v))) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      refine (Finset.sum_subset hsub_v fun v _ hv_not => ?_).symm
      rw [Fintype.mem_piFinset] at hv_not
      push Not at hv_not
      obtain ⟨i, hi_not⟩ := hv_not
      let ω_i : Fin q → Bool := fun j => decide (j = i)
      refine Finset.prod_eq_zero (Finset.mem_univ ω_i) ?_
      have hdot : bitDot ω_i v = v i := by
        unfold bitDot ω_i
        simp
      rw [hdot]
      have hnotK : (n + v i) - (A : ℤ) ∉ Finset.Icc (1 : ℤ) (K : ℤ) := by
        unfold symBox at hi_not
        rw [Finset.mem_Ioo] at hi_not
        rw [Finset.mem_Icc]
        omega
      simp [f, onInterval_of_not_mem b hnotK]
    rw [Finset.sum_congr rfl hvanish_v]
    refine Finset.sum_bij (fun n _ => n - (A : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ heq
      linarith
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m + (A : ℤ), ?_, by ring⟩
      rw [Finset.mem_Icc]
      omega
    · intro n _
      refine Finset.sum_congr rfl fun v _ => Finset.prod_congr rfl fun ω _ => ?_
      unfold f
      congr 2
      ring
  have hpow_c : (M : ℂ) ^ (q + 1) * gowersPow q M f = (K : ℂ) ^ (q + 1) * gowersPow q K b := by
    unfold gowersPow gowersInner
    have hMc : (M : ℂ) ^ (q + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have hKc : (K : ℂ) ^ (q + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    rw [← mul_assoc, mul_inv_cancel₀ hMc, one_mul, ← mul_assoc, mul_inv_cancel₀ hKc, one_mul,
      hsum_eq]
  have hpow_re : (M : ℝ) ^ (q + 1) * (gowersNorm q M f) ^ (2 ^ q) =
      (K : ℝ) ^ (q + 1) * (gowersNorm q K b) ^ (2 ^ q) := by
    rw [gowersNorm_pow_eq_re hq M f, gowersNorm_pow_eq_re hq K b]
    have hre := congrArg Complex.re hpow_c
    have hMcast : ((M : ℂ) ^ (q + 1)) = (((M : ℝ) ^ (q + 1) : ℝ) : ℂ) := by push_cast; rfl
    have hKcast : ((K : ℂ) ^ (q + 1)) = (((K : ℝ) ^ (q + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hMcast, hKcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have hpow_eq : (gowersNorm q M f) ^ (2 ^ q) =
      (((K : ℝ) / (M : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q K b) ^
        (2 ^ q) := by
    rw [mul_pow, ← Real.rpow_natCast (((K : ℝ) / (M : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity)]
    have h2ne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h2ne, Real.rpow_natCast, div_pow]
    have hMpow_ne : (M : ℝ) ^ (q + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
    apply mul_left_cancel₀ hMpow_ne
    rw [hpow_re]
    field_simp [hMpow_ne]
  have hnonneg_rhs :
      0 ≤ ((K : ℝ) / (M : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q K b :=
    mul_nonneg (by positivity) (gowersNorm_nonneg _ _ _)
  exact le_antisymm
    ((pow_le_pow_iff_left₀ (gowersNorm_nonneg _ _ _) hnonneg_rhs (by positivity)).mp hpow_eq.le)
    ((pow_le_pow_iff_left₀ hnonneg_rhs (gowersNorm_nonneg _ _ _) (by positivity)).mp hpow_eq.ge)

/-- Lemma 11(c): Lacunary interpolation (eq. (21)) for `1`-bounded `a : ℤ → ℂ`, `1 ≤ N ≤ M`,
`q ≥ 1`, and its lacunary-subsequence convergence corollary. -/
theorem lem_gowers_c {q : ℕ} (hq : 1 ≤ q) (a : ℤ → ℂ) (ha : ∀ n : ℤ, ‖a n‖ ≤ 1) :
    (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
      gowersNorm q N a ≤
        ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
          2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
    ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0)) := by
  let α : ℝ := ((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
  have hα_pos : 0 < α := by positivity
  have hpart1 : ∀ (N M : ℕ), 1 ≤ N → N ≤ M →
      gowersNorm q N a ≤
        ((M : ℝ) / (N : ℝ)) ^ α * gowersNorm q M a +
          2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ α := by
    intro N M hN hNM
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hEq : N = M
    · subst hEq
      rw [div_self hNpos.ne', Real.one_rpow, one_mul, Nat.sub_self, Nat.cast_zero, zero_div,
        Real.zero_rpow hα_pos.ne', mul_zero, add_zero]
    · have hlt : N < M := lt_of_le_of_ne hNM hEq
      have hK : 1 ≤ M - N := by omega
      have h1 : gowersNorm q M (onInterval N a) =
          ((N : ℝ) / (M : ℝ)) ^ α * gowersNorm q N a := by
        have hshift := gowersNorm_shift_subinterval (q := q) (A := 0) (K := N) (M := M)
          hq hN (by omega) a
        have hfn : (fun n : ℤ => onInterval N a (n - ((0 : ℕ) : ℤ))) = onInterval N a := by
          funext n; simp
        rw [hfn] at hshift
        exact hshift
      let f_tail : ℤ → ℂ := fun n => onInterval (M - N) (fun m => a (m + (N : ℤ))) (n - (N : ℤ))
      have h2 : gowersNorm q M f_tail =
          (((M - N : ℕ) : ℝ) / (M : ℝ)) ^ α * gowersNorm q (M - N) (fun m => a (m + (N : ℤ))) :=
        gowersNorm_shift_subinterval (q := q) (A := N) (K := M - N) (M := M)
          hq hK (by omega) (fun m => a (m + (N : ℤ)))
      have hdecomp : onInterval N a = fun n => onInterval M a n + (-f_tail n) := by
        funext n
        unfold f_tail onInterval
        split_ifs <;> first | (exfalso; omega) | simp [sub_add_cancel]
      have htri : gowersNorm q M (onInterval N a) ≤ gowersNorm q M a + gowersNorm q M f_tail := by
        rw [hdecomp]
        refine (gowersNorm_add_le hq M (onInterval M a) (fun n => -f_tail n)).trans_eq ?_
        rw [gowersNorm_onInterval, gowersNorm_neg hq M f_tail]
      have htail_bdd : gowersNorm q (M - N) (fun m => a (m + (N : ℤ))) ≤ 2 := by
        have hb := (lem_gowers_b hK hq zero_le_one (fun m => a (m + (N : ℤ))) 0
          (fun m _ _ => ha (m + (N : ℤ)))).1
        rw [mul_one] at hb
        refine hb.trans ?_
        have hexp_le : (q : ℝ) / ((2 ^ q : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
        calc
          (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 2 := Real.rpow_one 2
      have hMN_mul : ((M : ℝ) / (N : ℝ)) ^ α * ((N : ℝ) / (M : ℝ)) ^ α = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have : ((M : ℝ) / (N : ℝ)) * ((N : ℝ) / (M : ℝ)) = 1 := by
          field_simp [hNpos.ne', hMpos.ne']
        rw [this, Real.one_rpow]
      have hMN_tail :
          ((M : ℝ) / (N : ℝ)) ^ α * (((M - N : ℕ) : ℝ) / (M : ℝ)) ^ α =
            (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [hNpos.ne', hMpos.ne']
      calc
        gowersNorm q N a
          = ((M : ℝ) / (N : ℝ)) ^ α * (((N : ℝ) / (M : ℝ)) ^ α * gowersNorm q N a) := by
              rw [← mul_assoc, hMN_mul, one_mul]
        _ = ((M : ℝ) / (N : ℝ)) ^ α * gowersNorm q M (onInterval N a) := by rw [h1]
        _ ≤ ((M : ℝ) / (N : ℝ)) ^ α * (gowersNorm q M a + gowersNorm q M f_tail) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
        _ = ((M : ℝ) / (N : ℝ)) ^ α * gowersNorm q M a +
              (((M : ℝ) / (N : ℝ)) ^ α * (((M - N : ℕ) : ℝ) / (M : ℝ)) ^ α) *
                gowersNorm q (M - N) (fun m => a (m + (N : ℤ))) := by
              rw [mul_add, h2, mul_assoc]
        _ ≤ ((M : ℝ) / (N : ℝ)) ^ α * gowersNorm q M a +
              2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ α := by
              rw [hMN_tail, mul_comm _ (gowersNorm q (M - N) _)]
              refine add_le_add le_rfl ?_
              exact mul_le_mul_of_nonneg_right htail_bdd (by positivity)
  refine ⟨hpart1, ?_⟩
  intro hlac
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min ((1 : ℝ) / 2) (((ε / 4) ^ (1 / α)) / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    positivity
  obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn hδ_pos
  let ρ : ℚ := 1 + r
  have hr0_rat : (0 : ℚ) < r := by exact_mod_cast hr0
  have hρ1 : 1 < ρ := by simp [ρ, hr0_rat]
  have hρ2 : ρ < 2 := by
    have hδ_le : δ ≤ (1 : ℝ) / 2 := min_le_left _ _
    have : (1 : ℝ) + (r : ℝ) < 2 := by linarith
    exact_mod_cast this
  have hρR_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hρR_lt2 : (ρ : ℝ) < 2 := by exact_mod_cast hρ2
  have hρ_sub_pos : 0 < (ρ : ℝ) - 1 := by linarith
  have h4α_pos : 0 < (4 : ℝ) ^ α := by positivity
  have h_lac_conv := Metric.tendsto_atTop.mp (hlac ρ hρ1 hρ2) ((ε / 2) / ((4 : ℝ) ^ α))
    (div_pos (half_pos hε) h4α_pos)
  obtain ⟨K, hK⟩ := h_lac_conv
  let M_seq : ℕ → ℕ := fun j => ⌊(ρ : ℝ) ^ j⌋₊
  have hM_mono : Monotone M_seq := by
    intro i j hij
    exact Nat.floor_mono (pow_le_pow_right₀ hρR_gt1.le hij)
  have hM_unbdd : ∀ N : ℕ, ∃ J : ℕ, N < M_seq J := by
    intro N
    have htend := tendsto_pow_atTop_atTop_of_one_lt hρR_gt1
    obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp htend ((N : ℝ) + 1)).exists
    refine ⟨J, ?_⟩
    have hle : N + 1 ≤ M_seq J := Nat.le_floor (by exact_mod_cast hJ)
    omega
  let N₀ : ℕ := max (max 1 (M_seq K)) ⌈2 / ((ρ : ℝ) - 1)⌉₊
  refine ⟨N₀, fun N hNN₀ => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 (M_seq K)).trans ((le_max_left _ _).trans hNN₀)
  have hNMK : M_seq K ≤ N := (le_max_right 1 (M_seq K)).trans ((le_max_left _ _).trans hNN₀)
  have hNceil : ⌈2 / ((ρ : ℝ) - 1)⌉₊ ≤ N := (le_max_right _ _).trans hNN₀
  have hN_large : 2 / ((ρ : ℝ) - 1) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNceil)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  classical
  let hex := hM_unbdd N
  let j₁ : ℕ := Nat.find hex
  have hj₁_spec : N < M_seq j₁ := Nat.find_spec hex
  have hKj₁ : K + 1 ≤ j₁ := by
    by_contra hlt
    have hle : j₁ ≤ K := by omega
    have : M_seq j₁ ≤ N := (hM_mono hle).trans hNMK
    omega
  let j : ℕ := j₁ - 1
  have hj1_eq : j + 1 = j₁ := by omega
  have hKj1 : K ≤ j₁ := by omega
  have hj_lt : j < j₁ := by omega
  have hMj_le : M_seq j ≤ N := not_lt.mp (Nat.find_min hex hj_lt)
  have hN_le_Mj1 : N ≤ M_seq j₁ := hj₁_spec.le
  have hpow_j_lt : (ρ : ℝ) ^ j < (N : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    have : N + 1 ≤ M_seq j := Nat.le_floor (by exact_mod_cast hge)
    omega
  have hMj1_le_pow : (M_seq j₁ : ℝ) ≤ (ρ : ℝ) ^ j₁ :=
    Nat.floor_le (by positivity)
  have hMj1_bound : (M_seq j₁ : ℝ) ≤ (ρ : ℝ) * ((N : ℝ) + 1) := by
    calc
      (M_seq j₁ : ℝ) ≤ (ρ : ℝ) ^ j₁ := hMj1_le_pow
      _ = (ρ : ℝ) * (ρ : ℝ) ^ j := by rw [← hj1_eq, pow_succ']
      _ ≤ (ρ : ℝ) * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hpow_j_lt.le (by positivity)
  have hratio1 : (M_seq j₁ : ℝ) / (N : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hNpos]
    have h1leN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hratio1_pow : ((M_seq j₁ : ℝ) / (N : ℝ)) ^ α ≤ (4 : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hratio1 hα_pos.le
  have hfirst : ((M_seq j₁ : ℝ) / (N : ℝ)) ^ α * gowersNorm q (M_seq j₁) a < ε / 2 := by
    have hk_dist := hK j₁ hKj1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg _ _ _)] at hk_dist
    calc
      ((M_seq j₁ : ℝ) / (N : ℝ)) ^ α * gowersNorm q (M_seq j₁) a
        ≤ (4 : ℝ) ^ α * gowersNorm q (M_seq j₁) a :=
          mul_le_mul_of_nonneg_right hratio1_pow (gowersNorm_nonneg _ _ _)
      _ < (4 : ℝ) ^ α * ((ε / 2) / (4 : ℝ) ^ α) :=
          mul_lt_mul_of_pos_left hk_dist h4α_pos
      _ = ε / 2 := mul_div_cancel₀ _ h4α_pos.ne'
  have hratio2 : ((M_seq j₁ - N : ℕ) : ℝ) / (N : ℝ) ≤ 2 * ((ρ : ℝ) - 1) := by
    rw [Nat.cast_sub hN_le_Mj1, div_le_iff₀ hNpos]
    have h2N : (2 : ℝ) ≤ (N : ℝ) * ((ρ : ℝ) - 1) := (div_le_iff₀ hρ_sub_pos).mp hN_large
    nlinarith
  have h2ρ_lt : 2 * ((ρ : ℝ) - 1) < (ε / 4) ^ (1 / α) := by
    have h1 : (ρ : ℝ) - 1 = (r : ℝ) := by push_cast [ρ]; ring
    have h2 : δ ≤ ((ε / 4) ^ (1 / α)) / 2 := min_le_right _ _
    linarith
  have hsecond : 2 * (((M_seq j₁ - N : ℕ) : ℝ) / (N : ℝ)) ^ α < ε / 2 := by
    have hpow_le : (((M_seq j₁ - N : ℕ) : ℝ) / (N : ℝ)) ^ α ≤ (2 * ((ρ : ℝ) - 1)) ^ α :=
      Real.rpow_le_rpow (by positivity) hratio2 hα_pos.le
    have hpow_lt : (2 * ((ρ : ℝ) - 1)) ^ α < ((ε / 4) ^ (1 / α)) ^ α :=
      Real.rpow_lt_rpow (by positivity) h2ρ_lt hα_pos
    have hpow_cancel : ((ε / 4) ^ (1 / α)) ^ α = ε / 4 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg _ _ _)]
  calc
    gowersNorm q N a
      ≤ ((M_seq j₁ : ℝ) / (N : ℝ)) ^ α * gowersNorm q (M_seq j₁) a +
          2 * (((M_seq j₁ - N : ℕ) : ℝ) / (N : ℝ)) ^ α :=
        hpart1 N (M_seq j₁) hN1 hN_le_Mj1
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hsecond
    _ = ε := add_halves ε

/-! ## Section 7: Host–Kra nilsequence criterion (Lemma 11(d)) -/

private lemma isNilsequence_zero_const {ψ : ℤ → ℂ} (hψ : IsNilsequence 0 ψ) :
    ∀ n : ℤ, ψ n = ψ 0 := by
  intro n
  by_contra hne
  have hpos : 0 < ‖ψ n - ψ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ψ₀, hbasic, hclose⟩ := hψ (‖ψ n - ψ 0‖ / 2) (half_pos hpos)
  unfold IsBasicNilsequence at hbasic
  simp only [↓reduceIte] at hbasic
  obtain ⟨c, hc⟩ := hbasic
  have hn := hclose n
  have h0 := hclose 0
  rw [hc n] at hn
  rw [hc 0] at h0
  have htri : ‖ψ n - ψ 0‖ ≤ ‖ψ n - c‖ + ‖ψ 0 - c‖ := by
    calc
      ‖ψ n - ψ 0‖ = ‖(ψ n - c) - (ψ 0 - c)‖ := by ring_nf
      _ ≤ ‖ψ n - c‖ + ‖ψ 0 - c‖ := norm_sub_le _ _
  linarith

private lemma sum_Icc_one_eq_range (N : ℕ) (g : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), g n = ∑ j ∈ Finset.range N, g ((j : ℤ) + 1) := by
  symm
  refine Finset.sum_bij (fun j _ => (j : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨(n - 1).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro _ _
    rfl

private lemma norm_sum_Icc_shift_sub (N : ℕ) (b : ℤ → ℂ) (hb : ∀ m : ℤ, ‖b m‖ ≤ 1) (k : ℕ) :
    ‖(∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ))) -
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n)‖ ≤ 2 * (k : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep :
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + ((k + 1 : ℕ) : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ))) =
        b ((N : ℤ) + 1 + (k : ℤ)) - b (1 + (k : ℤ)) := by
      rw [sum_Icc_one_eq_range, sum_Icc_one_eq_range]
      let g : ℕ → ℂ := fun j => b ((j : ℤ) + 1 + (k : ℤ))
      have h1 : (∑ j ∈ Finset.range N, b (((j : ℤ) + 1) + ((k + 1 : ℕ) : ℤ))) =
          ∑ j ∈ Finset.range N, g (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [g]
        congr 1
        ring
      have h2 : (∑ j ∈ Finset.range N, b (((j : ℤ) + 1) + (k : ℤ))) =
          ∑ j ∈ Finset.range N, g j := rfl
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub g N]
      dsimp [g]
    have hsplit :
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + ((k + 1 : ℕ) : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n) =
        ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + ((k + 1 : ℕ) : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ)))) +
        ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n)) := by
      abel
    rw [hsplit]
    calc
      ‖((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + ((k + 1 : ℕ) : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ)))) +
        ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (k : ℤ))) -
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n))‖
        ≤ ‖b ((N : ℤ) + 1 + (k : ℤ)) - b (1 + (k : ℤ))‖ + 2 * (k : ℝ) := by
          rw [← hstep]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      _ ≤ (‖b ((N : ℤ) + 1 + (k : ℤ))‖ + ‖b (1 + (k : ℤ))‖) + 2 * (k : ℝ) :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (1 + 1) + 2 * (k : ℝ) :=
          add_le_add (add_le_add (hb _) (hb _)) le_rfl
      _ = 2 * ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring

/-- Lemma 11(d): Host–Kra nilsequence criterion (eq. (22)); `q = 1` is unconditional,
and `q ≥ 2` uses the explicit published input `HostKraNilsequenceCriterion`. -/
theorem lem_gowers_d (hHK : HostKraNilsequenceCriterion) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ → ℂ) (ha : ∀ n : ℤ, ‖a n‖ ≤ 1) (hcond : SatisfiesHKCondition q a) :
    ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
      Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0) := by
  by_cases hq2 : 2 ≤ q
  · exact hHK q hq2 a ha hcond
  · have hq1 : q = 1 := by omega
    subst hq1
    intro ψ hψ
    have hconst := isNilsequence_zero_const hψ
    have hrew_w : (fun N : ℕ => weightedErgAvg N ψ a) = fun N : ℕ => ψ 0 * ergAvg N a := by
      funext N
      unfold weightedErgAvg ergAvg
      simp_rw [hconst, ← Finset.mul_sum]
      ring
    rw [hrew_w]
    suffices herg : Tendsto (fun N : ℕ => ergAvg N a) atTop (𝓝 0) by
      simpa using herg.const_mul (ψ 0)
    let corr : ℕ → ℕ → ℝ := fun N d =>
      ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n * starRingEnd ℂ (a (n + (d : ℤ)))‖
    let hkInner : ℕ → ℕ → ℝ := fun H N =>
      ((H : ℝ))⁻¹ * ∑ d ∈ Finset.range H, corr N d
    have hhk_eq : ∀ (H N : ℕ),
        ((H : ℝ) ^ 1)⁻¹ *
          (∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range H),
            ‖((N : ℂ))⁻¹ *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ η : Fin 1 → Bool,
                  conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖) =
        hkInner H N := by
      intro H N
      unfold hkInner corr
      rw [pow_one]
      congr 1
      refine Finset.sum_bij (fun h _ => h 0) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Fintype.mem_piFinset] at hh
        exact hh 0
      · intro h₁ _ h₂ _ heq
        funext i
        rw [Fin.eq_zero i]
        exact heq
      · intro d hd
        refine ⟨fun _ => d, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro _
        exact hd
      · intro h _
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [prod_fin1_bool]
        have hf : (fun i : Fin 1 => (h i : ℤ)) = (fun _ : Fin 1 => (h 0 : ℤ)) := by
          funext i; rw [Fin.eq_zero i]
        have hw0 : bitWeight (fun _ : Fin 1 => false) = 0 := by simp [bitWeight]
        have hw1 : bitWeight (fun _ : Fin 1 => true) = 1 := by simp [bitWeight]
        have hd0 : bitDot (fun _ : Fin 1 => false) (fun _ : Fin 1 => (h 0 : ℤ)) = 0 := by
          simp [bitDot]
        have hd1 : bitDot (fun _ : Fin 1 => true) (fun _ : Fin 1 => (h 0 : ℤ)) = (h 0 : ℤ) := by
          simp [bitDot]
        rw [hf, hw0, hw1, hd0, hd1]
        simp
    have hcond' : Tendsto (fun H : ℕ => limsup (fun N : ℕ => hkInner H N) atTop) atTop (𝓝 0) := by
      unfold SatisfiesHKCondition at hcond
      simp_rw [hhk_eq] at hcond
      exact hcond
    have hcorr_le : ∀ N d : ℕ, corr N d ≤ 1 := by
      intro N d
      unfold corr
      by_cases hN0 : N = 0
      · subst hN0; simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        rw [norm_mul]
        have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
        rw [hinv]
        calc
          (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n * starRingEnd ℂ (a (n + (d : ℤ)))‖
            ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              rw [norm_mul, Complex.norm_conj]
              exact (mul_le_mul (ha n) (ha _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          _ = 1 := by
              simp [hNpos.ne']
    have hhk_bdd : ∀ H : ℕ, IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => hkInner H N) := by
      intro H
      refine ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => ?_)⟩
      unfold hkInner
      by_cases hH0 : H = 0
      · subst hH0; simp
      · have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
        calc
          (H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, corr N d
            ≤ (H : ℝ)⁻¹ * ∑ _ ∈ Finset.range H, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hcorr_le N d)
                (inv_nonneg.mpr hHpos.le)
          _ = 1 := by simp [hHpos.ne']
    -- Van der Corput inequality on [1, N] with shifts 0..H-1:
    have hvdc : ∀ (H N : ℕ), 1 ≤ H → 1 ≤ N →
        ‖ergAvg N a‖ ≤
          2 * ((H : ℝ) / (N : ℝ)) +
            Real.sqrt (2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N) := by
      intro H N hH hN
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      let S : ℂ := ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ d ∈ Finset.range H, a (n + (d : ℤ))
      have hstep1 : ‖ergAvg N a‖ ≤ 2 * ((H : ℝ) / (N : ℝ)) + ((H : ℝ) * (N : ℝ))⁻¹ * ‖S‖ := by
        have hdiff_eq :
            ergAvg N a - ((H : ℂ) * (N : ℂ))⁻¹ * S =
              -((H : ℂ) * (N : ℂ))⁻¹ *
                ∑ d ∈ Finset.range H,
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (d : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n)) := by
          unfold S ergAvg
          rw [Finset.sum_comm]
          have hHc : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hHc, hNc]
          ring
        have hdiff_norm : ‖ergAvg N a - ((H : ℂ) * (N : ℂ))⁻¹ * S‖ ≤ 2 * ((H : ℝ) / (N : ℝ)) := by
          rw [hdiff_eq, norm_mul, norm_neg]
          have hinv : ‖((H : ℂ) * (N : ℂ))⁻¹‖ = ((H : ℝ) * (N : ℝ))⁻¹ := by simp
          rw [hinv]
          calc
            ((H : ℝ) * (N : ℝ))⁻¹ *
                ‖∑ d ∈ Finset.range H,
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (d : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n))‖
              ≤ ((H : ℝ) * (N : ℝ))⁻¹ * ∑ _ ∈ Finset.range H, (2 * (H : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
                refine (norm_sum_Icc_shift_sub N a ha d).trans ?_
                have hd_le : (d : ℝ) ≤ (H : ℝ) := by
                  exact_mod_cast (Finset.mem_range.mp hd).le
                linarith
            _ = 2 * ((H : ℝ) / (N : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                field_simp [hHne, hNne]
        calc
          ‖ergAvg N a‖
            = ‖(ergAvg N a - ((H : ℂ) * (N : ℂ))⁻¹ * S) + ((H : ℂ) * (N : ℂ))⁻¹ * S‖ := by
                ring_nf
          _ ≤ ‖ergAvg N a - ((H : ℂ) * (N : ℂ))⁻¹ * S‖ + ‖((H : ℂ) * (N : ℂ))⁻¹ * S‖ :=
                norm_add_le _ _
          _ ≤ 2 * ((H : ℝ) / (N : ℝ)) + ((H : ℝ) * (N : ℝ))⁻¹ * ‖S‖ := by
                refine add_le_add hdiff_norm ?_
                rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      refine hstep1.trans (add_le_add le_rfl ?_)
      -- Bound ‖S‖² via Cauchy–Schwarz in n:
      have hS_cs : ‖S‖ ^ 2 ≤
          (N : ℝ) *
            ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖ := by
        have h1 : ‖S‖ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (1 : ℝ) * ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ := by
          simpa [S] using norm_sum_le (Finset.Icc (1 : ℤ) (N : ℤ))
            (fun n => ∑ d ∈ Finset.range H, a (n + (d : ℤ)))
        have h2 : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (1 : ℝ) * ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖) ^ 2 ≤
            (N : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ ^ 2 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℤ) (N : ℤ))
            (fun _ => (1 : ℝ)) (fun n => ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖)
          simpa using hcs
        refine (pow_le_pow_left₀ (norm_nonneg S) h1 2).trans (h2.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hNpos.le
        have hsq_sum :
            (((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ ^ 2 : ℝ)) : ℂ) =
            ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ))) := by
          rw [Complex.ofReal_sum]
          simp_rw [← mul_star_self_eq_norm_sq, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
        have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ ^ 2
            = ‖(((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖∑ d ∈ Finset.range H, a (n + (d : ℤ))‖ ^ 2 : ℝ)) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
          _ ≤ ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
                ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖ := by
              rw [hsq_sum]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _)
      have hpair_le : ∀ {u v : ℕ}, u ≤ v → u < H →
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            a (n + (u : ℤ)) * starRingEnd ℂ (a (n + (v : ℤ)))‖ ≤
          2 * (H : ℝ) + (N : ℝ) * corr N (v - u) := by
        intro u v huv huH
        let d : ℕ := v - u
        let b : ℤ → ℂ := fun m => a m * starRingEnd ℂ (a (m + (d : ℤ)))
        have hb : ∀ m : ℤ, ‖b m‖ ≤ 1 := by
          intro m
          dsimp [b]
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (ha m) (ha _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hrew_b : ∀ n : ℤ, b (n + (u : ℤ)) =
            a (n + (u : ℤ)) * starRingEnd ℂ (a (n + (v : ℤ))) := by
          intro n
          dsimp [b, d]
          have hvu : (u : ℤ) + ((v - u : ℕ) : ℤ) = (v : ℤ) := by omega
          rw [add_assoc, hvu]
        simp_rw [← hrew_b]
        have hshift := norm_sum_Icc_shift_sub N b hb u
        have hbase : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n‖ = (N : ℝ) * corr N d := by
          unfold corr
          dsimp [b]
          rw [norm_mul]
          have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
          rw [hinv, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
        have hu_le : (u : ℝ) ≤ (H : ℝ) := by exact_mod_cast huH.le
        calc
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (u : ℤ))‖
            = ‖((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (u : ℤ))) -
                (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n)) +
                (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n)‖ := by
              rw [sub_add_cancel]
          _ ≤ 2 * (u : ℝ) + (N : ℝ) * corr N d := by
              rw [← hbase]
              exact (norm_add_le _ _).trans (add_le_add hshift le_rfl)
          _ ≤ 2 * (H : ℝ) + (N : ℝ) * corr N d := by linarith
      have hpair_dist : ∀ d₁ ∈ Finset.range H, ∀ d₂ ∈ Finset.range H,
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖ ≤
          2 * (H : ℝ) + (N : ℝ) * corr N (Nat.dist d₁ d₂) := by
        intro d₁ hd₁ d₂ hd₂
        rw [Finset.mem_range] at hd₁ hd₂
        by_cases hle : d₁ ≤ d₂
        · have hdist : Nat.dist d₁ d₂ = d₂ - d₁ := Nat.dist_eq_sub_of_le hle
          rw [hdist]
          exact hpair_le hle hd₁
        · have hle' : d₂ ≤ d₁ := by omega
          have hdist : Nat.dist d₁ d₂ = d₁ - d₂ := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle']
          rw [hdist]
          have hsymm :
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖ =
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                a (n + (d₂ : ℤ)) * starRingEnd ℂ (a (n + (d₁ : ℤ)))‖ := by
            rw [← Complex.norm_conj]
            congr 1
            simp [map_sum, mul_comm]
          rw [hsymm]
          exact hpair_le hle' hd₂
      have hcorr_nonneg : ∀ d : ℕ, 0 ≤ corr N d := fun _ => norm_nonneg _
      have hdist_sum : ∀ d₁ ∈ Finset.range H,
          ∑ d₂ ∈ Finset.range H, corr N (Nat.dist d₁ d₂) ≤
            2 * ∑ d ∈ Finset.range H, corr N d := by
        intro d₁ hd₁
        rw [Finset.mem_range] at hd₁
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range H) (fun d₂ => d₁ ≤ d₂)]
        have hpartA :
            ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => d₁ ≤ d₂), corr N (Nat.dist d₁ d₂) ≤
              ∑ d ∈ Finset.range H, corr N d := by
          have hrew :
              ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => d₁ ≤ d₂), corr N (Nat.dist d₁ d₂) =
                ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => d₁ ≤ d₂), corr N (d₂ - d₁) := by
            refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
            rw [Nat.dist_eq_sub_of_le (Finset.mem_filter.mp hd₂).2]
          rw [hrew, ← Finset.sum_image (f := corr N) (g := fun d₂ => d₂ - d₁)]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hcorr_nonneg d)
            intro d hd
            obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hd
            have hd₂H := Finset.mem_range.mp (Finset.mem_filter.mp hd₂).1
            rw [Finset.mem_range]
            omega
          · intro x hx y hy hxy
            dsimp only at hxy
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            omega
        have hpartB :
            ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => ¬ d₁ ≤ d₂), corr N (Nat.dist d₁ d₂) ≤
              ∑ d ∈ Finset.range H, corr N d := by
          have hrew :
              ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => ¬ d₁ ≤ d₂), corr N (Nat.dist d₁ d₂) =
                ∑ d₂ ∈ (Finset.range H).filter (fun d₂ => ¬ d₁ ≤ d₂), corr N (d₁ - d₂) := by
            refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
            have hlt : d₂ ≤ d₁ := by
              have := (Finset.mem_filter.mp hd₂).2
              omega
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hlt]
          rw [hrew, ← Finset.sum_image (f := corr N) (g := fun d₂ => d₁ - d₂)]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hcorr_nonneg d)
            intro d hd
            obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hd
            rw [Finset.mem_range]
            omega
          · intro x hx y hy hxy
            dsimp only at hxy
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            omega
        linarith
      have hsq_final : (((H : ℝ) * (N : ℝ))⁻¹ * ‖S‖) ^ 2 ≤
          2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N := by
        have hdouble :
            ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖ ≤
            2 * (H : ℝ) ^ 3 + 2 * (N : ℝ) * (H : ℝ) ^ 2 * hkInner H N := by
          calc
            ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
                ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  a (n + (d₁ : ℤ)) * starRingEnd ℂ (a (n + (d₂ : ℤ)))‖
              ≤ ∑ d₁ ∈ Finset.range H, ∑ d₂ ∈ Finset.range H,
                  (2 * (H : ℝ) + (N : ℝ) * corr N (Nat.dist d₁ d₂)) :=
                Finset.sum_le_sum fun d₁ hd₁ =>
                  Finset.sum_le_sum fun d₂ hd₂ => hpair_dist d₁ hd₁ d₂ hd₂
            _ ≤ ∑ _ ∈ Finset.range H,
                  ((H : ℝ) * (2 * (H : ℝ)) +
                    (N : ℝ) * (2 * ∑ d ∈ Finset.range H, corr N d)) := by
                refine Finset.sum_le_sum fun d₁ hd₁ => ?_
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.mul_sum]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdist_sum d₁ hd₁) hNpos.le)
            _ = 2 * (H : ℝ) ^ 3 + 2 * (N : ℝ) * (H : ℝ) ^ 2 * hkInner H N := by
                unfold hkInner
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                field_simp [hHne]
        calc
          (((H : ℝ) * (N : ℝ))⁻¹ * ‖S‖) ^ 2
            = (((H : ℝ) * (N : ℝ))⁻¹) ^ 2 * ‖S‖ ^ 2 := by ring
          _ ≤ (((H : ℝ) * (N : ℝ))⁻¹) ^ 2 *
                ((N : ℝ) *
                  (2 * (H : ℝ) ^ 3 + 2 * (N : ℝ) * (H : ℝ) ^ 2 * hkInner H N)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact hS_cs.trans (mul_le_mul_of_nonneg_left hdouble hNpos.le)
          _ = 2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N := by
              field_simp [hHne, hNne]
      have hnonneg_lhs : 0 ≤ ((H : ℝ) * (N : ℝ))⁻¹ * ‖S‖ := by positivity
      rw [← Real.sqrt_sq hnonneg_lhs]
      exact Real.sqrt_le_sqrt hsq_final
    -- Conclude ergAvg N a → 0 from hvdc and hcond':
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min ((ε / 4) ^ 2 / 4) (ε / 8)
    have hδ_pos : 0 < δ := by
      refine lt_min ?_ ?_ <;> positivity
    obtain ⟨H₀, hH₀⟩ := Metric.tendsto_atTop.mp hcond' δ hδ_pos
    let H : ℕ := max 1 H₀
    have hH1 : 1 ≤ H := le_max_left 1 H₀
    have hH_ge : H₀ ≤ H := le_max_right 1 H₀
    have hlimsup_lt : limsup (fun N : ℕ => hkInner H N) atTop < δ := by
      have hd := hH₀ H hH_ge
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hev1 : ∀ᶠ N : ℕ in atTop, hkInner H N < δ :=
      Filter.eventually_lt_of_limsup_lt hlimsup_lt (hhk_bdd H)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev1
    let N₀ : ℕ := max (max 1 N₁) (⌈(H : ℝ) / δ⌉₊ + 1)
    refine ⟨N₀, fun N hNN₀ => ?_⟩
    have hN1 : 1 ≤ N := (le_max_left 1 N₁).trans ((le_max_left _ _).trans hNN₀)
    have hNN₁ : N₁ ≤ N := (le_max_right 1 N₁).trans ((le_max_left _ _).trans hNN₀)
    have hN_gt : ⌈(H : ℝ) / δ⌉₊ < N := by
      have : ⌈(H : ℝ) / δ⌉₊ + 1 ≤ N := (le_max_right _ _).trans hNN₀
      omega
    have hHN_lt : (H : ℝ) / (N : ℝ) < δ := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have h1 : (H : ℝ) / δ < (N : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hN_gt)
      have h2 : (H : ℝ) < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
      rw [div_lt_iff₀ hNpos]
      linarith
    have hhk_lt : hkInner H N < δ := hN₁ N hNN₁
    have hbound := hvdc H N hH1 hN1
    have hδ1 : δ ≤ (ε / 4) ^ 2 / 4 := min_le_left _ _
    have hδ2 : δ ≤ ε / 8 := min_le_right _ _
    have hsqrt_lt : Real.sqrt (2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N) < ε / 2 := by
      have hins : 2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N ≤ (ε / 4) ^ 2 := by linarith
      have hle : Real.sqrt (2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N) ≤ ε / 4 := by
        calc
          Real.sqrt (2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N)
            ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hins
          _ = ε / 4 := Real.sqrt_sq (by positivity)
      linarith
    rw [dist_zero_right]
    calc
      ‖ergAvg N a‖
        ≤ 2 * ((H : ℝ) / (N : ℝ)) +
            Real.sqrt (2 * ((H : ℝ) / (N : ℝ)) + 2 * hkInner H N) := hbound
      _ < 2 * δ + ε / 2 := add_lt_add (by linarith) hsqrt_lt
      _ < ε := by linarith

/-! ## Section 8: Universal weight elimination (Lemma 11(e)) -/

private lemma integral_mul_sq_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] (u v : Y → ℝ)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nonneg : ∀ y, 0 ≤ u y) (hv_nonneg : ∀ y, 0 ≤ v y)
    {Cu Cv : ℝ} (hu_bdd : ∀ y, u y ≤ Cu) (hv_bdd : ∀ y, v y ≤ Cv) :
    (∫ y, u y * v y ∂ν) ^ 2 ≤ (∫ y, (u y) ^ 2 ∂ν) * (∫ y, (v y) ^ 2 ∂ν) := by
  have hu_int2 : Integrable (fun y => (u y) ^ 2) ν := by
    refine Integrable.of_bound (hu_meas.pow_const 2).aestronglyMeasurable (max 0 Cu ^ 2)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hu_nonneg y) ((hu_bdd y).trans (le_max_right 0 Cu)) 2
  have hv_int2 : Integrable (fun y => (v y) ^ 2) ν := by
    refine Integrable.of_bound (hv_meas.pow_const 2).aestronglyMeasurable (max 0 Cv ^ 2)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hv_nonneg y) ((hv_bdd y).trans (le_max_right 0 Cv)) 2
  have huv_int : Integrable (fun y => u y * v y) ν := by
    refine Integrable.of_bound (hu_meas.mul hv_meas).aestronglyMeasurable
      (max 0 Cu * max 0 Cv) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hu_nonneg y) (hv_nonneg y))]
    exact mul_le_mul ((hu_bdd y).trans (le_max_right 0 Cu))
      ((hv_bdd y).trans (le_max_right 0 Cv)) (hv_nonneg y) (le_max_left 0 Cu)
  let a : ℝ := ∫ y, (u y) ^ 2 ∂ν
  let b : ℝ := ∫ y, u y * v y ∂ν
  let c : ℝ := ∫ y, (v y) ^ 2 ∂ν
  have ha0 : 0 ≤ a := integral_nonneg fun y => sq_nonneg (u y)
  have hb0 : 0 ≤ b := integral_nonneg fun y => mul_nonneg (hu_nonneg y) (hv_nonneg y)
  have hc0 : 0 ≤ c := integral_nonneg fun y => sq_nonneg (v y)
  have hquad1 : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    intro t
    have hnonneg : 0 ≤ ∫ y, (t * u y - v y) ^ 2 ∂ν :=
      integral_nonneg fun y => sq_nonneg _
    have hexp : (fun y => (t * u y - v y) ^ 2) =
        fun y => (t ^ 2 * (u y) ^ 2 - (2 * t) * (u y * v y)) + (v y) ^ 2 := by
      funext y; ring
    have ht1 : Integrable (fun y => t ^ 2 * (u y) ^ 2) ν := hu_int2.const_mul (t ^ 2)
    have ht2 : Integrable (fun y => (2 * t) * (u y * v y)) ν := huv_int.const_mul (2 * t)
    have hdiff : Integrable (fun y => t ^ 2 * (u y) ^ 2 - (2 * t) * (u y * v y)) ν := ht1.sub ht2
    rw [hexp, integral_add hdiff hv_int2, integral_sub ht1 ht2,
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [a, b, c]
    linarith
  have hquad2 : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c := by
    intro t
    have hnonneg : 0 ≤ ∫ y, (u y - t * v y) ^ 2 ∂ν :=
      integral_nonneg fun y => sq_nonneg _
    have hexp : (fun y => (u y - t * v y) ^ 2) =
        fun y => ((u y) ^ 2 - (2 * t) * (u y * v y)) + t ^ 2 * (v y) ^ 2 := by
      funext y; ring
    have ht2 : Integrable (fun y => (2 * t) * (u y * v y)) ν := huv_int.const_mul (2 * t)
    have ht3 : Integrable (fun y => t ^ 2 * (v y) ^ 2) ν := hv_int2.const_mul (t ^ 2)
    have hdiff : Integrable (fun y => (u y) ^ 2 - (2 * t) * (u y * v y)) ν := hu_int2.sub ht2
    rw [hexp, integral_add hdiff ht3, integral_sub hu_int2 ht2,
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [a, b, c]
    linarith
  change b ^ 2 ≤ a * c
  by_cases ha_pos : 0 < a
  · have h := hquad1 (b / a)
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hmul : 0 ≤ a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) :=
      mul_nonneg ha_pos.le h
    have hsimp : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha_ne]
      ring
    linarith
  · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_pos) ha0
    by_cases hc_pos : 0 < c
    · have h := hquad2 (b / c)
      rw [ha_eq] at h
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hmul : 0 ≤ c * (0 - 2 * (b / c) * b + (b / c) ^ 2 * c) :=
        mul_nonneg hc_pos.le h
      have hsimp : c * (0 - 2 * (b / c) * b + (b / c) ^ 2 * c) = -(b ^ 2) := by
        field_simp [hc_ne]
        ring
      rw [ha_eq, zero_mul]
      linarith
    · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc_pos) hc0
      have h := hquad2 1
      rw [ha_eq, hc_eq] at h
      have hb_eq : b = 0 := by linarith
      simp [ha_eq, hb_eq]

/-- Lemma 11(e): Universal weight elimination (eq. (23)) for any group `G`, measure-preserving
action `S`, measurable bounded `f_1, ..., f_k`, `1`-bounded weights `w`, and `N ≥ 1`. -/
theorem lem_gowers_e {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (f : Fin k → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1) :
    ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤
      Real.sqrt
        (∫ p : X × X,
          ‖ergAvg N (orbitProd (prodMPSystem S S) T
            (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)‖ ^ 2 ∂(μ.prod μ)) := by
  have : IsProbabilityMeasure μ := S.isProb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  choose C_raw hC_raw using hf_bdd
  let C : Fin k → ℝ := fun m => max 0 (C_raw m)
  have hC_nonneg : ∀ m, 0 ≤ C m := fun m => le_max_left 0 _
  have hC_bdd : ∀ m x, ‖f m x‖ ≤ C m := fun m x => (hC_raw m x).trans (le_max_right 0 _)
  let B : ℝ := ∏ m : Fin k, C m
  have hB_nonneg : 0 ≤ B := Finset.prod_nonneg fun m _ => hC_nonneg m
  let g : ℤ → X → ℂ := fun n x => orbitProd S T f x n
  have hg_meas : ∀ n : ℤ, Measurable (g n) := by
    intro n
    unfold g orbitProd
    exact Finset.measurable_prod Finset.univ fun m _ =>
      (hf_meas m).comp (S.mp ((T m) ^ n)).measurable
  have hg_bdd : ∀ (n : ℤ) (x : X), ‖g n x‖ ≤ B := by
    intro n x
    unfold g orbitProd B
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => hC_bdd m _
  let A : X → ℂ := fun x => weightedErgAvg N w (orbitProd S T f x)
  have hA_meas : Measurable A := by
    unfold A weightedErgAvg
    exact (Finset.measurable_sum (Finset.Icc (1 : ℤ) (N : ℤ)) fun n _ =>
      (hg_meas n).const_mul (w n)).const_mul ((N : ℂ))⁻¹
  have hA_bdd : ∀ x : X, ‖A x‖ ≤ B := by
    intro x
    unfold A weightedErgAvg
    rw [norm_mul]
    have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
    rw [hinv]
    calc
      (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * g n x‖
        ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), B := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          calc
            ‖w n‖ * ‖g n x‖ ≤ 1 * B :=
              mul_le_mul (hw n) (hg_bdd n x) (norm_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = B := by
          simp [hNne]
  let Bprod : X × X → ℂ := fun p =>
    ergAvg N (orbitProd (prodMPSystem S S) T
      (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)
  have hBprod_eq : ∀ p : X × X,
      Bprod p = ((N : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), g n p.1 * starRingEnd ℂ (g n p.2) := by
    intro p
    unfold Bprod ergAvg orbitProd g
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hact : ∀ (m : Fin k),
        (prodMPSystem S S).act ((T m) ^ n) p = (S.act ((T m) ^ n) p.1, S.act ((T m) ^ n) p.2) :=
      fun _ => rfl
    simp_rw [hact]
    rw [Finset.prod_mul_distrib, ← map_prod]
    rfl
  have hBprod_meas : Measurable Bprod := by
    have heq : Bprod = fun p : X × X => ((N : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), g n p.1 * starRingEnd ℂ (g n p.2) :=
      funext hBprod_eq
    rw [heq]
    refine (Finset.measurable_sum (Finset.Icc (1 : ℤ) (N : ℤ)) fun n _ => ?_).const_mul _
    exact ((hg_meas n).comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp ((hg_meas n).comp measurable_snd))
  have hBprod_bdd : ∀ p : X × X, ‖Bprod p‖ ≤ B ^ 2 := by
    intro p
    rw [hBprod_eq p, norm_mul]
    have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
    rw [hinv]
    calc
      (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), g n p.1 * starRingEnd ℂ (g n p.2)‖
        ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), B ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul (hg_bdd n p.1) (hg_bdd n p.2) (norm_nonneg _) hB_nonneg
      _ = B ^ 2 := by
          simp [hNne]
  let I : ℤ → ℂ := fun n => ∫ x, g n x * starRingEnd ℂ (A x) ∂μ
  have hF_int : ∀ n : ℤ, Integrable (fun x => g n x * starRingEnd ℂ (A x)) μ := by
    intro n
    refine Integrable.of_bound
      ((hg_meas n).mul (Complex.continuous_conj.measurable.comp hA_meas)).aestronglyMeasurable
      (B ^ 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hg_bdd n x) (hA_bdd x) (norm_nonneg _) hB_nonneg
  -- Step 1: ∫ ‖A‖² ≤ N⁻¹ ∑_n ‖I n‖
  let Xval : ℝ := ∫ x, ‖A x‖ ^ 2 ∂μ
  have hXval_nonneg : 0 ≤ Xval := integral_nonneg fun _ => sq_nonneg _
  have hstep1 : Xval ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ := by
    have hA2_eq : (((Xval : ℝ)) : ℂ) =
        ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * I n := by
      unfold Xval
      rw [← integral_complex_ofReal]
      have hpt : (fun x => ((‖A x‖ ^ 2 : ℝ) : ℂ)) =
          fun x => ((N : ℂ))⁻¹ *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * (g n x * starRingEnd ℂ (A x)) := by
        funext x
        rw [← mul_star_self_eq_norm_sq]
        have hAx : A x = ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * g n x := rfl
        conv_lhs =>
          arg 1
          rw [hAx]
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hpt, integral_const_mul,
        integral_finsetSum _ (fun n _ => (hF_int n).const_mul (w n))]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul]
    calc
      Xval = ‖(((Xval : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hXval_nonneg]
      _ = ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * I n‖ := by rw [hA2_eq]
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ := by
        rw [norm_mul]
        have hinv : ‖((N : ℂ))⁻¹‖ = (N : ℝ)⁻¹ := by simp
        rw [hinv]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul]
        calc
          ‖w n‖ * ‖I n‖ ≤ 1 * ‖I n‖ :=
            mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
          _ = ‖I n‖ := one_mul _
  -- Step 2: Cauchy–Schwarz in n
  have hstep2 : Xval ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℤ) (N : ℤ))
      (fun _ => (1 : ℝ)) (fun n => ‖I n‖)
    calc
      Xval ^ 2 ≤ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) * ‖I n‖) ^ 2 := by
        simpa using pow_le_pow_left₀ hXval_nonneg hstep1 2
      _ = ((N : ℝ)⁻¹) ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) * ‖I n‖) ^ 2 := by ring
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simpa using hcs
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 := by
        field_simp [hNne]
  -- Step 3: Product-measure identity via integral_prod_mul
  have hprod_int : ∀ n : ℤ,
      Integrable (fun p : X × X =>
        (g n p.1 * starRingEnd ℂ (A p.1)) * (starRingEnd ℂ (g n p.2) * A p.2)) (μ.prod μ) := by
    intro n
    have hm1 : Measurable (fun p : X × X => g n p.1 * starRingEnd ℂ (A p.1)) :=
      ((hg_meas n).comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hA_meas.comp measurable_fst))
    have hm2 : Measurable (fun p : X × X => starRingEnd ℂ (g n p.2) * A p.2) :=
      (Complex.continuous_conj.measurable.comp ((hg_meas n).comp measurable_snd)).mul
        (hA_meas.comp measurable_snd)
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (B ^ 4)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h1 : ‖g n p.1‖ * ‖A p.1‖ ≤ B * B :=
      mul_le_mul (hg_bdd n p.1) (hA_bdd p.1) (norm_nonneg _) hB_nonneg
    have h2 : ‖g n p.2‖ * ‖A p.2‖ ≤ B * B :=
      mul_le_mul (hg_bdd n p.2) (hA_bdd p.2) (norm_nonneg _) hB_nonneg
    calc
      (‖g n p.1‖ * ‖A p.1‖) * (‖g n p.2‖ * ‖A p.2‖)
        ≤ (B * B) * (B * B) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B ^ 4 := by ring
  have hstep3 :
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 ≤
        ∫ p : X × X, ‖Bprod p‖ * (‖A p.1‖ * ‖A p.2‖) ∂(μ.prod μ) := by
    have hid :
        ((((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 : ℝ)) : ℂ) =
        ∫ p : X × X, Bprod p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ) := by
      have hpt : (fun p : X × X => Bprod p * (starRingEnd ℂ (A p.1) * A p.2)) =
          fun p : X × X => ((N : ℂ))⁻¹ *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              (g n p.1 * starRingEnd ℂ (A p.1)) * (starRingEnd ℂ (g n p.2) * A p.2) := by
        funext p
        rw [hBprod_eq p, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hpt, integral_const_mul, integral_finsetSum _ (fun n _ => hprod_int n)]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hIn : ((‖I n‖ : ℂ) ^ 2) = I n * starRingEnd ℂ (I n) := by
        simpa using (mul_star_self_eq_norm_sq (I n)).symm
      rw [hIn,
        integral_prod_mul (fun x => g n x * starRingEnd ℂ (A x))
          (fun y => starRingEnd ℂ (g n y) * A y)]
      congr 1
      rw [← integral_conj]
      congr 1
      funext y
      simp
    have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2
        = ‖((((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖I n‖ ^ 2 : ℝ)) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖∫ p : X × X, Bprod p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ)‖ := by rw [hid]
      _ ≤ ∫ p : X × X, ‖Bprod p * (starRingEnd ℂ (A p.1) * A p.2)‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
      _ = ∫ p : X × X, ‖Bprod p‖ * (‖A p.1‖ * ‖A p.2‖) ∂(μ.prod μ) := by
          congr 1
          funext p
          rw [norm_mul, norm_mul, Complex.norm_conj]
  -- Step 4: Cauchy–Schwarz on X × X
  let Yval : ℝ := ∫ p : X × X, ‖Bprod p‖ ^ 2 ∂(μ.prod μ)
  have hYval_nonneg : 0 ≤ Yval := integral_nonneg fun _ => sq_nonneg _
  have hstep4 :
      (∫ p : X × X, ‖Bprod p‖ * (‖A p.1‖ * ‖A p.2‖) ∂(μ.prod μ)) ^ 2 ≤
        Yval * Xval ^ 2 := by
    have hcs_prod := integral_mul_sq_le (ν := μ.prod μ)
      (fun p : X × X => ‖Bprod p‖) (fun p : X × X => ‖A p.1‖ * ‖A p.2‖)
      hBprod_meas.norm
      ((hA_meas.comp measurable_fst).norm.mul (hA_meas.comp measurable_snd).norm)
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hBprod_bdd
      (fun p => by
        calc
          ‖A p.1‖ * ‖A p.2‖ ≤ B * B :=
            mul_le_mul (hA_bdd p.1) (hA_bdd p.2) (norm_nonneg _) hB_nonneg
          _ = B ^ 2 := (sq B).symm)
    have hA_prod : ∫ p : X × X, (‖A p.1‖ * ‖A p.2‖) ^ 2 ∂(μ.prod μ) = Xval ^ 2 := by
      have hmul_sq : (fun p : X × X => (‖A p.1‖ * ‖A p.2‖) ^ 2) =
          fun p : X × X => ‖A p.1‖ ^ 2 * ‖A p.2‖ ^ 2 := by
        funext p; ring
      rw [hmul_sq, integral_prod_mul (fun x => ‖A x‖ ^ 2) (fun y => ‖A y‖ ^ 2), sq]
    rw [hA_prod] at hcs_prod
    exact hcs_prod
  -- Conclude Xval ≤ √Yval:
  change Xval ≤ Real.sqrt Yval
  by_cases hX0 : Xval = 0
  · rw [hX0]
    exact Real.sqrt_nonneg Yval
  · have hX_pos : 0 < Xval := lt_of_le_of_ne hXval_nonneg (Ne.symm hX0)
    have hX2_pos : 0 < Xval ^ 2 := sq_pos_of_pos hX_pos
    have hX4 : (Xval ^ 2) * (Xval ^ 2) ≤ Yval * (Xval ^ 2) := by
      rw [← sq (Xval ^ 2)]
      have h23 : Xval ^ 2 ≤ ∫ p : X × X, ‖Bprod p‖ * (‖A p.1‖ * ‖A p.2‖) ∂(μ.prod μ) :=
        hstep2.trans hstep3
      exact (pow_le_pow_left₀ (sq_nonneg Xval) h23 2).trans hstep4
    have hX2_le : Xval ^ 2 ≤ Yval :=
      le_of_mul_le_mul_right hX4 hX2_pos
    rw [← Real.sqrt_sq hXval_nonneg]
    exact Real.sqrt_le_sqrt hX2_le

end NilpotentGowers.Proofs.Gowers
