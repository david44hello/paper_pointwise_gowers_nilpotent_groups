-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs

/-! ## Elementary helpers for `conjPow`, `symBox`, `avgSymBox`, and `gowersPow` -/

lemma conjPow_zero_exp (z : ℂ) : conjPow 0 z = z := by
  simp [conjPow]

lemma conjPow_one_exp (z : ℂ) : conjPow 1 z = starRingEnd ℂ z := by
  simp [conjPow]

lemma conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by
      rcases hk with ⟨m, rfl⟩
      rintro ⟨n, hn⟩
      omega
    simp [hk, hodd]
  · have hev : Even (k + 1) := by
      rw [Nat.not_even_iff_odd] at hk
      exact hk.add_odd odd_one
    simp [hk, hev]

lemma conjPow_add (k m : ℕ) (z : ℂ) : conjPow (k + m) z = conjPow k (conjPow m z) := by
  induction k with
  | zero => simp [conjPow]
  | succ k ih =>
    rw [Nat.succ_add, conjPow_succ, conjPow_succ, ih]

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_zero (k : ℕ) : conjPow k 0 = 0 := by
  unfold conjPow
  split_ifs <;> simp

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

lemma measurable_conjPow (k : ℕ) : Measurable (conjPow k) := by
  unfold conjPow
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf0 a (Finset.mem_insert_self a t)
    have hle := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hle (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) ht0 (le_trans hfa hle)

private lemma prod_norm_le_one {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  calc ∏ i ∈ s, ‖f i‖ ≤ ∏ _i ∈ s, (1 : ℝ) :=
        prod_le_prod_nonneg s (fun _ _ => norm_nonneg _) hf
    _ = 1 := by simp

lemma card_symBox_eq {N : ℕ} (hN : 1 ≤ N) : (symBox N).card = 2 * N - 1 := by
  unfold symBox
  rw [Int.card_Ioo]
  omega

lemma card_piFinset_symBox {m N : ℕ} (hN : 1 ≤ N) :
    (Fintype.piFinset (fun _ : Fin m => symBox N)).card = (2 * N - 1) ^ m := by
  rw [Fintype.card_piFinset]
  simp [card_symBox_eq hN]

lemma two_N_sub_one_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

lemma two_N_sub_one_div_N_le_two {N : ℕ} (hN : 1 ≤ N) :
    (2 * (N : ℝ) - 1) / (N : ℝ) ≤ 2 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  rw [div_le_iff₀ hNp]
  linarith

lemma avgSymBox_nonneg {m N : ℕ} (hN : 1 ≤ N) {F : (Fin m → ℤ) → ℝ}
    (hF : ∀ h, 0 ≤ F h) : 0 ≤ avgSymBox N F := by
  unfold avgSymBox
  have hpos : (0 : ℝ) < (2 * (N : ℝ) - 1) ^ m := pow_pos (two_N_sub_one_pos hN) m
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun h _ => hF h)

lemma avgSymBox_mono {m N : ℕ} (hN : 1 ≤ N) {F G : (Fin m → ℤ) → ℝ}
    (hFG : ∀ h ∈ Fintype.piFinset (fun _ : Fin m => symBox N), F h ≤ G h) :
    avgSymBox N F ≤ avgSymBox N G := by
  unfold avgSymBox
  have hpos : (0 : ℝ) < (2 * (N : ℝ) - 1) ^ m := pow_pos (two_N_sub_one_pos hN) m
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hFG) (inv_nonneg.mpr hpos.le)

lemma avgSymBox_const {m N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    avgSymBox (m := m) N (fun _ => c) = c := by
  unfold avgSymBox
  rw [Finset.sum_const, card_piFinset_symBox hN, nsmul_eq_mul]
  have hcast : (((2 * N - 1) ^ m : ℕ) : ℝ) = (2 * (N : ℝ) - 1) ^ m := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul]
    simp
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (two_N_sub_one_pos hN).ne'), one_mul]

lemma avgSymBox_add {m N : ℕ} (F G : (Fin m → ℤ) → ℝ) :
    avgSymBox N (fun h => F h + G h) = avgSymBox N F + avgSymBox N G := by
  unfold avgSymBox
  rw [Finset.sum_add_distrib, mul_add]

lemma avgSymBox_mul_const {m N : ℕ} (c : ℝ) (F : (Fin m → ℤ) → ℝ) :
    avgSymBox N (fun h => c * F h) = c * avgSymBox N F := by
  unfold avgSymBox
  rw [← Finset.mul_sum]
  ring

lemma avgSymBox_sqrt_le {m N : ℕ} (hN : 1 ≤ N) {F : (Fin m → ℤ) → ℝ}
    (hF : ∀ h, 0 ≤ F h) :
    avgSymBox N (fun h => Real.sqrt (F h)) ≤ Real.sqrt (avgSymBox N F) := by
  set c := avgSymBox N (fun h => Real.sqrt (F h))
  have hc0 : 0 ≤ c := avgSymBox_nonneg hN (fun h => Real.sqrt_nonneg _)
  have hsq : 0 ≤ avgSymBox N (fun h => (Real.sqrt (F h) - c) ^ 2) :=
    avgSymBox_nonneg hN (fun h => sq_nonneg _)
  have hexp : avgSymBox N (fun h => (Real.sqrt (F h) - c) ^ 2) = avgSymBox N F - c ^ 2 := by
    have h1 : ∀ h, (Real.sqrt (F h) - c) ^ 2 = F h + (-2 * c) * Real.sqrt (F h) + c ^ 2 := by
      intro h
      rw [sub_sq, Real.sq_sqrt (hF h)]
      ring
    simp_rw [h1]
    rw [avgSymBox_add, avgSymBox_add, avgSymBox_mul_const, avgSymBox_const hN]
    ring
  rw [hexp] at hsq
  have hle : c ^ 2 ≤ avgSymBox N F := by linarith
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0).symm
    _ ≤ Real.sqrt (avgSymBox N F) := Real.sqrt_le_sqrt hle

/-- Elementary Cauchy–Schwarz on a probability space: `(∫ u)^2 ≤ ∫ u^2` for bounded measurable `u ≥ 0`. -/
lemma integral_le_sqrt_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : X → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (hu_bdd : ∃ C : ℝ, ∀ x, u x ≤ C) :
    ∫ x, u x ∂μ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) := by
  rcases hu_bdd with ⟨C, hC⟩
  let C' := max C 0
  have hC' : ∀ x, u x ≤ C' := fun x => le_trans (hC x) (le_max_left C 0)
  have hu_int : Integrable u μ := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable C' (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hu0 x)]
    exact hC' x
  have hu2_int : Integrable (fun x => u x ^ 2) μ := by
    refine Integrable.of_bound (hu_meas.pow_const 2).aestronglyMeasurable (C' ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hu0 x) (hC' x) 2
  set c := ∫ x, u x ∂μ
  have hc0 : 0 ≤ c := integral_nonneg hu0
  have hsq : 0 ≤ ∫ x, (u x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (u x - c) ^ 2 ∂μ = (∫ x, u x ^ 2 ∂μ) - c ^ 2 := by
    have h1 : (fun x => (u x - c) ^ 2) = fun x => (u x ^ 2 + (-2 * c) * u x) + c ^ 2 := by
      ext x; ring
    rw [h1,
      integral_add (f := fun x => u x ^ 2 + (-2 * c) * u x) (g := fun _ => c ^ 2)
        (hu2_int.add (hu_int.const_mul (-2 * c))) (integrable_const (c ^ 2)),
      integral_add (f := fun x => u x ^ 2) (g := fun x => (-2 * c) * u x)
        hu2_int (hu_int.const_mul (-2 * c)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ x, u x ^ 2 ∂μ) + (-2 * c) * c + c ^ 2 = (∫ x, u x ^ 2 ∂μ) - c ^ 2
    ring
  rw [hexp] at hsq
  have hle : c ^ 2 ≤ ∫ x, u x ^ 2 ∂μ := by linarith
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0).symm
    _ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) := Real.sqrt_le_sqrt hle

/-- Rewrite `avgSymBox` over `Fin (r + 1)` as an iterated average over `Fin 1` and `Fin r`. -/
lemma avgSymBox_succ {r N : ℕ} (F : (Fin (r + 1) → ℤ) → ℝ) :
    avgSymBox N F =
      avgSymBox N (fun h₀ : Fin 1 → ℤ =>
        avgSymBox N (fun h' : Fin r → ℤ => F (Fin.cons (h₀ 0) h'))) := by
  unfold avgSymBox
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc]
  have hpow : ((2 * (N : ℝ) - 1) ^ (r + 1))⁻¹ =
      ((2 * (N : ℝ) - 1) ^ 1)⁻¹ * ((2 * (N : ℝ) - 1) ^ r)⁻¹ := by
    rw [pow_succ', pow_one, mul_inv]
  rw [hpow]
  congr 1
  rw [← Finset.sum_product']
  let e : (Fin 1 → ℤ) × (Fin r → ℤ) ≃ (Fin (r + 1) → ℤ) :=
    { toFun := fun p => (Fin.cons (p.1 0) p.2 : Fin (r + 1) → ℤ)
      invFun := fun h => (fun _ => h 0, Fin.tail h)
      left_inv := by
        rintro ⟨p1, p2⟩
        apply Prod.ext
        · funext i; fin_cases i; simp
        · funext i; simp
      right_inv := by
        intro h
        exact Fin.cons_self_tail h }
  symm
  refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [e] using hp.1 0
    · intro j; simpa [e] using hp.2 j
  · intro p₁ _ p₂ _ h
    exact e.injective h
  · intro h hh
    refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨fun _ => hh 0, fun j => hh j.succ⟩
  · intro p _; rfl

/-- `bitWeight` on `Fin.cons`. -/
lemma bitWeight_cons {q : ℕ} (b : Bool) (ω : Fin q → Bool) :
    bitWeight (Fin.cons b ω : Fin (q + 1) → Bool) = (if b then 1 else 0) + bitWeight ω := by
  unfold bitWeight
  rw [Fin.univ_succ, Finset.filter_cons]
  simp only [Fin.cons_zero]
  have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective q⟩).filter
      (fun i => (Fin.cons b ω : Fin (q + 1) → Bool) i = true)).card =
      (Finset.univ.filter fun i : Fin q => ω i = true).card := by
    rw [Finset.filter_map]
    simp [Finset.card_map]
  split_ifs with hb
  · rw [Finset.card_cons, hmap]; omega
  · rw [hmap]; omega

/-- `bitDot` on `Fin.cons`. -/
lemma bitDot_cons {q : ℕ} (b : Bool) (ω : Fin q → Bool) (v₀ : ℤ) (v : Fin q → ℤ) :
    bitDot (Fin.cons b ω : Fin (q + 1) → Bool) (Fin.cons v₀ v : Fin (q + 1) → ℤ) =
      (if b then v₀ else 0) + bitDot ω v := by
  unfold bitDot
  rw [Fin.sum_univ_succ]
  simp

/-- `gowersPow 1 N a` equals `‖ergAvg N a‖^2`. -/
lemma gowersPow_one_eq (N : ℕ) (a : ℤ → ℂ) :
    gowersPow 1 N a = ((‖ergAvg N a‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hN : N = 0
  · subst hN
    simp [gowersPow, gowersInner, ergAvg]
  unfold gowersPow gowersInner ergAvg
  have hsum : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        ∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)) =
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
        starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n ∧ n ≤ (N : ℤ) := Finset.mem_Icc.mp hn
    have hpi : ∀ v : Fin 1 → ℤ,
        (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
          a n * starRingEnd ℂ (onInterval N a (n + v 0)) := by
      intro v
      let ω0 : Fin 1 → Bool := fun _ => false
      let ω1 : Fin 1 → Bool := fun _ => true
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {ω0, ω1} := by
        ext ω
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : ω 0
        · left; funext i; fin_cases i; exact h0
        · right; funext i; fin_cases i; exact h0
      have hne : ω0 ≠ ω1 := by
        intro h; have := congrFun h 0; simp [ω0, ω1] at this
      rw [huniv, Finset.prod_pair hne]
      have hw0 : bitWeight ω0 = 0 := by decide
      have hw1 : bitWeight ω1 = 1 := by decide
      have hd0 : bitDot ω0 v = 0 := by simp [bitDot, ω0]
      have hd1 : bitDot ω1 v = v 0 := by simp [bitDot, ω1]
      rw [hw0, hw1, hd0, hd1, conjPow_zero_exp, conjPow_one_exp, add_zero]
      simp [onInterval, hn1.1, hn1.2]
    simp_rw [hpi, ← Finset.mul_sum, ← map_sum]
    congr 2
    have hreidx : ∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N), onInterval N a (n + v 0) =
        ∑ d ∈ symBox N, onInterval N a (n + d) := by
      refine Finset.sum_bij (fun v _ => v 0) ?_ ?_ ?_ ?_
      · intro v hv; exact (Fintype.mem_piFinset.mp hv) 0
      · intro v₁ _ v₂ _ h; funext i; fin_cases i; exact h
      · intro d hd; exact ⟨fun _ => d, Fintype.mem_piFinset.mpr fun _ => hd, rfl⟩
      · intro _ _; rfl
    rw [hreidx]
    rw [← Finset.sum_filter_of_ne (p := fun d => 1 ≤ n + d ∧ n + d ≤ (N : ℤ))]
    · refine Finset.sum_bij (fun d _ => n + d) ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hd).2
      · intro d₁ _ d₂ _ h; omega
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        refine ⟨m - n, Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩
        unfold symBox
        exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · intro d hd
        have hcond := (Finset.mem_filter.mp hd).2
        simp [onInterval, hcond.1, hcond.2]
    · intro d _ hne
      by_contra hnot
      exact hne (by simp [onInterval, hnot])
  rw [hsum]
  have hnorm : ((‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
        starRingEnd ℂ (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) := by
    rw [Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
  rw [hnorm]
  simp only [map_mul, map_inv₀, Complex.conj_natCast]
  ring

/-- Inductive step for `gowersPow`: `gowersPow (q+1) N a = N⁻¹ ∑_{v₀ ∈ symBox N} gowersPow q N (Δ_{v₀} a')`. -/
lemma gowersPow_succ_eq (q N : ℕ) (a : ℤ → ℂ) :
    gowersPow (q + 1) N a =
      ((N : ℂ))⁻¹ * ∑ v₀ ∈ symBox N,
        gowersPow q N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀))) := by
  unfold gowersPow gowersInner
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc]
  have hpow : ((N : ℂ) ^ (q + 1 + 1))⁻¹ = ((N : ℂ))⁻¹ * ((N : ℂ) ^ (q + 1))⁻¹ := by
    rw [pow_succ', mul_inv]
  rw [hpow]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  symm
  have hprod_sum :
      (∑ v₀ ∈ symBox N, ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
        ∏ ω' : Fin q → Bool, conjPow (bitWeight ω')
          (onInterval N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))
            (n + bitDot ω' v'))) =
      ∑ p ∈ symBox N ×ˢ Fintype.piFinset (fun _ : Fin q => symBox N),
        ∏ ω' : Fin q → Bool, conjPow (bitWeight ω')
          (onInterval N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + p.1)))
            (n + bitDot ω' p.2)) := by
    rw [Finset.sum_product]
  rw [hprod_sum]
  let e : ℤ × (Fin q → ℤ) ≃ (Fin (q + 1) → ℤ) :=
    { toFun := fun p => (Fin.cons p.1 p.2 : Fin (q + 1) → ℤ)
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := by rintro ⟨v₀, v'⟩; simp
      right_inv := fun v => Fin.cons_self_tail v }
  refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [e] using hp.1
    · intro j; simpa [e] using hp.2 j
  · intro p₁ _ p₂ _ h; exact e.injective h
  · intro v hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hv ⊢
    exact ⟨hv 0, fun j => hv j.succ⟩
  · intro ⟨v₀, v'⟩ _
    let eω : Bool × (Fin q → Bool) ≃ (Fin (q + 1) → Bool) :=
      { toFun := fun p => (Fin.cons p.1 p.2 : Fin (q + 1) → Bool)
        invFun := fun ω => (ω 0, Fin.tail ω)
        left_inv := by rintro ⟨b, ω'⟩; simp
        right_inv := fun ω => Fin.cons_self_tail ω }
    have hprod : ∏ ω : Fin (q + 1) → Bool,
        conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (Fin.cons v₀ v' : Fin (q + 1) → ℤ))) =
        ∏ ω' : Fin q → Bool,
          conjPow (bitWeight ω')
            (onInterval N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))
              (n + bitDot ω' v')) := by
      rw [← Equiv.prod_comp eω]
      rw [Fintype.prod_prod_type_right]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      rw [Fintype.prod_bool]
      simp only [eω, Equiv.coe_fn_mk, bitWeight_cons, bitDot_cons, ↓reduceIte, Bool.false_eq_true,
        zero_add]
      set m : ℤ := n + bitDot ω' v'
      have hm_add : n + (v₀ + bitDot ω' v') = m + v₀ := by omega
      rw [hm_add, add_comm 1 (bitWeight ω'), conjPow_succ, mul_comm]
      by_cases hm : 1 ≤ m ∧ m ≤ (N : ℤ)
      · simp only [onInterval, hm.1, hm.2, and_self, ↓reduceIte, conjPow_mul]
        congr 1
        unfold conjPow
        split_ifs <;> rfl
      · simp only [onInterval, hm, ↓reduceIte, zero_mul, conjPow_zero]
    exact hprod.symm

/-- For every `q ≥ 1`, `gowersPow q N a` is real and non-negative. -/
lemma gowersPow_real_nonneg {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re := by
  induction q generalizing a with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero =>
      rw [gowersPow_one_eq]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _⟩
    | succ q' =>
      have ih' := fun b => ih (Nat.succ_le_succ (Nat.zero_le _)) b
      rw [gowersPow_succ_eq]
      have hterm : ∀ v₀ ∈ symBox N,
          (gowersPow (q' + 1) N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))).im = 0 ∧
          0 ≤ (gowersPow (q' + 1) N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))).re :=
        fun v₀ _ => ih' _
      have him : (∑ v₀ ∈ symBox N,
          gowersPow (q' + 1) N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))).im = 0 := by
        rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun v₀ hv₀ => (hterm v₀ hv₀).1
      have hre : 0 ≤ (∑ v₀ ∈ symBox N,
          gowersPow (q' + 1) N (fun m => onInterval N a m * starRingEnd ℂ (onInterval N a (m + v₀)))).re := by
        rw [Complex.re_sum]
        exact Finset.sum_nonneg fun v₀ hv₀ => (hterm v₀ hv₀).2
      have hNre : (((N : ℂ))⁻¹).im = 0 ∧ 0 ≤ (((N : ℂ))⁻¹).re := by
        have h : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
        rw [h]
        exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact inv_nonneg.mpr (Nat.cast_nonneg N)⟩
      constructor
      · rw [Complex.mul_im, hNre.1, him]; ring
      · rw [Complex.mul_re, hNre.1, him]; simp only [mul_zero, sub_zero]
        exact mul_nonneg hNre.2 hre

lemma gowersNorm_pow_eq_re {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℤ → ℂ) :
    (gowersNorm q N a) ^ (2 ^ q) = (gowersPow q N a).re := by
  have hre := (gowersPow_real_nonneg hq N a).2
  unfold gowersNorm
  rw [max_eq_right hre]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hre]
  have hpos : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hpos, Real.rpow_one]

/-! ## Engel commutator group identities -/

lemma engelX_cast {G : Type*} [Group G] (U V : G) {j j' : ℕ} (heq : j = j')
    (h : Fin (j + 1) → ℤ) :
    engelX U V j h = engelX U V j' (h ∘ Fin.cast (by omega)) := by
  subst heq
  rfl

lemma engelX_snoc_one {G : Type*} [Group G] (U V : G) (m : ℕ) (h : Fin (m + 1) → ℤ) :
    engelX U V (m + 1) (Fin.snoc h 1) = ⁅U, engelX U V m h⁆ := by
  simp only [engelX]
  have hlast : (Fin.snoc h (1 : ℤ) : Fin (m + 2) → ℤ) ⟨m + 1, Nat.lt_succ_self _⟩ = 1 := by
    simp [Fin.snoc]
  have hinit : (fun i : Fin (m + 1) => (Fin.snoc h (1 : ℤ) : Fin (m + 2) → ℤ) i.castSucc) = h := by
    funext i; simp only [Fin.snoc_castSucc]
  rw [hlast, zpow_one, hinit]

lemma engelX_mem_lowerCentralSeries {G : Type*} [Group G] (U V : G) :
    ∀ (j : ℕ) (h : Fin (j + 1) → ℤ),
      engelX U V j h ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) j
  | 0, _ => by simp [Subgroup.lowerCentralSeries_zero]
  | j + 1, h => by
    rw [Subgroup.lowerCentralSeries_succ]
    unfold engelX
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (engelX_mem_lowerCentralSeries U V j _)

lemma engelLength_ge_two_of_not_commute {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (U V : G) (hcomm : ¬ Commute U V) :
    2 ≤ engelLength c U V := by
  classical
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by have := hG.1; omega
    have hbot := hG.2
    rw [hc1, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at hbot
    have hmem : ⁅U, V⁆ ∈ (⊥ : Subgroup G) := by
      rw [← hbot]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
    exact hcomm hmem
  unfold engelLength
  simp only [hcomm, ↓reduceIte]
  apply Nat.le_findGreatest hc2
  refine ⟨le_refl 2, fun _ => 1, ?_⟩
  intro heq
  have h1 : ⁅U, V⁻¹⁆ = 1 := by simpa [engelX] using heq
  rw [commutatorElement_eq_one_iff_commute] at h1
  exact hcomm (Commute.inv_right_iff.mp h1)

lemma engelLength_bounds {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G) (U V : G) :
    1 ≤ engelLength c U V ∧ engelLength c U V ≤ c := by
  classical
  by_cases hcomm : Commute U V
  · unfold engelLength
    simp only [hcomm, ↓reduceIte]
    exact ⟨le_refl 1, hG.1⟩
  · have h2 := engelLength_ge_two_of_not_commute hG U V hcomm
    refine ⟨by omega, ?_⟩
    unfold engelLength
    simp only [hcomm, ↓reduceIte]
    exact Nat.findGreatest_le c

lemma commute_U_terminalEngelShift {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (h : Fin (engelLength c U V) → ℤ) :
    Commute U (terminalEngelShift c U V h) := by
  classical
  have hbounds := engelLength_bounds hG U V
  unfold terminalEngelShift
  split_ifs with hcomm hr
  · exact ((Commute.refl U).mul_right hcomm.inv_right).zpow_right _
  · by_cases hrc : engelLength c U V < c
    · let P : ℕ → Prop := fun k => ∃ hr' : 2 ≤ k, ∃ h' : Fin k → ℤ,
        engelX U V (k - 1) (h' ∘ Fin.cast (by omega)) ≠ 1
      have hfg_eq : Nat.findGreatest P c = engelLength c U V := by
        unfold engelLength; simp [hcomm, P]
      have hmax : ¬ P (engelLength c U V + 1) :=
        Nat.findGreatest_is_greatest (P := P) (k := engelLength c U V + 1)
          (by rw [hfg_eq]; omega) (by omega)
      let h0 : Fin ((engelLength c U V - 1) + 1) → ℤ := h ∘ Fin.cast (by omega)
      let h1 : Fin (engelLength c U V + 1) → ℤ :=
        (Fin.snoc h0 1) ∘ Fin.cast (by omega)
      have heq : engelX U V (engelLength c U V) (h1 ∘ Fin.cast (by omega)) = 1 := by
        by_contra hne
        exact hmax ⟨by omega, h1, hne⟩
      have hcast : engelX U V (engelLength c U V) (h1 ∘ Fin.cast (by omega)) =
          engelX U V ((engelLength c U V - 1) + 1) (Fin.snoc h0 1) := by
        rw [engelX_cast U V (show engelLength c U V = (engelLength c U V - 1) + 1 by omega)]
        congr 1
      rw [hcast, engelX_snoc_one, commutatorElement_eq_one_iff_commute] at heq
      exact heq
    · have hrc' : engelLength c U V = c := by omega
      have hmem : engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (by omega)) ∈
          Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c - 1) := by
        rw [engelX_cast U V (show engelLength c U V - 1 = c - 1 by omega)]
        exact engelX_mem_lowerCentralSeries U V (c - 1) _
      have hlcs : Subgroup.lowerCentralSeries (⊤ : Subgroup G) c =
          ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c - 1), ⊤⁆ := by
        have hc_eq : c = (c - 1) + 1 := by have := hG.1; omega
        conv_lhs => rw [hc_eq, Subgroup.lowerCentralSeries_succ]
      have hcomm_mem : ⁅U, engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (by omega))⁆ ∈
          Subgroup.lowerCentralSeries (⊤ : Subgroup G) c := by
        rw [hlcs, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hmem
      rw [hG.2, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm_mem
      exact hcomm_mem
  · omega

/-- Definition 1 & Abstract subgroup properties: `1 ≤ r ≤ c`, `y_r ≢ 1`, `H_{U,V} ≤ C_G(U)`,
and when `r = c`, `H_{U,V} ≤ ⟨U, Z(G)⟩` and `H_{U,V}` is abelian. -/
theorem prop_engel_subgroup {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (_hU : U ≠ 1) (hUV : U ≠ V) :
    (1 ≤ engelLength c U V ∧ engelLength c U V ≤ c) ∧
    (∃ h : Fin (engelLength c U V) → ℤ, terminalEngelShift c U V h ≠ 1) ∧
    subgroupH_UV c U V ≤ Subgroup.centralizer ({U} : Set G) ∧
    (engelLength c U V = c →
      subgroupH_UV c U V ≤ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)) ∧
      ∀ x ∈ subgroupH_UV c U V, ∀ y ∈ subgroupH_UV c U V, Commute x y) := by
  classical
  have hbounds := engelLength_bounds hG U V
  refine ⟨hbounds, ?_, ?_, ?_⟩
  · by_cases hcomm : Commute U V
    · refine ⟨fun _ => 1, ?_⟩
      unfold terminalEngelShift
      simp only [hcomm, ↓reduceDIte, zpow_one]
      intro h1
      exact hUV (mul_inv_eq_one.mp h1)
    · have hr2 := engelLength_ge_two_of_not_commute hG U V hcomm
      let P : ℕ → Prop := fun k => ∃ hr' : 2 ≤ k, ∃ h' : Fin k → ℤ,
        engelX U V (k - 1) (h' ∘ Fin.cast (by omega)) ≠ 1
      have hfg_eq : Nat.findGreatest P c = engelLength c U V := by
        unfold engelLength; simp [hcomm, P]
      have hP2 : P 2 := by
        refine ⟨le_refl 2, fun _ => 1, ?_⟩
        intro heq
        have h1 : ⁅U, V⁻¹⁆ = 1 := by simpa [engelX] using heq
        rw [commutatorElement_eq_one_iff_commute] at h1
        exact hcomm (Commute.inv_right_iff.mp h1)
      have hPr : P (engelLength c U V) := by
        rw [← hfg_eq]
        exact Nat.findGreatest_spec (show 2 ≤ c by omega) hP2
      rcases hPr with ⟨_, h, hne⟩
      refine ⟨h, ?_⟩
      unfold terminalEngelShift
      have hr1 : 1 ≤ engelLength c U V := by omega
      simp only [hcomm, ↓reduceDIte, hr1]
      exact hne
  · rw [subgroupH_UV, Subgroup.closure_le]
    rintro x (rfl | ⟨h, rfl⟩)
    · exact Subgroup.mem_centralizer_iff.mpr fun g hg => by
        rw [Set.mem_singleton_iff] at hg; subst hg; rfl
    · exact Subgroup.mem_centralizer_iff.mpr fun g hg => by
        rw [Set.mem_singleton_iff] at hg; subst hg
        exact (commute_U_terminalEngelShift hG g V h).eq
  · intro hrc
    have hsub : subgroupH_UV c U V ≤ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)) := by
      rw [subgroupH_UV, Subgroup.closure_le]
      rintro x (rfl | ⟨h, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · apply Subgroup.subset_closure
        right
        show terminalEngelShift c U V h ∈ Subgroup.center G
        rw [Subgroup.mem_center_iff]
        intro g
        have hcomm_z : Commute g (terminalEngelShift c U V h) := by
          unfold terminalEngelShift
          split_ifs with hcomm hr
          · have hc1 : c = 1 := by
              have : engelLength c U V = 1 := by unfold engelLength; simp [hcomm]
              omega
            have hbot := hG.2
            rw [hc1, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at hbot
            have hmem : ⁅g, (U * V⁻¹) ^ h ⟨0, by unfold engelLength; simp [hcomm]⟩⁆ ∈ (⊥ : Subgroup G) := by
              rw [← hbot]
              exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
            rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
            exact hmem
          · have hmem : engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (by omega)) ∈
                Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c - 1) := by
              rw [engelX_cast U V (show engelLength c U V - 1 = c - 1 by omega)]
              exact engelX_mem_lowerCentralSeries U V (c - 1) _
            have hlcs : Subgroup.lowerCentralSeries (⊤ : Subgroup G) c =
                ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c - 1), ⊤⁆ := by
              have hc_eq : c = (c - 1) + 1 := by have := hG.1; omega
              conv_lhs => rw [hc_eq, Subgroup.lowerCentralSeries_succ]
            have hcm : ⁅g, engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (by omega))⁆ ∈
                Subgroup.lowerCentralSeries (⊤ : Subgroup G) c := by
              rw [hlcs, Subgroup.commutator_comm]
              exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hmem
            rw [hG.2, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcm
            exact hcm
          · omega
        exact hcomm_z.eq
    refine ⟨hsub, ?_⟩
    have hgen_comm : ∀ a ∈ ({U} ∪ (Subgroup.center G : Set G)),
        ∀ b ∈ ({U} ∪ (Subgroup.center G : Set G)), Commute a b := by
      rintro a (ha | ha) b (hb | hb)
      · rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact Commute.refl _
      · exact Subgroup.mem_center_iff.mp hb a
      · exact (Subgroup.mem_center_iff.mp ha b).symm
      · exact (Subgroup.mem_center_iff.mp ha b).symm
    have hclos_comm : ∀ x ∈ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)),
        ∀ y ∈ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)), Commute x y := by
      intro x hx
      refine Subgroup.closure_induction
        (p := fun a _ => ∀ y ∈ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)), Commute a y)
        (fun a ha y hy => Subgroup.closure_induction
          (p := fun b _ => Commute a b)
          (fun b hb => hgen_comm a ha b hb)
          (Commute.one_right a)
          (fun _ _ _ _ h1 h2 => h1.mul_right h2)
          (fun _ _ h1 => h1.inv_right)
          hy)
        (fun y _ => Commute.one_left y)
        (fun _ _ _ _ h1 h2 y hy => (h1 y hy).mul_left (h2 y hy))
        (fun _ _ h1 y hy => (h1 y hy).inv_left)
        hx
    intro x hx y hy
    exact hclos_comm x (hsub hx) y (hsub hy)

/-- Recursive Engel sequence `q_j(n; h)` from eq. (27). -/
def engelQ {G : Type*} [Group G] (U V : G) : (j : ℕ) → (Fin j → ℤ) → ℤ → G
  | 0, _, n => U ^ n * V ^ (-n)
  | j + 1, h, n =>
      engelQ U V j (fun i => h i.castSucc) (n + h ⟨j, Nat.lt_succ_self _⟩) *
        (engelQ U V j (fun i => h i.castSucc) n)⁻¹

/-- Exact group identity (eq. (27)) for `engelQ`. -/
lemma engelQ_one {G : Type*} [Group G] (U V : G) (h : Fin 1 → ℤ) (n : ℤ) :
    engelQ U V 1 h n = U ^ (h 0) * U ^ n * engelX U V 0 h * U ^ (-n) := by
  simp only [engelQ, engelX, Fin.mk_zero']
  have h1 : U ^ (n + h 0) = U ^ (h 0) * U ^ n := by rw [add_comm, zpow_add]
  have h2 : V ^ (-(n + h 0)) = V ^ (-(h 0)) * V ^ (-n) := by
    rw [neg_add, add_comm, zpow_add]
  have h3 : (U ^ n * V ^ (-n))⁻¹ = V ^ n * U ^ (-n) := by
    rw [mul_inv_rev, ← zpow_neg, neg_neg, ← zpow_neg]
  rw [h1, h2, h3]
  have hV : V ^ (-n) * V ^ n = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
  calc U ^ (h 0) * U ^ n * (V ^ (-(h 0)) * V ^ (-n)) * (V ^ n * U ^ (-n))
      = U ^ (h 0) * U ^ n * V ^ (-(h 0)) * (V ^ (-n) * V ^ n) * U ^ (-n) := by group
    _ = U ^ (h 0) * U ^ n * V ^ (-(h 0)) * U ^ (-n) := by rw [hV, mul_one]

lemma engelQ_ge_two {G : Type*} [Group G] (U V : G) :
    ∀ (j : ℕ) (h : Fin (j + 2) → ℤ) (n : ℤ),
      engelQ U V (j + 2) h n =
        U ^ (n + h 0) * engelX U V (j + 1) h * U ^ (-(n + h 0))
  | 0, h, n => by
    have h1 : engelQ U V 2 h n =
        engelQ U V 1 (fun i => h i.castSucc) (n + h ⟨1, by omega⟩) *
          (engelQ U V 1 (fun i => h i.castSucc) n)⁻¹ := rfl
    rw [h1, engelQ_one, engelQ_one]
    simp only [engelX]
    set h₀ := h 0
    set h₁ := h ⟨1, by omega⟩
    set x₁ := V ^ (-h₀)
    have hcast0 : h (0 : Fin 1).castSucc = h₀ := rfl
    rw [hcast0]
    have hU1 : U ^ (n + h₁) = U ^ n * U ^ h₁ := zpow_add U n h₁
    have hU2 : U ^ (-(n + h₁)) = U ^ (-h₁) * U ^ (-n) := by
      rw [neg_add, add_comm, zpow_add]
    have hU3 : U ^ (n + h₀) = U ^ h₀ * U ^ n := by rw [add_comm, zpow_add]
    have hU4 : U ^ (-(n + h₀)) = U ^ (-n) * U ^ (-h₀) := by rw [neg_add, zpow_add]
    have hUinv : (U ^ h₀ * U ^ n * x₁ * U ^ (-n))⁻¹ = U ^ n * x₁⁻¹ * U ^ (-n) * U ^ (-h₀) := by
      simp only [mul_inv_rev, ← zpow_neg U, neg_neg, mul_assoc]
    have hUn : U ^ (-n) * U ^ n = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
    rw [hU1, hU2, hU3, hU4, hUinv, commutatorElement_def, ← zpow_neg U h₁]
    calc U ^ h₀ * (U ^ n * U ^ h₁) * x₁ * (U ^ (-h₁) * U ^ (-n)) *
            (U ^ n * x₁⁻¹ * U ^ (-n) * U ^ (-h₀))
        = U ^ h₀ * U ^ n * U ^ h₁ * x₁ * U ^ (-h₁) * (U ^ (-n) * U ^ n) *
            x₁⁻¹ * U ^ (-n) * U ^ (-h₀) := by group
      _ = U ^ h₀ * U ^ n * (U ^ h₁ * x₁ * U ^ (-h₁) * x₁⁻¹) * (U ^ (-n) * U ^ (-h₀)) := by
            rw [hUn, mul_one]; group
  | j + 1, h, n => by
    have hstep : engelQ U V (j + 3) h n =
        engelQ U V (j + 2) (fun i => h i.castSucc) (n + h ⟨j + 2, by omega⟩) *
          (engelQ U V (j + 2) (fun i => h i.castSucc) n)⁻¹ := rfl
    rw [hstep, engelQ_ge_two U V j, engelQ_ge_two U V j]
    set h₀ := h 0
    set hlast := h ⟨j + 2, by omega⟩
    set xj := engelX U V (j + 1) (fun i => h i.castSucc)
    have hcast0 : h (0 : Fin (j + 2)).castSucc = h₀ := rfl
    rw [hcast0]
    have hx_eq : engelX U V (j + 2) h = ⁅U ^ hlast, xj⁆ := rfl
    rw [hx_eq]
    have he1 : U ^ (n + hlast + h₀) = U ^ (n + h₀) * U ^ hlast := by
      rw [show n + hlast + h₀ = (n + h₀) + hlast by omega, zpow_add]
    have he2 : U ^ (-(n + hlast + h₀)) = U ^ (-hlast) * U ^ (-(n + h₀)) := by
      rw [show -(n + hlast + h₀) = -hlast + -(n + h₀) by omega, zpow_add]
    have hUinv : (U ^ (n + h₀) * xj * U ^ (-(n + h₀)))⁻¹ =
        U ^ (n + h₀) * xj⁻¹ * U ^ (-(n + h₀)) := by
      simp only [mul_inv_rev, ← zpow_neg U, neg_neg, mul_assoc]
    have hUc : U ^ (-(n + h₀)) * U ^ (n + h₀) = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    rw [he1, he2, hUinv, commutatorElement_def, ← zpow_neg U hlast]
    calc U ^ (n + h₀) * U ^ hlast * xj * (U ^ (-hlast) * U ^ (-(n + h₀))) *
            (U ^ (n + h₀) * xj⁻¹ * U ^ (-(n + h₀)))
        = U ^ (n + h₀) * U ^ hlast * xj * U ^ (-hlast) *
            (U ^ (-(n + h₀)) * U ^ (n + h₀)) * xj⁻¹ * U ^ (-(n + h₀)) := by group
      _ = U ^ (n + h₀) * (U ^ hlast * xj * U ^ (-hlast) * xj⁻¹) * U ^ (-(n + h₀)) := by
            rw [hUc, mul_one]; group

lemma engelQ_cast {G : Type*} [Group G] (U V : G) {r r' : ℕ} (heq : r = r')
    (h : Fin r → ℤ) (n : ℤ) :
    engelQ U V r h n = engelQ U V r' (h ∘ Fin.cast heq.symm) n := by
  subst heq
  rfl

/-- At the Engel length `r = engelLength c U V`, `engelQ U V r h n = terminalEngelShift c U V h`
independently of `n`. -/
lemma engelQ_terminal_eq {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (h : Fin (engelLength c U V) → ℤ) (n : ℤ) :
    engelQ U V (engelLength c U V) h n = terminalEngelShift c U V h := by
  classical
  have hcommU := commute_U_terminalEngelShift hG U V h
  by_cases hcomm : Commute U V
  · have hr1 : engelLength c U V = 1 := by unfold engelLength; simp [hcomm]
    rw [engelQ_cast U V hr1, engelQ_one]
    have hVinv : Commute U V⁻¹ := hcomm.inv_right
    have hx : engelX U V 0 (h ∘ Fin.cast hr1.symm) = V ^ (-(h ⟨0, by omega⟩)) := rfl
    rw [hx]
    have hcomm_Un : Commute (U ^ n) (V ^ (-(h ⟨0, by omega⟩))) :=
      (hcomm.zpow_left n).zpow_right _
    calc U ^ ((h ∘ Fin.cast hr1.symm) 0) * U ^ n * V ^ (-(h ⟨0, by omega⟩)) * U ^ (-n)
        = U ^ (h ⟨0, by omega⟩) * (V ^ (-(h ⟨0, by omega⟩)) * (U ^ n * U ^ (-n))) := by
            have h0 : (h ∘ Fin.cast hr1.symm) 0 = h ⟨0, by omega⟩ := rfl
            rw [h0, mul_assoc (U ^ (h ⟨0, by omega⟩)), hcomm_Un.eq]; group
      _ = U ^ (h ⟨0, by omega⟩) * (V⁻¹) ^ (h ⟨0, by omega⟩) := by
            rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one, zpow_neg, inv_zpow]
      _ = (U * V⁻¹) ^ (h ⟨0, by omega⟩) := (hVinv.mul_zpow _).symm
      _ = terminalEngelShift c U V h := by
            unfold terminalEngelShift; simp [hcomm]
  · have hr2 : 2 ≤ engelLength c U V := engelLength_ge_two_of_not_commute hG U V hcomm
    have hreq : engelLength c U V = (engelLength c U V - 2) + 2 := by omega
    rw [engelQ_cast U V hreq, engelQ_ge_two]
    have hts : terminalEngelShift c U V h =
        engelX U V ((engelLength c U V - 2) + 1) (h ∘ Fin.cast hreq.symm) := by
      unfold terminalEngelShift
      have hr1 : 1 ≤ engelLength c U V := by omega
      simp only [hcomm, ↓reduceDIte, hr1]
      rw [engelX_cast U V (show engelLength c U V - 1 = (engelLength c U V - 2) + 1 by omega)]
      congr 1
    rw [← hts]
    have hcomm_pow : Commute (U ^ (n + (h ∘ Fin.cast hreq.symm) 0)) (terminalEngelShift c U V h) :=
      hcommU.zpow_left _
    rw [hcomm_pow.eq, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

/-! ## Van der Corput recursion for `c`-step Engel peeling -/

/-- The `L²` norm squared of the normalized average `(1/N) ∑_{n ∈ I} Gfun (T_{q(n)} y)`. -/
def avgL2Sq {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (N : ℕ) (I : Finset ℤ) (q : ℤ → G) (Gfun : X → ℂ) : ℝ :=
  ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Gfun (S.act (q n) y)‖ ^ 2 ∂μ

/-- Measurable equivalence induced by `S.act g`. -/
def actMeasurableEquiv {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (g : G) : X ≃ᵐ X where
  toFun := S.act g
  invFun := S.act g⁻¹
  left_inv x := by rw [← S.act_mul, inv_mul_cancel, S.act_one]
  right_inv x := by rw [← S.act_mul, mul_inv_cancel, S.act_one]
  measurable_toFun := (S.mp g).measurable
  measurable_invFun := (S.mp g⁻¹).measurable

lemma integral_act_eq {G X E : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : MPSystem G X μ) (g : G) (f : X → E) :
    ∫ x, f (S.act g x) ∂μ = ∫ x, f x ∂μ :=
  (S.mp g).integral_comp (actMeasurableEquiv S g).measurableEmbedding f

lemma avgL2Sq_vdc_exact' {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (_hN : 1 ≤ N) (I : Finset ℤ) (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (q : ℤ → G) (Gfun : X → ℂ) (hGm : Measurable Gfun) (hGb : ∀ x, ‖Gfun x‖ ≤ 1) :
    avgL2Sq S N I q Gfun =
      ((N : ℝ))⁻¹ * ∑ h ∈ symBox N,
        (∫ z, starRingEnd ℂ (Gfun z) *
          (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
            Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ).re := by
  have := S.isProb
  unfold avgL2Sq
  have hpt : ∀ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Gfun (S.act (q n) y)‖ ^ 2 =
      ((N : ℝ))⁻¹ * (((N : ℝ))⁻¹ *
        ∑ n ∈ I, ∑ n' ∈ I,
          (starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re) := by
    intro y
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have hsq : (‖∑ n ∈ I, Gfun (S.act (q n) y)‖ ^ 2 : ℝ) =
        (starRingEnd ℂ (∑ n ∈ I, Gfun (S.act (q n) y)) *
          (∑ n' ∈ I, Gfun (S.act (q n') y))).re := by
      have h1 : (∑ n ∈ I, Gfun (S.act (q n) y)) * starRingEnd ℂ (∑ n ∈ I, Gfun (S.act (q n) y)) =
          ((‖∑ n ∈ I, Gfun (S.act (q n) y)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_comm] at h1
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h2
      exact h2.symm
    have hsq2 : (starRingEnd ℂ (∑ n ∈ I, Gfun (S.act (q n) y)) *
        (∑ n' ∈ I, Gfun (S.act (q n') y))).re =
        ∑ n ∈ I, ∑ n' ∈ I,
          (starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re := by
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [hsq, hsq2, sq, mul_assoc]
  simp_rw [hpt]
  have hint_pair : ∀ n n' : ℤ,
      Integrable (fun y => (starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re) μ := by
    intro n n'
    have hm1 : Measurable (fun y => starRingEnd ℂ (Gfun (S.act (q n) y))) :=
      Complex.continuous_conj.measurable.comp (hGm.comp (S.mp (q n)).measurable)
    have hm2 : Measurable (fun y => Gfun (S.act (q n') y)) :=
      hGm.comp (S.mp (q n')).measurable
    refine Integrable.of_bound (Complex.continuous_re.measurable.comp (hm1.mul hm2)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    calc ‖(starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re‖
        ≤ ‖starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)‖ := Complex.abs_re_le_norm _
      _ = ‖Gfun (S.act (q n) y)‖ * ‖Gfun (S.act (q n') y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 * 1 := mul_le_mul (hGb _) (hGb _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun n _ => integrable_finsetSum _ fun n' _ => hint_pair n n']
  simp_rw [integral_finsetSum _ fun n' _ => hint_pair _ n']
  have hchg : ∀ n n' : ℤ,
      ∫ y, (starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re ∂μ =
      ∫ z, (starRingEnd ℂ (Gfun z) * Gfun (S.act (q n' * (q n)⁻¹) z)).re ∂μ := by
    intro n n'
    have hrew : (fun y => (starRingEnd ℂ (Gfun (S.act (q n) y)) * Gfun (S.act (q n') y)).re) =
        fun y => (starRingEnd ℂ (Gfun (S.act (q n) y)) *
          Gfun (S.act (q n' * (q n)⁻¹) (S.act (q n) y))).re := by
      ext y
      have hact : S.act (q n' * (q n)⁻¹) (S.act (q n) y) = S.act (q n') y := by
        rw [← S.act_mul, mul_assoc, inv_mul_cancel, mul_one]
      rw [hact]
    rw [hrew]
    exact integral_act_eq S (q n) (fun z => (starRingEnd ℂ (Gfun z) * Gfun (S.act (q n' * (q n)⁻¹) z)).re)
  simp_rw [hchg]
  have hreidx :
      ∑ n ∈ I, ∑ n' ∈ I,
        ∫ z, (starRingEnd ℂ (Gfun z) * Gfun (S.act (q n' * (q n)⁻¹) z)).re ∂μ =
      ∑ h ∈ symBox N, ∑ n ∈ I.filter (fun n => n + h ∈ I),
        ∫ z, (starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z)).re ∂μ := by
    rw [← Finset.sum_product']
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Finset.mem_sigma, Finset.mem_filter]
      have h1 := Finset.mem_Icc.mp (hI hp.1)
      have h2 := Finset.mem_Icc.mp (hI hp.2)
      refine ⟨?_, hp.1, by simpa using hp.2⟩
      change p.2 - p.1 ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    · intro p₁ _ p₂ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.2 (by omega)
    · intro s hs
      rw [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(s.2, s.2 + s.1), Finset.mem_product.mpr ⟨hs.2.1, hs.2.2⟩, ?_⟩
      ext <;> simp
    · intro p _
      simp
  rw [hreidx, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have hint_c : ∀ n : ℤ,
      Integrable (fun z => starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z)) μ := by
    intro n
    have hm1 : Measurable (fun z => starRingEnd ℂ (Gfun z)) :=
      Complex.continuous_conj.measurable.comp hGm
    have hm2 : Measurable (fun z => Gfun (S.act (q (n + h) * (q n)⁻¹) z)) :=
      hGm.comp (S.mp _).measurable
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_conj]
    calc ‖Gfun z‖ * ‖Gfun (S.act (q (n + h) * (q n)⁻¹) z)‖ ≤ 1 * 1 :=
          mul_le_mul (hGb _) (hGb _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum_int :
      ∑ n ∈ I.filter (fun n => n + h ∈ I),
        ∫ z, (starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z)).re ∂μ =
      (∫ z, ∑ n ∈ I.filter (fun n => n + h ∈ I),
        starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z) ∂μ).re := by
    rw [integral_finsetSum _ fun n _ => hint_c n, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact Complex.reCLM.integral_comp_comm (hint_c n)
  rw [hsum_int]
  have hmul_in :
      (∫ z, starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
          Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ) =
      ((N : ℂ))⁻¹ * ∫ z, ∑ n ∈ I.filter (fun n => n + h ∈ I),
        starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z) ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext z
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hmul_in]
  have hNre : (((N : ℂ))⁻¹ * ∫ z, ∑ n ∈ I.filter (fun n => n + h ∈ I),
      starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z) ∂μ).re =
      ((N : ℝ))⁻¹ * (∫ z, ∑ n ∈ I.filter (fun n => n + h ∈ I),
      starRingEnd ℂ (Gfun z) * Gfun (S.act (q (n + h) * (q n)⁻¹) z) ∂μ).re := by
    have hcast : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.re_ofReal_mul]
  rw [hNre]

/-- Single intermediate van der Corput step. -/
lemma avgL2Sq_vdc_step {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) (I : Finset ℤ) (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (q : ℤ → G) (Gfun : X → ℂ) (hGm : Measurable Gfun) (hGb : ∀ x, ‖Gfun x‖ ≤ 1) :
    avgL2Sq S N I q Gfun ≤
      2 * Real.sqrt (avgSymBox N (fun h : Fin 1 → ℤ =>
        avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) := by
  have := S.isProb
  rw [avgL2Sq_vdc_exact' S hN I hI q Gfun hGm hGb]
  have hterm : ∀ h ∈ symBox N,
      (∫ z, starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
          Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ).re ≤
      Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h ∈ I)) (fun n => q (n + h) * (q n)⁻¹) Gfun) := by
    intro h _
    let A : X → ℂ := fun z =>
      ((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I), Gfun (S.act (q (n + h) * (q n)⁻¹) z)
    have hAm : Measurable A := by
      refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
      exact hGm.comp (S.mp _).measurable
    have hAb : ∀ z, ‖A z‖ ≤ 1 := by
      intro z
      calc ‖A z‖ = ((N : ℝ))⁻¹ * ‖∑ n ∈ I.filter (fun n => n + h ∈ I), Gfun (S.act (q (n + h) * (q n)⁻¹) z)‖ := by
              simp [A]
        _ ≤ ((N : ℝ))⁻¹ * ∑ _n ∈ I.filter (fun n => n + h ∈ I), (1 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => hGb _)
        _ ≤ ((N : ℝ))⁻¹ * (N : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard : (I.filter (fun n => n + h ∈ I)).card ≤ N := by
                have hsub : I.filter (fun n => n + h ∈ I) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
                  (Finset.filter_subset _ _).trans hI
                have hc := Finset.card_le_card hsub
                rw [Int.card_Icc] at hc
                omega
              exact_mod_cast hcard
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hint1 : Integrable (fun z => starRingEnd ℂ (Gfun z) * A z) μ := by
      refine Integrable.of_bound ((Complex.continuous_conj.measurable.comp hGm).mul hAm).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_conj]
      calc ‖Gfun z‖ * ‖A z‖ ≤ 1 * 1 := mul_le_mul (hGb z) (hAb z) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hint2 : Integrable (fun z => ‖A z‖) μ :=
      Integrable.of_bound hAm.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hAb z)
    calc (∫ z, starRingEnd ℂ (Gfun z) * A z ∂μ).re
        ≤ ‖∫ z, starRingEnd ℂ (Gfun z) * A z ∂μ‖ := Complex.re_le_norm _
      _ ≤ ∫ z, ‖starRingEnd ℂ (Gfun z) * A z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖A z‖ ∂μ := by
          refine integral_mono hint1.norm hint2 fun z => ?_
          rw [norm_mul, Complex.norm_conj]
          calc ‖Gfun z‖ * ‖A z‖ ≤ 1 * ‖A z‖ := mul_le_mul_of_nonneg_right (hGb z) (norm_nonneg _)
            _ = ‖A z‖ := one_mul _
      _ ≤ Real.sqrt (∫ z, ‖A z‖ ^ 2 ∂μ) :=
          integral_le_sqrt_integral_sq hAm.norm (fun z => norm_nonneg _) ⟨1, hAb⟩
  have hsum_le : ((N : ℝ))⁻¹ * ∑ h ∈ symBox N,
      (∫ z, starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
          Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ).re ≤
      ((N : ℝ))⁻¹ * ∑ h ∈ symBox N,
        Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h ∈ I)) (fun n => q (n + h) * (q n)⁻¹) Gfun) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
  have hreidx_sum :
      ∑ h ∈ symBox N,
        Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h ∈ I)) (fun n => q (n + h) * (q n)⁻¹) Gfun) =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun) := by
    symm
    refine Finset.sum_bij (fun h _ => h 0) ?_ ?_ ?_ ?_
    · intro h hh; exact (Fintype.mem_piFinset.mp hh) 0
    · intro h₁ _ h₂ _ heq; funext i; fin_cases i; exact heq
    · intro h hh; exact ⟨fun _ => h, Fintype.mem_piFinset.mpr fun _ => hh, rfl⟩
    · intro _ _; rfl
  rw [hreidx_sum] at hsum_le
  have havg_eq :
      ((N : ℝ))⁻¹ * ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun) =
      ((2 * (N : ℝ) - 1) / (N : ℝ)) *
        avgSymBox N (fun h : Fin 1 → ℤ =>
          Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) := by
    unfold avgSymBox
    rw [pow_one]
    have hpos : (2 * (N : ℝ) - 1) ≠ 0 := (two_N_sub_one_pos hN).ne'
    have h1 : (2 * (N : ℝ) - 1) / (N : ℝ) * (2 * (N : ℝ) - 1)⁻¹ = (N : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (2 * (N : ℝ) - 1), mul_assoc, mul_inv_cancel₀ hpos, mul_one]
    rw [← mul_assoc, h1]
  rw [havg_eq] at hsum_le
  have hnonneg : 0 ≤ avgSymBox N (fun h : Fin 1 → ℤ =>
      Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) :=
    avgSymBox_nonneg hN (fun _ => Real.sqrt_nonneg _)
  calc _ ≤ ((2 * (N : ℝ) - 1) / (N : ℝ)) *
        avgSymBox N (fun h : Fin 1 → ℤ =>
          Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) := hsum_le
    _ ≤ 2 * avgSymBox N (fun h : Fin 1 → ℤ =>
          Real.sqrt (avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) :=
        mul_le_mul_of_nonneg_right (two_N_sub_one_div_N_le_two hN) hnonneg
    _ ≤ 2 * Real.sqrt (avgSymBox N (fun h : Fin 1 → ℤ =>
          avgL2Sq S N (I.filter (fun n => n + h 0 ∈ I)) (fun n => q (n + h 0) * (q n)⁻¹) Gfun)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact avgSymBox_sqrt_le hN (fun _ => integral_nonneg fun _ => sq_nonneg _)

/-- Final van der Corput step when `q (n + h) * (q n)⁻¹ = y h` is independent of `n`. -/
lemma avgL2Sq_vdc_final {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) (I : Finset ℤ) (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (q : ℤ → G) (y : ℤ → G) (hy : ∀ h n, q (n + h) * (q n)⁻¹ = y h)
    (Gfun : X → ℂ) (hGm : Measurable Gfun) (hGb : ∀ x, ‖Gfun x‖ ≤ 1) :
    avgL2Sq S N I q Gfun ≤
      2 * avgSymBox N (fun h : Fin 1 → ℤ =>
        ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y (h 0)) z) ∂μ‖) := by
  have := S.isProb
  rw [avgL2Sq_vdc_exact' S hN I hI q Gfun hGm hGb]
  have hterm : ∀ h ∈ symBox N,
      (∫ z, starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
          Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ).re ≤
      ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ := by
    intro h _
    simp_rw [hy h]
    have hconst : (fun z => starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ _n ∈ I.filter (fun n => n + h ∈ I), Gfun (S.act (y h) z))) =
        fun z => ((((I.filter (fun n => n + h ∈ I)).card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          (starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z)) := by
      ext z
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [hconst, integral_const_mul, Complex.re_ofReal_mul]
    have hfrac_le : ((I.filter (fun n => n + h ∈ I)).card : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsub : I.filter (fun n => n + h ∈ I) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
        (Finset.filter_subset _ _).trans hI
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc
      exact_mod_cast (by omega : (I.filter (fun n => n + h ∈ I)).card ≤ N)
    calc (((I.filter (fun n => n + h ∈ I)).card : ℝ) / (N : ℝ)) *
          (∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ).re
        ≤ (((I.filter (fun n => n + h ∈ I)).card : ℝ) / (N : ℝ)) *
          ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
      _ ≤ 1 * ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ :=
          mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg _)
      _ = ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ := one_mul _
  have hsum_le : ((N : ℝ))⁻¹ * ∑ h ∈ symBox N,
      (∫ z, starRingEnd ℂ (Gfun z) *
        (((N : ℂ))⁻¹ * ∑ n ∈ I.filter (fun n => n + h ∈ I),
          Gfun (S.act (q (n + h) * (q n)⁻¹) z)) ∂μ).re ≤
      ((N : ℝ))⁻¹ * ∑ h ∈ symBox N,
        ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
  have hreidx : ∑ h ∈ symBox N, ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖ =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y (h 0)) z) ∂μ‖ := by
    symm
    refine Finset.sum_bij (fun h _ => h 0) ?_ ?_ ?_ ?_
    · intro h hh; exact (Fintype.mem_piFinset.mp hh) 0
    · intro h₁ _ h₂ _ heq; funext i; fin_cases i; exact heq
    · intro h hh; exact ⟨fun _ => h, Fintype.mem_piFinset.mpr fun _ => hh, rfl⟩
    · intro _ _; rfl
  rw [hreidx] at hsum_le
  have havg_eq :
      ((N : ℝ))⁻¹ * ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
        ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y (h 0)) z) ∂μ‖ =
      ((2 * (N : ℝ) - 1) / (N : ℝ)) *
        avgSymBox N (fun h : Fin 1 → ℤ =>
          ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y (h 0)) z) ∂μ‖) := by
    unfold avgSymBox
    rw [pow_one]
    have hpos : (2 * (N : ℝ) - 1) ≠ 0 := (two_N_sub_one_pos hN).ne'
    have h1 : (2 * (N : ℝ) - 1) / (N : ℝ) * (2 * (N : ℝ) - 1)⁻¹ = (N : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (2 * (N : ℝ) - 1), mul_assoc, mul_inv_cancel₀ hpos, mul_one]
    rw [← mul_assoc, h1]
  rw [havg_eq] at hsum_le
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right (two_N_sub_one_div_N_le_two hN)
    (avgSymBox_nonneg hN (fun _ => norm_nonneg _)))

/-- Iterated Jensen inequality for `t ↦ t ^ (2 ^ (-k))` on `avgSymBox`. -/
lemma avgSymBox_rpow_two_neg_le {m N : ℕ} (hN : 1 ≤ N) :
    ∀ (k : ℕ) {F : (Fin m → ℤ) → ℝ} (_hF : ∀ h, 0 ≤ F h),
      avgSymBox N (fun h => (F h) ^ ((2 : ℝ) ^ (-(k : ℤ)))) ≤
        (avgSymBox N F) ^ ((2 : ℝ) ^ (-(k : ℤ)))
  | 0, F, _ => by simp
  | k + 1, F, hF => by
    have hexp : ∀ x : ℝ, 0 ≤ x →
        x ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) = Real.sqrt (x ^ ((2 : ℝ) ^ (-(k : ℤ)))) := by
      intro x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
      congr 1
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have h1 : (fun h => (F h) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) =
        fun h => Real.sqrt ((F h) ^ ((2 : ℝ) ^ (-(k : ℤ)))) := by
      ext h; exact hexp (F h) (hF h)
    rw [h1, hexp _ (avgSymBox_nonneg hN hF)]
    calc avgSymBox N (fun h => Real.sqrt ((F h) ^ ((2 : ℝ) ^ (-(k : ℤ)))))
        ≤ Real.sqrt (avgSymBox N (fun h => (F h) ^ ((2 : ℝ) ^ (-(k : ℤ))))) :=
          avgSymBox_sqrt_le hN (fun h => Real.rpow_nonneg (hF h) _)
      _ ≤ Real.sqrt ((avgSymBox N F) ^ ((2 : ℝ) ^ (-(k : ℤ)))) :=
          Real.sqrt_le_sqrt (avgSymBox_rpow_two_neg_le hN k hF)

/-- Iterated group differencing from the front. -/
def iterDiff {G : Type*} [Group G] : (k : ℕ) → (ℤ → G) → (Fin k → ℤ) → ℤ → G
  | 0, q, _, n => q n
  | k + 1, q, h, n => iterDiff k (fun m => q (m + h 0) * (q m)⁻¹) (Fin.tail h) n

lemma iterDiff_snoc {G : Type*} [Group G] :
    ∀ (k : ℕ) (q : ℤ → G) (h : Fin k → ℤ) (h_last n : ℤ),
      iterDiff (k + 1) q (Fin.snoc h h_last) n =
        iterDiff k q h (n + h_last) * (iterDiff k q h n)⁻¹
  | 0, q, h, h_last, n => by
    simp [iterDiff, Fin.snoc]
  | k + 1, q, h, h_last, n => by
    have h0 : (Fin.snoc h h_last : Fin (k + 2) → ℤ) 0 = h 0 := by
      have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    have htail : Fin.tail (Fin.snoc h h_last : Fin (k + 2) → ℤ) = Fin.snoc (Fin.tail h) h_last := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.tail, Fin.snoc]
      · intro j
        change (Fin.snoc h h_last : Fin (k + 2) → ℤ) j.castSucc.succ = _
        have hcs : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    change iterDiff (k + 1) (fun m => q (m + (Fin.snoc h h_last : Fin (k + 2) → ℤ) 0) * (q m)⁻¹)
      (Fin.tail (Fin.snoc h h_last : Fin (k + 2) → ℤ)) n = _
    rw [h0, htail, iterDiff_snoc k]
    rfl

lemma iterDiff_eq_engelQ {G : Type*} [Group G] (U V : G) :
    ∀ (k : ℕ) (h : Fin k → ℤ) (n : ℤ),
      iterDiff k (fun m => U ^ m * V ^ (-m)) h n = engelQ U V k h n
  | 0, _, _ => rfl
  | k + 1, h, n => by
    have hsnoc : h = (Fin.snoc (fun i : Fin k => h i.castSucc) (h ⟨k, Nat.lt_succ_self k⟩) : Fin (k + 1) → ℤ) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change h ⟨k, Nat.lt_succ_self k⟩ = _
        simp [Fin.snoc]
      · intro j; simp [Fin.snoc]
    conv_lhs => rw [hsnoc]
    rw [iterDiff_snoc, iterDiff_eq_engelQ U V k, iterDiff_eq_engelQ U V k]
    rfl

/-- Iterated van der Corput bound over `m ≥ 1` steps. -/
lemma avgL2Sq_vdc_iterate {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (I : Finset ℤ) (_hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
      (q : ℤ → G) (y : (Fin m → ℤ) → G)
      (_hy : ∀ h n, iterDiff m q h n = y h)
      (Gfun : X → ℂ) (_hGm : Measurable Gfun) (_hGb : ∀ x, ‖Gfun x‖ ≤ 1),
      avgL2Sq S N I q Gfun ≤
        (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) *
          (avgSymBox N (fun h : Fin m → ℤ =>
            ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖)) ^
              ((2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)))
  | 0, hm, _, _, _, _, _, _, _, _ => by omega
  | 1, _, I, hI, q, y, hy, Gfun, hGm, hGb => by
    simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [h2]
    have hy' : ∀ h n, q (n + h) * (q n)⁻¹ = y (fun _ => h) := by
      intro h n
      simpa [iterDiff] using hy (fun _ => h) n
    have hfin := avgL2Sq_vdc_final S hN I hI q (fun h => y (fun _ => h)) hy' Gfun hGm hGb
    refine le_trans hfin (le_of_eq ?_)
    congr 1; unfold avgSymBox; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have heq : (fun _ : Fin 1 => h 0) = h := by funext i; fin_cases i; rfl
    dsimp only
    rw [heq]
  | m + 2, _, I, hI, q, y, hy, Gfun, hGm, hGb => by
    have hstep := avgL2Sq_vdc_step S hN I hI q Gfun hGm hGb
    have hih : ∀ h₀ : Fin 1 → ℤ,
        avgL2Sq S N (I.filter (fun n => n + h₀ 0 ∈ I)) (fun n => q (n + h₀ 0) * (q n)⁻¹) Gfun ≤
        (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) *
          (avgSymBox N (fun h' : Fin (m + 1) → ℤ =>
            ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y (Fin.cons (h₀ 0) h')) z) ∂μ‖)) ^
              ((2 : ℝ) ^ (-(m : ℤ))) := by
      intro h₀
      have hI' : I.filter (fun n => n + h₀ 0 ∈ I) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
        (Finset.filter_subset _ _).trans hI
      have hy' : ∀ h' n, iterDiff (m + 1) (fun k => q (k + h₀ 0) * (q k)⁻¹) h' n =
          y (Fin.cons (h₀ 0) h') := by
        intro h' n
        have := hy (Fin.cons (h₀ 0) h') n
        simpa [iterDiff] using this
      exact avgL2Sq_vdc_iterate S hN (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) _ hI'
        (fun k => q (k + h₀ 0) * (q k)⁻¹) (fun h' => y (Fin.cons (h₀ 0) h')) hy' Gfun hGm hGb
    let F_full : (Fin (m + 2) → ℤ) → ℝ := fun h =>
      ‖∫ z, starRingEnd ℂ (Gfun z) * Gfun (S.act (y h) z) ∂μ‖
    set A := avgSymBox N F_full
    have hA0 : 0 ≤ A := avgSymBox_nonneg hN (fun _ => norm_nonneg _)
    have havg_le : avgSymBox N (fun h₀ : Fin 1 → ℤ =>
        avgL2Sq S N (I.filter (fun n => n + h₀ 0 ∈ I)) (fun n => q (n + h₀ 0) * (q n)⁻¹) Gfun) ≤
        (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * A ^ ((2 : ℝ) ^ (-(m : ℤ))) := by
      calc avgSymBox N (fun h₀ : Fin 1 → ℤ =>
              avgL2Sq S N (I.filter (fun n => n + h₀ 0 ∈ I)) (fun n => q (n + h₀ 0) * (q n)⁻¹) Gfun)
          ≤ avgSymBox N (fun h₀ : Fin 1 → ℤ =>
              (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) *
                (avgSymBox N (fun h' : Fin (m + 1) → ℤ => F_full (Fin.cons (h₀ 0) h'))) ^
                  ((2 : ℝ) ^ (-(m : ℤ)))) :=
            avgSymBox_mono hN fun h₀ _ => hih h₀
        _ = (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) *
              avgSymBox N (fun h₀ : Fin 1 → ℤ =>
                (avgSymBox N (fun h' : Fin (m + 1) → ℤ => F_full (Fin.cons (h₀ 0) h'))) ^
                  ((2 : ℝ) ^ (-(m : ℤ)))) :=
            avgSymBox_mul_const _ _
        _ ≤ (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) *
              (avgSymBox N (fun h₀ : Fin 1 → ℤ =>
                avgSymBox N (fun h' : Fin (m + 1) → ℤ => F_full (Fin.cons (h₀ 0) h')))) ^
                  ((2 : ℝ) ^ (-(m : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact avgSymBox_rpow_two_neg_le hN m (fun _ => avgSymBox_nonneg hN (fun _ => norm_nonneg _))
        _ = (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * A ^ ((2 : ℝ) ^ (-(m : ℤ))) := by
            rw [← avgSymBox_succ F_full]
    calc avgL2Sq S N I q Gfun
        ≤ 2 * Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * A ^ ((2 : ℝ) ^ (-(m : ℤ)))) :=
          le_trans hstep (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt havg_le) (by norm_num))
      _ = 2 * (Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ)))) * Real.sqrt (A ^ ((2 : ℝ) ^ (-(m : ℤ))))) := by
          rw [Real.sqrt_mul (by positivity)]
      _ = (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * A ^ ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by
          rw [← mul_assoc]
          congr 1
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have h2one : (2 : ℝ) * (2 : ℝ) ^ ((2 - (2 : ℝ) ^ (-(m : ℤ))) * (1 / 2)) =
                (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 - (2 : ℝ) ^ (-(m : ℤ))) * (1 / 2)) := by
              rw [Real.rpow_one]
            rw [h2one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num; ring
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0]
            congr 1
            rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num

/-! ## Theorem 2(a): Exact `c`-step Engel-commutator box reduction -/

theorem thm_engel_a {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (_hU : U ≠ 1) (_hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (s N : ℕ) (hN : 1 ≤ N) :
    ∫ x, (gowersNorm (s + 1) N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
        (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 2) *
        (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V s f₁ v h‖))) ^
          ((2 : ℝ) ^ (-(engelLength c U V : ℤ))) := by
  have := S.isProb
  set r := engelLength c U V
  have hr1 : 1 ≤ r := (engelLength_bounds hG U V).1
  let g_x : X → ℤ → ℂ := fun x n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)
  let G₁ : (Fin (s + 1) → ℤ) → X → ℂ := fun v y =>
    ∏ ω : Fin (s + 1) → Bool, conjPow (bitWeight ω) (f₁ (S.act (U ^ (bitDot ω v)) y))
  let G₂ : (Fin (s + 1) → ℤ) → X → ℂ := fun v y =>
    ∏ ω : Fin (s + 1) → Bool, conjPow (bitWeight ω) (f₂ (S.act (V ^ (bitDot ω v)) y))
  let I_N : (Fin (s + 1) → ℤ) → Finset ℤ := fun v =>
    (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n =>
      ∀ ω : Fin (s + 1) → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ)
  have hG₁m : ∀ v, Measurable (G₁ v) := fun v =>
    Finset.measurable_prod _ fun ω _ =>
      (measurable_conjPow _).comp (hf₁m.comp (S.mp _).measurable)
  have hG₂m : ∀ v, Measurable (G₂ v) := fun v =>
    Finset.measurable_prod _ fun ω _ =>
      (measurable_conjPow _).comp (hf₂m.comp (S.mp _).measurable)
  have hG₁b : ∀ v y, ‖G₁ v y‖ ≤ 1 := fun v y =>
    prod_norm_le_one _ fun ω _ => by rw [norm_conjPow]; exact hf₁ _
  have hG₂b : ∀ v y, ‖G₂ v y‖ ≤ 1 := fun v y =>
    prod_norm_le_one _ fun ω _ => by rw [norm_conjPow]; exact hf₂ _
  have hpt : ∀ x, (gowersNorm (s + 1) N (g_x x)) ^ (2 ^ (s + 1)) =
      ((N : ℝ) ^ (s + 1))⁻¹ * ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
        (((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re := by
    intro x
    rw [gowersNorm_pow_eq_re (Nat.succ_le_succ (Nat.zero_le s))]
    unfold gowersPow gowersInner
    have hpow : ((N : ℂ) ^ (s + 1 + 1))⁻¹ = ((N : ℂ) ^ (s + 1))⁻¹ * ((N : ℂ))⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm]
    rw [hpow, Finset.sum_comm]
    have hNcast : ((N : ℂ) ^ (s + 1))⁻¹ = ((((N : ℝ) ^ (s + 1))⁻¹ : ℝ) : ℂ) := by simp
    rw [mul_assoc, hNcast, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinner : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ω : Fin (s + 1) → Bool, conjPow (bitWeight ω) (onInterval N (g_x x) (n + bitDot ω v)) =
        ∑ n ∈ I_N v, G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x) := by
      rw [← Finset.sum_filter_of_ne (p := fun n => ∀ ω : Fin (s + 1) → Bool,
        1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hcond := (Finset.mem_filter.mp hn).2
        simp only [G₁, G₂, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ω _ => ?_
        have hc := hcond ω
        simp only [onInterval, hc.1, hc.2, and_self, ↓reduceIte, g_x, conjPow_mul]
        rw [← S.act_mul, ← S.act_mul, ← zpow_add, ← zpow_add, add_comm (bitDot ω v) n]
      · intro n _ hne
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨ω, hω⟩
        have hzero : onInterval N (g_x x) (n + bitDot ω v) = 0 := by
          unfold onInterval
          have hnot' : ¬ (1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ)) :=
            fun ⟨h1, h2⟩ => absurd h2 (not_le.mpr (hω h1))
          simp [hnot']
        apply hne
        exact Finset.prod_eq_zero (Finset.mem_univ ω) (by rw [hzero, conjPow_zero])
    rw [hinner]
  have hint_vn : ∀ (v : Fin (s + 1) → ℤ) (n : ℤ),
      Integrable (fun x => (G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re) μ := by
    intro v n
    have hm1 := (hG₁m v).comp (S.mp (U ^ n)).measurable
    have hm2 := (hG₂m v).comp (S.mp (V ^ n)).measurable
    refine Integrable.of_bound (Complex.continuous_re.measurable.comp (hm1.mul hm2)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    calc ‖(G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re‖
        ≤ ‖G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)‖ := Complex.abs_re_le_norm _
      _ = ‖G₁ v (S.act (U ^ n) x)‖ * ‖G₂ v (S.act (V ^ n) x)‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hG₁b _ _) (hG₂b _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hLHS_eq :
      ∫ x, (gowersNorm (s + 1) N (g_x x)) ^ (2 ^ (s + 1)) ∂μ =
      ((N : ℝ) ^ (s + 1))⁻¹ * ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
        (∫ y, G₂ v y * (((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n * V ^ (-n)) y)) ∂μ).re := by
    simp_rw [hpt]
    have hre_pull : ∀ v x,
        (((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re =
        ((N : ℝ))⁻¹ * ∑ n ∈ I_N v, (G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re := by
      intro v x
      have hcast : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hre_pull]
    rw [integral_const_mul,
      integral_finsetSum (Fintype.piFinset (fun _ : Fin (s + 1) => symBox N))
        fun v _ => (integrable_finsetSum (I_N v) fun n _ => hint_vn v n).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, integral_finsetSum (I_N v) fun n _ => hint_vn v n]
    have hchg : ∀ n : ℤ,
        ∫ x, (G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re ∂μ =
        ∫ y, (G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y)).re ∂μ := by
      intro n
      have hrew : (fun x => (G₁ v (S.act (U ^ n) x) * G₂ v (S.act (V ^ n) x)).re) =
          fun x => (G₂ v (S.act (V ^ n) x) *
            G₁ v (S.act (U ^ n * V ^ (-n)) (S.act (V ^ n) x))).re := by
        ext x
        have hact : S.act (U ^ n * V ^ (-n)) (S.act (V ^ n) x) = S.act (U ^ n) x := by
          rw [← S.act_mul, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        rw [hact, mul_comm]
      rw [hrew]
      exact integral_act_eq S (V ^ n) (fun y => (G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y)).re)
    simp_rw [hchg]
    have hint_y : ∀ n : ℤ, Integrable (fun y => G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y)) μ := by
      intro n
      refine Integrable.of_bound ((hG₂m v).mul ((hG₁m v).comp (S.mp _).measurable)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact le_trans (mul_le_mul (hG₂b _ _) (hG₁b _ _) (norm_nonneg _) zero_le_one) (by norm_num)
    have hsum_y : ∑ n ∈ I_N v, ∫ y, (G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y)).re ∂μ =
        (∫ y, ∑ n ∈ I_N v, G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y) ∂μ).re := by
      rw [integral_finsetSum (I_N v) fun n _ => hint_y n, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => Complex.reCLM.integral_comp_comm (hint_y n)
    rw [hsum_y]
    have hmul_in : ∫ y, G₂ v y * (((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n * V ^ (-n)) y)) ∂μ =
        ((N : ℂ))⁻¹ * ∫ y, ∑ n ∈ I_N v, G₂ v y * G₁ v (S.act (U ^ n * V ^ (-n)) y) ∂μ := by
      rw [← integral_const_mul]; congr 1; funext y
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hmul_in]
    have hcast : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.re_ofReal_mul]
  have hstep0 :
      ∫ x, (gowersNorm (s + 1) N (g_x x)) ^ (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 1) * Real.sqrt (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
        avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v))) := by
    rw [hLHS_eq]
    have hv_le : ∀ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
        (∫ y, G₂ v y * (((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n * V ^ (-n)) y)) ∂μ).re ≤
        Real.sqrt (avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v)) := by
      intro v _
      let A : X → ℂ := fun y => ((N : ℂ))⁻¹ * ∑ n ∈ I_N v, G₁ v (S.act (U ^ n * V ^ (-n)) y)
      have hAm : Measurable A :=
        measurable_const.mul (Finset.measurable_sum _ fun n _ => (hG₁m v).comp (S.mp _).measurable)
      have hAb : ∀ y, ‖A y‖ ≤ 1 := fun y => by
        calc ‖A y‖ = ((N : ℝ))⁻¹ * ‖∑ n ∈ I_N v, G₁ v (S.act (U ^ n * V ^ (-n)) y)‖ := by simp [A]
          _ ≤ ((N : ℝ))⁻¹ * ∑ _n ∈ I_N v, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => hG₁b _ _)) (by positivity)
          _ ≤ ((N : ℝ))⁻¹ * (N : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              have hc : (I_N v).card ≤ (Finset.Icc (1 : ℤ) (N : ℤ)).card :=
                Finset.card_le_card (Finset.filter_subset
                  (fun n => ∀ ω : Fin (s + 1) → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ))
                  (Finset.Icc (1 : ℤ) (N : ℤ)))
              rw [Int.card_Icc] at hc
              have hc' : (I_N v).card ≤ N := by omega
              exact_mod_cast hc'
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have hint1 : Integrable (fun y => G₂ v y * A y) μ :=
        Integrable.of_bound ((hG₂m v).mul hAm).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact le_trans (mul_le_mul (hG₂b _ _) (hAb y) (norm_nonneg _) zero_le_one) (by norm_num))
      have hint2 : Integrable (fun y => ‖A y‖) μ :=
        Integrable.of_bound hAm.norm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hAb y)
      calc (∫ y, G₂ v y * A y ∂μ).re
          ≤ ‖∫ y, G₂ v y * A y ∂μ‖ := Complex.re_le_norm _
        _ ≤ ∫ y, ‖G₂ v y * A y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, ‖A y‖ ∂μ := integral_mono hint1.norm hint2 fun y => by
            rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hG₂b _ _) (norm_nonneg _)) (by simp)
        _ ≤ Real.sqrt (∫ y, ‖A y‖ ^ 2 ∂μ) :=
            integral_le_sqrt_integral_sq hAm.norm (fun y => norm_nonneg _) ⟨1, hAb⟩
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_le) (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ (s + 1))⁻¹)
    have havg : ((N : ℝ) ^ (s + 1))⁻¹ * ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
        Real.sqrt (avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v)) =
        (((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1)) *
          avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            Real.sqrt (avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v))) := by
      unfold avgSymBox
      have hpos : (2 * (N : ℝ) - 1) ≠ 0 := (two_N_sub_one_pos hN).ne'
      have hNpos : (N : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hpos, hNpos]
    rw [havg] at hsum
    have hpow2 : ((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) :=
      pow_le_pow_left₀ (div_nonneg (two_N_sub_one_pos hN).le (by positivity))
        (two_N_sub_one_div_N_le_two hN) _
    calc _ ≤ (2 : ℝ) ^ (s + 1) * avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            Real.sqrt (avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v))) :=
          le_trans hsum (mul_le_mul_of_nonneg_right hpow2 (avgSymBox_nonneg hN (fun _ => Real.sqrt_nonneg _)))
      _ ≤ (2 : ℝ) ^ (s + 1) * Real.sqrt (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v))) :=
          mul_le_mul_of_nonneg_left (avgSymBox_sqrt_le hN (fun _ => integral_nonneg fun _ => sq_nonneg _)) (by positivity)
  have hident : ∀ v h,
      ‖∫ z, starRingEnd ℂ (G₁ v z) * G₁ v (S.act (terminalEngelShift c U V h) z) ∂μ‖ =
      ‖engelBoxIntegral S c U V s f₁ v h‖ := by
    intro v h
    have hpt_eq : ∀ z, starRingEnd ℂ (G₁ v z) * G₁ v (S.act (terminalEngelShift c U V h) z) =
        starRingEnd ℂ (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
          conjPow (bitWeight ω + if ε then 1 else 0)
            (f₁ (S.act (U ^ (bitDot ω v) * (if ε then terminalEngelShift c U V h else 1)) z))) := by
      intro z
      rw [map_prod]
      simp only [G₁, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      rw [Fintype.prod_bool]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, add_zero]
      rw [conjPow_succ, mul_comm, ← S.act_mul]
      congr 1
      exact (Complex.conj_conj _).symm
    simp_rw [hpt_eq]
    rw [integral_conj, Complex.norm_conj]
    rfl
  have hv_iter : ∀ v : Fin (s + 1) → ℤ,
      avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v) ≤
      (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) *
        (avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s f₁ v h‖)) ^
          ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) := by
    intro v
    have hy : ∀ h n, iterDiff r (fun m => U ^ m * V ^ (-m)) h n = terminalEngelShift c U V h := by
      intro h n
      rw [iterDiff_eq_engelQ, engelQ_terminal_eq hG]
    have h1 := avgL2Sq_vdc_iterate S hN r hr1 (I_N v) (Finset.filter_subset _ _)
      (fun m => U ^ m * V ^ (-m)) (terminalEngelShift c U V) hy (G₁ v) (hG₁m v) (hG₁b v)
    simpa [hident] using h1
  set B := avgSymBox N (fun v : Fin (s + 1) → ℤ =>
    avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s f₁ v h‖))
  have hB0 : 0 ≤ B := avgSymBox_nonneg hN (fun _ => avgSymBox_nonneg hN (fun _ => norm_nonneg _))
  have havg_v : avgSymBox N (fun v : Fin (s + 1) → ℤ =>
      avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v)) ≤
      (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) * B ^ ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) := by
    calc avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgL2Sq S N (I_N v) (fun n => U ^ n * V ^ (-n)) (G₁ v))
        ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) *
              (avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s f₁ v h‖)) ^
                ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) :=
          avgSymBox_mono hN fun v _ => hv_iter v
      _ = (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) *
            avgSymBox N (fun v : Fin (s + 1) → ℤ =>
              (avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s f₁ v h‖)) ^
                ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) :=
          avgSymBox_mul_const _ _
      _ ≤ (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) * B ^ ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact avgSymBox_rpow_two_neg_le hN (r - 1) (fun _ => avgSymBox_nonneg hN (fun _ => norm_nonneg _))
  calc ∫ x, (gowersNorm (s + 1) N (g_x x)) ^ (2 ^ (s + 1)) ∂μ
      ≤ (2 : ℝ) ^ (s + 1) * Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) *
          B ^ ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) :=
        le_trans hstep0 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt havg_v) (by positivity))
    _ = ((2 : ℝ) ^ (s + 1) * Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))))) *
          Real.sqrt (B ^ ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) := by
        rw [Real.sqrt_mul (by positivity), mul_assoc]
    _ ≤ (2 : ℝ) ^ (s + 2) * B ^ ((2 : ℝ) ^ (-(r : ℤ))) := by
        have hBpow : Real.sqrt (B ^ ((2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) =
            B ^ ((2 : ℝ) ^ (-(r : ℤ))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB0]
          congr 1
          have hr_eq : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
          rw [hr_eq, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        rw [hBpow]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB0 _)
        have h2le : Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))) ≤ 2 := by
          have h1 : (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))) ≤ (2 : ℝ) ^ (2 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (0 : ℝ) < (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ)) := by positivity
            linarith
          calc Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))))
              ≤ Real.sqrt ((2 : ℝ) ^ (2 : ℝ)) := Real.sqrt_le_sqrt h1
            _ = 2 := by
                rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
        calc (2 : ℝ) ^ (s + 1) * Real.sqrt ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((r - 1 : ℕ) : ℤ))))
            ≤ (2 : ℝ) ^ (s + 1) * 2 := mul_le_mul_of_nonneg_left h2le (by positivity)
          _ = (2 : ℝ) ^ (s + 2) := by ring

/-! ## Self-contained Universal Weight Elimination (Lemma 11(e)) and Theorem 2(b) -/

/-- Self-contained universal weight elimination (eq. (23)), used directly for Theorem 2(b). -/
lemma universal_weight_elim {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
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
  have := S.isProb
  let A : X → ℂ := fun x => weightedErgAvg N w (orbitProd S T f x)
  let B : X × X → ℂ := fun p =>
    ergAvg N (orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)
  choose C₀ hC₀ using hf_bdd
  let C : Fin k → ℝ := fun m => max (C₀ m) 0
  have hC : ∀ m x, ‖f m x‖ ≤ C m := fun m x => le_trans (hC₀ m x) (le_max_left _ _)
  have hC0 : ∀ m, 0 ≤ C m := fun m => le_max_right _ _
  let M_prod : ℝ := ∏ m : Fin k, C m
  have hM0 : 0 ≤ M_prod := Finset.prod_nonneg fun m _ => hC0 m
  have horb_m : ∀ n, Measurable (fun x => orbitProd S T f x n) := fun n =>
    Finset.measurable_prod _ fun m _ => (hf_meas m).comp (S.mp _).measurable
  have horb_b : ∀ n x, ‖orbitProd S T f x n‖ ≤ M_prod := fun n x => by
    unfold orbitProd; rw [norm_prod]
    exact prod_le_prod_nonneg _ (fun _ _ => norm_nonneg _) (fun m _ => hC m _)
  have hAm : Measurable A := by
    refine measurable_const.mul (Finset.measurable_sum _ fun n _ => measurable_const.mul (horb_m n))
  have hAb : ∀ x, ‖A x‖ ≤ M_prod := fun x => by
    calc ‖A x‖ = ((N : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * orbitProd S T f x n‖ := by
            simp [A, weightedErgAvg]
      _ ≤ ((N : ℝ))⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), M_prod := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul]
            calc ‖w n‖ * ‖orbitProd S T f x n‖ ≤ 1 * M_prod :=
                  mul_le_mul (hw n) (horb_b n x) (norm_nonneg _) zero_le_one
              _ = M_prod := one_mul _
      _ = M_prod := by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have hc : (((N + 1 - 1 : ℤ).toNat : ℕ) : ℝ) = (N : ℝ) := by
              have : (N + 1 - 1 : ℤ).toNat = N := by omega
              exact_mod_cast this
            rw [hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  set normA2 : ℝ := ∫ x, ‖A x‖ ^ 2 ∂μ
  have hnormA2_nn : 0 ≤ normA2 := integral_nonneg fun _ => sq_nonneg _
  by_cases hzero : normA2 = 0
  · rw [hzero]; exact Real.sqrt_nonneg _
  have hnormA2_pos : 0 < normA2 := lt_of_le_of_ne hnormA2_nn (Ne.symm hzero)
  have hinner_eq : normA2 =
      (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n * ∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ).re := by
    have hpt : ∀ x, ‖A x‖ ^ 2 =
        ((((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w n * (orbitProd S T f x n * starRingEnd ℂ (A x)))).re := by
      intro x
      have h1 : A x * starRingEnd ℂ (A x) = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h2
      rw [← h2]
      congr 1
      unfold A weightedErgAvg
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by ring
    have hint_n : ∀ n, Integrable (fun x => w n * (orbitProd S T f x n * starRingEnd ℂ (A x))) μ := by
      intro n
      refine Integrable.of_bound
        (measurable_const.mul ((horb_m n).mul (Complex.continuous_conj.measurable.comp hAm))).aestronglyMeasurable
        (M_prod * M_prod) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc ‖w n‖ * (‖orbitProd S T f x n‖ * ‖A x‖)
          ≤ 1 * (M_prod * M_prod) :=
            mul_le_mul (hw n) (mul_le_mul (horb_b n x) (hAb x) (norm_nonneg _) hM0)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = M_prod * M_prod := one_mul _
    simp_rw [normA2, hpt]
    have hint_all : Integrable (fun x => ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n * (orbitProd S T f x n * starRingEnd ℂ (A x))) μ :=
      (integrable_finsetSum (Finset.Icc (1 : ℤ) (N : ℤ)) fun n _ => hint_n n).const_mul ((N : ℂ))⁻¹
    have hcomm := Complex.reCLM.integral_comp_comm hint_all
    change ∫ x, Complex.reCLM (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n * (orbitProd S T f x n * starRingEnd ℂ (A x))) ∂μ = _
    rw [hcomm]
    change (∫ x, ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n * (orbitProd S T f x n * starRingEnd ℂ (A x)) ∂μ).re = _
    rw [integral_const_mul, integral_finsetSum (Finset.Icc (1 : ℤ) (N : ℤ)) fun n _ => hint_n n]
    congr 2
    refine Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  have hCS_n : normA2 ^ 2 ≤
      ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ ^ 2 := by
    let u : ℤ → ℝ := fun n => ‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖
    have hle_avg : normA2 ≤ ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n := by
      rw [hinner_eq]
      calc (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n * ∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ).re
          ≤ ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n * ∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ := Complex.re_le_norm _
        _ = ((N : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n * ∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ := by simp
        _ ≤ ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul]
            exact le_trans (mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)) (by simp [u])
    set c := ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n
    have hsq0 : 0 ≤ ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u n - c) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hexp : ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u n - c) ^ 2 =
        (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n ^ 2) - c ^ 2 := by
      have h1 : ∀ n, (u n - c) ^ 2 = u n ^ 2 + (-2 * c) * u n + c ^ 2 := fun n => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have hc : (((N + 1 - 1 : ℤ).toNat : ℕ) : ℝ) = (N : ℝ) := by
        have : (N + 1 - 1 : ℤ).toNat = N := by omega
        exact_mod_cast this
      rw [hc]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      simp only [c]
      field_simp [hNne]
      ring
    rw [hexp] at hsq0
    have hc2 : c ^ 2 ≤ ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n ^ 2 := by linarith
    exact le_trans (pow_le_pow_left₀ hnormA2_nn hle_avg 2) hc2
  have hFub :
      ((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ ^ 2 =
      (∫ p : X × X, B p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ)).re := by
    have hterm : ∀ n : ℤ,
        ((‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : X × X,
          orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n *
            (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ) := by
      intro n
      have h1 : ((‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ ^ 2 : ℝ) : ℂ) =
          (∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ) *
          (∫ y, starRingEnd ℂ (orbitProd S T f y n) * A y ∂μ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← integral_conj]
        congr 1; congr 1; funext y; simp
      rw [h1, ← integral_prod_mul (f := fun x => orbitProd S T f x n * starRingEnd ℂ (A x))
        (g := fun y => starRingEnd ℂ (orbitProd S T f y n) * A y)]
      congr 1; funext ⟨x, y⟩
      unfold orbitProd prodMPSystem
      simp only [map_prod, Finset.prod_mul_distrib]
      ring
    have hBm_n : ∀ n, Integrable (fun p : X × X =>
        orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n *
          (starRingEnd ℂ (A p.1) * A p.2)) (μ.prod μ) := by
      intro n
      have hm1 : Measurable (fun p : X × X =>
          orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n) :=
        Finset.measurable_prod _ fun m _ =>
          ((hf_meas m).comp ((S.mp _).measurable.comp measurable_fst)).mul
            (Complex.continuous_conj.measurable.comp ((hf_meas m).comp ((S.mp _).measurable.comp measurable_snd)))
      have hm2 : Measurable (fun p : X × X => starRingEnd ℂ (A p.1) * A p.2) :=
        (Complex.continuous_conj.measurable.comp (hAm.comp measurable_fst)).mul (hAm.comp measurable_snd)
      refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (M_prod ^ 4)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have horb2 : ‖orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n‖ ≤ M_prod ^ 2 := by
        have heq : orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n =
            orbitProd S T f p.1 n * starRingEnd ℂ (orbitProd S T f p.2 n) := by
          unfold orbitProd prodMPSystem
          rw [map_prod, ← Finset.prod_mul_distrib]
        rw [heq, norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul (horb_b n p.1) (horb_b n p.2) (norm_nonneg _) hM0
      have hA2 : ‖A p.1‖ * ‖A p.2‖ ≤ M_prod ^ 2 := by
        rw [sq]; exact mul_le_mul (hAb p.1) (hAb p.2) (norm_nonneg _) hM0
      calc _ ≤ M_prod ^ 2 * M_prod ^ 2 := mul_le_mul horb2 hA2 (by positivity) (by positivity)
        _ = M_prod ^ 4 := by ring
    have hsum_c : ((((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : X × X, B p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun n _ => hBm_n n, ← integral_const_mul]
      congr 1; funext p
      unfold B ergAvg
      rw [mul_assoc, Finset.sum_mul]
    have hre := congrArg Complex.re hsum_c
    rw [Complex.ofReal_re] at hre
    exact hre
  have hCS_prod :
      (∫ p : X × X, B p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ)).re ≤
      Real.sqrt (∫ p : X × X, ‖B p‖ ^ 2 ∂(μ.prod μ)) * normA2 := by
    have hBm : Measurable B :=
      measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Finset.measurable_prod _ fun m _ =>
          ((hf_meas m).comp ((S.mp _).measurable.comp measurable_fst)).mul
            (Complex.continuous_conj.measurable.comp ((hf_meas m).comp ((S.mp _).measurable.comp measurable_snd))))
    have hBb : ∀ p, ‖B p‖ ≤ M_prod ^ 2 := fun p => by
      calc ‖B p‖ = ((N : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n‖ := by
            simp [B, ergAvg]
        _ ≤ ((N : ℝ))⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), M_prod ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            have heq : orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p n =
                orbitProd S T f p.1 n * starRingEnd ℂ (orbitProd S T f p.2 n) := by
              unfold orbitProd prodMPSystem
              rw [map_prod, ← Finset.prod_mul_distrib]
            rw [heq, norm_mul, Complex.norm_conj, sq]
            exact mul_le_mul (horb_b n p.1) (horb_b n p.2) (norm_nonneg _) hM0
        _ = M_prod ^ 2 := by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have hc : (((N + 1 - 1 : ℤ).toNat : ℕ) : ℝ) = (N : ℝ) := by
              have : (N + 1 - 1 : ℤ).toNat = N := by omega
              exact_mod_cast this
            rw [hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    set u : X × X → ℝ := fun p => ‖B p‖
    set v : X × X → ℝ := fun p => ‖A p.1‖ * ‖A p.2‖
    have hu2_int : Integrable (fun p => u p ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hBm.norm.pow_const 2).aestronglyMeasurable (M_prod ^ 4)
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖B p‖ ^ 2 ≤ (M_prod ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBb p) 2
            _ = M_prod ^ 4 := by ring)
    have hv2_int : Integrable (fun p => v p ^ 2) (μ.prod μ) :=
      Integrable.of_bound ((hAm.norm.comp measurable_fst).mul (hAm.norm.comp measurable_snd) |>.pow_const 2).aestronglyMeasurable
        (M_prod ^ 4) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖A p.1‖ * ‖A p.2‖ ≤ M_prod ^ 2 := by
            rw [sq]; exact mul_le_mul (hAb p.1) (hAb p.2) (norm_nonneg _) hM0
          calc (‖A p.1‖ * ‖A p.2‖) ^ 2 ≤ (M_prod ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = M_prod ^ 4 := by ring)
    have huv_int : Integrable (fun p => u p * v p) (μ.prod μ) :=
      Integrable.of_bound (hBm.norm.mul ((hAm.norm.comp measurable_fst).mul (hAm.norm.comp measurable_snd))).aestronglyMeasurable
        (M_prod ^ 4) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖A p.1‖ * ‖A p.2‖ ≤ M_prod ^ 2 := by
            rw [sq]; exact mul_le_mul (hAb p.1) (hAb p.2) (norm_nonneg _) hM0
          calc ‖B p‖ * (‖A p.1‖ * ‖A p.2‖) ≤ M_prod ^ 2 * M_prod ^ 2 :=
                mul_le_mul (hBb p) h1 (by positivity) (by positivity)
            _ = M_prod ^ 4 := by ring)
    have hv2_eq : ∫ p : X × X, v p ^ 2 ∂(μ.prod μ) = normA2 ^ 2 := by
      have hpt_v : (fun p : X × X => v p ^ 2) = fun p => (‖A p.1‖ ^ 2) * (‖A p.2‖ ^ 2) := by
        funext p; simp [v, mul_pow]
      rw [hpt_v, integral_prod_mul (f := fun x => ‖A x‖ ^ 2) (g := fun y => ‖A y‖ ^ 2), sq]
    have hCS_uv : ∫ p : X × X, u p * v p ∂(μ.prod μ) ≤
        Real.sqrt (∫ p : X × X, u p ^ 2 ∂(μ.prod μ)) * normA2 := by
      set t := Real.sqrt (∫ p : X × X, u p ^ 2 ∂(μ.prod μ)) / normA2
      have hdisc : ∀ s : ℝ, 0 ≤ ∫ p : X × X, (u p - s * v p) ^ 2 ∂(μ.prod μ) :=
        fun s => integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ s : ℝ, ∫ p : X × X, (u p - s * v p) ^ 2 ∂(μ.prod μ) =
          (∫ p, u p ^ 2 ∂(μ.prod μ)) - 2 * s * (∫ p, u p * v p ∂(μ.prod μ)) +
            s ^ 2 * normA2 ^ 2 := by
        intro s
        have h1 : (fun p => (u p - s * v p) ^ 2) =
            fun p => (u p ^ 2 + (-2 * s) * (u p * v p)) + s ^ 2 * v p ^ 2 := by funext p; ring
        rw [h1,
          integral_add (f := fun p => u p ^ 2 + (-2 * s) * (u p * v p)) (g := fun p => s ^ 2 * v p ^ 2)
            (hu2_int.add (huv_int.const_mul (-2 * s))) (hv2_int.const_mul (s ^ 2)),
          integral_add (f := fun p => u p ^ 2) (g := fun p => (-2 * s) * (u p * v p))
            hu2_int (huv_int.const_mul (-2 * s)),
          integral_const_mul, integral_const_mul, hv2_eq]
        ring
      by_cases hu0 : ∫ p : X × X, u p ^ 2 ∂(μ.prod μ) = 0
      · have h0 : ∀ s : ℝ, 0 ≤ -2 * s * (∫ p, u p * v p ∂(μ.prod μ)) + s ^ 2 * normA2 ^ 2 := by
          intro s
          have hds := hdisc s
          rw [hexp s, hu0] at hds
          linarith
        have huv0 : ∫ p, u p * v p ∂(μ.prod μ) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have := h0 ((∫ p, u p * v p ∂(μ.prod μ)) / normA2 ^ 2)
          have hbad : -2 * ((∫ p, u p * v p ∂(μ.prod μ)) / normA2 ^ 2) * (∫ p, u p * v p ∂(μ.prod μ)) +
              ((∫ p, u p * v p ∂(μ.prod μ)) / normA2 ^ 2) ^ 2 * normA2 ^ 2 =
              -((∫ p, u p * v p ∂(μ.prod μ)) ^ 2 / normA2 ^ 2) := by
            field_simp [hnormA2_pos.ne']; ring
          rw [hbad] at this
          have : 0 < (∫ p, u p * v p ∂(μ.prod μ)) ^ 2 / normA2 ^ 2 := by positivity
          linarith
        rw [hu0, Real.sqrt_zero, zero_mul]; exact huv0
      · have hupos : 0 < ∫ p : X × X, u p ^ 2 ∂(μ.prod μ) :=
          lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hu0)
        have hst := hdisc t
        rw [hexp t] at hst
        have ht2 : t ^ 2 * normA2 ^ 2 = ∫ p, u p ^ 2 ∂(μ.prod μ) := by
          simp only [t, div_pow, Real.sq_sqrt hupos.le]
          field_simp [hnormA2_pos.ne']
        rw [ht2] at hst
        have hmul_le : 2 * t * (∫ p, u p * v p ∂(μ.prod μ)) ≤ 2 * (∫ p, u p ^ 2 ∂(μ.prod μ)) := by linarith
        have htpos : 0 < t := div_pos (Real.sqrt_pos.mpr hupos) hnormA2_pos
        have hdiv : ∫ p, u p * v p ∂(μ.prod μ) ≤ (∫ p, u p ^ 2 ∂(μ.prod μ)) / t := by
          rw [le_div_iff₀ htpos]; linarith
        have hsimp : (∫ p, u p ^ 2 ∂(μ.prod μ)) / t =
            Real.sqrt (∫ p, u p ^ 2 ∂(μ.prod μ)) * normA2 := by
          set R := Real.sqrt (∫ p, u p ^ 2 ∂(μ.prod μ))
          have hRpos : 0 < R := Real.sqrt_pos.mpr hupos
          have hR2 : ∫ p, u p ^ 2 ∂(μ.prod μ) = R ^ 2 := (Real.sq_sqrt hupos.le).symm
          change (∫ p, u p ^ 2 ∂(μ.prod μ)) / (R / normA2) = R * normA2
          rw [hR2]
          field_simp [hRpos.ne', hnormA2_pos.ne']
        rwa [hsimp] at hdiv
    calc (∫ p : X × X, B p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ)).re
        ≤ ‖∫ p : X × X, B p * (starRingEnd ℂ (A p.1) * A p.2) ∂(μ.prod μ)‖ := Complex.re_le_norm _
      _ ≤ ∫ p : X × X, ‖B p * (starRingEnd ℂ (A p.1) * A p.2)‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
      _ = ∫ p : X × X, u p * v p ∂(μ.prod μ) := by
          congr 1; funext p; simp [u, v]
      _ ≤ Real.sqrt (∫ p : X × X, u p ^ 2 ∂(μ.prod μ)) * normA2 := hCS_uv
  have hcomb : normA2 ^ 2 ≤ Real.sqrt (∫ p : X × X, ‖B p‖ ^ 2 ∂(μ.prod μ)) * normA2 :=
    le_trans hCS_n (hFub ▸ hCS_prod)
  nlinarith

/-! ## Theorem 2(b): Uniformly weighted `L²` bound -/

theorem thm_engel_b {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∫ x, ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
      2 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))) := by
  have := S.isProb
  let T : Fin 2 → G := ![U, V]
  let f : Fin 2 → X → ℂ := ![f₁, f₂]
  have horb_eq : ∀ x, orbitProd S T f x = fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x) := by
    intro x; funext n; simp [orbitProd, T, f, Fin.prod_univ_two]
  have hfm : ∀ m, Measurable (f m) := fun m => by fin_cases m <;> assumption
  have hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C := fun m => by
    fin_cases m
    · exact ⟨1, hf₁⟩
    · exact ⟨1, hf₂⟩
  have hwe := universal_weight_elim S hN T f hfm hfb w hw
  simp_rw [horb_eq] at hwe
  let F₁ : X × X → ℂ := fun p => f₁ p.1 * starRingEnd ℂ (f₁ p.2)
  let F₂ : X × X → ℂ := fun p => f₂ p.1 * starRingEnd ℂ (f₂ p.2)
  have hF₁m : Measurable F₁ :=
    (hf₁m.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hf₁m.comp measurable_snd))
  have hF₂m : Measurable F₂ :=
    (hf₂m.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hf₂m.comp measurable_snd))
  have hF₁b : ∀ p, ‖F₁ p‖ ≤ 1 := fun p => by
    rw [norm_mul, Complex.norm_conj]
    exact le_trans (mul_le_mul (hf₁ _) (hf₁ _) (norm_nonneg _) zero_le_one) (by norm_num)
  have hF₂b : ∀ p, ‖F₂ p‖ ≤ 1 := fun p => by
    rw [norm_mul, Complex.norm_conj]
    exact le_trans (mul_le_mul (hf₂ _) (hf₂ _) (norm_nonneg _) zero_le_one) (by norm_num)
  have hprod_orb : ∀ p : X × X,
      ‖ergAvg N (orbitProd (prodMPSystem S S) T
        (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)‖ ^ 2 =
      (gowersNorm 1 N (fun n => F₁ ((prodMPSystem S S).act (U ^ n) p) *
        F₂ ((prodMPSystem S S).act (V ^ n) p))) ^ (2 ^ 1) := by
    intro p
    rw [gowersNorm_pow_eq_re (le_refl 1), gowersPow_one_eq, Complex.ofReal_re]
    have hfn : orbitProd (prodMPSystem S S) T (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p =
        fun n => F₁ ((prodMPSystem S S).act (U ^ n) p) * F₂ ((prodMPSystem S S).act (V ^ n) p) := by
      funext n; simp [orbitProd, T, f, F₁, F₂, Fin.prod_univ_two]
    rw [hfn]
  simp_rw [hprod_orb] at hwe
  have hta := thm_engel_a hG (prodMPSystem S S) U V hU hUV F₁ F₂ hF₁m hF₂m hF₁b hF₂b 0 N hN
  have hbox_eq : ∀ v₁ h,
      ‖engelBoxIntegral (prodMPSystem S S) c U V 0 F₁ v₁ h‖ =
      ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2 := by
    intro v₁ h
    unfold engelBoxIntegral
    have hsplit : ∀ p : X × X,
        (∏ ω : Fin 1 → Bool, ∏ ε : Bool,
          conjPow (bitWeight ω + if ε then 1 else 0)
            (F₁ ((prodMPSystem S S).act (U ^ bitDot ω v₁ * if ε then terminalEngelShift c U V h else 1) p))) =
        (∏ ω : Fin 1 → Bool, ∏ ε : Bool,
          conjPow (bitWeight ω + if ε then 1 else 0)
            (f₁ (S.act (U ^ bitDot ω v₁ * if ε then terminalEngelShift c U V h else 1) p.1))) *
        starRingEnd ℂ (∏ ω : Fin 1 → Bool, ∏ ε : Bool,
          conjPow (bitWeight ω + if ε then 1 else 0)
            (f₁ (S.act (U ^ bitDot ω v₁ * if ε then terminalEngelShift c U V h else 1) p.2))) := by
      intro p
      simp only [F₁, prodMPSystem, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => Finset.prod_congr rfl fun ε _ => ?_
      rw [conjPow_mul]
      congr 1
      unfold conjPow
      split_ifs <;> rfl
    simp_rw [hsplit]
    rw [integral_prod_mul
      (f := fun x => ∏ ω : Fin 1 → Bool, ∏ ε : Bool,
        conjPow (bitWeight ω + if ε then 1 else 0)
          (f₁ (S.act (U ^ bitDot ω v₁ * if ε then terminalEngelShift c U V h else 1) x)))
      (g := fun y => starRingEnd ℂ (∏ ω : Fin 1 → Bool, ∏ ε : Bool,
        conjPow (bitWeight ω + if ε then 1 else 0)
          (f₁ (S.act (U ^ bitDot ω v₁ * if ε then terminalEngelShift c U V h else 1) y)))),
      integral_conj, norm_mul, Complex.norm_conj, sq]
  simp_rw [hbox_eq] at hta
  set A := avgSymBox N (fun v₁ : Fin 1 → ℤ =>
    avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
      ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))
  have hA0 : 0 ≤ A := avgSymBox_nonneg hN (fun _ => avgSymBox_nonneg hN (fun _ => sq_nonneg _))
  calc ∫ x, ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ
      ≤ Real.sqrt ((2 : ℝ) ^ (0 + 2) * A ^ ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))) :=
        le_trans hwe (Real.sqrt_le_sqrt hta)
    _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (A ^ ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))) := by
        rw [zero_add, Real.sqrt_mul (by positivity)]
    _ = 2 * A ^ ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))) := by
        congr 1
        · norm_num
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0]
          congr 1
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num

end NilpotentGowers.Proofs
