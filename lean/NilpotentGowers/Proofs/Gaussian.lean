-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Witnesses
public import NilpotentGowers.Proofs.EdgeCover
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology NilpotentGowers.Proofs.EdgeCover
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.Gaussian

/-! ## Section 1: Word-length metric, Gowers norm helpers, and Mal'cev polynomial closure -/

private lemma list_map_inv_reverse_prod {G : Type*} [Group G] :
    ∀ l : List G, (l.map (·⁻¹)).reverse.prod = l.prod⁻¹
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
        mul_one, list_map_inv_reverse_prod tl, mul_inv_rev]

theorem exists_word_of_isSymmetricGenSet {G : Type*} [Group G]
    {S : Finset G} (hS : IsSymmetricGenSet S) (g : G) :
    ∃ l : List G, l.length = wordLength S g ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  have hne : ({n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}).Nonempty := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by
      rw [hS.2]
      trivial
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ n, ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = x)
      ?_ ?_ ?_ ?_ hg
    · intro s hs
      exact ⟨1, [s], rfl, by simpa using Finset.mem_coe.mp hs, by simp⟩
    · exact ⟨0, [], rfl, by simp, by simp⟩
    · rintro x y _ _ ⟨_, l₁, rfl, hl₁, rfl⟩ ⟨_, l₂, rfl, hl₂, rfl⟩
      refine ⟨(l₁ ++ l₂).length, l₁ ++ l₂, rfl, ?_, List.prod_append⟩
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact hl₁ s h1
      · exact hl₂ s h2
    · rintro x _ ⟨_, l, rfl, hl, rfl⟩
      refine ⟨(l.map (·⁻¹)).reverse.length, (l.map (·⁻¹)).reverse, rfl, ?_,
        list_map_inv_reverse_prod l⟩
      intro s hs
      rcases List.mem_map.mp (List.mem_reverse.mp hs) with ⟨t, ht, rfl⟩
      exact hS.1 t (hl t ht)
  exact Nat.sInf_mem hne

theorem wordLength_one {G : Type*} [Group G] (S : Finset G) :
    wordLength S (1 : G) = 0 := by
  unfold wordLength
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
  exact ⟨[], rfl, by simp, by simp⟩

theorem wordLength_mul_le {G : Type*} [Group G] {S : Finset G}
    (hS : IsSymmetricGenSet S) (g₁ g₂ : G) :
    wordLength S (g₁ * g₂) ≤ wordLength S g₁ + wordLength S g₂ := by
  obtain ⟨l₁, hl₁_len, hl₁_mem, hl₁_prod⟩ := exists_word_of_isSymmetricGenSet hS g₁
  obtain ⟨l₂, hl₂_len, hl₂_mem, hl₂_prod⟩ := exists_word_of_isSymmetricGenSet hS g₂
  rw [← hl₁_len, ← hl₂_len]
  refine Nat.sInf_le
    ⟨l₁ ++ l₂, List.length_append, ?_, by rw [List.prod_append, hl₁_prod, hl₂_prod]⟩
  intro s hs
  rcases List.mem_append.mp hs with h1 | h2
  · exact hl₁_mem s h1
  · exact hl₂_mem s h2

theorem wordLength_inv {G : Type*} [Group G] {S : Finset G}
    (hS : IsSymmetricGenSet S) (g : G) :
    wordLength S g⁻¹ = wordLength S g := by
  have hle : ∀ x : G, wordLength S x⁻¹ ≤ wordLength S x := by
    intro x
    obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := exists_word_of_isSymmetricGenSet hS x
    rw [← hl_len]
    refine Nat.sInf_le ⟨(l.map (·⁻¹)).reverse, by simp, ?_, ?_⟩
    · intro s hs
      rcases List.mem_map.mp (List.mem_reverse.mp hs) with ⟨t, ht, rfl⟩
      exact hS.1 t (hl_mem t ht)
    · rw [list_map_inv_reverse_prod, hl_prod]
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

theorem conjPow_mul (k : ℕ) (z₁ z₂ : ℂ) :
    conjPow k (z₁ * z₂) = conjPow k z₁ * conjPow k z₂ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_mul _ z₁ z₂

theorem conjPow_prod {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    conjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow k (f i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_prod _ f s

theorem norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact Complex.norm_conj z

theorem conjPow_eq_bool (k : ℕ) (z : ℂ) :
    conjPow k z = conjPow (if Even k then 0 else 1) z := by
  unfold conjPow
  split_ifs with h1 h2 h2 <;> simp_all

theorem gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  exact Real.rpow_nonneg (le_max_left 0 _) _

theorem measurable_gowersNorm {Y : Type*} [MeasurableSpace Y]
    (q N : ℕ) (g : Y → ℤ → ℂ) (hg : ∀ n : ℤ, Measurable (fun y => g y n)) :
    Measurable (fun y => gowersNorm q N (g y)) := by
  unfold gowersNorm gowersPow gowersInner
  have hinner : Measurable (fun y : Y =>
      ((N : ℂ) ^ (q + 1))⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
            ∏ ω : Fin q → Bool,
              conjPow (bitWeight ω) (onInterval N (g y) (n + bitDot ω v))) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
    refine Finset.measurable_sum _ fun v _ => ?_
    refine Finset.measurable_prod _ fun ω _ => ?_
    unfold conjPow onInterval
    split_ifs
    · exact hg _
    · exact measurable_const
    · exact Complex.continuous_conj.measurable.comp (hg _)
    · exact measurable_const
  exact ((measurable_const.max (Complex.continuous_re.measurable.comp hinner)).pow_const _)

theorem measurable_weightedErgAvg {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (w : ℤ → ℂ) (g : Y → ℤ → ℂ) (hg : ∀ n : ℤ, Measurable (fun y => g y n)) :
    Measurable (fun y => weightedErgAvg N w (g y)) := by
  unfold weightedErgAvg
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ => measurable_const.mul (hg n))

theorem gowersNorm_const_real_mul (q N : ℕ) {r : ℝ} (hr : 0 ≤ r) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => (r : ℂ) * a n) = r * gowersNorm q N a := by
  have hpow : gowersPow q N (fun n => (r : ℂ) * a n) =
      ((r ^ (2 ^ q) : ℝ) : ℂ) * gowersPow q N a := by
    unfold gowersPow gowersInner
    rw [← mul_assoc, mul_comm (((r ^ (2 ^ q) : ℝ) : ℂ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ ω : Fin q → Bool,
        conjPow (bitWeight ω) (onInterval N (fun m => (r : ℂ) * a m) (n + bitDot ω v)) =
          if 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ) then
            (r : ℂ) * conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))
          else 0 := by
      intro ω
      unfold onInterval conjPow
      split_ifs <;> simp
    by_cases hall : ∀ ω : Fin q → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ)
    · have h1 : (∏ ω : Fin q → Bool,
          conjPow (bitWeight ω) (onInterval N (fun m => (r : ℂ) * a m) (n + bitDot ω v))) =
          ∏ ω : Fin q → Bool,
            ((r : ℂ) * conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) := by
        refine Finset.prod_congr rfl fun ω _ => ?_
        rw [hterm ω]
        simp [hall ω]
      rw [h1, Finset.prod_mul_distrib]
      have hcard : Fintype.card (Fin q → Bool) = 2 ^ q := by simp
      simp [hcard]
    · simp only [not_forall] at hall
      rcases hall with ⟨ω₀, hω₀⟩
      have hzero1 : (∏ ω : Fin q → Bool,
          conjPow (bitWeight ω) (onInterval N (fun m => (r : ℂ) * a m) (n + bitDot ω v))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
        rw [hterm ω₀]
        simp [hω₀]
      have hzero2 : (∏ ω : Fin q → Bool,
          conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
        unfold onInterval conjPow
        simp [hω₀]
      rw [hzero1, hzero2, mul_zero]
  unfold gowersNorm
  rw [hpow]
  have hre : (((r ^ (2 ^ q) : ℝ) : ℂ) * gowersPow q N a).re =
      r ^ (2 ^ q) * (gowersPow q N a).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hmax : max 0 (r ^ (2 ^ q) * (gowersPow q N a).re) =
      r ^ (2 ^ q) * max 0 (gowersPow q N a).re := by
    simpa using (mul_max_of_nonneg 0 (gowersPow q N a).re (pow_nonneg hr (2 ^ q))).symm
  rw [hmax, Real.mul_rpow (pow_nonneg hr _) (le_max_left 0 _)]
  congr 1
  have h2q : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast r (2 ^ q), ← Real.rpow_mul hr, one_div, mul_inv_cancel₀ h2q, Real.rpow_one]

/-- Direct evaluation `gowersNorm 1 N a = ‖ergAvg N a‖` for `N ≥ 1`. -/
theorem gowersNorm_one_eq_norm_ergAvg {N : ℕ} (hN : 1 ≤ N) (a : ℤ → ℂ) :
    gowersNorm 1 N a = ‖ergAvg N a‖ := by
  have _ := hN
  have hpow : gowersPow 1 N a = ((‖ergAvg N a‖ ^ 2 : ℝ) : ℂ) := by
    unfold gowersPow gowersInner
    have hprod : ∀ (n : ℤ) (v : Fin 1 → ℤ),
        (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
          onInterval N a n * starRingEnd ℂ (onInterval N a (n + v 0)) := by
      intro n v
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext ω
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h : ω 0
        · right; ext i; fin_cases i; exact h
        · left; ext i; fin_cases i; simpa using h
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
        intro h; have := congrFun h 0; simp at this
      rw [huniv, Finset.prod_pair hne]
      have hw0 : bitWeight (fun _ : Fin 1 => false) = 0 := by unfold bitWeight; simp
      have hw1 : bitWeight (fun _ : Fin 1 => true) = 1 := by unfold bitWeight; simp
      have hd0 : bitDot (fun _ : Fin 1 => false) v = 0 := by unfold bitDot; simp
      have hd1 : bitDot (fun _ : Fin 1 => true) v = v 0 := by unfold bitDot; simp
      rw [hw0, hw1, hd0, hd1, add_zero]
      simp [conjPow]
    simp_rw [hprod]
    have hinner : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
          onInterval N a n * starRingEnd ℂ (onInterval N a (n + v 0))) =
          a n * starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m) := by
      intro n hn
      rw [← Finset.mul_sum]
      have hn' : 1 ≤ n ∧ n ≤ (N : ℤ) := Finset.mem_Icc.mp hn
      have hon : onInterval N a n = a n := by unfold onInterval; simp [hn']
      rw [hon, map_sum]
      congr 1
      let Sv := (Fintype.piFinset (fun _ : Fin 1 => symBox N)).filter
        (fun v => 1 ≤ n + v 0 ∧ n + v 0 ≤ (N : ℤ))
      have hfilt : (∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
          starRingEnd ℂ (onInterval N a (n + v 0))) =
          ∑ v ∈ Sv, starRingEnd ℂ (a (n + v 0)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold onInterval
        split_ifs <;> simp
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun m _ => fun _ : Fin 1 => m - n) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' : 1 ≤ m ∧ m ≤ (N : ℤ) := Finset.mem_Icc.mp hm
        simp only [Sv, Finset.mem_filter, Fintype.mem_piFinset, symBox, Finset.mem_Ioo]
        refine ⟨fun _ => by omega, by omega, by omega⟩
      · intro m₁ _ m₂ _ hEq
        have := congrFun hEq 0
        omega
      · intro v hv
        simp only [Sv, Finset.mem_filter] at hv
        refine ⟨n + v 0, Finset.mem_Icc.mpr hv.2, ?_⟩
        ext i; fin_cases i; simp
      · intro m _
        congr 2
        ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    unfold ergAvg
    have hmul : (((N : ℂ) ^ (1 + 1))⁻¹ *
        ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
          starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m))) =
        (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
          starRingEnd ℂ (((N : ℂ))⁻¹ * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m) := by
      simp only [map_mul, map_inv₀, Complex.conj_natCast]
      ring
    rw [hmul, Complex.mul_conj', ← Complex.ofReal_pow]
  unfold gowersNorm
  rw [hpow]
  simp only [Complex.ofReal_re]
  rw [max_eq_right (sq_nonneg _)]
  have h1 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- Polynomial Mal'cev coordinate predicate for a map `P : (Fin d → ℤ) → G`. -/
def HasMalcevPoly {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    (MC : MalcevCoords c G Sgen) (P : (Fin d → ℤ) → G) : Prop :=
  ∀ i : Fin MC.D, ∃ Q : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℤ,
    MvPolynomial.eval (fun j => (x j : ℚ)) Q = (MC.coord (QuotientGroup.mk (P x)) i : ℚ)

theorem hasMalcevPoly_const {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    (MC : MalcevCoords c G Sgen) (g₀ : G) :
    HasMalcevPoly MC (fun _ : Fin d → ℤ => g₀) := fun i =>
  ⟨MvPolynomial.C (MC.coord (QuotientGroup.mk g₀) i : ℚ), fun _ => by simp⟩

theorem HasMalcevPoly.mul {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    {MC : MalcevCoords c G Sgen} {P₁ P₂ : (Fin d → ℤ) → G}
    (h₁ : HasMalcevPoly MC P₁) (h₂ : HasMalcevPoly MC P₂) :
    HasMalcevPoly MC (fun x => P₁ x * P₂ x) := by
  have : MC.torSub.Normal := MC.tor_normal
  choose Q₁ hQ₁ using h₁
  choose Q₂ hQ₂ using h₂
  intro i
  refine ⟨MvPolynomial.aeval (Sum.elim Q₁ Q₂) (MC.mulPoly i), fun x => ?_⟩
  change MvPolynomial.aeval (fun j => (x j : ℚ)) (MvPolynomial.aeval (Sum.elim Q₁ Q₂) (MC.mulPoly i)) = _
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun s : Fin MC.D ⊕ Fin MC.D =>
    MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q₁ Q₂ s)) (MC.mulPoly i) = _
  have harg : (fun s : Fin MC.D ⊕ Fin MC.D =>
      MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q₁ Q₂ s)) =
      Sum.elim (fun j => (MC.coord (QuotientGroup.mk (P₁ x)) j : ℚ))
        (fun j => (MC.coord (QuotientGroup.mk (P₂ x)) j : ℚ)) := by
    ext s; cases s <;> simp [hQ₁, hQ₂]
  rw [harg, MC.mul_eq, ← QuotientGroup.mk_mul]

theorem HasMalcevPoly.inv {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    {MC : MalcevCoords c G Sgen} {P : (Fin d → ℤ) → G}
    (hP : HasMalcevPoly MC P) :
    HasMalcevPoly MC (fun x => (P x)⁻¹) := by
  have : MC.torSub.Normal := MC.tor_normal
  choose Q hQ using hP
  intro i
  refine ⟨MvPolynomial.aeval Q (MC.invPoly i), fun x => ?_⟩
  change MvPolynomial.aeval (fun k => (x k : ℚ)) (MvPolynomial.aeval Q (MC.invPoly i)) = _
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun j : Fin MC.D => MvPolynomial.eval (fun k => (x k : ℚ)) (Q j)) (MC.invPoly i) = _
  have harg : (fun j : Fin MC.D => MvPolynomial.eval (fun k => (x k : ℚ)) (Q j)) =
      fun j => (MC.coord (QuotientGroup.mk (P x)) j : ℚ) := by
    ext j; exact hQ j x
  rw [harg, MC.inv_eq, ← QuotientGroup.mk_inv]

theorem HasMalcevPoly.zpow {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    {MC : MalcevCoords c G Sgen} {P : (Fin d → ℤ) → G}
    (hP : HasMalcevPoly MC P) (E : MvPolynomial (Fin d) ℚ) (e : (Fin d → ℤ) → ℤ)
    (he : ∀ x : Fin d → ℤ, MvPolynomial.eval (fun j => (x j : ℚ)) E = (e x : ℚ)) :
    HasMalcevPoly MC (fun x => (P x) ^ (e x)) := by
  have : MC.torSub.Normal := MC.tor_normal
  choose Q hQ using hP
  intro i
  refine ⟨MvPolynomial.aeval (Sum.elim Q (fun _ : Unit => E)) (MC.powPoly i), fun x => ?_⟩
  change MvPolynomial.aeval (fun j => (x j : ℚ))
    (MvPolynomial.aeval (Sum.elim Q (fun _ : Unit => E)) (MC.powPoly i)) = _
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun s : Fin MC.D ⊕ Unit =>
    MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q (fun _ => E) s)) (MC.powPoly i) = _
  have harg : (fun s : Fin MC.D ⊕ Unit =>
      MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q (fun _ => E) s)) =
      Sum.elim (fun j => (MC.coord (QuotientGroup.mk (P x)) j : ℚ))
        (fun _ => (e x : ℚ)) := by
    ext s; cases s <;> simp [hQ, he]
  rw [harg, MC.pow_eq, ← QuotientGroup.mk_zpow]

theorem HasMalcevPoly.commutator {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    {MC : MalcevCoords c G Sgen} {P₁ P₂ : (Fin d → ℤ) → G}
    (h₁ : HasMalcevPoly MC P₁) (h₂ : HasMalcevPoly MC P₂) :
    HasMalcevPoly MC (fun x => ⁅P₁ x, P₂ x⁆) := by
  simpa [commutatorElement_def] using ((h₁.mul h₂).mul h₁.inv).mul h₂.inv

theorem hasMalcevPoly_orderedBitProd {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    {MC : MalcevCoords c G Sgen} :
    ∀ {n : ℕ} (F : Fin n → (Fin d → ℤ) → G) (τ : Fin n → Bool),
      (∀ t : Fin n, HasMalcevPoly MC (F t)) →
      HasMalcevPoly MC (fun x => orderedBitProd (fun t => F t x) τ)
  | 0, _, _, _ => hasMalcevPoly_const MC 1
  | n + 1, F, τ, hF => by
      have h1 := hasMalcevPoly_orderedBitProd
        (fun i : Fin n => F i.castSucc) (fun i : Fin n => τ i.castSucc)
        (fun i => hF i.castSucc)
      have h2 : HasMalcevPoly MC
          (fun x => if τ ⟨n, Nat.lt_succ_self n⟩ then F ⟨n, Nat.lt_succ_self n⟩ x else 1) := by
        by_cases hτ : τ ⟨n, Nat.lt_succ_self n⟩
        · simpa [hτ] using hF ⟨n, Nat.lt_succ_self n⟩
        · simpa [hτ] using hasMalcevPoly_const MC 1
      exact h1.mul h2

theorem hasMalcevPoly_engelX {c d : ℕ} {G : Type*} [Group G] {Sgen : Finset G}
    (MC : MalcevCoords c G Sgen) (U V : G) :
    ∀ (j : ℕ) (idx : Fin (j + 1) → Fin d),
      HasMalcevPoly MC (fun x : Fin d → ℤ => engelX U V j (fun i => x (idx i)))
  | 0, idx => by
      simpa [engelX] using
        (hasMalcevPoly_const MC V).zpow (-MvPolynomial.X (idx 0)) (fun x => -(x (idx 0)))
          (fun x => by simp)
  | j + 1, idx => by
      have hU : HasMalcevPoly MC
          (fun x : Fin d → ℤ => U ^ (x (idx ⟨j + 1, Nat.lt_succ_self _⟩))) :=
        (hasMalcevPoly_const MC U).zpow (MvPolynomial.X (idx ⟨j + 1, Nat.lt_succ_self _⟩))
          (fun x => x (idx ⟨j + 1, Nat.lt_succ_self _⟩)) (fun x => by simp)
      have hrec := hasMalcevPoly_engelX MC U V j (fun i => idx i.castSucc)
      simpa [engelX] using hU.commutator hrec

/-! ## Section 2: Lacunary summability, maximal ergodic transfer, and Gaussian tensor density -/

/-- Beppo Levi summability along `N_j = ⌊ρ^j⌋₊` (`1 < ρ < 2`) from `(log N)^{-β} + N^{-γ}` decay
with `β > 1` and `γ > 0`. -/
theorem ae_tendsto_zero_lacunary_of_log_decay {Y : Type*} [MeasurableSpace Y]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    (Φ : ℕ → Y → ℝ)
    (hΦ_meas : ∀ N, 1 ≤ N → Measurable (Φ N))
    (hΦ_nonneg : ∀ N, 1 ≤ N → ∀ y, 0 ≤ Φ N y)
    (hΦ_int : ∀ N, 1 ≤ N → Integrable (Φ N) μY)
    {N₀ : ℕ} (hN₀ : 3 ≤ N₀) {C β γ : ℝ} (hC : 0 ≤ C) (hβ : 1 < β) (hγ : 0 < γ)
    (hbound : ∀ N, N₀ ≤ N →
      ∫ y, Φ N y ∂μY ≤ C * ((Real.log (N : ℝ)) ^ (-β) + (N : ℝ) ^ (-γ)))
    (ρ : ℚ) (hρ1 : 1 < ρ) (hρ2 : ρ < 2) :
    ∀ᵐ y ∂μY, Tendsto (fun j : ℕ => Φ ⌊(ρ : ℝ) ^ j⌋₊ y) atTop (𝓝 0) := by
  have _ := hN₀
  have _ := hρ2
  let r : ℝ := (ρ : ℝ)
  have hr1 : 1 < r := by
    show (1 : ℝ) < (ρ : ℝ)
    exact_mod_cast hρ1
  have hrpos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have htend_pow : Tendsto (fun j : ℕ => r ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr1
  have hev1 : ∀ᶠ j : ℕ in atTop, ((N₀ + 4 : ℕ) : ℝ) ≤ r ^ j :=
    htend_pow.eventually_ge_atTop _
  have hev2 : ∀ᶠ j : ℕ in atTop, (2 * Real.log 2 / Real.log r) ≤ (j : ℝ) ∧ (1 : ℝ) ≤ (j : ℝ) := by
    filter_upwards [ tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.log 2 / Real.log r),
      Filter.eventually_ge_atTop 1 ] with j hj1 hj2
    exact ⟨hj1, by exact_mod_cast hj2⟩
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  let Nj : ℕ → ℕ := fun j => ⌊r ^ j⌋₊
  have hNj_pos : ∀ j : ℕ, 1 ≤ Nj j := by
    intro j
    dsimp [Nj]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (one_le_pow₀ hr1.le)).ne'
  let B : ℕ → ℝ := fun k =>
    C * (((Real.log r / 2) ^ (-β)) * (((k + J₀ : ℕ) : ℝ) ^ (-β)) +
      ((2 : ℝ) ^ γ) * ((r ^ (-γ)) ^ (k + J₀)))
  have hB_le : ∀ k : ℕ, ∫ y, Φ (Nj (k + J₀)) y ∂μY ≤ B k := by
    intro k
    set j := k + J₀
    obtain ⟨hrj, hjlog, hj1⟩ := hJ₀ j (Nat.le_add_left J₀ k)
    have hNj_ge : N₀ ≤ Nj j := by
      have : (N₀ : ℝ) ≤ r ^ j := by
        calc (N₀ : ℝ) ≤ ((N₀ + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N₀ 4
          _ ≤ r ^ j := hrj
      exact Nat.le_floor this
    have hNj_half : r ^ j / 2 ≤ (Nj j : ℝ) := by
      have hlt : r ^ j - 1 < (Nj j : ℝ) := Nat.sub_one_lt_floor (r ^ j)
      have h4 : (4 : ℝ) ≤ r ^ j := by
        have : (4 : ℝ) ≤ ((N₀ + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 N₀
        linarith
      linarith
    have hlog_ge : (Real.log r / 2) * (j : ℝ) ≤ Real.log (Nj j : ℝ) := by
      have hpos1 : 0 < r ^ j / 2 := by positivity
      have h1 : Real.log (r ^ j / 2) ≤ Real.log (Nj j : ℝ) :=
        Real.log_le_log hpos1 hNj_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
      have h2 : Real.log 2 ≤ (Real.log r / 2) * (j : ℝ) := by
        have := (div_le_iff₀ hlogr).mp hjlog
        linarith
      linarith
    have hterm1 : (Real.log (Nj j : ℝ)) ^ (-β) ≤
        ((Real.log r / 2) ^ (-β)) * ((j : ℝ) ^ (-β)) := by
      have hpos_lhs : 0 < (Real.log r / 2) * (j : ℝ) := by positivity
      calc (Real.log (Nj j : ℝ)) ^ (-β)
          ≤ ((Real.log r / 2) * (j : ℝ)) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos hpos_lhs hlog_ge (by linarith)
        _ = ((Real.log r / 2) ^ (-β)) * ((j : ℝ) ^ (-β)) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hterm2 : (Nj j : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ γ) * ((r ^ (-γ)) ^ j) := by
      have hpos_lhs : 0 < r ^ j / 2 := by positivity
      calc (Nj j : ℝ) ^ (-γ)
          ≤ (r ^ j / 2) ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos hpos_lhs hNj_half (by linarith)
        _ = ((r ^ j) * (2 : ℝ)⁻¹) ^ (-γ) := by ring_nf
        _ = ((r ^ j) ^ (-γ)) * (((2 : ℝ)⁻¹) ^ (-γ)) :=
            Real.mul_rpow (by positivity) (by norm_num)
        _ = ((2 : ℝ) ^ γ) * ((r ^ (-γ)) ^ j) := by
            have h2inv : ((2 : ℝ)⁻¹) ^ (-γ) = (2 : ℝ) ^ γ := by
              rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
            have hrpow : (r ^ j) ^ (-γ) = (r ^ (-γ)) ^ j := by
              rw [← Real.rpow_natCast r j, ← Real.rpow_mul hrpos.le,
                mul_comm (j : ℝ) (-γ), Real.rpow_mul hrpos.le, Real.rpow_natCast]
            rw [h2inv, hrpow, mul_comm]
    calc ∫ y, Φ (Nj j) y ∂μY
        ≤ C * ((Real.log (Nj j : ℝ)) ^ (-β) + (Nj j : ℝ) ^ (-γ)) := hbound (Nj j) hNj_ge
      _ ≤ C * (((Real.log r / 2) ^ (-β)) * ((j : ℝ) ^ (-β)) +
            ((2 : ℝ) ^ γ) * ((r ^ (-γ)) ^ j)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC
      _ = B k := rfl
  have hB_summable : Summable B := by
    have hs1 : Summable (fun j : ℕ => (j : ℝ) ^ (-β)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hs1_shift : Summable (fun k : ℕ => ((k + J₀ : ℕ) : ℝ) ^ (-β)) :=
      (summable_nat_add_iff J₀).mpr hs1
    have hr_lt : r ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr1 (by linarith)
    have hs2 : Summable (fun j : ℕ => (r ^ (-γ)) ^ j) :=
      summable_geometric_of_lt_one (by positivity) hr_lt
    have hs2_shift : Summable (fun k : ℕ => (r ^ (-γ)) ^ (k + J₀)) :=
      (summable_nat_add_iff J₀).mpr hs2
    exact ((hs1_shift.mul_left _).add (hs2_shift.mul_left _)).mul_left C
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := fun k =>
    (integral_nonneg (hΦ_nonneg (Nj (k + J₀)) (hNj_pos _))).trans (hB_le k)
  have htsum_lt_top :
      (∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (Φ (Nj (k + J₀)) y) ∂μY) < ⊤ := by
    have heq : ∀ k : ℕ,
        ∫⁻ y, ENNReal.ofReal (Φ (Nj (k + J₀)) y) ∂μY =
          ENNReal.ofReal (∫ y, Φ (Nj (k + J₀)) y ∂μY) := fun k =>
      (ofReal_integral_eq_lintegral_ofReal (hΦ_int _ (hNj_pos _))
        (ae_of_all _ (hΦ_nonneg _ (hNj_pos _)))).symm
    simp_rw [heq]
    calc (∑' k : ℕ, ENNReal.ofReal (∫ y, Φ (Nj (k + J₀)) y ∂μY))
        ≤ ∑' k : ℕ, ENNReal.ofReal (B k) :=
          tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hB_le k)
      _ = ENNReal.ofReal (∑' k : ℕ, B k) :=
          (ENNReal.ofReal_tsum_of_nonneg hB_nonneg hB_summable).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have htsum_meas : Measurable (fun y : Y => ∑' k : ℕ, ENNReal.ofReal (Φ (Nj (k + J₀)) y)) := by
    have := fun k : ℕ => (hΦ_meas _ (hNj_pos (k + J₀))).ennreal_ofReal
    measurability
  have hlint : ∫⁻ y, (∑' k : ℕ, ENNReal.ofReal (Φ (Nj (k + J₀)) y)) ∂μY < ⊤ := by
    rw [lintegral_tsum (fun k => (hΦ_meas _ (hNj_pos _)).ennreal_ofReal.aemeasurable)]
    exact htsum_lt_top
  filter_upwards [ae_lt_top htsum_meas hlint.ne] with y hy
  have hnn : ∀ k : ℕ, 0 ≤ Φ (Nj (k + J₀)) y := fun k => hΦ_nonneg _ (hNj_pos _) y
  have hsum_y : Summable (fun k : ℕ => Φ (Nj (k + J₀)) y) := by
    refine summable_of_sum_range_le hnn (c := (∑' k : ℕ, ENNReal.ofReal (Φ (Nj (k + J₀)) y)).toReal)
      fun M => ?_
    have hle_enn : ENNReal.ofReal (∑ k ∈ Finset.range M, Φ (Nj (k + J₀)) y) ≤
        ∑' k : ℕ, ENNReal.ofReal (Φ (Nj (k + J₀)) y) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn k)]
      exact sum_le_tsum (Finset.range M)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, Φ (Nj (k + J₀)) y :=
      Finset.sum_nonneg fun k _ => hnn k
    exact (ENNReal.toReal_ofReal hsum_nn) ▸ ENNReal.toReal_mono hy.ne hle_enn
  have htend_shift : Tendsto (fun k : ℕ => Φ (Nj (k + J₀)) y) atTop (𝓝 0) :=
    hsum_y.tendsto_atTop_zero
  exact (tendsto_add_atTop_iff_nat J₀).mp htend_shift

/-- Maximal ergodic L¹ orbit-difference transfer along a measure-preserving shift `T`. -/
theorem ae_orbit_l1_error_small {Y : Type*} [MeasurableSpace Y]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {T : Y → Y} (hT : MeasurePreserving T μY μY)
    (f : Y → ℂ) (hf_meas : Measurable f) (hf_int : Integrable f μY)
    (p : ℕ → Y → ℂ) (hp_meas : ∀ j, Measurable (p j)) (hp_int : ∀ j, Integrable (p j) μY)
    (herr : ∀ j : ℕ, ∫ z, ‖f z - p j z‖ ∂μY ≤ ((4 : ℝ) ^ j)⁻¹) :
    ∀ᵐ z ∂μY, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ))⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f (T^[n.toNat] z) - p j (T^[n.toNat] z)‖) ≤ ε := by
  let g : ℕ → Y → ℂ := fun j z => f (T z) - p j (T z)
  have hg_int : ∀ j : ℕ, Integrable (g j) μY := by
    intro j
    have hm : AEStronglyMeasurable (fun z => f z - p j z) (μY.map T) := by
      rw [hT.map_eq]
      exact (hf_meas.sub (hp_meas j)).aestronglyMeasurable
    have hi : Integrable (fun z => f z - p j z) (μY.map T) := by
      rw [hT.map_eq]
      exact hf_int.sub (hp_int j)
    exact (integrable_map_measure hm hT.measurable.aemeasurable).mp hi
  have hg_norm : ∀ j : ℕ, ∫ z, ‖g j z‖ ∂μY ≤ ((4 : ℝ) ^ j)⁻¹ := by
    intro j
    have hm : AEStronglyMeasurable (fun z => ‖f z - p j z‖) (μY.map T) := by
      rw [hT.map_eq]
      exact ((hf_meas.sub (hp_meas j)).norm).aestronglyMeasurable
    have heq : ∫ z, ‖g j z‖ ∂μY = ∫ w, ‖f w - p j w‖ ∂μY := by
      calc ∫ z, ‖g j z‖ ∂μY
          = ∫ w, ‖f w - p j w‖ ∂(μY.map T) :=
            (integral_map hT.measurable.aemeasurable hm).symm
        _ = ∫ w, ‖f w - p j w‖ ∂μY := by rw [hT.map_eq]
    rw [heq]
    exact herr j
  let S : ℕ → Set Y := fun j =>
    { z : Y | (((2 : ℝ) ^ j)⁻¹ : ℝ) < birkhoffAverageSup T (fun w => ‖g j w‖) z }
  have hS_le : ∀ j : ℕ, μY (S j) ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) := by
    intro j
    have hmax := mul_measureReal_lt_birkhoffAverageSup_le_norm μY hT (hg_int j) (((2 : ℝ) ^ j)⁻¹)
    have hle : (((2 : ℝ) ^ j)⁻¹) * μY.real (S j) ≤ ((4 : ℝ) ^ j)⁻¹ :=
      hmax.trans (hg_norm j)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hreal : μY.real (S j) ≤ ((2 : ℝ) ^ j)⁻¹ := by
      have h1 : (2 : ℝ) ^ j * ((((2 : ℝ) ^ j)⁻¹) * μY.real (S j)) ≤
          (2 : ℝ) ^ j * ((4 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_left hle hpos.le
      have h2 : (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * μY.real (S j)) = μY.real (S j) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      have h3 : (2 : ℝ) ^ j * ((4 : ℝ) ^ j)⁻¹ = ((2 : ℝ) ^ j)⁻¹ := by
        have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [h4, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      linarith
    rw [← MeasureTheory.ofReal_measureReal (μ := μY) (s := S j)]
    exact ENNReal.ofReal_le_ofReal hreal
  have htsum_ne_top : (∑' j : ℕ, μY (S j)) ≠ ⊤ := by
    have hgeom : Summable (fun j : ℕ => (((2 : ℝ) ^ j)⁻¹ : ℝ)) := by
      simpa [inv_pow] using summable_geometric_two
    have hnn : ∀ j : ℕ, (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ := fun _ => by positivity
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hgeom]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with z hz ε hε
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hz
  have htend : Tendsto (fun j : ℕ => (((2 : ℝ) ^ j)⁻¹ : ℝ)) atTop (𝓝 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let j := max J J₁
  refine ⟨j, fun N hN => ?_⟩
  have _ := hN
  have hnotS : z ∉ S j := hJ j (le_max_left J J₁)
  have hlt_ε : ((2 : ℝ) ^ j)⁻¹ < ε := hJ₁ j (le_max_right J J₁)
  simp only [S, Set.mem_ofPred_eq, not_lt] at hnotS
  have havg_eq :
      ((N : ℝ))⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f (T^[n.toNat] z) - p j (T^[n.toNat] z)‖) =
        birkhoffAverage ℝ T (fun w => ‖g j w‖) N z := by
    unfold birkhoffAverage birkhoffSum
    rw [smul_eq_mul]
    congr 1
    symm
    refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ hEq
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨(n - 1).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro k _
      have hto : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := rfl
      rw [hto, Function.iterate_succ_apply']
  rw [havg_eq]
  let avgVal : ℝ := birkhoffAverage ℝ T (fun w => ‖g j w‖) N z
  have hle_sup : (avgVal : EReal) ≤ birkhoffAverageSup T (fun w => ‖g j w‖) z :=
    le_iSup (fun n : ℕ => ((birkhoffAverage ℝ T (fun w => ‖g j w‖) n z : ℝ) : EReal)) N
  have hle_real : avgVal ≤ ((2 : ℝ) ^ j)⁻¹ :=
    EReal.coe_le_coe_iff.mp (hle_sup.trans hnotS)
  exact hle_real.trans hlt_ε.le

/-- `L¹`-closure of uncentered elementary tensor exponentials `a(x₀) * exp(i ∑_{u ∈ F} t_u y(u))`. -/
def InExpSpan {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    (μ₀ : Measure X₀) (μ_φ : Measure (G → ℝ)) (f : X₀ × (G → ℝ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → X₀ → ℂ)
      (F : Fin m → Finset G) (t : ∀ i : Fin m, F i → ℝ),
      (∀ i, Measurable (a i)) ∧
      (∀ i x₀, ‖a i x₀‖ ≤ 1) ∧
      ∫ z, ‖f z - ∑ i : Fin m, c i *
        (a i z.1 * Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))‖
        ∂(μ₀.prod μ_φ) < ε

private lemma inExpSpan_zero {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    (μ₀ : Measure X₀) (μ_φ : Measure (G → ℝ)) :
    InExpSpan μ₀ μ_φ (fun _ => 0) := by
  intro ε hε
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  simpa using hε

private lemma inExpSpan_const_one {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    (μ₀ : Measure X₀) (μ_φ : Measure (G → ℝ)) :
    InExpSpan μ₀ μ_φ (fun _ => 1) := by
  intro ε hε
  refine ⟨1, fun _ => 1, fun _ _ => 1, fun _ => ∅,
    fun _ u => False.elim (Finset.notMem_empty u.1 u.2),
    fun _ => measurable_const, fun _ _ => by simp, ?_⟩
  simpa using hε

private lemma inExpSpan_smul {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {f : X₀ × (G → ℝ) → ℂ} (hf : InExpSpan μ₀ μ_φ f) (α : ℂ) :
    InExpSpan μ₀ μ_φ (fun z => α * f z) := by
  intro ε hε
  by_cases hα : α = 0
  · subst hα
    simpa using inExpSpan_zero μ₀ μ_φ ε hε
  · have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    obtain ⟨m, c, a, F, t, ha_m, ha_b, hlt⟩ := hf (ε / ‖α‖) (div_pos hε hαpos)
    refine ⟨m, fun i => α * c i, a, F, t, ha_m, ha_b, ?_⟩
    have hpull : ∀ z : X₀ × (G → ℝ),
        ‖α * f z - ∑ i : Fin m, (α * c i) *
          (a i z.1 * Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))‖ =
        ‖α‖ * ‖f z - ∑ i : Fin m, c i *
          (a i z.1 * Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))‖ := by
      intro z
      rw [← norm_mul, mul_sub, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpull]
    rw [integral_const_mul]
    exact (mul_lt_mul_of_pos_left hlt hαpos).trans_eq (mul_div_cancel₀ ε hαpos.ne')

private lemma inExpSpan_add {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {f₁ f₂ : X₀ × (G → ℝ) → ℂ}
    (hf₁i : Integrable f₁ (μ₀.prod μ_φ)) (hf₂i : Integrable f₂ (μ₀.prod μ_φ))
    (h₁ : InExpSpan μ₀ μ_φ f₁) (h₂ : InExpSpan μ₀ μ_φ f₂) :
    InExpSpan μ₀ μ_φ (fun z => f₁ z + f₂ z) := by
  intro ε hε
  obtain ⟨m₁, c₁, a₁, F₁, t₁, ha₁_m, ha₁_b, hlt₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨m₂, c₂, a₂, F₂, t₂, ha₂_m, ha₂_b, hlt₂⟩ := h₂ (ε / 2) (half_pos hε)
  let e := finSumFinEquiv (m := m₁) (n := m₂)
  let F' : Fin m₁ ⊕ Fin m₂ → Finset G
    | Sum.inl i₁ => F₁ i₁
    | Sum.inr i₂ => F₂ i₂
  let t' : (s : Fin m₁ ⊕ Fin m₂) → F' s → ℝ
    | Sum.inl i₁ => t₁ i₁
    | Sum.inr i₂ => t₂ i₂
  let c : Fin (m₁ + m₂) → ℂ := fun i => Sum.elim c₁ c₂ (e.symm i)
  let a : Fin (m₁ + m₂) → X₀ → ℂ := fun i => Sum.elim a₁ a₂ (e.symm i)
  let F : Fin (m₁ + m₂) → Finset G := fun i => F' (e.symm i)
  let t : ∀ i : Fin (m₁ + m₂), F i → ℝ := fun i => t' (e.symm i)
  refine ⟨m₁ + m₂, c, a, F, t, ?_, ?_, ?_⟩
  · intro i
    rcases h : e.symm i with i₁ | i₂
    · simpa [a, h] using ha₁_m i₁
    · simpa [a, h] using ha₂_m i₂
  · intro i x₀
    rcases h : e.symm i with i₁ | i₂
    · simpa [a, h] using ha₁_b i₁ x₀
    · simpa [a, h] using ha₂_b i₂ x₀
  · let P₁ : X₀ × (G → ℝ) → ℂ := fun z =>
      ∑ i : Fin m₁, c₁ i * (a₁ i z.1 *
        Complex.exp (Complex.I * ((∑ u : F₁ i, t₁ i u * z.2 u.1 : ℝ) : ℂ)))
    let P₂ : X₀ × (G → ℝ) → ℂ := fun z =>
      ∑ i : Fin m₂, c₂ i * (a₂ i z.1 *
        Complex.exp (Complex.I * ((∑ u : F₂ i, t₂ i u * z.2 u.1 : ℝ) : ℂ)))
    have hsplit : ∀ z : X₀ × (G → ℝ),
        (∑ i : Fin (m₁ + m₂), c i * (a i z.1 *
          Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))) =
          P₁ z + P₂ z := by
      intro z
      let term' : Fin m₁ ⊕ Fin m₂ → ℂ := fun s =>
        Sum.elim c₁ c₂ s * (Sum.elim a₁ a₂ s z.1 *
          Complex.exp (Complex.I * ((∑ u : F' s, t' s u * z.2 u.1 : ℝ) : ℂ)))
      change (∑ i : Fin (m₁ + m₂), term' (e.symm i)) = P₁ z + P₂ z
      rw [Equiv.sum_comp e.symm term', Fintype.sum_sum_type]
      rfl
    simp_rw [hsplit]
    have hP₁i : Integrable P₁ (μ₀.prod μ_φ) := by
      refine integrable_finsetSum _ fun i _ => ?_
      have hm : Measurable (fun z : X₀ × (G → ℝ) =>
          a₁ i z.1 * Complex.exp (Complex.I * ((∑ u : F₁ i, t₁ i u * z.2 u.1 : ℝ) : ℂ))) := by
        refine ((ha₁_m i).comp measurable_fst).mul ?_
        refine Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp ?_))
        exact Finset.measurable_sum _ fun u _ =>
          measurable_const.mul ((measurable_pi_apply u.1).comp measurable_snd)
      refine (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).const_mul _
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ha₁_b i z.1
    have hP₂i : Integrable P₂ (μ₀.prod μ_φ) := by
      refine integrable_finsetSum _ fun i _ => ?_
      have hm : Measurable (fun z : X₀ × (G → ℝ) =>
          a₂ i z.1 * Complex.exp (Complex.I * ((∑ u : F₂ i, t₂ i u * z.2 u.1 : ℝ) : ℂ))) := by
        refine ((ha₂_m i).comp measurable_fst).mul ?_
        refine Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp ?_))
        exact Finset.measurable_sum _ fun u _ =>
          measurable_const.mul ((measurable_pi_apply u.1).comp measurable_snd)
      refine (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).const_mul _
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ha₂_b i z.1
    calc ∫ z, ‖(f₁ z + f₂ z) - (P₁ z + P₂ z)‖ ∂(μ₀.prod μ_φ)
        ≤ ∫ z, (‖f₁ z - P₁ z‖ + ‖f₂ z - P₂ z‖) ∂(μ₀.prod μ_φ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hf₁i.sub hP₁i).norm.add (hf₂i.sub hP₂i).norm) (ae_of_all _ fun z => ?_)
          calc ‖(f₁ z + f₂ z) - (P₁ z + P₂ z)‖
              = ‖(f₁ z - P₁ z) + (f₂ z - P₂ z)‖ := by ring_nf
            _ ≤ ‖f₁ z - P₁ z‖ + ‖f₂ z - P₂ z‖ := norm_add_le _ _
      _ = (∫ z, ‖f₁ z - P₁ z‖ ∂(μ₀.prod μ_φ)) + (∫ z, ‖f₂ z - P₂ z‖ ∂(μ₀.prod μ_φ)) :=
          integral_add (hf₁i.sub hP₁i).norm (hf₂i.sub hP₂i).norm
      _ < ε / 2 + ε / 2 := add_lt_add hlt₁ hlt₂
      _ = ε := add_halves ε

private lemma inExpSpan_finset_sum {G X₀ ι : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    (s : Finset ι) {f : ι → X₀ × (G → ℝ) → ℂ}
    (hfi : ∀ i ∈ s, Integrable (f i) (μ₀.prod μ_φ))
    (hfs : ∀ i ∈ s, InExpSpan μ₀ μ_φ (f i)) :
    InExpSpan μ₀ μ_φ (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inExpSpan_zero μ₀ μ_φ
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine inExpSpan_add (hfi a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi => hfi i (Finset.mem_insert_of_mem hi))
        (hfs a (Finset.mem_insert_self a s))
        (ih (fun i hi => hfi i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))

private lemma inExpSpan_of_l1_approx {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {f : X₀ × (G → ℝ) → ℂ} (hfi : Integrable f (μ₀.prod μ_φ))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ g : X₀ × (G → ℝ) → ℂ,
      Integrable g (μ₀.prod μ_φ) ∧ InExpSpan μ₀ μ_φ g ∧
      ∫ z, ‖f z - g z‖ ∂(μ₀.prod μ_φ) < δ) :
    InExpSpan μ₀ μ_φ f := by
  intro ε hε
  obtain ⟨g, hgi, hg_span, hfg⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨m, c, a, F, t, ha_m, ha_b, hgp⟩ := hg_span (ε / 2) (half_pos hε)
  refine ⟨m, c, a, F, t, ha_m, ha_b, ?_⟩
  let P : X₀ × (G → ℝ) → ℂ := fun z =>
    ∑ i : Fin m, c i * (a i z.1 *
      Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))
  have hPi : Integrable P (μ₀.prod μ_φ) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hm : Measurable (fun z : X₀ × (G → ℝ) =>
        a i z.1 * Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ))) := by
      refine ((ha_m i).comp measurable_fst).mul ?_
      refine Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ?_))
      exact Finset.measurable_sum _ fun u _ =>
        measurable_const.mul ((measurable_pi_apply u.1).comp measurable_snd)
    refine (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).const_mul _
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ha_b i z.1
  calc ∫ z, ‖f z - P z‖ ∂(μ₀.prod μ_φ)
      ≤ ∫ z, (‖f z - g z‖ + ‖g z - P z‖) ∂(μ₀.prod μ_φ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((hfi.sub hgi).norm.add (hgi.sub hPi).norm) (ae_of_all _ fun z => ?_)
        calc ‖f z - P z‖ = ‖(f z - g z) + (g z - P z)‖ := by ring_nf
          _ ≤ ‖f z - g z‖ + ‖g z - P z‖ := norm_add_le _ _
    _ = (∫ z, ‖f z - g z‖ ∂(μ₀.prod μ_φ)) + (∫ z, ‖g z - P z‖ ∂(μ₀.prod μ_φ)) :=
        integral_add (hfi.sub hgi).norm (hgi.sub hPi).norm
    _ < ε / 2 + ε / 2 := add_lt_add hfg hgp
    _ = ε := add_halves ε

/-- 1D trigonometric polynomial approximation of `1_{[r₁, r₂]}` on `(G → ℝ, μ_φ)` with global
`L^∞` bound `≤ 2`. -/
private lemma approx_one_dim_Icc_trig {G : Type*} [Group G] {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ_φ] (u₀ : G) (r₁ r₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (ω : Fin m → ℝ),
      (∀ x : ℝ, ‖∑ i : Fin m, c i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ))‖ ≤ 2) ∧
      ∫ y, ‖(Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ) -
        (∑ i : Fin m, c i * Complex.exp (Complex.I * ((ω i * y u₀ : ℝ) : ℂ)))‖ ∂μ_φ < δ := by
  by_cases hle : r₁ ≤ r₂
  · have _ := hle
    let ϕ : ℕ → ℝ → ℝ := fun k x =>
      max 0 (min 1 (min (1 + (x - r₁) * ((k : ℝ) + 1)) (1 + (r₂ - x) * ((k : ℝ) + 1))))
    have hϕ_cont : ∀ k : ℕ, Continuous (ϕ k) := fun k => by dsimp [ϕ]; fun_prop
    have hϕ_bounds : ∀ (k : ℕ) (x : ℝ), 0 ≤ ϕ k x ∧ ϕ k x ≤ 1 := fun k x =>
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hϕ_supp : ∀ (k : ℕ) (x : ℝ),
        (x ≤ r₁ - ((k : ℝ) + 1)⁻¹ ∨ r₂ + ((k : ℝ) + 1)⁻¹ ≤ x) → ϕ k x = 0 := by
      intro k x hx
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      dsimp [ϕ]
      rw [max_eq_left_iff]
      rcases hx with hx1 | hx2
      · have hsub : x - r₁ ≤ -((k : ℝ) + 1)⁻¹ := by linarith
        have h1 : 1 + (x - r₁) * ((k : ℝ) + 1) ≤ 0 := by
          have hmul : (x - r₁) * ((k : ℝ) + 1) ≤ (-((k : ℝ) + 1)⁻¹) * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hsub hkpos.le
          rw [neg_mul, inv_mul_cancel₀ hkpos.ne'] at hmul
          linarith
        exact (min_le_right 1 _).trans ((min_le_left _ _).trans h1)
      · have hsub : r₂ - x ≤ -((k : ℝ) + 1)⁻¹ := by linarith
        have h2 : 1 + (r₂ - x) * ((k : ℝ) + 1) ≤ 0 := by
          have hmul : (r₂ - x) * ((k : ℝ) + 1) ≤ (-((k : ℝ) + 1)⁻¹) * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hsub hkpos.le
          rw [neg_mul, inv_mul_cancel₀ hkpos.ne'] at hmul
          linarith
        exact (min_le_right 1 _).trans ((min_le_right _ _).trans h2)
    have hϕ_tendsto : ∀ x : ℝ,
        Tendsto (fun k : ℕ => ϕ k x) atTop
          (𝓝 (Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ Set.Icc r₁ r₂
      · rw [Set.indicator_of_mem hx]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => ?_)
        dsimp [ϕ]
        have h1 : 1 ≤ 1 + (x - r₁) * ((k : ℝ) + 1) := by nlinarith [hx.1]
        have h2 : 1 ≤ 1 + (r₂ - x) * ((k : ℝ) + 1) := by nlinarith [hx.2]
        rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · have hev : ∀ᶠ k : ℕ in atTop, ((r₁ - x)⁻¹) ≤ (k : ℝ) + 1 :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          symm
          apply hϕ_supp k x
          left
          have hpos : 0 < r₁ - x := sub_pos.mpr hlt
          have hprod : 1 ≤ (r₁ - x) * ((k : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hk hpos.le
            rwa [mul_inv_cancel₀ hpos.ne'] at this
          have hinv : ((k : ℝ) + 1)⁻¹ ≤ r₁ - x := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hkpos.le)
            rwa [one_mul, mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one] at this
          linarith
        · have hev : ∀ᶠ k : ℕ in atTop, ((x - r₂)⁻¹) ≤ (k : ℝ) + 1 :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          symm
          apply hϕ_supp k x
          right
          have hpos : 0 < x - r₂ := sub_pos.mpr hgt
          have hprod : 1 ≤ (x - r₂) * ((k : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hk hpos.le
            rwa [mul_inv_cancel₀ hpos.ne'] at this
          have hinv : ((k : ℝ) + 1)⁻¹ ≤ x - r₂ := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hkpos.le)
            rwa [one_mul, mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one] at this
          linarith
    have hm_ind : Measurable (fun y : G → ℝ =>
        (Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ)) :=
      ((measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply u₀))
    have hdct : Tendsto (fun k : ℕ =>
        ∫ y, ‖(Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ) -
          (ϕ k (y u₀) : ℂ)‖ ∂μ_φ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : G → ℝ, (0 : ℝ) ∂μ_φ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ : G → ℝ => (2 : ℝ))
        (fun k => ?_) (integrable_const 2) (fun k => ae_of_all _ fun y => ?_)
        (ae_of_all _ fun y => ?_)
      · have hm2 : Measurable (fun y : G → ℝ => (ϕ k (y u₀) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((hϕ_cont k).measurable.comp (measurable_pi_apply u₀))
        exact (hm_ind.sub hm2).norm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_norm]
        calc ‖(Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ) -
              (ϕ k (y u₀) : ℂ)‖
            ≤ ‖(Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ)‖ +
                ‖(ϕ k (y u₀) : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              refine add_le_add ?_ ?_
              · by_cases hy : y u₀ ∈ Set.Icc r₁ r₂ <;> simp [hy]
              · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hϕ_bounds k _).1]
                exact (hϕ_bounds k _).2
          _ = 2 := by norm_num
      · let c₀ : ℂ := (Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ)
        have ht : Tendsto (fun k : ℕ => (ϕ k (y u₀) : ℂ)) atTop (𝓝 c₀) := by
          have h1 : Tendsto (fun k : ℕ => (ϕ k (y u₀) : ℂ)) atTop
              (𝓝 ((Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto _).comp (hϕ_tendsto (y u₀))
          have h2 : (((Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℝ) : ℂ)) = c₀ := by
            dsimp [c₀]; by_cases hy : y u₀ ∈ Set.Icc r₁ r₂ <;> simp [hy]
          rwa [h2] at h1
        have hsub : Tendsto (fun k : ℕ => c₀ - (ϕ k (y u₀) : ℂ)) atTop (𝓝 (c₀ - c₀)) :=
          tendsto_const_nhds.sub ht
        rw [sub_self] at hsub
        simpa [c₀] using hsub.norm
    obtain ⟨k₀, hk₀⟩ := (hdct.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))).exists
    let ϕ₀ : ℝ → ℝ := ϕ k₀
    let η₀ : ℝ := ((k₀ : ℝ) + 1)⁻¹
    have htail_zero : Tendsto (fun N : ℕ => μ_φ.real { y : G → ℝ | (N : ℝ) ≤ |y u₀| })
        atTop (𝓝 0) := by
      have hanti : Antitone (fun N : ℕ => { y : G → ℝ | (N : ℝ) ≤ |y u₀| }) := by
        intro a b hab y hy
        show (a : ℝ) ≤ |y u₀|
        exact (Nat.cast_le.mpr hab).trans hy
      have hinter : (⋂ N : ℕ, { y : G → ℝ | (N : ℝ) ≤ |y u₀| }) = ∅ := by
        ext y
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨N, hN⟩ := exists_nat_gt |y u₀|
        exact ⟨N, not_le.mpr hN⟩
      have hm : ∀ N : ℕ, NullMeasurableSet { y : G → ℝ | (N : ℝ) ≤ |y u₀| } μ_φ := fun N =>
        (measurableSet_le measurable_const (continuous_abs.measurable.comp
          (measurable_pi_apply u₀))).nullMeasurableSet
      have htend_enn := MeasureTheory.tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at htend_enn
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
      simpa [Measure.real, Function.comp_def] using this
    have hevR : ∀ᶠ N : ℕ in atTop,
        μ_φ.real { y : G → ℝ | (N : ℝ) ≤ |y u₀| } < δ / 12 ∧
        2 * (max (|r₁| + η₀ + 1) (|r₂| + η₀ + 1)) < (N : ℝ) :=
      (htail_zero.eventually (gt_mem_nhds (by positivity))).and
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop _)
    obtain ⟨N_R, hNR_meas, hNR_gt⟩ := hevR.exists
    let R : ℝ := (N_R : ℝ) / 2
    have hR_pos : 0 < R := by
      have : (0 : ℝ) < max (|r₁| + η₀ + 1) (|r₂| + η₀ + 1) := by
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        have : 0 ≤ |r₁| := abs_nonneg r₁
        have : 0 < η₀ := by dsimp [η₀]; positivity
        linarith
      dsimp [R]; linarith
    have hR_gt1 : |r₁| + η₀ + 1 < R := by
      have := le_max_left (|r₁| + η₀ + 1) (|r₂| + η₀ + 1); dsimp [R]; linarith
    have hR_gt2 : |r₂| + η₀ + 1 < R := by
      have := le_max_right (|r₁| + η₀ + 1) (|r₂| + η₀ + 1); dsimp [R]; linarith
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let f_per : ℝ → ℂ := fun s => (ϕ₀ (4 * R * s) : ℂ)
    have hf_end : f_per (-(1 / 2 : ℝ)) = f_per (-(1 / 2 : ℝ) + 1) := by
      dsimp [f_per, ϕ₀]
      have h1 : ϕ k₀ (4 * R * (-(1 / 2 : ℝ))) = 0 :=
        hϕ_supp k₀ _ (Or.inl (by linarith [neg_abs_le r₁]))
      have h2 : ϕ k₀ (4 * R * (-(1 / 2 : ℝ) + 1)) = 0 :=
        hϕ_supp k₀ _ (Or.inr (by linarith [le_abs_self r₂]))
      rw [h1, h2]
    have hf_cont : Continuous (AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) f_per) := by
      refine AddCircle.liftIco_continuous hf_end ?_
      have : Continuous f_per :=
        Complex.continuous_ofReal.comp ((hϕ_cont k₀).comp (continuous_const.mul continuous_id))
      exact this.continuousOn
    let gC : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) f_per, hf_cont⟩
    have hgC_le_one : ∀ θ : AddCircle (1 : ℝ), ‖gC θ‖ ≤ 1 := by
      intro θ
      change ‖AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) f_per θ‖ ≤ 1
      unfold AddCircle.liftIco
      dsimp only [Function.comp_apply, Set.domRestrict_apply, f_per, ϕ₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hϕ_bounds k₀ _).1]
      exact (hϕ_bounds k₀ _).2
    have hmem_top :
        gC ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))).topologicalClosure := by
      rw [AddCircle.span_fourier_closure_eq_top]; trivial
    change gC ∈ closure
      ((Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) :
        Set C(AddCircle (1 : ℝ), ℂ)) at hmem_top
    rw [Metric.mem_closure_iff] at hmem_top
    obtain ⟨P₀, hP₀_mem, hP₀_dist⟩ := hmem_top (min (δ / 3) 1) (by positivity)
    have hP₀_pt : ∀ θ : AddCircle (1 : ℝ), ‖gC θ - P₀ θ‖ < min (δ / 3) 1 := by
      intro θ
      simpa [dist_eq_norm] using (ContinuousMap.dist_lt_iff (by positivity)).mp hP₀_dist θ
    have hP₀_le_two : ∀ θ : AddCircle (1 : ℝ), ‖P₀ θ‖ ≤ 2 := by
      intro θ
      calc ‖P₀ θ‖ = ‖gC θ - (gC θ - P₀ θ)‖ := by ring_nf
        _ ≤ ‖gC θ‖ + ‖gC θ - P₀ θ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hgC_le_one θ) ((hP₀_pt θ).le.trans (min_le_right _ _))
        _ = 2 := by norm_num
    obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP₀_mem
    let supp := cf.support
    let eFin : Fin supp.card ≃ supp := (Finset.equivFin supp).symm
    let c : Fin supp.card → ℂ := fun i => cf (eFin i).1
    let ω : Fin supp.card → ℝ := fun i => 2 * Real.pi * ((eFin i).1 : ℝ) / (4 * R)
    have hP_eval : ∀ x : ℝ,
        P₀ ((x / (4 * R) : ℝ) : AddCircle (1 : ℝ)) =
          ∑ i : Fin supp.card, c i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) := by
      intro x
      rw [← hcf]
      simp only [Finsupp.sum, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← supp.sum_attach]
      change (∑ n ∈ (Finset.univ : Finset supp),
          cf n.1 * AddCircle.fourier n.1 ((x / (4 * R) : ℝ) : AddCircle (1 : ℝ))) = _
      rw [← Equiv.sum_comp eFin]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c, ω]
      congr 1
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      have h4R : (4 * (R : ℂ)) ≠ 0 := by
        exact_mod_cast (by positivity : (4 * R : ℝ) ≠ 0)
      field_simp [h4R]
    refine ⟨supp.card, c, ω, fun x => ?_, ?_⟩
    · rw [← hP_eval x]
      exact hP₀_le_two _
    · let Pfun : (G → ℝ) → ℂ := fun y =>
        ∑ i : Fin supp.card, c i * Complex.exp (Complex.I * ((ω i * y u₀ : ℝ) : ℂ))
      let ϕfun : (G → ℝ) → ℂ := fun y => (ϕ₀ (y u₀) : ℂ)
      let Ifun : (G → ℝ) → ℂ := fun y =>
        (Set.indicator (Set.Icc r₁ r₂) (fun _ : ℝ => (1 : ℝ)) (y u₀) : ℂ)
      have hϕm : Measurable ϕfun :=
        Complex.continuous_ofReal.measurable.comp ((hϕ_cont k₀).measurable.comp (measurable_pi_apply u₀))
      have hPm : Measurable Pfun := by
        refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
        exact Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (measurable_pi_apply u₀))))
      have hIi : Integrable Ifun μ_φ :=
        Integrable.of_bound hm_ind.aestronglyMeasurable 1 (ae_of_all _ fun y => by
          dsimp [Ifun]; by_cases hy : y u₀ ∈ Set.Icc r₁ r₂ <;> simp [hy])
      have hϕi : Integrable ϕfun μ_φ :=
        Integrable.of_bound hϕm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
          dsimp [ϕfun, ϕ₀]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hϕ_bounds k₀ _).1]
          exact (hϕ_bounds k₀ _).2)
      have hPi : Integrable Pfun μ_φ :=
        Integrable.of_bound hPm.aestronglyMeasurable 2 (ae_of_all _ fun y => by
          dsimp [Pfun]; rw [← hP_eval]; exact hP₀_le_two _)
      let tailSet : Set (G → ℝ) := { y : G → ℝ | (N_R : ℝ) ≤ |y u₀| }
      have htail_m : MeasurableSet tailSet :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp (measurable_pi_apply u₀))
      have hpt_err : ∀ y : G → ℝ,
          ‖ϕfun y - Pfun y‖ ≤ δ / 3 + 3 * Set.indicator tailSet (fun _ => (1 : ℝ)) y := by
        intro y
        dsimp [ϕfun, Pfun]
        rw [← hP_eval (y u₀)]
        by_cases hy : y ∈ tailSet
        · rw [Set.indicator_of_mem hy]
          calc ‖(ϕ₀ (y u₀) : ℂ) - P₀ ((y u₀ / (4 * R) : ℝ) : AddCircle (1 : ℝ))‖
              ≤ ‖(ϕ₀ (y u₀) : ℂ)‖ + ‖P₀ ((y u₀ / (4 * R) : ℝ) : AddCircle (1 : ℝ))‖ :=
                norm_sub_le _ _
            _ ≤ 1 + 2 := by
                refine add_le_add ?_ (hP₀_le_two _)
                dsimp [ϕ₀]
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hϕ_bounds k₀ _).1]
                exact (hϕ_bounds k₀ _).2
            _ ≤ δ / 3 + 3 * 1 := by linarith
        · rw [Set.indicator_of_notMem hy]
          simp only [tailSet, Set.mem_ofPred_eq, not_le] at hy
          have h2R : |y u₀| < 2 * R := by dsimp [R]; linarith
          have hIco : y u₀ / (4 * R) ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
            rw [abs_lt] at h2R
            constructor
            · rw [le_div_iff₀ (by positivity)]; linarith
            · rw [div_lt_iff₀ (by positivity)]; linarith
          have hgC_eq : gC ((y u₀ / (4 * R) : ℝ) : AddCircle (1 : ℝ)) = (ϕ₀ (y u₀) : ℂ) := by
            change AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) f_per ↑(y u₀ / (4 * R)) = _
            rw [AddCircle.liftIco_coe_apply hIco]
            dsimp [f_per]
            congr 2
            field_simp [hR_pos.ne']
          rw [← hgC_eq]
          have := (hP₀_pt ((y u₀ / (4 * R) : ℝ) : AddCircle (1 : ℝ))).le.trans (min_le_left _ _)
          linarith
      have hint_err : ∫ y, ‖ϕfun y - Pfun y‖ ∂μ_φ ≤ δ / 3 + 3 * μ_φ.real tailSet := by
        have hdom_int : Integrable
            (fun y => δ / 3 + 3 * Set.indicator tailSet (fun _ => (1 : ℝ)) y) μ_φ :=
          (integrable_const (δ / 3)).add
            (((integrable_const (1 : ℝ)).indicator htail_m).const_mul 3)
        calc ∫ y, ‖ϕfun y - Pfun y‖ ∂μ_φ
            ≤ ∫ y, (δ / 3 + 3 * Set.indicator tailSet (fun _ => (1 : ℝ)) y) ∂μ_φ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                hdom_int (ae_of_all _ hpt_err)
          _ = (∫ _ : G → ℝ, (δ / 3) ∂μ_φ) +
                3 * ∫ y, Set.indicator tailSet (fun _ => (1 : ℝ)) y ∂μ_φ := by
              rw [integral_add (integrable_const _)
                (((integrable_const (1 : ℝ)).indicator htail_m).const_mul 3),
                integral_const_mul]
          _ = δ / 3 + 3 * μ_φ.real tailSet := by
              rw [integral_const, probReal_univ, one_smul, integral_indicator_const (1 : ℝ) htail_m, smul_eq_mul, mul_one]
      calc ∫ y, ‖Ifun y - Pfun y‖ ∂μ_φ
          ≤ ∫ y, (‖Ifun y - ϕfun y‖ + ‖ϕfun y - Pfun y‖) ∂μ_φ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hIi.sub hϕi).norm.add (hϕi.sub hPi).norm) (ae_of_all _ fun y => ?_)
            calc ‖Ifun y - Pfun y‖ = ‖(Ifun y - ϕfun y) + (ϕfun y - Pfun y)‖ := by ring_nf
              _ ≤ ‖Ifun y - ϕfun y‖ + ‖ϕfun y - Pfun y‖ := norm_add_le _ _
        _ = (∫ y, ‖Ifun y - ϕfun y‖ ∂μ_φ) + (∫ y, ‖ϕfun y - Pfun y‖ ∂μ_φ) :=
            integral_add (hIi.sub hϕi).norm (hϕi.sub hPi).norm
        _ < δ / 3 + (δ / 3 + 3 * (δ / 12)) := by
            have hlt2 : ∫ y, ‖ϕfun y - Pfun y‖ ∂μ_φ < δ / 3 + 3 * (δ / 12) := by
              linarith [hint_err, hNR_meas]
            exact add_lt_add hk₀ hlt2
        _ < δ := by linarith
  · have hlt : r₂ < r₁ := lt_of_not_ge hle
    have hemp : Set.Icc r₁ r₂ = ∅ := Set.Icc_eq_empty_of_lt hlt
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => by norm_num, ?_⟩
    simpa [hemp] using hδ

private lemma norm_prod_sub_prod_le_two_pow {ι : Type*} (s : Finset ι) (α β : ι → ℂ)
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 2) (hβ : ∀ i ∈ s, ‖β i‖ ≤ 2) :
    ‖(∏ i ∈ s, α i) - (∏ i ∈ s, β i)‖ ≤
      ((2 : ℝ) ^ s.card) * ∑ i ∈ s, ‖α i - β i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hprod_α : ‖∏ i ∈ s, α i‖ ≤ (2 : ℝ) ^ s.card := by
        rw [norm_prod]
        calc ∏ i ∈ s, ‖α i‖ ≤ ∏ _ ∈ s, (2 : ℝ) := by
              gcongr with i hi
              exact hα i (Finset.mem_insert_of_mem hi)
          _ = (2 : ℝ) ^ s.card := by simp
      have hrec := ih (fun i hi => hα i (Finset.mem_insert_of_mem hi))
        (fun i hi => hβ i (Finset.mem_insert_of_mem hi))
      calc ‖α a * (∏ i ∈ s, α i) - β a * (∏ i ∈ s, β i)‖
          = ‖(α a - β a) * (∏ i ∈ s, α i) +
              β a * ((∏ i ∈ s, α i) - (∏ i ∈ s, β i))‖ := by ring_nf
        _ ≤ ‖(α a - β a) * (∏ i ∈ s, α i)‖ +
              ‖β a * ((∏ i ∈ s, α i) - (∏ i ∈ s, β i))‖ := norm_add_le _ _
        _ = ‖α a - β a‖ * ‖∏ i ∈ s, α i‖ +
              ‖β a‖ * ‖(∏ i ∈ s, α i) - (∏ i ∈ s, β i)‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖α a - β a‖ * ((2 : ℝ) ^ s.card) +
              2 * (((2 : ℝ) ^ s.card) * ∑ i ∈ s, ‖α i - β i‖) := by
            gcongr
            exact hβ a (Finset.mem_insert_self a s)
        _ ≤ ((2 : ℝ) ^ (s.card + 1)) * (‖α a - β a‖ + ∑ i ∈ s, ‖α i - β i‖) := by
            rw [pow_succ]
            have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ s.card := by positivity
            have hnpos : 0 ≤ ‖α a - β a‖ := norm_nonneg _
            nlinarith

private lemma inExpSpan_cylinder_rect {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    (A : Set X₀) (hA : MeasurableSet A) (F : Finset G) (r₁ r₂ : G → ℝ) :
    InExpSpan μ₀ μ_φ
      (Set.indicator (A ×ˢ { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) })
        (fun _ => (1 : ℂ))) := by
  classical
  intro ε hε
  let δ : ℝ := ε / (((2 : ℝ) ^ F.card) * ((F.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose m c ω hP_bound hP_err using
    fun (u : F) => approx_one_dim_Icc_trig (μ_φ := μ_φ) u.1 (r₁ u.1) (r₂ u.1) hδ
  let Γ := ∀ u : F, Fin (m u)
  let M : ℕ := Fintype.card Γ
  let eΓ : Fin M ≃ Γ := (Fintype.equivFin Γ).symm
  let aA : X₀ → ℂ := Set.indicator A (fun _ => (1 : ℂ))
  have haA_m : Measurable aA := measurable_const.indicator hA
  have haA_b : ∀ x₀, ‖aA x₀‖ ≤ 1 := by
    intro x₀; dsimp [aA]; by_cases hx : x₀ ∈ A <;> simp [hx]
  refine ⟨M, fun i => ∏ u : F, c u (eΓ i u), fun _ => aA, fun _ => F,
    fun i u => ω u (eΓ i u), fun _ => haA_m, fun _ => haA_b, ?_⟩
  have hrect_eq : ∀ z : X₀ × (G → ℝ),
      Set.indicator (A ×ˢ { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) })
        (fun _ => (1 : ℂ)) z =
      aA z.1 * ∏ u : F,
        (Set.indicator (Set.Icc (r₁ u.1) (r₂ u.1)) (fun _ : ℝ => (1 : ℝ)) (z.2 u.1) : ℂ) := by
    intro ⟨x₀, y⟩
    by_cases hx : x₀ ∈ A
    · have ha1 : aA x₀ = 1 := Set.indicator_of_mem hx _
      rw [ha1, one_mul]
      by_cases hy : ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u)
      · have hmem : (x₀, y) ∈ A ×ˢ { y' : G → ℝ | ∀ u ∈ F, y' u ∈ Set.Icc (r₁ u) (r₂ u) } :=
          ⟨hx, hy⟩
        rw [Set.indicator_of_mem hmem]
        symm
        refine Finset.prod_eq_one fun u _ => ?_
        rw [Set.indicator_of_mem (hy u.1 u.2)]
        simp
      · have hnot : (x₀, y) ∉ A ×ˢ { y' : G → ℝ | ∀ u ∈ F, y' u ∈ Set.Icc (r₁ u) (r₂ u) } :=
          fun h => hy h.2
        rw [Set.indicator_of_notMem hnot]
        push Not at hy
        rcases hy with ⟨u₀, hu₀F, hu₀not⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨u₀, hu₀F⟩) ?_
        simp [Set.indicator_of_notMem hu₀not]
    · have ha0 : aA x₀ = 0 := Set.indicator_of_notMem hx _
      have hnot : (x₀, y) ∉ A ×ˢ { y' : G → ℝ | ∀ u ∈ F, y' u ∈ Set.Icc (r₁ u) (r₂ u) } :=
        fun h => hx h.1
      rw [Set.indicator_of_notMem hnot, ha0, zero_mul]
  let P_u : F → (G → ℝ) → ℂ := fun u y =>
    ∑ j : Fin (m u), c u j * Complex.exp (Complex.I * ((ω u j * y u.1 : ℝ) : ℂ))
  let I_u : F → (G → ℝ) → ℂ := fun u y =>
    (Set.indicator (Set.Icc (r₁ u.1) (r₂ u.1)) (fun _ : ℝ => (1 : ℝ)) (y u.1) : ℂ)
  have hprod_sum : ∀ (x₀ : X₀) (y : G → ℝ),
      (∑ i : Fin M, (∏ u : F, c u (eΓ i u)) * (aA x₀ *
        Complex.exp (Complex.I * ((∑ u : F, ω u (eΓ i u) * y u.1 : ℝ) : ℂ)))) =
      aA x₀ * ∏ u : F, P_u u y := by
    intro x₀ y
    dsimp [P_u]
    change _ = aA x₀ * ∏ u ∈ (Finset.univ : Finset F),
      ∑ j ∈ (Finset.univ : Finset (Fin (m u))),
        c u j * Complex.exp (Complex.I * ((ω u j * y u.1 : ℝ) : ℂ))
    rw [Fintype.prod_sum, Finset.mul_sum, ← Equiv.sum_comp eΓ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∏ u ∈ (Finset.univ : Finset F), c u (eΓ i u)) *
        (aA x₀ * Complex.exp (Complex.I * ((∑ u ∈ (Finset.univ : Finset F),
          ω u (eΓ i u) * y u.1 : ℝ) : ℂ))) =
      aA x₀ * ∏ u ∈ (Finset.univ : Finset F),
        (c u (eΓ i u) * Complex.exp (Complex.I * ((ω u (eΓ i u) * y u.1 : ℝ) : ℂ)))
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hexp_arg : (∑ u ∈ (Finset.univ : Finset F),
        Complex.I * ((ω u (eΓ i u) * y u.1 : ℝ) : ℂ)) =
        Complex.I * ((∑ u ∈ (Finset.univ : Finset F), ω u (eΓ i u) * y u.1 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
    rw [hexp_arg]
    ring
  have hpt_le : ∀ z : X₀ × (G → ℝ),
      ‖Set.indicator (A ×ˢ { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) })
          (fun _ => (1 : ℂ)) z -
        ∑ i : Fin M, (∏ u : F, c u (eΓ i u)) * (aA z.1 *
          Complex.exp (Complex.I * ((∑ u : F, ω u (eΓ i u) * z.2 u.1 : ℝ) : ℂ)))‖ ≤
      ((2 : ℝ) ^ F.card) * ∑ u : F, ‖I_u u z.2 - P_u u z.2‖ := by
    intro ⟨x₀, y⟩
    rw [hrect_eq, hprod_sum, ← mul_sub, norm_mul]
    calc ‖aA x₀‖ * ‖(∏ u : F, I_u u y) - (∏ u : F, P_u u y)‖
        ≤ 1 * ‖(∏ u : F, I_u u y) - (∏ u : F, P_u u y)‖ :=
          mul_le_mul_of_nonneg_right (haA_b x₀) (norm_nonneg _)
      _ = ‖(∏ u : F, I_u u y) - (∏ u : F, P_u u y)‖ := one_mul _
      _ ≤ ((2 : ℝ) ^ (Finset.univ : Finset F).card) *
            ∑ u ∈ (Finset.univ : Finset F), ‖I_u u y - P_u u y‖ := by
          refine norm_prod_sub_prod_le_two_pow Finset.univ (fun u => I_u u y) (fun u => P_u u y)
            (fun u _ => ?_) (fun u _ => hP_bound u (y u.1))
          dsimp [I_u]
          by_cases hy : y u.1 ∈ Set.Icc (r₁ u.1) (r₂ u.1)
          · simp [hy]
          · simp [hy]
      _ = ((2 : ℝ) ^ F.card) * ∑ u : F, ‖I_u u y - P_u u y‖ := by simp
  have hdiff_int : ∀ u : F, Integrable (fun z : X₀ × (G → ℝ) => ‖I_u u z.2 - P_u u z.2‖)
      (μ₀.prod μ_φ) := by
    intro u
    have hmI : Measurable (I_u u) :=
      (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply u.1)
    have hmP : Measurable (P_u u) := by
      refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_pi_apply u.1))))
    have hm : Measurable (fun z : X₀ × (G → ℝ) => ‖I_u u z.2 - P_u u z.2‖) :=
      ((hmI.sub hmP).norm).comp measurable_snd
    refine Integrable.of_bound hm.aestronglyMeasurable 3 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖I_u u z.2 - P_u u z.2‖ ≤ ‖I_u u z.2‖ + ‖P_u u z.2‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := by
          refine add_le_add ?_ (hP_bound u _)
          dsimp [I_u]
          by_cases hy : z.2 u.1 ∈ Set.Icc (r₁ u.1) (r₂ u.1) <;> simp [hy]
      _ = 3 := by norm_num
  have hrhs_int : Integrable
      (fun z : X₀ × (G → ℝ) => ((2 : ℝ) ^ F.card) * ∑ u : F, ‖I_u u z.2 - P_u u z.2‖)
      (μ₀.prod μ_φ) :=
    (integrable_finsetSum _ fun u _ => hdiff_int u).const_mul _
  calc ∫ z, ‖Set.indicator (A ×ˢ { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) })
          (fun _ => (1 : ℂ)) z -
        ∑ i : Fin M, (∏ u : F, c u (eΓ i u)) * (aA z.1 *
          Complex.exp (Complex.I * ((∑ u : F, ω u (eΓ i u) * z.2 u.1 : ℝ) : ℂ)))‖
        ∂(μ₀.prod μ_φ)
      ≤ ∫ z, (((2 : ℝ) ^ F.card) * ∑ u : F, ‖I_u u z.2 - P_u u z.2‖) ∂(μ₀.prod μ_φ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hrhs_int (ae_of_all _ hpt_le)
    _ = ((2 : ℝ) ^ F.card) * ∑ u : F, ∫ z, ‖I_u u z.2 - P_u u z.2‖ ∂(μ₀.prod μ_φ) := by
        rw [integral_const_mul, integral_finsetSum _ fun u _ => hdiff_int u]
    _ = ((2 : ℝ) ^ F.card) * ∑ u : F, ∫ y, ‖I_u u y - P_u u y‖ ∂μ_φ := by
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : (fun z : X₀ × (G → ℝ) => ‖I_u u z.2 - P_u u z.2‖) =
            fun z => (fun _ : X₀ => (1 : ℝ)) z.1 * (fun y : G → ℝ => ‖I_u u y - P_u u y‖) z.2 := by
          ext z; simp
        rw [h1, integral_prod_mul (μ := μ₀) (ν := μ_φ)
          (fun _ : X₀ => (1 : ℝ)) (fun y : G → ℝ => ‖I_u u y - P_u u y‖)]
        simp
    _ ≤ ((2 : ℝ) ^ F.card) * ∑ _ : F, δ := by
        gcongr with u _
        exact (hP_err u).le
    _ = ((2 : ℝ) ^ F.card) * ((F.card : ℝ) * δ) := by simp
    _ < ε := by
        dsimp [δ]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
        have hdenom : (0 : ℝ) < ((2 : ℝ) ^ F.card) * ((F.card : ℝ) + 1) := by positivity
        have heq : ((2 : ℝ) ^ F.card) * ((F.card : ℝ) *
            (ε / (((2 : ℝ) ^ F.card) * ((F.card : ℝ) + 1)))) =
            (((2 : ℝ) ^ F.card) * (F.card : ℝ) * ε) /
              (((2 : ℝ) ^ F.card) * ((F.card : ℝ) + 1)) := by ring
        rw [heq, div_lt_iff₀ hdenom]
        nlinarith

private lemma inExpSpan_indicator {G X₀ : Type*} [Group G] [mX₀ : MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    (E : Set (X₀ × (G → ℝ))) (hE : MeasurableSet E) :
    InExpSpan μ₀ μ_φ (Set.indicator E (fun _ => (1 : ℂ))) := by
  classical
  let 𝓒 : Set (Set (X₀ × (G → ℝ))) :=
    { S | ∃ (A : Set X₀) (F : Finset G) (r₁ r₂ : G → ℝ),
        MeasurableSet A ∧ S = A ×ˢ { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) } }
  have h_inter : IsPiSystem 𝓒 := by
    rintro S₁ ⟨A₁, F₁, r₁, r₂, hA₁, rfl⟩ S₂ ⟨A₂, F₂, r₁', r₂', hA₂, rfl⟩ _
    let L : G → ℝ := fun u =>
      if u ∈ F₁ then (if u ∈ F₂ then max (r₁ u) (r₁' u) else r₁ u) else r₁' u
    let U : G → ℝ := fun u =>
      if u ∈ F₁ then (if u ∈ F₂ then min (r₂ u) (r₂' u) else r₂ u) else r₂' u
    refine ⟨A₁ ∩ A₂, F₁ ∪ F₂, L, U, hA₁.inter hA₂, ?_⟩
    ext ⟨x₀, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, Finset.mem_union,
      Set.mem_Icc, L, U]
    constructor
    · rintro ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
      refine ⟨⟨hx₁, hx₂⟩, fun u hu => ?_⟩
      by_cases hu1 : u ∈ F₁
      · by_cases hu2 : u ∈ F₂
        · simp [hu1, hu2, hy₁ u hu1, hy₂ u hu2]
        · simp [hu1, hu2, hy₁ u hu1]
      · have hu2 : u ∈ F₂ := hu.resolve_left hu1
        simp [hu1, hy₂ u hu2]
    · rintro ⟨⟨hx₁, hx₂⟩, hy⟩
      refine ⟨⟨hx₁, fun u hu1 => ?_⟩, ⟨hx₂, fun u hu2 => ?_⟩⟩
      · have h := hy u (Or.inl hu1)
        by_cases hu2 : u ∈ F₂ <;> simp_all
      · have h := hy u (Or.inr hu2)
        by_cases hu1 : u ∈ F₁ <;> simp_all
  have h_eq : (inferInstance : MeasurableSpace (X₀ × (G → ℝ))) = MeasurableSpace.generateFrom 𝓒 := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [MeasurableSpace.comap_le_iff_le_map]
        intro A hA
        have hmem : Prod.fst ⁻¹' A ∈ 𝓒 :=
          ⟨A, ∅, fun _ => 0, fun _ => 0, hA, by ext ⟨x₀, y⟩; simp⟩
        exact MeasurableSpace.measurableSet_generateFrom hmem
      · change MeasurableSpace.comap Prod.snd
            (⨆ u : G, MeasurableSpace.comap (fun y : G → ℝ => y u) inferInstance) ≤ _
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun u₀ => ?_
        rw [MeasurableSpace.comap_comp]
        have hR : (inferInstance : MeasurableSpace ℝ) =
            MeasurableSpace.generateFrom { B : Set ℝ | ∃ l r : ℝ, l ≤ r ∧ Set.Icc l r = B } := by
          rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Icc ℝ]
        rw [hR, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨B, ⟨l, r, _, rfl⟩, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨Set.univ, {u₀}, fun _ => l, fun _ => r, MeasurableSet.univ, ?_⟩
        ext ⟨x₀, y⟩
        simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, F, r₁, r₂, hA, rfl⟩
      refine hA.prod ?_
      have heq : { y : G → ℝ | ∀ u ∈ F, y u ∈ Set.Icc (r₁ u) (r₂ u) } =
          ⋂ u ∈ F, (fun y : G → ℝ => y u) ⁻¹' Set.Icc (r₁ u) (r₂ u) := by
        ext y; simp
      rw [heq]
      exact Finset.measurableSet_biInter F fun u _ =>
        measurableSet_Icc.preimage (measurable_pi_apply u)
  refine MeasurableSpace.induction_on_inter h_eq h_inter ?_ ?_ ?_ ?_ E hE
  · simpa using inExpSpan_zero μ₀ μ_φ
  · rintro S ⟨A, F, r₁, r₂, hA, rfl⟩
    exact inExpSpan_cylinder_rect A hA F r₁ r₂
  · intro S hSm hS
    have hcomp_eq : Set.indicator Sᶜ (fun _ => (1 : ℂ)) =
        fun z => (1 : ℂ) + (-1 : ℂ) * Set.indicator S (fun _ => (1 : ℂ)) z := by
      ext z
      by_cases hz : z ∈ S <;> simp [hz]
    rw [hcomp_eq]
    have hSi : Integrable (fun z => (-1 : ℂ) * Set.indicator S (fun _ => (1 : ℂ)) z)
        (μ₀.prod μ_φ) :=
      ((integrable_const (1 : ℂ)).indicator hSm).const_mul (-1 : ℂ)
    exact inExpSpan_add (integrable_const 1) hSi
      (inExpSpan_const_one μ₀ μ_φ) (inExpSpan_smul hS (-1 : ℂ))
  · intro f hdisj hfm hf_span
    have hUi : Integrable (Set.indicator (⋃ i, f i) (fun _ => (1 : ℂ))) (μ₀.prod μ_φ) :=
      (integrable_const (1 : ℂ)).indicator (MeasurableSet.iUnion hfm)
    refine inExpSpan_of_l1_approx hUi fun δ hδ => ?_
    let gN : ℕ → X₀ × (G → ℝ) → ℂ := fun N z =>
      ∑ i ∈ Finset.range N, Set.indicator (f i) (fun _ => (1 : ℂ)) z
    have hgN_eq_ind : ∀ (N : ℕ) (z : X₀ × (G → ℝ)),
        gN N z = Set.indicator (⋃ i ∈ Finset.range N, f i) (fun _ => (1 : ℂ)) z := by
      intro N z
      induction N with
      | zero => simp [gN]
      | succ N ih =>
          simp only [gN, Finset.sum_range_succ] at ih ⊢
          rw [ih]
          have hdisjN : Disjoint (⋃ i ∈ Finset.range N, f i) (f N) := by
            rw [Set.disjoint_iUnion_left]
            intro i
            rw [Set.disjoint_iUnion_left]
            intro hi
            exact hdisj (ne_of_lt (Finset.mem_range.mp hi))
          have hU_succ : (⋃ i ∈ Finset.range (N + 1), f i) =
              (⋃ i ∈ Finset.range N, f i) ∪ f N := by
            ext w
            simp [le_iff_lt_or_eq, or_and_right, exists_or]
          rw [hU_succ]
          exact (congrFun (Set.indicator_union_of_disjoint hdisjN (fun _ => (1 : ℂ))) z).symm
    let errN : ℕ → X₀ × (G → ℝ) → ℝ := fun N z =>
      ‖Set.indicator (⋃ i, f i) (fun _ => (1 : ℂ)) z - gN N z‖
    have hdct : Tendsto (fun N : ℕ => ∫ z, errN N z ∂(μ₀.prod μ_φ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : X₀ × (G → ℝ), (0 : ℝ) ∂(μ₀.prod μ_φ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun N => ?_) (integrable_const 2) (fun N => ae_of_all _ fun z => ?_)
        (ae_of_all _ fun z => ?_)
      · have hmU : Measurable (Set.indicator (⋃ i, f i) (fun _ : X₀ × (G → ℝ) => (1 : ℂ))) :=
          measurable_const.indicator (MeasurableSet.iUnion hfm)
        have hmg : Measurable (gN N) :=
          Finset.measurable_sum _ fun i _ => measurable_const.indicator (hfm i)
        exact (hmU.sub hmg).norm.aestronglyMeasurable
      · simp only [errN, Real.norm_eq_abs, abs_norm]
        rw [hgN_eq_ind]
        calc ‖Set.indicator (⋃ i, f i) (fun _ => (1 : ℂ)) z -
              Set.indicator (⋃ i ∈ Finset.range N, f i) (fun _ => (1 : ℂ)) z‖
            ≤ 1 + 1 := by
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · by_cases h1 : z ∈ ⋃ i, f i <;> simp [h1]
              · by_cases h2 : z ∈ ⋃ i ∈ Finset.range N, f i
                · rw [Set.indicator_of_mem h2]; simp
                · rw [Set.indicator_of_notMem h2]; simp
          _ = 2 := by norm_num
      · by_cases hz : z ∈ ⋃ i, f i
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hz
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop i₀] with N hN
          have hzN : z ∈ ⋃ i ∈ Finset.range N, f i :=
            Set.mem_biUnion (Finset.mem_range.mpr hN) hi₀
          dsimp only [errN]
          rw [hgN_eq_ind, Set.indicator_of_mem hz, Set.indicator_of_mem hzN, sub_self, norm_zero]
        · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N => ?_)
          have hzN : z ∉ ⋃ i ∈ Finset.range N, f i := fun h =>
            hz (let ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion.mpr ⟨i, hi⟩)
          dsimp only [errN]
          rw [hgN_eq_ind, Set.indicator_of_notMem hz, Set.indicator_of_notMem hzN,
            sub_self, norm_zero]
    obtain ⟨N₀, hN₀⟩ := (hdct.eventually (gt_mem_nhds hδ)).exists
    refine ⟨gN N₀, ?_, ?_, hN₀⟩
    · exact integrable_finsetSum _ fun i _ => (integrable_const (1 : ℂ)).indicator (hfm i)
    · exact inExpSpan_finset_sum (Finset.range N₀)
        (fun i _ => (integrable_const (1 : ℂ)).indicator (hfm i))
        (fun i _ => hf_span i)

private lemma inExpSpan_of_real_bounded {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {g : X₀ × (G → ℝ) → ℝ} (hgm : Measurable g) {C : ℝ} (hC : 0 < C)
    (hgb : ∀ z, |g z| ≤ C) :
    InExpSpan μ₀ μ_φ (fun z => (g z : ℂ)) := by
  have hgi : Integrable (fun z => (g z : ℂ)) (μ₀.prod μ_φ) :=
    Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hgm).aestronglyMeasurable C
      (ae_of_all _ fun z => by simpa [Complex.norm_real, Real.norm_eq_abs] using hgb z)
  refine inExpSpan_of_l1_approx hgi fun δ hδ => ?_
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * C / (δ / 2))
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < 2 * C / (δ / 2) := by positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := this.trans hK_gt
    exact Nat.one_le_iff_ne_zero.mpr (by intro h0; simp [h0] at hKpos)
  let w : ℝ := 2 * C / (K : ℝ)
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_lt : w < δ / 2 := by
    dsimp [w]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))]
    have := (div_lt_iff₀ (half_pos hδ)).mp hK_gt
    linarith
  let Sk : Fin K → Set (X₀ × (G → ℝ)) := fun k =>
    if k.1 + 1 = K then
      { z | -C + (k.1 : ℝ) * w ≤ g z ∧ g z ≤ C }
    else
      { z | -C + (k.1 : ℝ) * w ≤ g z ∧ g z < -C + ((k.1 + 1 : ℕ) : ℝ) * w }
  have hSk_m : ∀ k : Fin K, MeasurableSet (Sk k) := by
    intro k
    dsimp [Sk]
    split_ifs
    · exact (measurableSet_le measurable_const hgm).inter (measurableSet_le hgm measurable_const)
    · exact (measurableSet_le measurable_const hgm).inter (measurableSet_lt hgm measurable_const)
  let approx : X₀ × (G → ℝ) → ℂ := fun z =>
    ∑ k : Fin K, ((-C + (k.1 : ℝ) * w : ℝ) : ℂ) *
      Set.indicator (Sk k) (fun _ => (1 : ℂ)) z
  have hpt : ∀ z : X₀ × (G → ℝ), ‖(g z : ℂ) - approx z‖ ≤ w := by
    intro z
    have hbounds := abs_le.mp (hgb z)
    have hex_unique : ∃ k₀ : Fin K, z ∈ Sk k₀ ∧ ∀ k : Fin K, k ≠ k₀ → z ∉ Sk k := by
      by_cases htop : g z = C
      · let k₀ : Fin K := ⟨K - 1, Nat.sub_lt (by omega) zero_lt_one⟩
        have hk₀_last : k₀.1 + 1 = K := Nat.sub_add_cancel hK1
        refine ⟨k₀, ?_, ?_⟩
        · dsimp [Sk]
          simp only [hk₀_last, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨?_, htop.le⟩
          rw [htop]
          have : (k₀.1 : ℝ) * w ≤ (K : ℝ) * w :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast k₀.2.le) hw_pos.le
          have hKw : (K : ℝ) * w = 2 * C := mul_div_cancel₀ (2 * C) (by positivity)
          linarith
        · intro k hk hmem
          have hk_lt : k.1 + 1 < K := by
            have hne : k.1 ≠ K - 1 := fun h => hk (Fin.ext h)
            omega
          dsimp [Sk] at hmem
          simp only [hk_lt.ne, ↓reduceIte, Set.mem_ofPred_eq] at hmem
          have : ((k.1 + 1 : ℕ) : ℝ) * w ≤ (K : ℝ) * w :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) hw_pos.le
          have hKw : (K : ℝ) * w = 2 * C := mul_div_cancel₀ (2 * C) (by positivity)
          linarith [hmem.2, htop]
      · have hltC : g z < C := lt_of_le_of_ne hbounds.2 htop
        let idx : ℕ := ⌊(g z + C) / w⌋₊
        have hnn : 0 ≤ (g z + C) / w := div_nonneg (by linarith [hbounds.1]) hw_pos.le
        have hltK_real : (g z + C) / w < (K : ℝ) := by
          have hKw : (K : ℝ) * w = 2 * C := mul_div_cancel₀ (2 * C) (by positivity)
          rw [div_lt_iff₀ hw_pos, hKw]
          linarith
        have hidx_lt : idx < K := (Nat.floor_lt hnn).mpr hltK_real
        let k₀ : Fin K := ⟨idx, hidx_lt⟩
        have hlo : -C + (k₀.1 : ℝ) * w ≤ g z := by
          have := (le_div_iff₀ hw_pos).mp (Nat.floor_le hnn)
          linarith
        have hhi : g z < -C + ((k₀.1 + 1 : ℕ) : ℝ) * w := by
          have := (div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one ((g z + C) / w))
          push_cast
          linarith
        refine ⟨k₀, ?_, ?_⟩
        · dsimp [Sk]
          split_ifs
          · exact ⟨hlo, hbounds.2⟩
          · exact ⟨hlo, hhi⟩
        · intro k hk hmem
          have hne : k.1 ≠ k₀.1 := fun h => hk (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hk_not_last : k.1 + 1 ≠ K := by omega
            dsimp [Sk] at hmem
            simp only [hk_not_last, ↓reduceIte, Set.mem_ofPred_eq] at hmem
            have hle_k : ((k.1 + 1 : ℕ) : ℝ) * w ≤ (k₀.1 : ℝ) * w :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k.1 + 1 ≤ k₀.1)) hw_pos.le
            linarith [hmem.2, hlo]
          · have hle_k : ((k₀.1 + 1 : ℕ) : ℝ) * w ≤ (k.1 : ℝ) * w :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k₀.1 + 1 ≤ k.1)) hw_pos.le
            dsimp [Sk] at hmem
            split_ifs at hmem with hlast
            · linarith [hmem.1, hhi]
            · linarith [hmem.1, hhi]
    obtain ⟨k₀, hk₀_mem, hk₀_uniq⟩ := hex_unique
    have happrox_eq : approx z = ((-C + (k₀.1 : ℝ) * w : ℝ) : ℂ) := by
      dsimp [approx]
      rw [Finset.sum_eq_single k₀]
      · simp [Set.indicator_of_mem hk₀_mem]
      · intro k _ hk
        simp [Set.indicator_of_notMem (hk₀_uniq k hk)]
      · intro h; exact False.elim (h (Finset.mem_univ k₀))
    rw [happrox_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [Sk] at hk₀_mem
    split_ifs at hk₀_mem with hlast
    · have hKw : ((k₀.1 : ℝ) + 1) * w = 2 * C := by
        have : ((k₀.1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hlast
        push_cast at this
        rw [this]
        exact mul_div_cancel₀ (2 * C) (by positivity)
      rw [abs_le]
      constructor <;> linarith [hk₀_mem.1, hk₀_mem.2]
    · push_cast at hk₀_mem
      rw [abs_le]
      constructor <;> linarith [hk₀_mem.1, hk₀_mem.2]
  refine ⟨approx, ?_, ?_, ?_⟩
  · exact integrable_finsetSum _ fun k _ =>
      ((integrable_const (1 : ℂ)).indicator (hSk_m k)).const_mul _
  · exact inExpSpan_finset_sum Finset.univ
      (fun k _ => ((integrable_const (1 : ℂ)).indicator (hSk_m k)).const_mul _)
      (fun k _ => inExpSpan_smul (inExpSpan_indicator (Sk k) (hSk_m k)) _)
  · calc ∫ z, ‖(g z : ℂ) - approx z‖ ∂(μ₀.prod μ_φ)
        ≤ ∫ _ : X₀ × (G → ℝ), w ∂(μ₀.prod μ_φ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const w) (ae_of_all _ hpt)
      _ = w := by simp
      _ < δ / 2 := hw_lt
      _ < δ := half_lt_self hδ

private lemma inExpSpan_of_bounded {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {f : X₀ × (G → ℝ) → ℂ} (hfm : Measurable f) (hfb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    InExpSpan μ₀ μ_φ f := by
  obtain ⟨C₀, hC₀⟩ := hfb
  let C : ℝ := max 1 C₀
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hfC : ∀ z, ‖f z‖ ≤ C := fun z => (hC₀ z).trans (le_max_right 1 C₀)
  have hre : InExpSpan μ₀ μ_φ (fun z => ((f z).re : ℂ)) :=
    inExpSpan_of_real_bounded (Complex.continuous_re.measurable.comp hfm) hC_pos
      (fun z => (Complex.abs_re_le_norm (f z)).trans (hfC z))
  have him : InExpSpan μ₀ μ_φ (fun z => ((f z).im : ℂ)) :=
    inExpSpan_of_real_bounded (Complex.continuous_im.measurable.comp hfm) hC_pos
      (fun z => (Complex.abs_im_le_norm (f z)).trans (hfC z))
  have hre_i : Integrable (fun z => ((f z).re : ℂ)) (μ₀.prod μ_φ) :=
    Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp hfm)).aestronglyMeasurable
      C (ae_of_all _ fun z => by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          (Complex.abs_re_le_norm (f z)).trans (hfC z))
  have him_i : Integrable (fun z => Complex.I * ((f z).im : ℂ)) (μ₀.prod μ_φ) :=
    (Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_im.measurable.comp hfm)).aestronglyMeasurable
      C (ae_of_all _ fun z => by
        simpa [Complex.norm_real, Real.norm_eq_abs] using
          (Complex.abs_im_le_norm (f z)).trans (hfC z))).const_mul Complex.I
  have hdecomp : f = fun z => ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ) := by
    ext z
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (f z)).symm
  rw [hdecomp]
  exact inExpSpan_add hre_i him_i hre (inExpSpan_smul him Complex.I)

/-- Density of centered Gaussian elementary tensors `a(x₀) * centeredGaussianExp μ_φ F t y`
in `{ f ∈ L^∞(X₀ × X_φ) : E[f | X₀] = 0 }` with respect to `L¹(μ₀ ⊗ μ_φ)`. -/
theorem approx_centered_gaussian_tensors {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {μ_φ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_φ]
    {f : X₀ × (G → ℝ) → ℂ} (hfm : Measurable f) (hfb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (hf0 : (μ₀.prod μ_φ)[f | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → X₀ → ℂ)
        (F : Fin m → Finset G) (t : ∀ i : Fin m, F i → ℝ),
        (∀ i, Measurable (a i)) ∧
        (∀ i x₀, ‖a i x₀‖ ≤ 1) ∧
        ∫ z, ‖f z - ∑ i : Fin m, c i *
          (a i z.1 * centeredGaussianExp μ_φ (F i) (t i) z.2)‖ ∂(μ₀.prod μ_φ) < ε := by
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := hfb
  let C : ℝ := max 1 C₀
  have hfC : ∀ z, ‖f z‖ ≤ C := fun z => (hC₀ z).trans (le_max_right 1 C₀)
  have hfi : Integrable f (μ₀.prod μ_φ) :=
    Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all _ hfC)
  let g0 : X₀ → ℂ := fun x₀ => ∫ y, f (x₀, y) ∂μ_φ
  have hg0_sm : StronglyMeasurable g0 := hfm.stronglyMeasurable.integral_prod_right'
  let G0 : X₀ × (G → ℝ) → ℂ := fun z => g0 z.1
  have hG0_int : Integrable G0 (μ₀.prod μ_φ) := by
    refine Integrable.of_bound (hg0_sm.comp_measurable measurable_fst).aestronglyMeasurable
      C (ae_of_all _ fun z => ?_)
    dsimp [G0, g0]
    calc ‖∫ y, f (z.1, y) ∂μ_φ‖
        ≤ ∫ y, ‖f (z.1, y)‖ ∂μ_φ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G → ℝ, C ∂μ_φ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
            (ae_of_all _ fun y => hfC (z.1, y))
      _ = C := by simp
  have hG0_zero : G0 =ᵐ[μ₀.prod μ_φ] 0 := by
    have hmfst_le : MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X₀) ≤
        (inferInstance : MeasurableSpace (X₀ × (G → ℝ))) := measurable_fst.comap_le
    have hG0_sm_fst :
        StronglyMeasurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X₀)] G0 :=
      hg0_sm.comp_measurable (comap_measurable Prod.fst)
    have hcond_eq : G0 =ᵐ[μ₀.prod μ_φ]
        (μ₀.prod μ_φ)[f | MeasurableSpace.comap Prod.fst inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hmfst_le hfi
        (fun s _ _ => hG0_int.integrableOn) (fun s hs _ => ?_)
        hG0_sm_fst.aestronglyMeasurable
      rcases hs with ⟨A, hA, rfl⟩
      have hA_prod : MeasurableSet (Prod.fst ⁻¹' A : Set (X₀ × (G → ℝ))) := hA.preimage measurable_fst
      rw [← integral_indicator hA_prod, ← integral_indicator hA_prod]
      rw [integral_prod _ (hG0_int.indicator hA_prod), integral_prod _ (hfi.indicator hA_prod)]
      refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
      by_cases hx : x₀ ∈ A
      · have h1 : (fun y : G → ℝ => Set.indicator (Prod.fst ⁻¹' A) G0 (x₀, y)) =
            fun _ => ∫ y, f (x₀, y) ∂μ_φ := by
          ext y; simp [hx, G0, g0]
        have h2 : (fun y : G → ℝ => Set.indicator (Prod.fst ⁻¹' A) f (x₀, y)) =
            fun y => f (x₀, y) := by
          ext y; simp [hx]
        dsimp only
        rw [h1, h2, integral_const, probReal_univ, one_smul]
      · have h1 : (fun y : G → ℝ => Set.indicator (Prod.fst ⁻¹' A) G0 (x₀, y)) = 0 := by
          ext y; simp [hx]
        have h2 : (fun y : G → ℝ => Set.indicator (Prod.fst ⁻¹' A) f (x₀, y)) = 0 := by
          ext y; simp [hx]
        dsimp only
        rw [h1, h2]
    exact hcond_eq.trans hf0
  obtain ⟨m, c, a, F, t, ha_m, ha_b, hlt⟩ :=
    inExpSpan_of_bounded (μ₀ := μ₀) (μ_φ := μ_φ) hfm ⟨C, hfC⟩ (ε / 2) (half_pos hε)
  refine ⟨m, fun i => 2 * c i, a, F, t, ha_m, ha_b, ?_⟩
  let P : X₀ × (G → ℝ) → ℂ := fun z =>
    ∑ i : Fin m, c i * (a i z.1 *
      Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ)))
  have hPi : Integrable P (μ₀.prod μ_φ) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hm : Measurable (fun z : X₀ × (G → ℝ) =>
        a i z.1 * Complex.exp (Complex.I * ((∑ u : F i, t i u * z.2 u.1 : ℝ) : ℂ))) := by
      refine ((ha_m i).comp measurable_fst).mul ?_
      refine Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ?_))
      exact Finset.measurable_sum _ fun u _ =>
        measurable_const.mul ((measurable_pi_apply u.1).comp measurable_snd)
    refine (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).const_mul _
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ha_b i z.1
  have hP_center : ∀ z : X₀ × (G → ℝ),
      P z - (∫ y, P (z.1, y) ∂μ_φ) =
        ∑ i : Fin m, (2 * c i) *
          (a i z.1 * centeredGaussianExp μ_φ (F i) (t i) z.2) := by
    intro ⟨x₀, y⟩
    dsimp only [P]
    have hE_int : ∀ i : Fin m,
        Integrable (fun y' : G → ℝ =>
          c i * (a i x₀ * Complex.exp (Complex.I * ((∑ u : F i, t i u * y' u.1 : ℝ) : ℂ)))) μ_φ := by
      intro i
      have hm : Measurable (fun y' : G → ℝ =>
          Complex.exp (Complex.I * ((∑ u : F i, t i u * y' u.1 : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (Finset.measurable_sum _ fun u _ => measurable_const.mul (measurable_pi_apply u.1))))
      refine ((Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y' => ?_)).const_mul
        (a i x₀)).const_mul (c i)
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [integral_finsetSum _ fun i _ => hE_int i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    unfold centeredGaussianExp
    ring
  simp_rw [← hP_center]
  have hae_rw : (fun z : X₀ × (G → ℝ) => ‖f z - (P z - ∫ y, P (z.1, y) ∂μ_φ)‖) =ᵐ[μ₀.prod μ_φ]
      fun z => ‖(f z - G0 z) - (P z - ∫ y, P (z.1, y) ∂μ_φ)‖ := by
    filter_upwards [hG0_zero] with z hz
    simp [hz]
  rw [integral_congr_ae hae_rw]
  let D : X₀ × (G → ℝ) → ℂ := fun z => f z - P z
  have hDi : Integrable D (μ₀.prod μ_φ) := hfi.sub hPi
  have hD_center : ∀ z : X₀ × (G → ℝ),
      (f z - G0 z) - (P z - ∫ y, P (z.1, y) ∂μ_φ) =
        D z - ∫ y, D (z.1, y) ∂μ_φ := by
    intro ⟨x₀, y⟩
    dsimp [D, G0, g0]
    have hfx : Integrable (fun y' => f (x₀, y')) μ_φ :=
      Integrable.of_bound
        (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (ae_of_all _ fun y' => hfC (x₀, y'))
    have hPx : Integrable (fun y' => P (x₀, y')) μ_φ := by
      dsimp only [P]
      refine integrable_finsetSum _ fun i _ => ?_
      have hm : Measurable (fun y' : G → ℝ =>
          Complex.exp (Complex.I * ((∑ u : F i, t i u * y' u.1 : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (Finset.measurable_sum _ fun u _ => measurable_const.mul (measurable_pi_apply u.1))))
      refine ((Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y' => ?_)).const_mul
        (a i x₀)).const_mul (c i)
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [integral_sub hfx hPx]
    ring
  simp_rw [hD_center]
  have hmean_norm_int : Integrable (fun z : X₀ × (G → ℝ) => ‖∫ y, D (z.1, y) ∂μ_φ‖)
      (μ₀.prod μ_φ) := by
    have hPm : Measurable P := by
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      refine ((ha_m i).comp measurable_fst).mul ?_
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_sum _ fun u _ =>
            measurable_const.mul ((measurable_pi_apply u.1).comp measurable_snd))))
    have hDm_sm : StronglyMeasurable (fun x₀ : X₀ => ∫ y, D (x₀, y) ∂μ_φ) :=
      (hfm.sub hPm).stronglyMeasurable.integral_prod_right'
    have hbound_x : Integrable (fun x₀ : X₀ => ∫ y, ‖D (x₀, y)‖ ∂μ_φ) μ₀ :=
      hDi.norm.integral_prod_left
    have h1 : Integrable (fun x₀ : X₀ => ‖∫ y, D (x₀, y) ∂μ_φ‖) μ₀ :=
      hbound_x.mono' hDm_sm.norm.aestronglyMeasurable
        (ae_of_all _ fun x₀ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_integral_le_integral_norm _)
    simpa using h1.comp_fst μ_φ
  calc ∫ z, ‖D z - ∫ y, D (z.1, y) ∂μ_φ‖ ∂(μ₀.prod μ_φ)
      ≤ ∫ z, (‖D z‖ + ‖∫ y, D (z.1, y) ∂μ_φ‖) ∂(μ₀.prod μ_φ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hDi.norm.add hmean_norm_int) (ae_of_all _ fun z => norm_sub_le _ _)
    _ = (∫ z, ‖D z‖ ∂(μ₀.prod μ_φ)) + ∫ z, ‖∫ y, D (z.1, y) ∂μ_φ‖ ∂(μ₀.prod μ_φ) :=
        integral_add hDi.norm hmean_norm_int
    _ ≤ (∫ z, ‖D z‖ ∂(μ₀.prod μ_φ)) + ∫ z, ‖D z‖ ∂(μ₀.prod μ_φ) := by
        refine add_le_add le_rfl ?_
        rw [integral_prod _ hmean_norm_int, integral_prod _ hDi.norm]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          hDi.norm.integral_prod_left (ae_of_all _ fun x₀ => ?_)
        simp only [integral_const, probReal_univ, one_smul]
        exact norm_integral_le_integral_norm _
    _ < ε / 2 + ε / 2 := add_lt_add hlt hlt
    _ = ε := add_halves ε


/-! ## Section 3: Proof of Theorem 8(a) (Cases I & II) and Theorem 8(b) -/

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  have ha0 : 0 ≤ 1 - a := by linarith
  nlinarith

private lemma prod_norm_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, norm_mul]
      exact mul_le_one_of_nonneg (hf a (Finset.mem_insert_self a t)) (norm_nonneg _)
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_zero {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      have h1 := h i₀ (Finset.mem_insert_self i₀ s)
      have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      simpa using h1.add h2


/-- Statement-level hypothesis alias for Lemma 11(a). -/
abbrev StmtLemGowersA : Prop :=
  ∀ {N : ℕ}, 1 ≤ N →
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : (Fin q → Bool) → ℤ → ℂ),
      ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω)) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a b : ℤ → ℂ),
      gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a)

/-- Statement-level hypothesis alias for Lemma 11(b). -/
abbrev StmtLemGowersB : Prop :=
  ∀ {N q : ℕ}, 1 ≤ N → 1 ≤ q → ∀ {M : ℝ}, 0 ≤ M →
    ∀ (a b : ℤ → ℂ), (∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) →
      gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
      (gowersNorm q N a) ^ (2 ^ q) ≤
        gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
          ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
            (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)

/-- Statement-level hypothesis alias for Lemma 11(c). -/
abbrev StmtLemGowersC : Prop :=
  ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
    (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
      gowersNorm q N a ≤
        ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
          2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
    ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0))

/-- Statement-level hypothesis alias for Lemma 11(d). -/
abbrev StmtLemGowersD : Prop :=
  HostKraNilsequenceCriterion → ∀ {q : ℕ}, 1 ≤ q →
    ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) → SatisfiesHKCondition q a →
      ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
        Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0)

/-- Statement-level hypothesis alias for Lemma 13(a). -/
abbrev StmtLemMalcevA.{u} : Prop :=
  ∀ {c : ℕ} {G : Type u} [Group G], IsNilpotentOfStep c G →
    ∀ (S : Finset G), IsSymmetricGenSet S →
      (∀ H : Subgroup G, Subgroup.FG H) ∧ Nonempty (MalcevCoords c G S)

/-- Statement-level hypothesis alias for Lemma 13(c). -/
abbrev StmtLemMalcevC.{u} : Prop :=
  ∀ {c d : ℕ} {G : Type u} [Group G], IsNilpotentOfStep c G →
    ∀ (S : Finset G), IsSymmetricGenSet S → ∀ (MC : MalcevCoords c G S)
      (P : (Fin d → ℤ) → G),
      (∀ i : Fin MC.D, ∃ Q : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℤ,
        MvPolynomial.eval (fun j => (x j : ℚ)) Q = (MC.coord (QuotientGroup.mk (P x)) i : ℚ)) →
      (∃ x y : Fin d → ℤ,
        QuotientGroup.mk (s := MC.torSub) (P x) ≠ QuotientGroup.mk (s := MC.torSub) (P y)) →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
        (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
          (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) /
            ((2 * (N : ℝ) - 1) ^ d) ≤
          C * (N : ℝ) ^ (-(1 : ℝ) / 2)

/-- Statement-level hypothesis alias for Theorem 2(a). -/
abbrev StmtThmEngelA.{u, v} : Prop :=
  ∀ {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
      (U V : G), U ≠ 1 → U ≠ V →
      ∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
        (∀ x, ‖f₁ x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        ∀ (s N : ℕ), 1 ≤ N →
          ∫ x, (gowersNorm (s + 1) N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
              (2 ^ (s + 1)) ∂μ ≤
            (2 : ℝ) ^ (s + 2) *
              (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
                  ‖engelBoxIntegral S c U V s f₁ v h‖))) ^
                ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))

/-- Statement-level hypothesis alias for Theorem 2(b). -/
abbrev StmtThmEngelB.{u, v} : Prop :=
  ∀ {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
      (U V : G), U ≠ 1 → U ≠ V →
      ∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
        (∀ x, ‖f₁ x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
          ∀ (N : ℕ), 1 ≤ N →
            ∫ x, ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
              2 *
                (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                  avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
                    ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))) ^
                  ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))

/-- Statement-level hypothesis alias for Theorem 3. -/
abbrev StmtThm2Step.{u, v} : Prop :=
  ∀ {G : Type u} [Group G], IsNilpotentOfStep 2 G →
    ∀ {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → G), Function.Injective T →
      ∀ (l : Fin k), T l ≠ 1 →
        ∃ (M₁ t₀ L R p : ℕ) (ht₀ : t₀ ≤ M₁ + 1) (hp : p = M₁ + 1 + L)
          (d : Fin t₀ → (Fin p → ℤ) → G)
          (z : Fin L → (Fin p → ℤ) → G)
          (b : Fin L → Multiplicative (Fin (M₁ + 1) → ℤ) →* G),
          1 ≤ R ∧
          (let hasC := ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
           let hasN := ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
           ((¬ hasC → t₀ = 0 ∧ 1 ≤ L ∧
              ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ)
                (ω : Fin (s + 1) → Bool) (τ : Fin t₀ → Bool) (ε : Fin L → Bool),
                twoStepVertexShift (T l) d z v h ω τ ε ∈
                  Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))) ∧
            (hasC ∧ hasN → 1 ≤ t₀ ∧ t₀ ≤ M₁ ∧ 1 ≤ L) ∧
            (¬ hasN → t₀ = M₁ + 1 ∧ L = 0))) ∧
          (∀ t : Fin t₀,
            let tIdx : Fin p := ⟨t.1, by omega⟩
            (∀ h, d t h ∈ Subgroup.centralizer ({T l} : Set G)) ∧
            (∀ h₁ h₂ : Fin p → ℤ, (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d t h₁ = d t h₂) ∧
            ∃ (m_t : Fin k),
              m_t ≠ l ∧ Commute (T l) (T m_t) ∧
              (∀ h, h tIdx = 0 → d t h = 1) ∧
              (∀ a : ℤ, d t (Pi.single tIdx a) = (T l * (T m_t)⁻¹) ^ a) ∧
              (∀ h, d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹ ∈ Subgroup.center G) ∧
              IsCentralPolyDegLe2 T (fun h => d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹)) ∧
          (∀ j : Fin L,
            let uIdx : Fin p := ⟨M₁ + 1 + j.1, by omega⟩
            let proj : (Fin p → ℤ) → Fin (M₁ + 1) → ℤ := fun h i => h ⟨i.1, by omega⟩
            (∀ u, b j u ∈ Subgroup.center G) ∧
            (∀ h, z j h = (b j (Multiplicative.ofAdd (proj h))) ^ (h uIdx)) ∧
            (∀ h, z j h ∈ Subgroup.center G) ∧
            ((∃ m_star : Fin k, m_star ≠ l ∧ ¬ Commute (T l) (T m_star) ∧
                ∀ a : ℤ,
                  b j (Multiplicative.ofAdd (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ a)) =
                    ⁅T l, T m_star⁆ ^ (-a)) ∨
             (∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
                t₀ ≤ r.1 ∧ r.1 < M₁ ∧ (sgn = 1 ∨ sgn = -1) ∧
                m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
                ∀ a : ℤ,
                  b j (Multiplicative.ofAdd (Pi.single r a)) = ⁅T l, T m_r⁆ ^ (sgn * a)))) ∧
          (∀ (X : Type v) [MeasurableSpace X] (μ : Measure X) (S : MPSystem G X μ)
             (f : Fin k → X → ℂ),
             (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) →
             (∀ (s N : ℕ), 1 ≤ N →
               ∫ x, (gowersNorm (s + 1) N (orbitProd S T f x)) ^ (2 ^ (s + 1)) ∂μ ≤
                 (2 : ℝ) ^ (s + 2) *
                   (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                     avgSymBox N (fun h : Fin p → ℤ =>
                       ‖twoStepBoxIntegral S (T l) d z (f l) v h‖))) ^
                     ((2 : ℝ) ^ (-(R : ℤ)))) ∧
             (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 1 ≤ N →
               ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤
                 2 *
                   (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                     avgSymBox N (fun h : Fin p → ℤ =>
                       ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
                     ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ)))))

private lemma exists_bound_of_isNilsequence {d₀ : ℕ} {ψ : ℤ → ℂ} (hψ : IsNilsequence d₀ ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℤ, ‖ψ n‖ ≤ B := by
  obtain ⟨ψ₀, hbasic, hclose⟩ := hψ 1 zero_lt_one
  unfold IsBasicNilsequence at hbasic
  by_cases hd : d₀ = 0
  · simp only [hd, ↓reduceIte] at hbasic
    obtain ⟨c, hc⟩ := hbasic
    refine ⟨‖c‖ + 2, by positivity, fun n => ?_⟩
    have h1 := (hclose n).le
    rw [hc n] at h1
    have h2 : ‖ψ n‖ ≤ ‖ψ n - c‖ + ‖c‖ := by
      calc ‖ψ n‖ = ‖(ψ n - c) + c‖ := by ring_nf
        _ ≤ ‖ψ n - c‖ + ‖c‖ := norm_add_le _ _
    linarith
  · simp only [hd, ↓reduceIte] at hbasic
    obtain ⟨N₀, instG, instT, instTG, Γ, instComp, instDisc, g, x₀, F, _, hF⟩ := hbasic
    obtain ⟨C₀, hC₀⟩ :=
      (@isCompact_univ (N₀ ⧸ Γ) _ instComp).exists_bound_of_continuousOn F.continuous.continuousOn
    refine ⟨max 1 (C₀ + 2), by positivity, fun n => ?_⟩
    have hF_le : ‖ψ₀ n‖ ≤ C₀ := by
      rw [hF n]
      exact hC₀ _ (Set.mem_univ _)
    have h1 := (hclose n).le
    have h2 : ‖ψ n‖ ≤ ‖ψ n - ψ₀ n‖ + ‖ψ₀ n‖ := by
      calc ‖ψ n‖ = ‖(ψ n - ψ₀ n) + ψ₀ n‖ := by ring_nf
        _ ≤ ‖ψ n - ψ₀ n‖ + ‖ψ₀ n‖ := norm_add_le _ _
    have h3 : ‖ψ n‖ ≤ C₀ + 2 := by linarith
    exact h3.trans (le_max_right 1 (C₀ + 2))

private lemma add_rpow_le_two_rpow_mul {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    (a + b) ^ γ ≤ (2 : ℝ) ^ γ * (a ^ γ + b ^ γ) := by
  have hmax : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have hle : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  calc (a + b) ^ γ ≤ (2 * max a b) ^ γ := Real.rpow_le_rpow (add_nonneg ha hb) hle hγ
    _ = (2 : ℝ) ^ γ * (max a b) ^ γ := Real.mul_rpow (by norm_num) hmax
    _ ≤ (2 : ℝ) ^ γ * (a ^ γ + b ^ γ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) γ)
        rcases max_choice a b with h | h <;> rw [h]
        · linarith [Real.rpow_nonneg hb γ]
        · linarith [Real.rpow_nonneg ha γ]

private lemma avgSymBox_nested_eq {d₁ d₂ : ℕ} (N : ℕ)
    (F : (Fin d₁ → ℤ) → (Fin d₂ → ℤ) → ℝ) :
    avgSymBox N (fun v => avgSymBox N (fun h => F v h)) =
      avgSymBox N (fun x : Fin (d₁ + d₂) → ℤ =>
        F (fun i => x (Fin.castAdd d₂ i)) (fun j => x (Fin.natAdd d₁ j))) := by
  unfold avgSymBox
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, ← mul_inv, ← pow_add]
  congr 1
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => Fin.addCases p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [Fin.addCases_left] using Fintype.mem_piFinset.mp hp.1 i
    · simpa [Fin.addCases_right] using Fintype.mem_piFinset.mp hp.2 j
  · intro p₁ _ p₂ _ hEq
    ext1
    · ext i
      have := congrFun hEq (Fin.castAdd d₂ i)
      simpa [Fin.addCases_left] using this
    · ext j
      have := congrFun hEq (Fin.natAdd d₁ j)
      simpa [Fin.addCases_right] using this
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine ⟨(fun i => x (Fin.castAdd d₂ i), fun j => x (Fin.natAdd d₁ j)), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun i => hx _, fun j => hx _⟩
    · ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [Fin.addCases_left]
      · simp [Fin.addCases_right]
  · intro p _
    congr 1
    · ext i; simp [Fin.addCases_left]
    · ext j; simp [Fin.addCases_right]

/-- Core edge-cover + Mal'cev small-value box-average decay bound on `(-N, N)^d`. -/
private lemma avgSymBox_edgecover_decay.{u, v}
    {c d m : ℕ} {G : Type u} {X₀ : Type v} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (h_malcev_c : StmtLemMalcevC.{u})
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (MC : MalcevCoords c G Sgen)
    (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    (a : X₀ → ℂ) (ha_b : ∀ x₀, ‖a x₀‖ ≤ 1)
    (F : Finset G) (t : F → ℝ)
    (hm : 1 ≤ m)
    (w_sign : Fin (2 * m) → ℕ)
    (g_shift : (Fin d → ℤ) → Fin (2 * m) → G)
    (hpoly : ∀ v v' : Fin (2 * m), v ≠ v' →
      HasMalcevPoly MC (fun x => g_shift x v * (g_shift x v')⁻¹))
    (hnonconst : ∀ v v' : Fin (2 * m), v ≠ v' →
      ∃ x y : Fin d → ℤ,
        QuotientGroup.mk (s := MC.torSub) (g_shift x v * (g_shift x v')⁻¹) ≠
          QuotientGroup.mk (s := MC.torSub) (g_shift y v * (g_shift y v')⁻¹)) :
    let SY := prodMPSystem S₀ GS.toMPSystem
    let J : (Fin d → ℤ) → ℂ := fun x =>
      ∫ z, (∏ v : Fin (2 * m),
        conjPow (w_sign v)
          (a (SY.act (g_shift x v) z).1 *
            centeredGaussianExp μ_φ F t (SY.act (g_shift x v) z).2)) ∂(μ₀.prod μ_φ)
    ∃ (N₀ : ℕ) (C₁ C₂ : ℝ), 3 ≤ N₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ N : ℕ, N₀ ≤ N →
        avgSymBox N (fun x => ‖J x‖) ≤
          C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)) + C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) ∧
        avgSymBox N (fun x => ‖J x‖ ^ 2) ≤
          C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α)) + C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  have : IsProbabilityMeasure μ₀ := S₀.isProb
  have : IsProbabilityMeasure μ_φ := GS.isProb
  intro SY J
  have hc1 : 1 ≤ c := hG.1
  let θ₀ : ℝ := (1 : ℝ) / (2 * (c : ℝ))
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity
  let OffDiag := { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }
  have hmc_pair : ∀ p : OffDiag,
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
          (fun x => (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤
            (N : ℝ) ^ θ₀)).card : ℝ) / ((2 * (N : ℝ) - 1) ^ d) ≤
          C * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
    fun p => h_malcev_c hG Sgen hSgen MC _ (hpoly p.1.1 p.1.2 p.2) (hnonconst p.1.1 p.1.2 p.2)
  choose C_p hCp_pos hCp_bound using hmc_pair
  let C₂ : ℝ := 1 + ∑ p : OffDiag, C_p p
  have hC₂_pos : 0 < C₂ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => (hCp_pos p).le)
  let B_F : ℕ := F.sup (wordLength Sgen)
  let S_t : ℝ := ∑ u : F, ∑ v : F, |t u * t v|
  have hSt_nn : 0 ≤ S_t :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C_δ : ℝ := (S_t + 1) * C_φ * ((θ₀ / 2) ^ (-α))
  have hCδ_pos : 0 < C_δ := by
    dsimp [C_δ]
    exact mul_pos (mul_pos (by linarith) hC) (Real.rpow_pos_of_pos (half_pos hθ₀) _)
  let C₁ : ℝ := (2 * Real.exp 2) ^ ((2 * m) ^ 2) * (C_δ ^ m)
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos (pow_pos (by positivity) _) (pow_pos hCδ_pos _)
  have htend_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (θ₀ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hθ₀)).comp tendsto_natCast_atTop_atTop
  have htend_delta : Tendsto (fun N : ℕ => C_δ * (Real.log (N : ℝ)) ^ (-α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-α)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop hα
    have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-α)) atTop (𝓝 0) :=
      h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h2.const_mul C_δ
  have hevN₀ : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ 2 * (B_F : ℝ) + 2 ≤ (N : ℝ) ^ (θ₀ / 2) ∧
        C_δ * (Real.log (N : ℝ)) ^ (-α) ≤ 1 :=
    (Filter.eventually_ge_atTop 3).and
      ((htend_rpow.eventually_ge_atTop (2 * (B_F : ℝ) + 2)).and
        (htend_delta.eventually (ge_mem_nhds zero_lt_one)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hevN₀
  refine ⟨max 3 N₁, C₁, C₂, le_max_left 3 N₁, hC₁_pos, hC₂_pos, fun N hN => ?_⟩
  obtain ⟨hN3, hN_rpow, hN_delta⟩ := hN₁ N ((le_max_right 3 N₁).trans hN)
  have hN1_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_real
  have hJ_le_one : ∀ x : Fin d → ℤ, ‖J x‖ ≤ 1 := by
    intro x
    calc ‖J x‖
        ≤ ∫ z, ‖∏ v : Fin (2 * m),
            conjPow (w_sign v)
              (a (SY.act (g_shift x v) z).1 *
                centeredGaussianExp μ_φ F t (SY.act (g_shift x v) z).2)‖ ∂(μ₀.prod μ_φ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X₀ × (G → ℝ), (1 : ℝ) ∂(μ₀.prod μ_φ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const 1) (ae_of_all _ fun z => ?_)
          refine prod_norm_le_one _ _ fun v _ => ?_
          rw [norm_conjPow, norm_mul]
          exact mul_le_one_of_nonneg (ha_b _) (norm_nonneg _)
            (EdgeCover.norm_centeredGaussianExp_le_one (μ := μ_φ) F t _)
      _ = 1 := by simp
  let σ : Fin (2 * m) → Bool := fun v => decide (¬ Even (w_sign v))
  have hJ_factor : ∀ x : Fin d → ℤ,
      ‖J x‖ ≤ ‖∫ y, (∏ v : Fin (2 * m),
        conjPow (if σ v then 1 else 0)
          (centeredGaussianExp μ_φ F t (GS.toMPSystem.act (g_shift x v) y))) ∂μ_φ‖ := by
    intro x
    have hprod_split : ∀ z : X₀ × (G → ℝ),
        (∏ v : Fin (2 * m),
          conjPow (w_sign v)
            (a (SY.act (g_shift x v) z).1 *
              centeredGaussianExp μ_φ F t (SY.act (g_shift x v) z).2)) =
        (∏ v : Fin (2 * m), conjPow (w_sign v) (a (S₀.act (g_shift x v) z.1))) *
          (∏ v : Fin (2 * m),
            conjPow (if σ v then 1 else 0)
              (centeredGaussianExp μ_φ F t (GS.toMPSystem.act (g_shift x v) z.2))) := by
      intro z
      simp_rw [conjPow_mul]
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [conjPow_eq_bool]
      dsimp [σ, SY, prodMPSystem]
      by_cases he : Even (w_sign v) <;> simp [he]
    dsimp only [J]
    simp_rw [hprod_split]
    rw [integral_prod_mul
      (fun x₀ : X₀ => ∏ v : Fin (2 * m), conjPow (w_sign v) (a (S₀.act (g_shift x v) x₀)))
      (fun y : G → ℝ => ∏ v : Fin (2 * m),
        conjPow (if σ v then 1 else 0)
          (centeredGaussianExp μ_φ F t (GS.toMPSystem.act (g_shift x v) y))),
      norm_mul]
    have ha_int_le : ‖∫ x₀, (∏ v : Fin (2 * m),
        conjPow (w_sign v) (a (S₀.act (g_shift x v) x₀))) ∂μ₀‖ ≤ 1 := by
      calc ‖∫ x₀, (∏ v : Fin (2 * m),
              conjPow (w_sign v) (a (S₀.act (g_shift x v) x₀))) ∂μ₀‖
          ≤ ∫ x₀, ‖∏ v : Fin (2 * m),
              conjPow (w_sign v) (a (S₀.act (g_shift x v) x₀))‖ ∂μ₀ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X₀, (1 : ℝ) ∂μ₀ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun x₀ => ?_)
            refine prod_norm_le_one _ _ fun v _ => ?_
            rw [norm_conjPow]
            exact ha_b _
        _ = 1 := by simp
    calc ‖∫ x₀, (∏ v : Fin (2 * m), conjPow (w_sign v) (a (S₀.act (g_shift x v) x₀))) ∂μ₀‖ *
          ‖∫ y, (∏ v : Fin (2 * m),
            conjPow (if σ v then 1 else 0)
              (centeredGaussianExp μ_φ F t (GS.toMPSystem.act (g_shift x v) y))) ∂μ_φ‖
        ≤ 1 * ‖∫ y, (∏ v : Fin (2 * m),
            conjPow (if σ v then 1 else 0)
              (centeredGaussianExp μ_φ F t (GS.toMPSystem.act (g_shift x v) y))) ∂μ_φ‖ :=
          mul_le_mul_of_nonneg_right ha_int_le (norm_nonneg _)
      _ = _ := one_mul _
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => symBox N)
  let bad : Finset (Fin d → ℤ) :=
    box.filter (fun x => ∃ p : OffDiag,
      (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)
  have hbox_denom_pos : 0 < (2 * (N : ℝ) - 1) ^ d := by
    refine pow_pos ?_ d
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hbad_frac : ((bad.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d)) ≤
      C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hsub : bad ⊆ Finset.univ.biUnion (fun p : OffDiag =>
        box.filter (fun x =>
          (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)) := by
      intro x hx
      simp only [bad, Finset.mem_filter] at hx
      obtain ⟨hx_box, p, hp⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨hx_box, hp⟩⟩
    have hcard_le : (bad.card : ℝ) ≤
        ∑ p : OffDiag,
          ((box.filter (fun x =>
            (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤
              (N : ℝ) ^ θ₀)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((bad.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d))
        ≤ (∑ p : OffDiag,
            ((box.filter (fun x =>
              (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤
                (N : ℝ) ^ θ₀)).card : ℝ)) / ((2 * (N : ℝ) - 1) ^ d) :=
          div_le_div_of_nonneg_right hcard_le hbox_denom_pos.le
      _ = ∑ p : OffDiag,
            (((box.filter (fun x =>
              (wordLength Sgen (g_shift x p.1.1 * (g_shift x p.1.2)⁻¹) : ℝ) ≤
                (N : ℝ) ^ θ₀)).card : ℝ) / ((2 * (N : ℝ) - 1) ^ d)) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ p : OffDiag, C_p p * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
          Finset.sum_le_sum fun p _ => hCp_bound p N (by omega)
      _ = (∑ p : OffDiag, C_p p) * (N : ℝ) ^ (-(1 : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          dsimp [C₂]; linarith
  let δ_N : ℝ := C_δ * (Real.log (N : ℝ)) ^ (-α)
  have hδN_nn : 0 ≤ δ_N := mul_nonneg hCδ_pos.le (Real.rpow_nonneg hlogN_pos.le _)
  have hgood_bound : ∀ x ∈ box \ bad,
      ‖J x‖ ≤ C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hx_good : ∀ v v' : Fin (2 * m), v ≠ v' →
        (N : ℝ) ^ θ₀ < (wordLength Sgen (g_shift x v * (g_shift x v')⁻¹) : ℝ) := by
      intro v v' hne
      by_contra hnot
      push Not at hnot
      exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, ⟨⟨(v, v'), hne⟩, hnot⟩⟩)
    have hcov_le : ∀ v v' : Fin (2 * m), v ≠ v' →
        |∫ y, (∑ u : F, t u * y ((g_shift x v)⁻¹ * u.1)) *
          (∑ u : F, t u * y ((g_shift x v')⁻¹ * u.1)) ∂μ_φ| ≤ δ_N := by
      intro v v' hne
      rw [EdgeCover.shifted_linearForm_cov_eq GS F t (g_shift x v) (g_shift x v')]
      have hterm_le : ∀ (u w : F),
          |φ (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)| ≤
            C_φ * ((θ₀ / 2) ^ (-α)) * (Real.log (N : ℝ)) ^ (-α) := by
        intro u w
        have hu_le : wordLength Sgen u.1 ≤ B_F := Finset.le_sup u.2
        have hw_le : wordLength Sgen w.1⁻¹ ≤ B_F := by
          rw [wordLength_inv hSgen]
          exact Finset.le_sup w.2
        have htri : wordLength Sgen (g_shift x v * (g_shift x v')⁻¹) ≤
            wordLength Sgen u.1 +
              wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) +
              wordLength Sgen w.1⁻¹ := by
          have heq : g_shift x v * (g_shift x v')⁻¹ =
              u.1 * (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) * w.1⁻¹ := by group
          calc wordLength Sgen (g_shift x v * (g_shift x v')⁻¹)
              = wordLength Sgen (u.1 * (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) * w.1⁻¹) := by
                rw [← heq]
            _ ≤ wordLength Sgen (u.1 * (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)) +
                  wordLength Sgen w.1⁻¹ := wordLength_mul_le hSgen _ _
            _ ≤ wordLength Sgen u.1 +
                  wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) +
                  wordLength Sgen w.1⁻¹ :=
                Nat.add_le_add_right (wordLength_mul_le hSgen _ _) _
        have htri_R : (wordLength Sgen (g_shift x v * (g_shift x v')⁻¹) : ℝ) ≤
            2 * (B_F : ℝ) +
              (wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) : ℝ) := by
          have h1 : wordLength Sgen (g_shift x v * (g_shift x v')⁻¹) ≤
              2 * B_F + wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) := by
            omega
          exact_mod_cast h1
        have hrpow_sq : (N : ℝ) ^ θ₀ = (N : ℝ) ^ (θ₀ / 2) * (N : ℝ) ^ (θ₀ / 2) := by
          rw [← Real.rpow_add (by positivity), add_halves]
        have hN_half_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (θ₀ / 2) := by
          have : (0 : ℝ) ≤ (B_F : ℝ) := Nat.cast_nonneg B_F
          linarith
        have htheta_ge : 2 * (B_F : ℝ) + (N : ℝ) ^ (θ₀ / 2) ≤ (N : ℝ) ^ θ₀ := by
          rw [hrpow_sq]
          nlinarith
        have hwl_ge : (N : ℝ) ^ (θ₀ / 2) ≤
            2 + (wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) : ℝ) := by
          have hgt := hx_good v v' hne
          linarith
        have hlog_half_pos : 0 < Real.log ((N : ℝ) ^ (θ₀ / 2)) := by
          rw [Real.log_rpow (by positivity)]
          exact mul_pos (half_pos hθ₀) hlogN_pos
        have hlog_le : Real.log ((N : ℝ) ^ (θ₀ / 2)) ≤
            Real.log (2 + (wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) : ℝ)) :=
          Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hwl_ge
        calc |φ (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)|
            ≤ C_φ * (Real.log (2 +
                (wordLength Sgen (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1) : ℝ))) ^ (-α) :=
              hdecay _
          _ ≤ C_φ * (Real.log ((N : ℝ) ^ (θ₀ / 2))) ^ (-α) := by
              refine mul_le_mul_of_nonneg_left ?_ hC.le
              exact Real.rpow_le_rpow_of_nonpos hlog_half_pos hlog_le (neg_nonpos.mpr hα.le)
          _ = C_φ * ((θ₀ / 2) ^ (-α)) * (Real.log (N : ℝ)) ^ (-α) := by
              rw [Real.log_rpow (by positivity),
                Real.mul_rpow (half_pos hθ₀).le hlogN_pos.le, mul_assoc]
      calc |∑ u : F, ∑ w : F, t u * t w * φ (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)|
          ≤ ∑ u : F, |∑ w : F, t u * t w * φ (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : F, ∑ w : F, |t u * t w * φ (u.1⁻¹ * (g_shift x v * (g_shift x v')⁻¹) * w.1)| :=
            Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : F, ∑ w : F,
              |t u * t w| * (C_φ * ((θ₀ / 2) ^ (-α)) * (Real.log (N : ℝ)) ^ (-α)) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hterm_le u w) (abs_nonneg _)
        _ = S_t * (C_φ * ((θ₀ / 2) ^ (-α)) * (Real.log (N : ℝ)) ^ (-α)) := by
            dsimp [S_t]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        _ ≤ δ_N := by
            dsimp [δ_N, C_δ]
            have hpos_r : 0 ≤ C_φ * ((θ₀ / 2) ^ (-α)) * (Real.log (N : ℝ)) ^ (-α) :=
              mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (half_pos hθ₀).le _))
                (Real.rpow_nonneg hlogN_pos.le _)
            nlinarith
    have hedge := EdgeCover.lem_edgecover GS F t hm σ (g_shift x) δ_N hδN_nn hcov_le
    calc ‖J x‖
        ≤ (2 * Real.exp (2 * δ_N)) ^ ((2 * m) ^ 2) * δ_N ^ m :=
          (hJ_factor x).trans hedge
      _ ≤ (2 * Real.exp 2) ^ ((2 * m) ^ 2) * δ_N ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδN_nn m)
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : Real.exp (2 * δ_N) ≤ Real.exp 2 :=
            Real.exp_le_exp.mpr (by dsimp [δ_N]; linarith)
          linarith
      _ = C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)) := by
          have hlog_pow : ((Real.log (N : ℝ)) ^ (-α)) ^ m =
              (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)) := by
            rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (-α)) m,
              ← Real.rpow_mul hlogN_pos.le]
            congr 1; ring
          dsimp [C₁, δ_N]
          rw [mul_pow C_δ, hlog_pow, ← mul_assoc]
  have hsub_bad : bad ⊆ box := Finset.filter_subset _ _
  have hgood_card_le : ((box \ bad).card : ℝ) ≤ (2 * (N : ℝ) - 1) ^ d := by
    have h1 : (box \ bad).card ≤ box.card := Finset.card_le_card sdiff_le
    have hbox_card : (box.card : ℝ) = (2 * (N : ℝ) - 1) ^ d := by
      have hsym_card : (symBox N).card = 2 * N - 1 := by
        dsimp [symBox]
        rw [Int.card_Ioo]
        omega
      have hc : box.card = (2 * N - 1) ^ d := by
        simp [box, hsym_card]
      rw [hc]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
      push_cast
      rfl
    exact (Nat.cast_le.mpr h1).trans hbox_card.le
  constructor
  · unfold avgSymBox
    change ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ box, ‖J x‖) ≤ _
    rw [← Finset.sum_sdiff hsub_bad]
    have hs1 : ∑ x ∈ box \ bad, ‖J x‖ ≤
        ((box \ bad).card : ℝ) * (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) := by
      calc ∑ x ∈ box \ bad, ‖J x‖
          ≤ ∑ _ ∈ box \ bad, (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) :=
            Finset.sum_le_sum fun x hx => hgood_bound x hx
        _ = ((box \ bad).card : ℝ) * (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ bad, ‖J x‖ ≤ (bad.card : ℝ) := by
      calc ∑ x ∈ bad, ‖J x‖ ≤ ∑ _ ∈ bad, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hJ_le_one x
        _ = (bad.card : ℝ) := by simp
    calc ((2 * (N : ℝ) - 1) ^ d)⁻¹ * ((∑ x ∈ box \ bad, ‖J x‖) + ∑ x ∈ bad, ‖J x‖)
        = ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ box \ bad, ‖J x‖) +
            ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ bad, ‖J x‖) := mul_add _ _ _
      _ ≤ ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
            (((box \ bad).card : ℝ) * (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)))) +
            ((bad.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hbox_denom_pos.le)
          · rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hbox_denom_pos.le)
      _ ≤ 1 * (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) +
            C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          refine add_le_add ?_ hbad_frac
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hlogN_pos.le _))
          exact (inv_mul_le_iff₀ hbox_denom_pos).mpr (by simpa using hgood_card_le)
      _ = C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α)) + C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [one_mul]
  · unfold avgSymBox
    change ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ box, ‖J x‖ ^ 2) ≤ _
    rw [← Finset.sum_sdiff hsub_bad]
    have hs1 : ∑ x ∈ box \ bad, ‖J x‖ ^ 2 ≤
        ((box \ bad).card : ℝ) * (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α))) := by
      calc ∑ x ∈ box \ bad, ‖J x‖ ^ 2
          ≤ ∑ _ ∈ box \ bad, (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hgood_bound x hx) 2
            calc ‖J x‖ ^ 2
                ≤ (C₁ * (Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) ^ 2 := h1
              _ = C₁ ^ 2 * ((Real.log (N : ℝ)) ^ (-((m : ℝ) * α))) ^ (2 : ℕ) := mul_pow _ _ 2
              _ = C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α)) := by
                  congr 1
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogN_pos.le]
                  congr 1
                  ring
        _ = ((box \ bad).card : ℝ) * (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ bad, ‖J x‖ ^ 2 ≤ (bad.card : ℝ) := by
      calc ∑ x ∈ bad, ‖J x‖ ^ 2 ≤ ∑ _ ∈ bad, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (hJ_le_one x) 2
        _ = (bad.card : ℝ) := by simp
    calc ((2 * (N : ℝ) - 1) ^ d)⁻¹ * ((∑ x ∈ box \ bad, ‖J x‖ ^ 2) + ∑ x ∈ bad, ‖J x‖ ^ 2)
        = ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ box \ bad, ‖J x‖ ^ 2) +
            ((2 * (N : ℝ) - 1) ^ d)⁻¹ * (∑ x ∈ bad, ‖J x‖ ^ 2) := mul_add _ _ _
      _ ≤ ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
            (((box \ bad).card : ℝ) * (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α)))) +
            ((bad.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hbox_denom_pos.le)
          · rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hbox_denom_pos.le)
      _ ≤ 1 * (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α))) +
            C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          refine add_le_add ?_ hbad_frac
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (sq_nonneg C₁) (Real.rpow_nonneg hlogN_pos.le _))
          exact (inv_mul_le_iff₀ hbox_denom_pos).mpr (by simpa using hgood_card_le)
      _ = C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m : ℝ) * α)) + C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [one_mul]

/-- Gowers `U^q` triangle inequality on `Finset` sums (for all `q ≥ 1` and `N ≥ 1`). -/
private lemma gowersNorm_finset_sum_le
    (h_gowers_a : StmtLemGowersA)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (g : ι → ℤ → ℂ) :
    gowersNorm q N (fun n => ∑ i ∈ s, g i n) ≤ ∑ i ∈ s, gowersNorm q N (g i) := by
  induction s using Finset.induction_on with
  | empty =>
      by_cases hq2 : 2 ≤ q
      · have h0 := ((h_gowers_a hN).2.2.2.1 q hq2 (fun _ => 0)).mpr (fun _ _ _ => rfl)
        simpa using h0.le
      · have hq1 : q = 1 := by omega
        subst hq1
        rw [gowersNorm_one_eq_norm_ergAvg hN]
        simp [ergAvg]
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      by_cases hq2 : 2 ≤ q
      · exact ((h_gowers_a hN).2.2.1 q hq2 (g i₀) (fun n => ∑ i ∈ s, g i n)).trans
          (add_le_add le_rfl ih)
      · have hq1 : q = 1 := by omega
        subst hq1
        rw [gowersNorm_one_eq_norm_ergAvg hN, gowersNorm_one_eq_norm_ergAvg hN]
        have herg : ergAvg N (fun n => g i₀ n + ∑ i ∈ s, g i n) =
            ergAvg N (g i₀) + ergAvg N (fun n => ∑ i ∈ s, g i n) := by
          unfold ergAvg
          rw [Finset.sum_add_distrib, mul_add]
        rw [herg]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rwa [← gowersNorm_one_eq_norm_ergAvg hN]


/-- Unified Gaussian edge-cover boosting theorem for both Case I and Case II box bounds. -/
private theorem gaussian_boosting_of_box_bound.{u, v}
    (h_gowers_a : StmtLemGowersA)
    (h_gowers_b : StmtLemGowersB)
    (h_gowers_c : StmtLemGowersC)
    (h_gowers_d : StmtLemGowersD)
    (h_malcev_a : StmtLemMalcevA.{u})
    (h_malcev_c : StmtLemMalcevC.{u})
    {c : ℕ} {G : Type u} {X₀ : Type v} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    {k : ℕ} (T : Fin k → G) (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (r₀ p_dim : ℕ) (hr₀ : 1 ≤ r₀)
    (m_s : ℕ → ℕ) (hm_s : ∀ s : ℕ, 2 ^ (s + 1) ≤ m_s s)
    (w_sign : ∀ s : ℕ, Fin (2 * m_s s) → ℕ)
    (g_shift : ∀ s : ℕ, (Fin (s + 1) → ℤ) → (Fin p_dim → ℤ) → Fin (2 * m_s s) → G)
    (hpoly : ∀ (MC : MalcevCoords c G Sgen) (s : ℕ) (v v' : Fin (2 * m_s s)), v ≠ v' →
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p_dim) → ℤ =>
        g_shift s (fun i => x (Fin.castAdd p_dim i)) (fun j => x (Fin.natAdd (s + 1) j)) v *
          (g_shift s (fun i => x (Fin.castAdd p_dim i))
            (fun j => x (Fin.natAdd (s + 1) j)) v')⁻¹))
    (hnonconst : ∀ (MC : MalcevCoords c G Sgen) (s : ℕ) (v v' : Fin (2 * m_s s)), v ≠ v' →
      ∃ x y : Fin ((s + 1) + p_dim) → ℤ,
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => x (Fin.castAdd p_dim i)) (fun j => x (Fin.natAdd (s + 1) j)) v *
            (g_shift s (fun i => x (Fin.castAdd p_dim i))
              (fun j => x (Fin.natAdd (s + 1) j)) v')⁻¹) ≠
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => y (Fin.castAdd p_dim i)) (fun j => y (Fin.natAdd (s + 1) j)) v *
            (g_shift s (fun i => y (Fin.castAdd p_dim i))
              (fun j => y (Fin.natAdd (s + 1) j)) v')⁻¹))
    (hbox_U :
      let SY := prodMPSystem S₀ GS.toMPSystem
      ∀ (f : Fin k → X₀ × (G → ℝ) → ℂ),
        (∀ m, Measurable (f m)) → (∀ m z, ‖f m z‖ ≤ 1) →
        ∀ (s N : ℕ), 1 ≤ N →
          ∫ z, (gowersNorm (s + 1) N (orbitProd SY T f z)) ^ (2 ^ (s + 1)) ∂(μ₀.prod μ_φ) ≤
            (2 : ℝ) ^ (s + 2) *
              (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                avgSymBox N (fun h : Fin p_dim → ℤ =>
                  ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                    conjPow (w_sign s ξ)
                      (f l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ)‖))) ^
                ((2 : ℝ) ^ (-(r₀ : ℤ))))
    (hbox_L2 :
      let SY := prodMPSystem S₀ GS.toMPSystem
      ∀ (f : Fin k → X₀ × (G → ℝ) → ℂ),
        (∀ m, Measurable (f m)) → (∀ m z, ‖f m z‖ ≤ 1) →
        ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
        ∀ (N : ℕ), 1 ≤ N →
          ∫ z, ‖weightedErgAvg N w (orbitProd SY T f z)‖ ^ 2 ∂(μ₀.prod μ_φ) ≤
            2 *
              (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                avgSymBox N (fun h : Fin p_dim → ℤ =>
                  ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                    conjPow (w_sign 0 ξ)
                      (f l (SY.act (g_shift 0 v₁ h ξ) w'))) ∂(μ₀.prod μ_φ)‖ ^ 2))) ^
                ((2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ))))
    (f : Fin k → X₀ × (G → ℝ) → ℂ)
    (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ z, ‖f m z‖ ≤ C)
    (hfl0 : (μ₀.prod μ_φ)[f l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) :
    let SY := prodMPSystem S₀ GS.toMPSystem
    (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd SY T f y)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T f y)) atTop (𝓝 0)) ∧
    ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w (orbitProd SY T f y))
          atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ₀ := S₀.isProb
  have : IsProbabilityMeasure μ_φ := GS.isProb
  obtain ⟨_, ⟨MC⟩⟩ := h_malcev_a hG Sgen hSgen
  let SY := prodMPSystem S₀ GS.toMPSystem
  have _ := hr₀
  have hStep1 :
      ∀ (g : Fin k → X₀ × (G → ℝ) → ℂ)
        (a : X₀ → ℂ) (F : Finset G) (t : F → ℝ),
        (∀ m, Measurable (g m)) →
        (∀ m z, ‖g m z‖ ≤ 1) →
        Measurable a → (∀ x₀, ‖a x₀‖ ≤ 1) →
        (∀ z, g l z = a z.1 * centeredGaussianExp μ_φ F t z.2) →
        (∀ᵐ z ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N => gowersNorm q N (orbitProd SY T g z)) atTop (𝓝 0)) ∧
        ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
          ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
            ∀ᵐ z ∂(μ₀.prod μ_φ),
              Tendsto (fun N => weightedErgAvg N w (orbitProd SY T g z)) atTop (𝓝 0)) := by
    intro g a F t hgm hgb ham hab hgl
    have horb_1bdd : ∀ z n, ‖orbitProd SY T g z n‖ ≤ 1 := fun z n => by
      unfold orbitProd
      exact prod_norm_le_one _ _ fun m _ => hgb m _
    have horb_meas : ∀ n : ℤ, Measurable (fun z => orbitProd SY T g z n) := fun n =>
      Finset.measurable_prod _ fun m _ => (hgm m).comp (SY.mp ((T m) ^ n)).measurable
    have htend_s : Tendsto (fun s : ℕ => α * (2 : ℝ) ^ ((s + 1 : ℤ) - (r₀ : ℤ))) atTop atTop := by
      have h1 : Tendsto (fun s : ℕ => ((2 : ℝ) ^ ((1 : ℤ) - (r₀ : ℤ))) * ((2 : ℝ) ^ s))
          atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop (by positivity)
      have h2 : (fun s : ℕ => α * (2 : ℝ) ^ ((s + 1 : ℤ) - (r₀ : ℤ))) =
          fun s : ℕ => α * (((2 : ℝ) ^ ((1 : ℤ) - (r₀ : ℤ))) * ((2 : ℝ) ^ s)) := by
        ext s
        have hexp : ((s + 1 : ℤ) - (r₀ : ℤ)) = ((1 : ℤ) - (r₀ : ℤ)) + (s : ℤ) := by ring
        rw [hexp, zpow_add₀ (by norm_num), zpow_natCast]
      rw [h2]
      exact h1.const_mul_atTop hα
    obtain ⟨s₀, hs₀⟩ := (htend_s.eventually_gt_atTop 1).exists
    have hs_ge : ∀ s : ℕ, s₀ ≤ s →
        ∀ᵐ z ∂(μ₀.prod μ_φ),
          Tendsto (fun N => gowersNorm (s + 1) N (orbitProd SY T g z)) atTop (𝓝 0) := by
      intro s hs
      have hm_pos : 1 ≤ m_s s := le_trans Nat.one_le_two_pow (hm_s s)
      obtain ⟨N₀, C₁, C₂, hN₀, hC₁, hC₂, hdecay_box⟩ :=
        avgSymBox_edgecover_decay h_malcev_c hG Sgen hSgen MC S₀ GS C_φ α hC hα hdecay
          a hab F t hm_pos (w_sign s)
          (fun x : Fin ((s + 1) + p_dim) → ℤ =>
            g_shift s (fun i => x (Fin.castAdd p_dim i)) (fun j => x (Fin.natAdd (s + 1) j)))
          (hpoly MC s) (hnonconst MC s)
      let γ₀ : ℝ := (2 : ℝ) ^ (-(r₀ : ℤ))
      have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
      let β_s : ℝ := ((m_s s : ℝ) * α) * γ₀
      have hβ_gt1 : 1 < β_s := by
        have h1 : (2 : ℝ) ^ (s₀ + 1) ≤ (2 : ℝ) ^ (s + 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        have h2 : (2 : ℝ) ^ (s + 1) ≤ (m_s s : ℝ) := by exact_mod_cast hm_s s
        calc (1 : ℝ) < α * (2 : ℝ) ^ ((s₀ + 1 : ℤ) - (r₀ : ℤ)) := hs₀
          _ = ((2 : ℝ) ^ (s₀ + 1) * α) * γ₀ := by
              dsimp [γ₀]
              have hcast : ((s₀ : ℤ) + 1) = ((s₀ + 1 : ℕ) : ℤ) := by push_cast; rfl
              rw [sub_eq_add_neg, hcast, zpow_add₀ (by norm_num), zpow_natCast]
              ring
          _ ≤ ((m_s s : ℝ) * α) * γ₀ := by
              refine mul_le_mul_of_nonneg_right ?_ hγ₀_pos.le
              exact mul_le_mul_of_nonneg_right (h1.trans h2) hα.le
      let Φ : ℕ → X₀ × (G → ℝ) → ℝ := fun N z =>
        (gowersNorm (s + 1) N (orbitProd SY T g z)) ^ (2 ^ (s + 1))
      have hΦ_meas : ∀ N, 1 ≤ N → Measurable (Φ N) := fun N _ =>
        (measurable_gowersNorm (s + 1) N _ horb_meas).pow_const _
      have hΦ_nn : ∀ N, 1 ≤ N → ∀ z, 0 ≤ Φ N z := fun N _ z =>
        pow_nonneg (gowersNorm_nonneg _ _ _) _
      have hΦ_int : ∀ N, 1 ≤ N → Integrable (Φ N) (μ₀.prod μ_φ) := fun N hN => by
        refine Integrable.of_bound (hΦ_meas N hN).aestronglyMeasurable
          (((2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ))) ^ (2 ^ (s + 1)))
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn N hN z)]
        have hb1 := (h_gowers_b hN (by omega : 1 ≤ s + 1) zero_le_one
          (orbitProd SY T g z) (fun _ => 0) (fun n _ _ => horb_1bdd z n)).1
        rw [mul_one] at hb1
        exact pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hb1 _
      let C_tot : ℝ := (2 : ℝ) ^ (s + 2) * ((2 : ℝ) ^ γ₀ * max (C₁ ^ γ₀) (C₂ ^ γ₀))
      have hC_tot_nn : 0 ≤ C_tot := by
        dsimp [C_tot]
        exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (le_trans (Real.rpow_nonneg hC₁.le _) (le_max_left _ _)))
      have hΦ_bound : ∀ N, N₀ ≤ N →
          ∫ z, Φ N z ∂(μ₀.prod μ_φ) ≤
            C_tot * ((Real.log (N : ℝ)) ^ (-β_s) + (N : ℝ) ^ (-(γ₀ / 2))) := by
        intro N hN
        have hN1 : 1 ≤ N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hlog_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hU := hbox_U g hgm hgb s N hN1
        have hrew : (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin p_dim → ℤ =>
              ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                conjPow (w_sign s ξ) (g l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ)‖))) =
            avgSymBox N (fun x : Fin ((s + 1) + p_dim) → ℤ =>
              ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                conjPow (w_sign s ξ)
                  (a (SY.act (g_shift s (fun i => x (Fin.castAdd p_dim i))
                      (fun j => x (Fin.natAdd (s + 1) j)) ξ) w).1 *
                    centeredGaussianExp μ_φ F t
                      (SY.act (g_shift s (fun i => x (Fin.castAdd p_dim i))
                        (fun j => x (Fin.natAdd (s + 1) j)) ξ) w).2)) ∂(μ₀.prod μ_φ)‖) := by
          rw [avgSymBox_nested_eq]
          congr 1; ext x; congr 1; congr 1; ext w
          refine Finset.prod_congr rfl fun ξ _ => ?_
          rw [hgl]
        have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have havg_nn : 0 ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin p_dim → ℤ =>
              ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                conjPow (w_sign s ξ) (g l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ)‖)) := by
          unfold avgSymBox
          refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        have hd1 := (hdecay_box N hN).1
        rw [← hrew] at hd1
        have hrpow_le := Real.rpow_le_rpow havg_nn hd1 hγ₀_pos.le
        have hsplit := add_rpow_le_two_rpow_mul
          (mul_nonneg hC₁.le (Real.rpow_nonneg hlog_pos.le (-((m_s s : ℝ) * α))))
          (mul_nonneg hC₂.le (Real.rpow_nonneg hN_pos.le (-(1 : ℝ) / 2))) hγ₀_pos.le
        have ht1 : (C₁ * (Real.log (N : ℝ)) ^ (-((m_s s : ℝ) * α))) ^ γ₀ =
            C₁ ^ γ₀ * (Real.log (N : ℝ)) ^ (-β_s) := by
          rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hlog_pos.le _),
            ← Real.rpow_mul hlog_pos.le]
          dsimp [β_s]
          congr 2; ring
        have ht2 : (C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ γ₀ =
            C₂ ^ γ₀ * (N : ℝ) ^ (-(γ₀ / 2)) := by
          rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le]
          congr 2; ring
        rw [ht1, ht2] at hsplit
        calc ∫ z, Φ N z ∂(μ₀.prod μ_φ)
            ≤ (2 : ℝ) ^ (s + 2) *
                ((2 : ℝ) ^ γ₀ * (C₁ ^ γ₀ * (Real.log (N : ℝ)) ^ (-β_s) +
                  C₂ ^ γ₀ * (N : ℝ) ^ (-(γ₀ / 2)))) :=
              hU.trans (mul_le_mul_of_nonneg_left (hrpow_le.trans hsplit) (by positivity))
          _ ≤ C_tot * ((Real.log (N : ℝ)) ^ (-β_s) + (N : ℝ) ^ (-(γ₀ / 2))) := by
              dsimp [C_tot]
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
              rw [mul_add]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog_pos.le _))
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _))
      let Qrat := { ρ : ℚ // 1 < ρ ∧ ρ < 2 }
      have hae_rat : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ ρ : Qrat,
          Tendsto (fun j : ℕ => Φ ⌊(ρ.1 : ℝ) ^ j⌋₊ z) atTop (𝓝 0) :=
        ae_all_iff.mpr fun ρ =>
          ae_tendsto_zero_lacunary_of_log_decay Φ hΦ_meas hΦ_nn hΦ_int
            hN₀ hC_tot_nn hβ_gt1 (half_pos hγ₀_pos) hΦ_bound ρ.1 ρ.2.1 ρ.2.2
      filter_upwards [hae_rat] with z hz
      refine (h_gowers_c (by omega : 1 ≤ s + 1) (orbitProd SY T g z) (horb_1bdd z)).2 ?_
      intro ρ hρ1 hρ2
      have hpow0 := hz ⟨ρ, hρ1, hρ2⟩
      have hexp_pos : (0 : ℝ) < ((2 ^ (s + 1) : ℕ) : ℝ)⁻¹ := by positivity
      have hcont := ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp hpow0
      rw [Function.comp_def, Real.zero_rpow hexp_pos.ne'] at hcont
      refine hcont.congr fun j => ?_
      dsimp only [Φ]
      rw [← Real.rpow_natCast (gowersNorm _ _ _) (2 ^ (s + 1)),
        ← Real.rpow_mul (gowersNorm_nonneg _ _ _),
        mul_inv_cancel₀ (by positivity), Real.rpow_one]
    have hae_all_s : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ k : ℕ,
        Tendsto (fun N => gowersNorm (s₀ + k + 1) N (orbitProd SY T g z)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun k => hs_ge (s₀ + k) (Nat.le_add_right s₀ k)
    constructor
    · filter_upwards [hae_all_s] with z hz q hq
      by_cases hge : s₀ + 1 ≤ q
      · have hq_eq : q = s₀ + (q - (s₀ + 1)) + 1 := by omega
        rw [hq_eq]
        exact hz (q - (s₀ + 1))
      · have hdown : ∀ d : ℕ, 1 ≤ s₀ + 1 - d →
            Tendsto (fun N => gowersNorm (s₀ + 1 - d) N (orbitProd SY T g z)) atTop (𝓝 0) := by
          intro d
          induction d with
          | zero =>
              intro _
              simpa using hz 0
          | succ d ih =>
              intro hle
              have hprev : Tendsto (fun N => gowersNorm (s₀ + 1 - d) N (orbitProd SY T g z))
                  atTop (𝓝 0) := ih (by omega)
              have hsq : Tendsto (fun N =>
                  (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (s₀ + 1 - d) N (orbitProd SY T g z))
                  atTop (𝓝 0) := by
                simpa using hprev.const_mul ((2 : ℝ) ^ ((1 : ℝ) / 4))
              refine squeeze_zero' (Filter.Eventually.of_forall fun N => gowersNorm_nonneg _ _ _)
                ?_ hsq
              filter_upwards [Filter.eventually_ge_atTop 1] with N hN
              have hstep : s₀ + 1 - d = (s₀ + 1 - (d + 1)) + 1 := by omega
              rw [hstep]
              exact (h_gowers_a hN).2.2.2.2 (s₀ + 1 - (d + 1)) hle (orbitProd SY T g z)
        have hq_eq : q = s₀ + 1 - (s₀ + 1 - q) := by omega
        rw [hq_eq]
        exact hdown (s₀ + 1 - q) (by omega)
    · intro hα_gt w hw
      have hm0_pos : 1 ≤ m_s 0 := le_trans (by norm_num : 1 ≤ 2 ^ (0 + 1)) (hm_s 0)
      obtain ⟨N₀, C₁, C₂, hN₀, hC₁, hC₂, hdecay_box⟩ :=
        avgSymBox_edgecover_decay h_malcev_c hG Sgen hSgen MC S₀ GS C_φ α hC hα hdecay
          a hab F t hm0_pos (w_sign 0)
          (fun x : Fin (1 + p_dim) → ℤ =>
            g_shift 0 (fun i => x (Fin.castAdd p_dim i)) (fun j => x (Fin.natAdd 1 j)))
          (hpoly MC 0) (hnonconst MC 0)
      let γ₁ : ℝ := (2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ))
      have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; positivity
      let β₀ : ℝ := (2 * (m_s 0 : ℝ) * α) * γ₁
      have hβ₀_gt1 : 1 < β₀ := by
        have hm0_ge2 : (2 : ℝ) ≤ (m_s 0 : ℝ) := by exact_mod_cast hm_s 0
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((r₀ : ℤ) - 1) := by positivity
        have h1 : 1 < α * (2 : ℝ) ^ (1 - (r₀ : ℤ)) := by
          have := (div_lt_div_iff_of_pos_right hpow_pos).mpr hα_gt
          rw [div_self hpow_pos.ne', div_eq_mul_inv, ← zpow_neg, neg_sub] at this
          exact this
        calc (1 : ℝ) < α * (2 : ℝ) ^ (1 - (r₀ : ℤ)) := h1
          _ = (2 * 2 * α) * γ₁ := by
              dsimp [γ₁]
              have hexp : (1 - (r₀ : ℤ)) = (2 : ℤ) + (-((r₀ + 1 : ℕ) : ℤ)) := by push_cast; ring
              rw [hexp, zpow_add₀ (by norm_num)]
              norm_num
              ring
          _ ≤ (2 * (m_s 0 : ℝ) * α) * γ₁ := by
              refine mul_le_mul_of_nonneg_right ?_ hγ₁_pos.le
              nlinarith
      let Φ : ℕ → X₀ × (G → ℝ) → ℝ := fun N z =>
        ‖weightedErgAvg N w (orbitProd SY T g z)‖ ^ 2
      have hΦ_meas : ∀ N, 1 ≤ N → Measurable (Φ N) := fun N _ =>
        ((measurable_weightedErgAvg N w _ horb_meas).norm).pow_const 2
      have hΦ_nn : ∀ N, 1 ≤ N → ∀ z, 0 ≤ Φ N z := fun N _ z => sq_nonneg _
      have hΦ_int : ∀ N, 1 ≤ N → Integrable (Φ N) (μ₀.prod μ_φ) := fun N hN => by
        refine Integrable.of_bound (hΦ_meas N hN).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle1 : ‖weightedErgAvg N w (orbitProd SY T g z)‖ ≤ 1 := by
          unfold weightedErgAvg
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * orbitProd SY T g z n‖ ≤
              (N : ℝ) := by
            calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * orbitProd SY T g z n‖
                ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n * orbitProd SY T g z n‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
                  Finset.sum_le_sum fun n _ => by
                    rw [norm_mul]; exact mul_le_one_of_nonneg (hw n) (norm_nonneg _) (horb_1bdd z n)
              _ = (N : ℝ) := by
                  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
                  have : ((N : ℤ) + 1 - 1).toNat = N := by omega
                  rw [this]
          exact (inv_mul_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))).mpr
            (by simpa using hsum_le)
        calc Φ N z = ‖weightedErgAvg N w (orbitProd SY T g z)‖ ^ 2 := rfl
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = 1 := one_pow 2
      let C_tot : ℝ := 2 * ((2 : ℝ) ^ γ₁ * max ((C₁ ^ 2) ^ γ₁) (C₂ ^ γ₁))
      have hC_tot_nn : 0 ≤ C_tot := by
        dsimp [C_tot]
        exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (le_trans (Real.rpow_nonneg (sq_nonneg C₁) _) (le_max_left _ _)))
      have hΦ_bound : ∀ N, N₀ ≤ N →
          ∫ z, Φ N z ∂(μ₀.prod μ_φ) ≤
            C_tot * ((Real.log (N : ℝ)) ^ (-β₀) + (N : ℝ) ^ (-(γ₁ / 2))) := by
        intro N hN
        have hN1 : 1 ≤ N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hlog_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hL2 := hbox_L2 g hgm hgb w hw N hN1
        have hrew : (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin p_dim → ℤ =>
              ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                conjPow (w_sign 0 ξ) (g l (SY.act (g_shift 0 v₁ h ξ) w'))) ∂(μ₀.prod μ_φ)‖ ^ 2))) =
            avgSymBox N (fun x : Fin (1 + p_dim) → ℤ =>
              ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                conjPow (w_sign 0 ξ)
                  (a (SY.act (g_shift 0 (fun i => x (Fin.castAdd p_dim i))
                      (fun j => x (Fin.natAdd 1 j)) ξ) w').1 *
                    centeredGaussianExp μ_φ F t
                      (SY.act (g_shift 0 (fun i => x (Fin.castAdd p_dim i))
                        (fun j => x (Fin.natAdd 1 j)) ξ) w').2)) ∂(μ₀.prod μ_φ)‖ ^ 2) := by
          rw [avgSymBox_nested_eq]
          congr 1; ext x; congr 1; congr 1; congr 1; ext w'
          refine Finset.prod_congr rfl fun ξ _ => ?_
          rw [hgl]
        have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have havg_nn : 0 ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin p_dim → ℤ =>
              ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                conjPow (w_sign 0 ξ) (g l (SY.act (g_shift 0 v₁ h ξ) w'))) ∂(μ₀.prod μ_φ)‖ ^ 2)) := by
          unfold avgSymBox
          refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hd2 := (hdecay_box N hN).2
        rw [← hrew] at hd2
        have hrpow_le := Real.rpow_le_rpow havg_nn hd2 hγ₁_pos.le
        have hsplit := add_rpow_le_two_rpow_mul
          (mul_nonneg (sq_nonneg C₁) (Real.rpow_nonneg hlog_pos.le (-(2 * (m_s 0 : ℝ) * α))))
          (mul_nonneg hC₂.le (Real.rpow_nonneg hN_pos.le (-(1 : ℝ) / 2))) hγ₁_pos.le
        have ht1 : (C₁ ^ 2 * (Real.log (N : ℝ)) ^ (-(2 * (m_s 0 : ℝ) * α))) ^ γ₁ =
            (C₁ ^ 2) ^ γ₁ * (Real.log (N : ℝ)) ^ (-β₀) := by
          rw [Real.mul_rpow (sq_nonneg C₁) (Real.rpow_nonneg hlog_pos.le _),
            ← Real.rpow_mul hlog_pos.le]
          dsimp [β₀]
          congr 2; ring
        have ht2 : (C₂ * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ γ₁ =
            C₂ ^ γ₁ * (N : ℝ) ^ (-(γ₁ / 2)) := by
          rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le]
          congr 2; ring
        rw [ht1, ht2] at hsplit
        calc ∫ z, Φ N z ∂(μ₀.prod μ_φ)
            ≤ 2 * ((2 : ℝ) ^ γ₁ * ((C₁ ^ 2) ^ γ₁ * (Real.log (N : ℝ)) ^ (-β₀) +
                C₂ ^ γ₁ * (N : ℝ) ^ (-(γ₁ / 2)))) :=
              hL2.trans (mul_le_mul_of_nonneg_left (hrpow_le.trans hsplit) zero_le_two)
          _ ≤ C_tot * ((Real.log (N : ℝ)) ^ (-β₀) + (N : ℝ) ^ (-(γ₁ / 2))) := by
              dsimp [C_tot]
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
              rw [mul_add]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog_pos.le _))
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _))
      let Qrat := { ρ : ℚ // 1 < ρ ∧ ρ < 2 }
      have hae_rat : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ ρ : Qrat,
          Tendsto (fun j : ℕ => Φ ⌊(ρ.1 : ℝ) ^ j⌋₊ z) atTop (𝓝 0) :=
        ae_all_iff.mpr fun ρ =>
          ae_tendsto_zero_lacunary_of_log_decay Φ hΦ_meas hΦ_nn hΦ_int
            hN₀ hC_tot_nn hβ₀_gt1 (half_pos hγ₁_pos) hΦ_bound ρ.1 ρ.2.1 ρ.2.2
      filter_upwards [hae_rat] with z hz
      have hwbdd : ∀ n : ℤ, ‖w n * orbitProd SY T g z n‖ ≤ 1 := fun n => by
        rw [norm_mul]; exact mul_le_one_of_nonneg (hw n) (norm_nonneg _) (horb_1bdd z n)
      have hg1 : Tendsto (fun N => gowersNorm 1 N (fun n => w n * orbitProd SY T g z n))
          atTop (𝓝 0) := by
        refine (h_gowers_c le_rfl _ hwbdd).2 fun ρ hρ1 hρ2 => ?_
        have hsq0 := hz ⟨ρ, hρ1, hρ2⟩
        have hsqrt0 := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Function.comp_def, Real.sqrt_zero] at hsqrt0
        have hr1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
        refine hsqrt0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with j _
        have hNj_pos : 1 ≤ ⌊(ρ : ℝ) ^ j⌋₊ :=
          Nat.floor_pos.mpr (one_le_pow₀ hr1.le)
        dsimp only [Φ]
        rw [Real.sqrt_sq (norm_nonneg _), gowersNorm_one_eq_norm_ergAvg hNj_pos]
        rfl
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (hg1.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      rw [gowersNorm_one_eq_norm_ergAvg hN]
      rfl
  have hStep2 :
      ∀ (g : Fin k → X₀ × (G → ℝ) → ℂ)
        (a : X₀ → ℂ) (F : Finset G) (t : F → ℝ),
        (∀ m, Measurable (g m)) →
        (∀ m z, ‖g m z‖ ≤ 1) →
        Measurable a → (∀ x₀, ‖a x₀‖ ≤ 1) →
        (∀ z, g l z = a z.1 * centeredGaussianExp μ_φ F t z.2) →
        ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
          SatisfiesHKCondition q (orbitProd SY T g z) := by
    intro g a F t hgm hgb ham hab hgl
    have hq_ae : ∀ q : ℕ, 1 ≤ q →
        ∀ᵐ z ∂(μ₀.prod μ_φ), SatisfiesHKCondition q (orbitProd SY T g z) := by
      intro q hq
      classical
      let E₀ : ℂ := ∫ y', Complex.exp (Complex.I * ((∑ u : F, t u * y' u.1 : ℝ) : ℂ)) ∂μ_φ
      let s_η : (Fin q → Bool) → ℝ := fun η => if Even (bitWeight η) then 1 else -1
      let E_η : (Fin q → Bool) → ℂ := fun η => conjPow (bitWeight η) E₀
      let F_big (h : Fin q → ℕ) : Finset G :=
        Finset.univ.biUnion fun η : Fin q → Bool =>
          F.image fun u => ((T l) ^ (bitDot η (fun i => (h i : ℤ))))⁻¹ * u
      let t_S (h : Fin q → ℕ) (S : Finset (Fin q → Bool)) : F_big h → ℝ := fun u =>
        ∑ η ∈ S, ∑ v ∈ F.attach,
          if ((T l) ^ (bitDot η (fun i => (h i : ℤ))))⁻¹ * v.1 = u.1 then s_η η * t v else 0
      let A_h (h : Fin q → ℕ) : X₀ → ℂ := fun x₀ =>
        ∏ η : Fin q → Bool,
          conjPow (bitWeight η) (a (S₀.act ((T l) ^ (bitDot η (fun i => (h i : ℤ)))) x₀))
      let g_Sh (h : Fin q → ℕ) (S : Finset (Fin q → Bool)) :
          Fin k → X₀ × (G → ℝ) → ℂ := fun m z =>
        if m = l then
          A_h h z.1 * centeredGaussianExp μ_φ (F_big h) (t_S h S) z.2
        else
          ∏ η : Fin q → Bool,
            conjPow (bitWeight η)
              (g m (SY.act ((T m) ^ (bitDot η (fun i => (h i : ℤ)))) z))
      have hA_meas : ∀ h, Measurable (A_h h) := fun h =>
        Finset.measurable_prod _ fun η _ => by
          unfold conjPow
          have hm1 : Measurable fun x₀ =>
              a (S₀.act ((T l) ^ (bitDot η (fun i => (h i : ℤ)))) x₀) :=
            ham.comp (S₀.mp _).measurable
          split_ifs
          · exact hm1
          · exact Complex.continuous_conj.measurable.comp hm1
      have hA_bdd : ∀ h x₀, ‖A_h h x₀‖ ≤ 1 := fun h x₀ => by
        dsimp [A_h]
        refine prod_norm_le_one _ _ fun η _ => ?_
        rw [norm_conjPow]
        exact hab _
      have hgSh_meas : ∀ h S m, Measurable (g_Sh h S m) := by
        intro h S m
        dsimp [g_Sh]
        split_ifs
        · exact ((hA_meas h).comp measurable_fst).mul
            ((EdgeCover.measurable_centeredGaussianExp _ _ _).comp measurable_snd)
        · refine Finset.measurable_prod _ fun η _ => ?_
          have hm1 := (hgm m).comp (SY.mp ((T m) ^ (bitDot η (fun i => (h i : ℤ))))).measurable
          unfold conjPow
          split_ifs
          · exact hm1
          · exact Complex.continuous_conj.measurable.comp hm1
      have hgSh_bdd : ∀ h S m z, ‖g_Sh h S m z‖ ≤ 1 := by
        intro h S m z
        dsimp [g_Sh]
        split_ifs
        · rw [norm_mul]
          exact mul_le_one_of_nonneg (hA_bdd h z.1) (norm_nonneg _)
            (EdgeCover.norm_centeredGaussianExp_le_one (μ := μ_φ) _ _ z.2)
        · refine prod_norm_le_one _ _ fun η _ => ?_
          rw [norm_conjPow]
          exact hgb m _
      have hae_rem : ∀ᵐ z ∂(μ₀.prod μ_φ),
          ∀ (h : Fin q → ℕ) (S : Finset (Fin q → Bool)),
            Tendsto (fun N => ergAvg N (orbitProd SY T (g_Sh h S) z)) atTop (𝓝 0) := by
        rw [ae_all_iff]
        intro h
        rw [ae_all_iff]
        intro S
        have h1 := (hStep1 (g_Sh h S) (A_h h) (F_big h) (t_S h S)
          (hgSh_meas h S) (hgSh_bdd h S) (hA_meas h) (hA_bdd h)
          (fun z => by simp [g_Sh])).1
        filter_upwards [h1] with z hz
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ((hz 1 le_rfl).congr' ?_)
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact gowersNorm_one_eq_norm_ergAvg hN _
      let B_x (x : Fin q → ℤ) (y : G → ℝ) : ℂ :=
        ∏ η : Fin q → Bool,
          conjPow (bitWeight η)
            (centeredGaussianExp μ_φ F t (GS.toMPSystem.act ((T l) ^ (bitDot η x)) y))
      let μ_x (x : Fin q → ℤ) : ℂ := ∫ y, B_x x y ∂μ_φ
      let coeff_S (S : Finset (Fin q → Bool)) : ℂ :=
        ((2 : ℂ)⁻¹ ^ (2 ^ q)) * (∏ η ∈ Sᶜ, (-E_η η))
      have hB_decomp : ∀ (h : Fin q → ℕ) (y : G → ℝ),
          B_x (fun i => (h i : ℤ)) y =
            μ_x (fun i => (h i : ℤ)) +
              ∑ S : Finset (Fin q → Bool),
                (2 * coeff_S S) * centeredGaussianExp μ_φ (F_big h) (t_S h S) y := by
        intro h y
        let h' : Fin q → ℤ := fun i => (h i : ℤ)
        have hfactor_η : ∀ (η : Fin q → Bool) (y' : G → ℝ),
            conjPow (bitWeight η)
              (centeredGaussianExp μ_φ F t (GS.toMPSystem.act ((T l) ^ (bitDot η h')) y')) =
            (2 : ℂ)⁻¹ *
              (Complex.exp (Complex.I *
                ((s_η η * (∑ u : F, t u * y' (((T l) ^ (bitDot η h'))⁻¹ * u.1)) : ℝ) : ℂ)) -
                E_η η) := by
          intro η y'
          unfold centeredGaussianExp conjPow
          dsimp [s_η, E_η, conjPow, E₀, StationaryGaussianSystem.toMPSystem]
          split_ifs with he
          · simp
          · rw [map_mul, map_sub, map_inv₀, Complex.conj_ofNat, ← Complex.exp_conj, map_mul,
              Complex.conj_I, Complex.conj_ofReal]
            congr 2
            congr 1
            push_cast
            ring
        have hlin_S : ∀ (S : Finset (Fin q → Bool)) (y' : G → ℝ),
            (∑ u : F_big h, t_S h S u * y' u.1) =
              ∑ η ∈ S, s_η η * (∑ v : F, t v * y' (((T l) ^ (bitDot η h'))⁻¹ * v.1)) := by
          intro S y'
          dsimp [t_S]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          change (∑ v ∈ F.attach, ∑ u ∈ (F_big h).attach,
              (if ((T l) ^ (bitDot η h'))⁻¹ * v.1 = u.1 then s_η η * t v else 0) * y' u.1) =
            ∑ v ∈ (Finset.univ : Finset F), s_η η * (t v * y' (((T l) ^ (bitDot η h'))⁻¹ * v.1))
          rw [Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hmem : ((T l) ^ (bitDot η h'))⁻¹ * v.1 ∈ F_big h :=
            Finset.mem_biUnion.mpr ⟨η, Finset.mem_univ η, Finset.mem_image_of_mem _ v.2⟩
          let u₀ : F_big h := ⟨((T l) ^ (bitDot η h'))⁻¹ * v.1, hmem⟩
          have hite_rw : ∀ u ∈ (F_big h).attach,
              (if ((T l) ^ (bitDot η h'))⁻¹ * v.1 = u.1 then s_η η * t v else 0) * y' u.1 =
                if u = u₀ then s_η η * (t v * y' u₀.1) else 0 := by
            intro u _
            by_cases hu : u = u₀
            · subst hu; simp [u₀, mul_assoc]
            · have hne_val : ((T l) ^ (bitDot η h'))⁻¹ * v.1 ≠ u.1 :=
                fun h => hu (Subtype.ext h.symm)
              simp [hu, hne_val]
          rw [Finset.sum_congr rfl hite_rw]
          simp [Finset.mem_attach, u₀]
        have hB_exp : ∀ y' : G → ℝ,
            B_x h' y' =
              ∑ S : Finset (Fin q → Bool),
                coeff_S S *
                  Complex.exp (Complex.I *
                    ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ)) := by
          intro y'
          dsimp only [B_x]
          rw [Finset.prod_congr rfl fun η _ => hfactor_η η y']
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          simp_rw [sub_eq_add_neg]
          rw [Finset.prod_add, Finset.mul_sum]
          simp only [Finset.powerset_univ]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only [coeff_S]
          have hexp_prod :
              (∏ η ∈ S, Complex.exp (Complex.I *
                ((s_η η * (∑ u : F, t u * y' (((T l) ^ (bitDot η h'))⁻¹ * u.1)) : ℝ) : ℂ))) =
              Complex.exp (Complex.I * ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ)) := by
            rw [← Complex.exp_sum, hlin_S S y']
            congr 1; push_cast; rw [Finset.mul_sum]
          rw [hexp_prod]
          have hc : Sᶜ = (Finset.univ : Finset (Fin q → Bool)) \ S := by ext; simp
          rw [hc]
          ring
        have hμ_exp : μ_x h' =
            ∑ S : Finset (Fin q → Bool),
              coeff_S S *
                ∫ y', Complex.exp (Complex.I *
                  ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ)) ∂μ_φ := by
          dsimp [μ_x]
          simp_rw [hB_exp]
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun S _ => integral_const_mul _ _
          · intro S _
            have hm : Measurable (fun y' : G → ℝ =>
                Complex.exp (Complex.I * ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ))) :=
              Complex.continuous_exp.measurable.comp (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp
                  (Finset.measurable_sum _ fun u _ =>
                    measurable_const.mul (measurable_pi_apply u.1))))
            refine (Integrable.of_bound hm.aestronglyMeasurable 1
              (ae_of_all _ fun y' => ?_)).const_mul _
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [hB_exp y, hμ_exp]
        symm
        calc (∑ S : Finset (Fin q → Bool),
              coeff_S S * ∫ y', Complex.exp (Complex.I *
                ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ)) ∂μ_φ) +
            ∑ S : Finset (Fin q → Bool),
              (2 * coeff_S S) * centeredGaussianExp μ_φ (F_big h) (t_S h S) y
            = ∑ S : Finset (Fin q → Bool),
                (coeff_S S * ∫ y', Complex.exp (Complex.I *
                  ((∑ u : F_big h, t_S h S u * y' u.1 : ℝ) : ℂ)) ∂μ_φ +
                 (2 * coeff_S S) * centeredGaussianExp μ_φ (F_big h) (t_S h S) y) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ S : Finset (Fin q → Bool),
                coeff_S S * Complex.exp (Complex.I *
                  ((∑ u : F_big h, t_S h S u * y u.1 : ℝ) : ℂ)) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              unfold centeredGaussianExp
              ring
      have hM_tendsto : Tendsto
          (fun H : ℕ => ((H : ℝ) ^ q)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖μ_x (fun i => (h i : ℤ))‖)
          atTop (𝓝 0) := by
        have hm_q : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
        have hcard_eq : Fintype.card (Fin q → Bool) = 2 * 2 ^ (q - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          cases q with
          | zero => omega
          | succ q' => simp [pow_succ']
        let eVq : (Fin q → Bool) ≃ Fin (2 * 2 ^ (q - 1)) :=
          Fintype.equivFinOfCardEq hcard_eq
        have hpoly_q : ∀ v v' : Fin (2 * 2 ^ (q - 1)), v ≠ v' →
            HasMalcevPoly MC (fun x : Fin q → ℤ =>
              (T l) ^ (bitDot (eVq.symm v) x) * ((T l) ^ (bitDot (eVq.symm v') x))⁻¹) := by
          intro v v' _
          refine HasMalcevPoly.mul ?_ (HasMalcevPoly.inv ?_)
          · refine HasMalcevPoly.zpow (hasMalcevPoly_const MC (T l))
              (∑ i : Fin q, if eVq.symm v i then MvPolynomial.X i else 0)
              (fun x => bitDot (eVq.symm v) x) fun x => ?_
            unfold bitDot; rw [map_sum]; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
          · refine HasMalcevPoly.zpow (hasMalcevPoly_const MC (T l))
              (∑ i : Fin q, if eVq.symm v' i then MvPolynomial.X i else 0)
              (fun x => bitDot (eVq.symm v') x) fun x => ?_
            unfold bitDot; rw [map_sum]; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        have hnonconst_q : ∀ v v' : Fin (2 * 2 ^ (q - 1)), v ≠ v' →
            ∃ x y : Fin q → ℤ,
              QuotientGroup.mk (s := MC.torSub)
                ((T l) ^ (bitDot (eVq.symm v) x) * ((T l) ^ (bitDot (eVq.symm v') x))⁻¹) ≠
              QuotientGroup.mk (s := MC.torSub)
                ((T l) ^ (bitDot (eVq.symm v) y) * ((T l) ^ (bitDot (eVq.symm v') y))⁻¹) := by
          intro v v' hne
          have hne_symm : eVq.symm v ≠ eVq.symm v' := fun h => hne (eVq.symm.injective h)
          have hex : ∃ i₀ : Fin q, eVq.symm v i₀ ≠ eVq.symm v' i₀ := by
            by_contra hall; push Not at hall; exact hne_symm (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          refine ⟨0, Pi.single i₀ 1, ?_⟩
          have h0 : bitDot (eVq.symm v) 0 = 0 ∧ bitDot (eVq.symm v') 0 = 0 := by
            unfold bitDot; simp
          rw [h0.1, h0.2]
          simp only [zpow_zero, inv_one, mul_one]
          intro hEq
          have : MC.torSub.Normal := MC.tor_normal
          have hmem_tor :
              (T l) ^ (bitDot (eVq.symm v) (Pi.single i₀ 1)) *
                ((T l) ^ (bitDot (eVq.symm v') (Pi.single i₀ 1)))⁻¹ ∈ MC.torSub := by
            have hEq' := hEq.symm
            rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
          have hfin : IsOfFinOrder
              ((T l) ^ (bitDot (eVq.symm v) (Pi.single i₀ 1)) *
                ((T l) ^ (bitDot (eVq.symm v') (Pi.single i₀ 1)))⁻¹) := by
            have hmem_set :
                (T l) ^ (bitDot (eVq.symm v) (Pi.single i₀ 1)) *
                  ((T l) ^ (bitDot (eVq.symm v') (Pi.single i₀ 1)))⁻¹ ∈ (MC.torSub : Set G) :=
              hmem_tor
            rwa [MC.tor_carrier] at hmem_set
          have hbd1 : bitDot (eVq.symm v) (Pi.single i₀ 1) = if eVq.symm v i₀ then 1 else 0 := by
            unfold bitDot; rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hbd2 : bitDot (eVq.symm v') (Pi.single i₀ 1) = if eVq.symm v' i₀ then 1 else 0 := by
            unfold bitDot; rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hbd1, hbd2] at hfin
          cases hb1 : eVq.symm v i₀ <;> cases hb2 : eVq.symm v' i₀
          · exact hi₀ (hb1.trans hb2.symm)
          · simp [hb1, hb2] at hfin; exact hTlinf hfin
          · simp [hb1, hb2] at hfin; exact hTlinf hfin
          · exact hi₀ (hb1.trans hb2.symm)
        obtain ⟨N₀, C₁, C₂, hN₀, hC₁, hC₂, hdecay_q⟩ :=
          avgSymBox_edgecover_decay h_malcev_c hG Sgen hSgen MC S₀ GS C_φ α hC hα hdecay
            (fun _ => 1) (fun _ => by simp) F t hm_q
            (fun v => bitWeight (eVq.symm v))
            (fun x v => (T l) ^ (bitDot (eVq.symm v) x))
            hpoly_q hnonconst_q
        have hJ_eq_μ : ∀ x : Fin q → ℤ,
            ‖∫ z : X₀ × (G → ℝ), (∏ v : Fin (2 * 2 ^ (q - 1)),
              conjPow (bitWeight (eVq.symm v))
                ((1 : ℂ) * centeredGaussianExp μ_φ F t
                  (GS.toMPSystem.act ((T l) ^ (bitDot (eVq.symm v) x)) z.2))) ∂(μ₀.prod μ_φ)‖ =
            ‖μ_x x‖ := by
          intro x
          simp only [one_mul]
          have h1 : (∫ z : X₀ × (G → ℝ), (∏ v : Fin (2 * 2 ^ (q - 1)),
              conjPow (bitWeight (eVq.symm v))
                (centeredGaussianExp μ_φ F t
                  (GS.toMPSystem.act ((T l) ^ (bitDot (eVq.symm v) x)) z.2))) ∂(μ₀.prod μ_φ)) =
              (∫ _ : X₀, (1 : ℂ) ∂μ₀) * ∫ y : G → ℝ, (∏ v : Fin (2 * 2 ^ (q - 1)),
                conjPow (bitWeight (eVq.symm v))
                  (centeredGaussianExp μ_φ F t
                    (GS.toMPSystem.act ((T l) ^ (bitDot (eVq.symm v) x)) y))) ∂μ_φ := by
            simpa using integral_prod_mul (μ := μ₀) (ν := μ_φ) (fun _ : X₀ => (1 : ℂ))
              (fun y : G → ℝ => ∏ v : Fin (2 * 2 ^ (q - 1)),
                conjPow (bitWeight (eVq.symm v))
                  (centeredGaussianExp μ_φ F t
                    (GS.toMPSystem.act ((T l) ^ (bitDot (eVq.symm v) x)) y)))
          rw [h1]
          simp only [integral_const, probReal_univ, one_smul, one_mul]
          congr 1
          dsimp [μ_x, B_x]
          congr 1; ext y
          exact Equiv.prod_comp eVq.symm
            (fun η => conjPow (bitWeight η)
              (centeredGaussianExp μ_φ F t (GS.toMPSystem.act ((T l) ^ (bitDot η x)) y)))
        have hdom_tendsto : Tendsto
            (fun H : ℕ => ((2 : ℝ) ^ q) *
              (C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)) +
                C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2)))
            atTop (𝓝 0) := by
          have ht1 : Tendsto
              (fun H : ℕ => C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)))
              atTop (𝓝 0) := by
            have hexp : 0 < ((2 ^ (q - 1) : ℕ) : ℝ) * α := mul_pos (by positivity) hα
            have hrp : Tendsto (fun x : ℝ => x ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)))
                atTop (𝓝 0) := by simpa using tendsto_rpow_neg_atTop hexp
            simpa using (hrp.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C₁
          have ht2 : Tendsto (fun H : ℕ => C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
            have hrp : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
              have : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by ring
              rw [this]
              exact tendsto_rpow_neg_atTop (by norm_num)
            simpa using (hrp.comp tendsto_natCast_atTop_atTop).const_mul C₂
          simpa using (ht1.add ht2).const_mul ((2 : ℝ) ^ q)
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun H =>
            mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg H) q))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          ?_ hdom_tendsto
        filter_upwards [Filter.eventually_ge_atTop N₀] with H hH
        have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
        have hsum_inj :
            (∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖μ_x (fun i => (h i : ℤ))‖) ≤
            ∑ x ∈ Fintype.piFinset (fun _ : Fin q => symBox H), ‖μ_x x‖ := by
          let emb : (Fin q → ℕ) ↪ (Fin q → ℤ) :=
            ⟨fun h i => (h i : ℤ), fun h₁ h₂ hEq => funext fun i => Int.ofNat.inj (congrFun hEq i)⟩
          have hmap := Finset.sum_map
            (Fintype.piFinset (fun _ : Fin q => Finset.range H)) emb (fun x => ‖μ_x x‖)
          have hmap' : (∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖μ_x (fun i => (h i : ℤ))‖) =
              ∑ x ∈ (Fintype.piFinset (fun _ : Fin q => Finset.range H)).map emb, ‖μ_x x‖ :=
            hmap.symm
          rw [hmap']
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨h, hh, rfl⟩
          rw [Fintype.mem_piFinset] at hh ⊢
          intro i
          have hi := Finset.mem_range.mp (hh i)
          change (h i : ℤ) ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ)
          rw [Finset.mem_Ioo]
          have hH_pos_nat : 0 < H := by omega
          have h1 : -(H : ℤ) < 0 := by omega
          have h2 : (0 : ℤ) ≤ (h i : ℤ) := Int.natCast_nonneg (h i)
          have h3 : (h i : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hi
          exact ⟨lt_of_lt_of_le h1 h2, h3⟩
        have hH1_R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
        have hbox_le : ((2 * (H : ℝ) - 1) ^ q) ≤ ((2 : ℝ) ^ q) * ((H : ℝ) ^ q) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith) (by linarith) q
        have hdq := (hdecay_q H hH).1
        dsimp only [SY, prodMPSystem] at hdq
        simp_rw [hJ_eq_μ] at hdq
        unfold avgSymBox at hdq
        have hbox_pos : 0 < (2 * (H : ℝ) - 1) ^ q := pow_pos (by linarith) q
        have hsum_le : ∑ x ∈ Fintype.piFinset (fun _ : Fin q => symBox H), ‖μ_x x‖ ≤
            ((2 * (H : ℝ) - 1) ^ q) *
              (C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)) +
                C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2)) := by
          have := mul_le_mul_of_nonneg_left hdq hbox_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hbox_pos.ne', one_mul] at this
        have hrhs_nn : 0 ≤ C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)) +
            C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2) :=
          add_nonneg
            (mul_nonneg hC₁.le (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))) _))
            (mul_nonneg hC₂.le (Real.rpow_nonneg hH_pos.le _))
        calc ((H : ℝ) ^ q)⁻¹ *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                ‖μ_x (fun i => (h i : ℤ))‖
            ≤ ((H : ℝ) ^ q)⁻¹ *
                (((2 : ℝ) ^ q * (H : ℝ) ^ q) *
                  (C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)) +
                    C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hH_pos.le q))
              exact hsum_inj.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hbox_le hrhs_nn))
          _ = ((2 : ℝ) ^ q) *
                (C₁ * (Real.log (H : ℝ)) ^ (-(((2 ^ (q - 1) : ℕ) : ℝ) * α)) +
                  C₂ * (H : ℝ) ^ (-(1 : ℝ) / 2)) := by
              have hHq_ne : ((H : ℝ) ^ q) ≠ 0 := (pow_pos hH_pos q).ne'
              field_simp [hHq_ne]
      filter_upwards [hae_rem] with z hz
      unfold SatisfiesHKCondition
      let Φ_HK (H N : ℕ) : ℝ :=
        ((H : ℝ) ^ q)⁻¹ *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖((N : ℂ))⁻¹ *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ η : Fin q → Bool,
                  conjPow (bitWeight η)
                    (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖
      let M_H (H : ℕ) : ℝ :=
        ((H : ℝ) ^ q)⁻¹ *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖μ_x (fun i => (h i : ℤ))‖
      refine squeeze_zero' ?_ ?_ hM_tendsto
      · filter_upwards [Filter.eventually_ge_atTop 1] with H hH
        have hnn : ∀ N : ℕ, 0 ≤ Φ_HK H N := fun N =>
          mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg H) q))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (Φ_HK H) := by
          refine ⟨1, Filter.eventually_map.mpr ?_⟩
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          dsimp [Φ_HK]
          have hterm_le : ∀ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ η : Fin q → Bool,
                  conjPow (bitWeight η)
                    (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖ ≤ 1 := by
            intro h _
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hs : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ η : Fin q → Bool,
                  conjPow (bitWeight η)
                    (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖ ≤ (N : ℝ) := by
              calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                      ‖∏ η : Fin q → Bool,
                        conjPow (bitWeight η)
                          (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
                    Finset.sum_le_sum fun n _ => by
                      refine prod_norm_le_one _ _ fun η _ => ?_
                      rw [norm_conjPow]
                      unfold orbitProd
                      exact prod_norm_le_one _ _ fun m _ => hgb m _
                _ = (N : ℝ) := by
                    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
                    have : ((N : ℤ) + 1 - 1).toNat = N := by omega
                    rw [this]
            exact (inv_mul_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))).mpr
              (by simpa using hs)
          have hcardH : (Fintype.piFinset (fun _ : Fin q => Finset.range H)).card = H ^ q := by
            simp
          calc ((H : ℝ) ^ q)⁻¹ *
                ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                  ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    ∏ η : Fin q → Bool,
                      conjPow (bitWeight η)
                        (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖
              ≤ ((H : ℝ) ^ q)⁻¹ *
                  ∑ _ ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H), (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
                  (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg H) q))
            _ = 1 := by
                rw [Finset.sum_const, hcardH, nsmul_eq_mul, mul_one]
                push_cast
                exact inv_mul_cancel₀ (pow_pos (by exact_mod_cast hH : (0 : ℝ) < (H : ℝ)) q).ne'
        exact le_limsup_of_le hbdd fun b hb => by
          obtain ⟨N, hN⟩ := hb.exists
          exact (hnn N).trans hN
      · filter_upwards [Filter.eventually_ge_atTop 1] with H _
        have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (Φ_HK H) :=
          ⟨0, fun b hb => by
            obtain ⟨N, hN⟩ := (Filter.eventually_map.mp hb).exists
            exact (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg H) q))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hN⟩
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hrem_tend : ∀ h : Fin q → ℕ,
            Tendsto (fun N : ℕ =>
              ∑ S : Finset (Fin q → Bool),
                ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖)
              atTop (𝓝 0) := by
          intro h
          refine tendsto_sum_zero _ _ fun S _ => ?_
          simpa using ((hz h S).norm).const_mul ‖2 * coeff_S S‖
        have hsum_rem_tend : Tendsto (fun N : ℕ =>
            ((H : ℝ) ^ q)⁻¹ *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                ∑ S : Finset (Fin q → Bool),
                  ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ =>
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                ∑ S : Finset (Fin q → Bool),
                  ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖)
              atTop (𝓝 0) := by
            exact tendsto_sum_zero _ _ fun h _ => hrem_tend h
          simpa using h1.const_mul (((H : ℝ) ^ q)⁻¹)
        refine limsup_le_of_le hcobdd ?_
        filter_upwards [Filter.eventually_ge_atTop 1,
          hsum_rem_tend.eventually (gt_mem_nhds hε)] with N hN hrem_lt
        have hpt_h : ∀ h : Fin q → ℕ,
            ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ η : Fin q → Bool,
                conjPow (bitWeight η)
                  (orbitProd SY T g z (n + bitDot η (fun i => (h i : ℤ))))‖ ≤
            ‖μ_x (fun i => (h i : ℤ))‖ +
              ∑ S : Finset (Fin q → Bool),
                ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖ := by
          intro h
          let h' : Fin q → ℤ := fun i => (h i : ℤ)
          let P0 (n : ℤ) : ℂ :=
            A_h h (S₀.act ((T l) ^ n) z.1) *
              ∏ m ∈ (Finset.univ : Finset (Fin k)).erase l,
                ∏ η : Fin q → Bool,
                  conjPow (bitWeight η) (g m (SY.act ((T m) ^ (bitDot η h')) (SY.act ((T m) ^ n) z)))
          have hP0_le1 : ∀ n : ℤ, ‖P0 n‖ ≤ 1 := by
            intro n; dsimp [P0]; rw [norm_mul]
            refine mul_le_one_of_nonneg (hA_bdd h _) (norm_nonneg _) ?_
            refine prod_norm_le_one _ _ fun m _ => ?_
            refine prod_norm_le_one _ _ fun η _ => ?_
            rw [norm_conjPow]; exact hgb m _
          have hn_id : ∀ n : ℤ,
              (∏ η : Fin q → Bool,
                conjPow (bitWeight η) (orbitProd SY T g z (n + bitDot η h'))) =
              μ_x h' * P0 n +
                ∑ S : Finset (Fin q → Bool),
                  (2 * coeff_S S) * orbitProd SY T (g_Sh h S) z n := by
            intro n
            unfold orbitProd
            simp_rw [conjPow_prod]
            rw [Finset.prod_comm]
            have hact_add : ∀ (m : Fin k) (d_z : ℤ),
                SY.act ((T m) ^ (n + d_z)) z = SY.act ((T m) ^ d_z) (SY.act ((T m) ^ n) z) := by
              intro m d_z; rw [add_comm n d_z, zpow_add, SY.act_mul]
            simp_rw [hact_add]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
            have hl_fac :
                (∏ η : Fin q → Bool,
                  conjPow (bitWeight η)
                    (g l (SY.act ((T l) ^ (bitDot η h')) (SY.act ((T l) ^ n) z)))) =
                A_h h (S₀.act ((T l) ^ n) z.1) *
                  B_x h' (GS.toMPSystem.act ((T l) ^ n) z.2) := by
              simp_rw [hgl]
              dsimp [SY, prodMPSystem, A_h, B_x]
              simp_rw [conjPow_mul]
              exact Finset.prod_mul_distrib
            rw [hl_fac, hB_decomp h (GS.toMPSystem.act ((T l) ^ n) z.2), mul_add, add_mul]
            congr 1
            · dsimp [P0]; ring
            · rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ (fun m => g_Sh h S m (SY.act ((T m) ^ n) z))
                (Finset.mem_univ l)]
              have hl_S : g_Sh h S l (SY.act ((T l) ^ n) z) =
                  A_h h (S₀.act ((T l) ^ n) z.1) *
                    centeredGaussianExp μ_φ (F_big h) (t_S h S)
                      (GS.toMPSystem.act ((T l) ^ n) z.2) := by
                simp [g_Sh, SY, prodMPSystem]
              have hne_S :
                  (∏ m ∈ (Finset.univ : Finset (Fin k)).erase l,
                    g_Sh h S m (SY.act ((T m) ^ n) z)) =
                  (∏ m ∈ (Finset.univ : Finset (Fin k)).erase l,
                    ∏ η : Fin q → Bool,
                      conjPow (bitWeight η)
                        (g m (SY.act ((T m) ^ (bitDot η h')) (SY.act ((T m) ^ n) z)))) := by
                refine Finset.prod_congr rfl fun m hm => ?_
                have hne : m ≠ l := Finset.ne_of_mem_erase hm
                dsimp [g_Sh]
                split_ifs with hml
                · exact absurd hml hne
                · rfl
              rw [hl_S, hne_S]; ring
          simp_rw [show (fun i : Fin q => (h i : ℤ)) = h' from rfl, hn_id]
          rw [Finset.sum_add_distrib, mul_add]
          have hfirst_le :
              ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), μ_x h' * P0 n‖ ≤ ‖μ_x h'‖ := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ))⁻¹, mul_assoc, norm_mul]
            have hP_avg : ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), P0 n‖ ≤ 1 := by
              rw [norm_mul, norm_inv, Complex.norm_natCast]
              have hs : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), P0 n‖ ≤ (N : ℝ) := by
                calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), P0 n‖
                    ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖P0 n‖ := norm_sum_le _ _
                  _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
                      Finset.sum_le_sum fun n _ => hP0_le1 n
                  _ = (N : ℝ) := by
                      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
                      have : ((N : ℤ) + 1 - 1).toNat = N := by omega
                      rw [this]
              exact (inv_mul_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))).mpr
                (by simpa using hs)
            exact (mul_le_mul_of_nonneg_left hP_avg (norm_nonneg _)).trans (mul_one _).le
          have hsec_eq :
              ((N : ℂ))⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ S : Finset (Fin q → Bool),
                  (2 * coeff_S S) * orbitProd SY T (g_Sh h S) z n) =
              ∑ S : Finset (Fin q → Bool),
                (2 * coeff_S S) * ergAvg N (orbitProd SY T (g_Sh h S) z) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ))⁻¹, mul_assoc]
            rfl
          rw [hsec_eq]
          refine (norm_add_le _ _).trans (add_le_add hfirst_le ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
          rw [norm_mul]
        calc Φ_HK H N
            ≤ ((H : ℝ) ^ q)⁻¹ *
                ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                  (‖μ_x (fun i => (h i : ℤ))‖ +
                    ∑ S : Finset (Fin q → Bool),
                      ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hpt_h h)
                (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg H) q))
          _ = M_H H +
                ((H : ℝ) ^ q)⁻¹ *
                  ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                    ∑ S : Finset (Fin q → Bool),
                      ‖2 * coeff_S S‖ * ‖ergAvg N (orbitProd SY T (g_Sh h S) z)‖ := by
              rw [Finset.sum_add_distrib, mul_add]
          _ ≤ M_H H + ε := add_le_add le_rfl hrem_lt.le
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · filter_upwards [hq_ae q hq] with z hz _
      exact hz
    · exact ae_of_all _ fun _ h => absurd h hq
  have hLinearSpan :
      ∀ (g : Fin k → X₀ × (G → ℝ) → ℂ)
        (m : ℕ) (c_vec : Fin m → ℂ) (a_vec : Fin m → X₀ → ℂ)
        (F_vec : Fin m → Finset G) (t_vec : ∀ i : Fin m, F_vec i → ℝ),
        (∀ r, r ≠ l → Measurable (g r) ∧ ∀ z, ‖g r z‖ ≤ 1) →
        (∀ i, Measurable (a_vec i)) →
        (∀ i x₀, ‖a_vec i x₀‖ ≤ 1) →
        (∀ z, g l z = ∑ i : Fin m, c_vec i *
          (a_vec i z.1 * centeredGaussianExp μ_φ (F_vec i) (t_vec i) z.2)) →
        (∀ᵐ z ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N => gowersNorm q N (orbitProd SY T g z)) atTop (𝓝 0)) ∧
        (HostKraNilsequenceCriterion →
          ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
            Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T g z)) atTop (𝓝 0)) ∧
        ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
          ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
            ∀ᵐ z ∂(μ₀.prod μ_φ),
              Tendsto (fun N => weightedErgAvg N w (orbitProd SY T g z)) atTop (𝓝 0)) := by
    intro g m c_vec a_vec F_vec t_vec hg_other ha_m ha_b hgl_sum
    let u_phase (i : Fin m) : ℂ := if c_vec i = 0 then 0 else c_vec i / (‖c_vec i‖ : ℂ)
    let a'_vec (i : Fin m) : X₀ → ℂ := fun x₀ => u_phase i * a_vec i x₀
    have hu_norm : ∀ i, ‖u_phase i‖ ≤ 1 := by
      intro i; dsimp [u_phase]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
    have hc_eq : ∀ i, (‖c_vec i‖ : ℂ) * u_phase i = c_vec i := by
      intro i; dsimp [u_phase]
      split_ifs with h0
      · simp [h0]
      · have hne : (‖c_vec i‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        exact mul_div_cancel₀ _ hne
    let g_i (i : Fin m) : Fin k → X₀ × (G → ℝ) → ℂ := fun r z =>
      if r = l then a'_vec i z.1 * centeredGaussianExp μ_φ (F_vec i) (t_vec i) z.2
      else g r z
    have hgi_m : ∀ i r, Measurable (g_i i r) := by
      intro i r; dsimp [g_i]
      split_ifs with hrl
      · exact ((measurable_const.mul (ha_m i)).comp measurable_fst).mul
          ((EdgeCover.measurable_centeredGaussianExp _ _ _).comp measurable_snd)
      · exact (hg_other r hrl).1
    have hgi_b : ∀ i r z, ‖g_i i r z‖ ≤ 1 := by
      intro i r z; dsimp [g_i]
      split_ifs with hrl
      · rw [norm_mul, norm_mul]
        exact mul_le_one_of_nonneg (mul_le_one_of_nonneg (hu_norm i) (norm_nonneg _) (ha_b i z.1))
          (norm_nonneg _) (EdgeCover.norm_centeredGaussianExp_le_one (μ := μ_φ) _ _ z.2)
      · exact (hg_other r hrl).2 z
    have horb_sum : ∀ z n,
        orbitProd SY T g z n =
          ∑ i : Fin m, ((‖c_vec i‖ : ℝ) : ℂ) * orbitProd SY T (g_i i) z n := by
      intro z n
      unfold orbitProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hgl_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun r => g_i i r (SY.act ((T r) ^ n) z))
        (Finset.mem_univ l)]
      have hl_eq : g_i i l (SY.act ((T l) ^ n) z) =
          a'_vec i (SY.act ((T l) ^ n) z).1 *
            centeredGaussianExp μ_φ (F_vec i) (t_vec i) (SY.act ((T l) ^ n) z).2 := by
        simp [g_i]
      have hne_eq :
          (∏ r ∈ (Finset.univ : Finset (Fin k)).erase l,
            g_i i r (SY.act ((T r) ^ n) z)) =
          (∏ r ∈ (Finset.univ : Finset (Fin k)).erase l,
            g r (SY.act ((T r) ^ n) z)) :=
        Finset.prod_congr rfl fun r hr => by simp [g_i, Finset.ne_of_mem_erase hr]
      rw [hl_eq, hne_eq]; dsimp [a'_vec]
      calc c_vec i * (a_vec i (SY.act ((T l) ^ n) z).1 *
              centeredGaussianExp μ_φ (F_vec i) (t_vec i) (SY.act ((T l) ^ n) z).2) *
              (∏ r ∈ (Finset.univ : Finset (Fin k)).erase l, g r (SY.act ((T r) ^ n) z))
          = ((‖c_vec i‖ : ℂ) * u_phase i) * (a_vec i (SY.act ((T l) ^ n) z).1 *
              centeredGaussianExp μ_φ (F_vec i) (t_vec i) (SY.act ((T l) ^ n) z).2) *
              (∏ r ∈ (Finset.univ : Finset (Fin k)).erase l, g r (SY.act ((T r) ^ n) z)) := by
            rw [hc_eq i]
        _ = _ := by ring
    have hw_avg_sum : ∀ (w : ℤ → ℂ) (N : ℕ) (z : X₀ × (G → ℝ)),
        weightedErgAvg N w (orbitProd SY T g z) =
          ∑ i : Fin m, ((‖c_vec i‖ : ℝ) : ℂ) * weightedErgAvg N w (orbitProd SY T (g_i i) z) := by
      intro w N z
      have h_in : ∀ n : ℤ, w n * orbitProd SY T g z n =
          ∑ i : Fin m, ((‖c_vec i‖ : ℝ) : ℂ) * (w n * orbitProd SY T (g_i i) z n) := by
        intro n; rw [horb_sum z n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      unfold weightedErgAvg
      simp_rw [h_in]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ))⁻¹, mul_assoc]
    have hae_s1 : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (i : Fin m) (q : ℕ), 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd SY T (g_i i) z)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun i =>
        (hStep1 (g_i i) (a'_vec i) (F_vec i) (t_vec i)
          (hgi_m i) (hgi_b i) (measurable_const.mul (ha_m i))
          (fun x₀ => by rw [norm_mul]; exact mul_le_one_of_nonneg (hu_norm i) (norm_nonneg _) (ha_b i x₀))
          (fun _ => by simp [g_i])).1
    have hae_s2 : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (i : Fin m) (q : ℕ), 1 ≤ q →
        SatisfiesHKCondition q (orbitProd SY T (g_i i) z) :=
      ae_all_iff.mpr fun i =>
        hStep2 (g_i i) (a'_vec i) (F_vec i) (t_vec i)
          (hgi_m i) (hgi_b i) (measurable_const.mul (ha_m i))
          (fun x₀ => by rw [norm_mul]; exact mul_le_one_of_nonneg (hu_norm i) (norm_nonneg _) (ha_b i x₀))
          (fun _ => by simp [g_i])
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hae_s1] with z hz q hq
      have hdom : Tendsto
          (fun N => ∑ i : Fin m, ‖c_vec i‖ * gowersNorm q N (orbitProd SY T (g_i i) z))
          atTop (𝓝 0) := by
        exact tendsto_sum_zero _ _ fun i _ => by simpa using (hz i q hq).const_mul ‖c_vec i‖
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => gowersNorm_nonneg _ _ _) ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hrw : gowersNorm q N (orbitProd SY T g z) =
          gowersNorm q N (fun n => ∑ i : Fin m,
            ((‖c_vec i‖ : ℝ) : ℂ) * orbitProd SY T (g_i i) z n) := by
        congr 1; ext n; exact horb_sum z n
      rw [hrw]
      refine (gowersNorm_finset_sum_le h_gowers_a Finset.univ hq hN _).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [gowersNorm_const_real_mul q N (norm_nonneg (c_vec i))]
    · intro hHK
      filter_upwards [hae_s2] with z hz d₀ ψ hψ
      simp_rw [hw_avg_sum ψ]
      refine tendsto_sum_zero _ _ fun i _ => ?_
      have horb_b : ∀ n : ℤ, ‖orbitProd SY T (g_i i) z n‖ ≤ 1 := fun n => by
        unfold orbitProd; exact prod_norm_le_one _ _ fun r _ => hgi_b i r _
      have ht := h_gowers_d hHK (q := d₀ + 1) (by omega)
        (orbitProd SY T (g_i i) z) horb_b (hz i (d₀ + 1) (by omega)) ψ (by simpa using hψ)
      simpa using ht.const_mul ((‖c_vec i‖ : ℂ))
    · intro hα_gt w hw
      have hae_w : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ i : Fin m,
          Tendsto (fun N => weightedErgAvg N w (orbitProd SY T (g_i i) z)) atTop (𝓝 0) :=
        ae_all_iff.mpr fun i =>
          (hStep1 (g_i i) (a'_vec i) (F_vec i) (t_vec i)
            (hgi_m i) (hgi_b i) (measurable_const.mul (ha_m i))
            (fun x₀ => by rw [norm_mul]; exact mul_le_one_of_nonneg (hu_norm i) (norm_nonneg _) (ha_b i x₀))
            (fun _ => by simp [g_i])).2 hα_gt w hw
      filter_upwards [hae_w] with z hz
      simp_rw [hw_avg_sum w]
      exact tendsto_sum_zero _ _ fun i _ => by simpa using (hz i).const_mul ((‖c_vec i‖ : ℂ))
  choose C_m hCm using hfb
  let M_m : Fin k → ℝ := fun m => max 1 (C_m m)
  have hMm_pos : ∀ m, 0 < M_m m := fun m => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let f' : Fin k → X₀ × (G → ℝ) → ℂ := fun m z => ((M_m m : ℂ))⁻¹ * f m z
  have hf'_m : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hfm m)
  have hf'_b : ∀ m z, ‖f' m z‖ ≤ 1 := fun m z => by
    dsimp [f']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hMm_pos m)]
    exact (inv_mul_le_iff₀ (hMm_pos m)).mpr (by rw [mul_one]; exact (hCm m z).trans (le_max_right 1 _))
  have hfl'0 : (μ₀.prod μ_φ)[f' l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0 := by
    have hsmul : f' l = ((M_m l : ℂ))⁻¹ • f l := rfl
    rw [hsmul]
    filter_upwards [condExp_smul (((M_m l : ℂ))⁻¹) (f l)
      (MeasurableSpace.comap Prod.fst inferInstance), hfl0] with z hz1 hz2
    simp [hz1, hz2]
  have happrox_seq : ∀ j : ℕ,
      ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → X₀ → ℂ)
        (F : Fin m → Finset G) (t : ∀ i : Fin m, F i → ℝ),
        (∀ i, Measurable (a i)) ∧ (∀ i x₀, ‖a i x₀‖ ≤ 1) ∧
        ∫ z, ‖f' l z - ∑ i : Fin m, c i *
          (a i z.1 * centeredGaussianExp μ_φ (F i) (t i) z.2)‖ ∂(μ₀.prod μ_φ) < ((4 : ℝ) ^ j)⁻¹ :=
    fun j => approx_centered_gaussian_tensors (hf'_m l) ⟨1, hf'_b l⟩ hfl'0 _ (by positivity)
  choose m_j c_j a_j F_j t_j ha_jm ha_jb herr_j using happrox_seq
  let P_j (j : ℕ) : X₀ × (G → ℝ) → ℂ := fun z =>
    ∑ i : Fin (m_j j), c_j j i *
      (a_j j i z.1 * centeredGaussianExp μ_φ (F_j j i) (t_j j i) z.2)
  have hPj_m : ∀ j, Measurable (P_j j) := fun j =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((ha_jm j i).comp measurable_fst).mul
        ((EdgeCover.measurable_centeredGaussianExp _ _ _).comp measurable_snd))
  have hPj_int : ∀ j, Integrable (P_j j) (μ₀.prod μ_φ) := fun j =>
    integrable_finsetSum _ fun i _ => by
      have hm := ((ha_jm j i).comp measurable_fst).mul
        ((EdgeCover.measurable_centeredGaussianExp (μ := μ_φ) (F_j j i) (t_j j i)).comp measurable_snd)
      refine (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).const_mul _
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul]
      exact mul_le_one_of_nonneg (ha_jb j i z.1) (norm_nonneg _)
        (EdgeCover.norm_centeredGaussianExp_le_one (μ := μ_φ) _ _ z.2)
  have hf'l_int : Integrable (f' l) (μ₀.prod μ_φ) :=
    Integrable.of_bound (hf'_m l).aestronglyMeasurable 1 (ae_of_all _ (hf'_b l))
  have hae_orb : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ))⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖) ≤ ε :=
    ae_orbit_l1_error_small (SY.mp (T l)) (f' l) (hf'_m l) hf'l_int
      P_j hPj_m hPj_int (fun j => (herr_j j).le)
  let gP (j : ℕ) : Fin k → X₀ × (G → ℝ) → ℂ := Function.update f' l (P_j j)
  have hact_iter : ∀ (g₀ : G) (k₀ : ℕ) (z : X₀ × (G → ℝ)),
      SY.act (g₀ ^ k₀) z = (SY.act g₀)^[k₀] z := by
    intro g₀ k₀
    induction k₀ with
    | zero => intro z; simp [SY.act_one]
    | succ k₀ ih =>
        intro z
        rw [pow_succ', SY.act_mul, ih, Function.iterate_succ_apply']
  have horb_diff_le : ∀ (j : ℕ) (z : X₀ × (G → ℝ)) (n : ℤ), 1 ≤ n →
      ‖orbitProd SY T f' z n - orbitProd SY T (gP j) z n‖ ≤
        ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖ := by
    intro j z n hn
    unfold orbitProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ (fun m => gP j m (SY.act ((T m) ^ n) z))
        (Finset.mem_univ l)]
    have hother :
        (∏ m ∈ (Finset.univ : Finset (Fin k)).erase l, gP j m (SY.act ((T m) ^ n) z)) =
        (∏ m ∈ (Finset.univ : Finset (Fin k)).erase l, f' m (SY.act ((T m) ^ n) z)) :=
      Finset.prod_congr rfl fun m hm => by simp [gP, Finset.ne_of_mem_erase hm]
    rw [hother, ← sub_mul, norm_mul]
    have hprod_le :
        ‖∏ m ∈ (Finset.univ : Finset (Fin k)).erase l, f' m (SY.act ((T m) ^ n) z)‖ ≤ 1 := by
      exact prod_norm_le_one _ _ fun m _ => hf'_b m _
    have hn_nat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hl_eq : SY.act ((T l) ^ n) z = (SY.act (T l))^[n.toNat] z := by
      conv_lhs => rw [← hn_nat]
      rw [zpow_natCast, hact_iter]
    simp only [gP, Function.update_self, hl_eq]
    exact (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans (mul_one _).le
  have horb_scale : ∀ z n,
      orbitProd SY T f z n = ((∏ m : Fin k, M_m m : ℝ) : ℂ) * orbitProd SY T f' z n := by
    intro z n
    unfold orbitProd
    dsimp [f']
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    have hcancel : ((∏ m : Fin k, M_m m : ℝ) : ℂ) * (∏ m : Fin k, ((M_m m : ℂ))⁻¹) = 1 := by
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ => mul_inv_cancel₀ ?_
      exact Complex.ofReal_ne_zero.mpr (hMm_pos m).ne'
    rw [hcancel, one_mul]
  let S_prod : ℝ := ∏ m : Fin k, M_m m
  have hS_prod_nn : 0 ≤ S_prod := Finset.prod_nonneg fun m _ => (hMm_pos m).le
  have hspan_j : ∀ j : ℕ,
      (∀ᵐ z ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd SY T (gP j) z)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T (gP j) z)) atTop (𝓝 0)) ∧
      ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
        ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
          ∀ᵐ z ∂(μ₀.prod μ_φ),
            Tendsto (fun N => weightedErgAvg N w (orbitProd SY T (gP j) z)) atTop (𝓝 0)) :=
    fun j => hLinearSpan (gP j) (m_j j) (c_j j) (a_j j) (F_j j) (t_j j)
      (fun r hr => ⟨by simpa [gP, hr] using hf'_m r, fun z => by simpa [gP, hr] using hf'_b r z⟩)
      (ha_jm j) (ha_jb j) (fun z => by simp [gP, P_j])
  refine ⟨?_, ?_, ?_⟩
  · have hae_all_j : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (j q : ℕ), 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd SY T (gP j) z)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun j => (hspan_j j).1
    filter_upwards [hae_orb, hae_all_j] with z horb hPj_zero q hq
    have hf'_tend : Tendsto (fun N => gowersNorm q N (orbitProd SY T f' z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let K_q : ℝ := (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ))
      have hKq_pos : 0 < K_q ^ (2 ^ q - 1) := pow_pos (by dsimp [K_q]; positivity) _
      have hδpow_pos : 0 < δ ^ (2 ^ q) := pow_pos hδ _
      let ε₀ : ℝ := (δ ^ (2 ^ q)) / (4 * ((2 ^ q : ℕ) : ℝ))
      obtain ⟨j, hj⟩ := horb ε₀ (by dsimp [ε₀]; positivity)
      have hP_ev := (hPj_zero j q hq).eventually
        (Metric.ball_mem_nhds 0 (div_pos (half_pos hδpow_pos) hKq_pos))
      filter_upwards [Filter.eventually_ge_atTop 1, hP_ev] with N hN hPN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg _ _ _)] at hPN ⊢
      have horb_f'_1 : ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖orbitProd SY T f' z n‖ ≤ 1 := by
        intro n _ _
        unfold orbitProd; exact prod_norm_le_one _ _ fun m _ => hf'_b m _
      obtain ⟨hgb1, hgb2⟩ := h_gowers_b hN hq zero_le_one
        (orbitProd SY T f' z) (orbitProd SY T (gP j) z) horb_f'_1
      rw [mul_one] at hgb1
      have hl1_le : ((N : ℝ))⁻¹ *
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖orbitProd SY T f' z n - orbitProd SY T (gP j) z n‖) ≤ ε₀ := by
        refine (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n hn => horb_diff_le j z n (Finset.mem_Icc.mp hn).1)
          (inv_nonneg.mpr (Nat.cast_nonneg N))).trans (hj N hN)
      have hpow_lt : (gowersNorm q N (orbitProd SY T f' z)) ^ (2 ^ q) < δ ^ (2 ^ q) := by
        have ht1 : gowersNorm q N (orbitProd SY T (gP j) z) *
            (gowersNorm q N (orbitProd SY T f' z)) ^ (2 ^ q - 1) < (δ ^ (2 ^ q)) / 2 := by
          calc gowersNorm q N (orbitProd SY T (gP j) z) *
                (gowersNorm q N (orbitProd SY T f' z)) ^ (2 ^ q - 1)
              ≤ gowersNorm q N (orbitProd SY T (gP j) z) * K_q ^ (2 ^ q - 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hgb1 _) (gowersNorm_nonneg _ _ _)
            _ < ((δ ^ (2 ^ q) / 2) / (K_q ^ (2 ^ q - 1))) * K_q ^ (2 ^ q - 1) :=
                mul_lt_mul_of_pos_right hPN hKq_pos
            _ = (δ ^ (2 ^ q)) / 2 := div_mul_cancel₀ _ hKq_pos.ne'
        have ht2 : ((2 ^ q : ℕ) : ℝ) * (1 : ℝ) ^ (2 ^ q - 1) *
            (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖orbitProd SY T f' z n - orbitProd SY T (gP j) z n‖) < (δ ^ (2 ^ q)) / 2 := by
          rw [one_pow, mul_one]
          have h2q_pos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
          calc ((2 ^ q : ℕ) : ℝ) *
                (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ‖orbitProd SY T f' z n - orbitProd SY T (gP j) z n‖)
              ≤ ((2 ^ q : ℕ) : ℝ) * ε₀ := mul_le_mul_of_nonneg_left hl1_le h2q_pos.le
            _ = (δ ^ (2 ^ q)) / 4 := by dsimp [ε₀]; field_simp [h2q_pos.ne']
            _ < (δ ^ (2 ^ q)) / 2 := by linarith
        linarith
      by_contra hnot
      push Not at hnot
      exact absurd (pow_le_pow_left₀ hδ.le hnot (2 ^ q)) (not_le.mpr hpow_lt)
    have hscaled := hf'_tend.const_mul S_prod
    rw [mul_zero] at hscaled
    refine hscaled.congr fun N => ?_
    have hrw : orbitProd SY T f z = fun n => (S_prod : ℂ) * orbitProd SY T f' z n :=
      funext (horb_scale z)
    rw [hrw, gowersNorm_const_real_mul q N hS_prod_nn]
  · intro hHK
    have hae_all_j : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ (j d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T (gP j) z)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun j => (hspan_j j).2.1 hHK
    filter_upwards [hae_orb, hae_all_j] with z horb hPj_nil d₀ ψ hψ
    obtain ⟨B, hB_pos, hB⟩ := exists_bound_of_isNilsequence hψ
    have hf'_nil : Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T f' z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨j, hj⟩ := horb (δ / (4 * B)) (by positivity)
      have hP_ev := (hPj_nil j d₀ ψ hψ).eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
      filter_upwards [Filter.eventually_ge_atTop 1, hP_ev] with N hN hPN
      rw [dist_zero_right] at hPN ⊢
      have hdiff_le :
          ‖weightedErgAvg N ψ (orbitProd SY T f' z) -
            weightedErgAvg N ψ (orbitProd SY T (gP j) z)‖ ≤ δ / 4 := by
        unfold weightedErgAvg
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        have hs : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (ψ n * orbitProd SY T f' z n - ψ n * orbitProd SY T (gP j) z n)‖ ≤
            B * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖ := by
          calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ‖ψ n * (orbitProd SY T f' z n - orbitProd SY T (gP j) z n)‖ := by
                simp_rw [← mul_sub]; exact norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  B * ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖ :=
                Finset.sum_le_sum fun n hn => by
                  rw [norm_mul]
                  exact mul_le_mul (hB n) (horb_diff_le j z n (Finset.mem_Icc.mp hn).1)
                    (norm_nonneg _) hB_pos.le
            _ = _ := (Finset.mul_sum _ _ _).symm
        calc ((N : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                (ψ n * orbitProd SY T f' z n - ψ n * orbitProd SY T (gP j) z n)‖
            ≤ ((N : ℝ))⁻¹ * (B * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖) :=
              mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ = B * (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖) := by
              ring
          _ ≤ B * (δ / (4 * B)) := mul_le_mul_of_nonneg_left (hj N hN) hB_pos.le
          _ = δ / 4 := by field_simp [hB_pos.ne']
      have htri : ‖weightedErgAvg N ψ (orbitProd SY T f' z)‖ ≤
          ‖weightedErgAvg N ψ (orbitProd SY T f' z) -
            weightedErgAvg N ψ (orbitProd SY T (gP j) z)‖ +
          ‖weightedErgAvg N ψ (orbitProd SY T (gP j) z)‖ := by
        calc ‖weightedErgAvg N ψ (orbitProd SY T f' z)‖
            = ‖(weightedErgAvg N ψ (orbitProd SY T f' z) -
                weightedErgAvg N ψ (orbitProd SY T (gP j) z)) +
               weightedErgAvg N ψ (orbitProd SY T (gP j) z)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hscaled := hf'_nil.const_mul (S_prod : ℂ)
    rw [mul_zero] at hscaled
    refine hscaled.congr fun N => ?_
    change (S_prod : ℂ) * weightedErgAvg N ψ (orbitProd SY T f' z) =
      weightedErgAvg N ψ (orbitProd SY T f z)
    unfold weightedErgAvg
    rw [show orbitProd SY T f z = fun n => (S_prod : ℂ) * orbitProd SY T f' z n from
      funext (horb_scale z)]
    have h1 : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ψ n * ((S_prod : ℂ) * orbitProd SY T f' z n)) =
        (S_prod : ℂ) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ψ n * orbitProd SY T f' z n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [h1]
    ring
  · intro hα_gt w ⟨B₀, hB₀⟩
    let B : ℝ := max 1 B₀
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B₀)
    let w' : ℤ → ℂ := fun n => ((B : ℂ))⁻¹ * w n
    have hw'_b : ∀ n : ℤ, ‖w' n‖ ≤ 1 := fun n => by
      dsimp [w']
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos]
      exact (inv_mul_le_iff₀ hB_pos).mpr (by rw [mul_one]; exact (hB₀ n).trans (le_max_right 1 B₀))
    have hae_all_j : ∀ᵐ z ∂(μ₀.prod μ_φ), ∀ j : ℕ,
        Tendsto (fun N => weightedErgAvg N w' (orbitProd SY T (gP j) z)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun j => (hspan_j j).2.2 hα_gt w' hw'_b
    filter_upwards [hae_orb, hae_all_j] with z horb hPj_w
    have hf'_w : Tendsto (fun N => weightedErgAvg N w' (orbitProd SY T f' z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨j, hj⟩ := horb (δ / 4) (by positivity)
      have hP_ev := (hPj_w j).eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
      filter_upwards [Filter.eventually_ge_atTop 1, hP_ev] with N hN hPN
      rw [dist_zero_right] at hPN ⊢
      have hdiff_le :
          ‖weightedErgAvg N w' (orbitProd SY T f' z) -
            weightedErgAvg N w' (orbitProd SY T (gP j) z)‖ ≤ δ / 4 := by
        unfold weightedErgAvg
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        have hs : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (w' n * orbitProd SY T f' z n - w' n * orbitProd SY T (gP j) z n)‖ ≤
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖f' l ((SY.act (T l))^[n.toNat] z) - P_j j ((SY.act (T l))^[n.toNat] z)‖ := by
          calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ‖w' n * (orbitProd SY T f' z n - orbitProd SY T (gP j) z n)‖ := by
                simp_rw [← mul_sub]; exact norm_sum_le _ _
            _ ≤ _ := Finset.sum_le_sum fun n hn => by
                rw [norm_mul]
                exact (mul_le_mul (hw'_b n) (horb_diff_le j z n (Finset.mem_Icc.mp hn).1)
                  (norm_nonneg _) zero_le_one).trans (one_mul _).le
        exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg N))).trans (hj N hN)
      have htri : ‖weightedErgAvg N w' (orbitProd SY T f' z)‖ ≤
          ‖weightedErgAvg N w' (orbitProd SY T f' z) -
            weightedErgAvg N w' (orbitProd SY T (gP j) z)‖ +
          ‖weightedErgAvg N w' (orbitProd SY T (gP j) z)‖ := by
        calc ‖weightedErgAvg N w' (orbitProd SY T f' z)‖
            = ‖(weightedErgAvg N w' (orbitProd SY T f' z) -
                weightedErgAvg N w' (orbitProd SY T (gP j) z)) +
               weightedErgAvg N w' (orbitProd SY T (gP j) z)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hscaled := hf'_w.const_mul ((B : ℂ) * (S_prod : ℂ))
    rw [mul_zero] at hscaled
    refine hscaled.congr fun N => ?_
    change ((B : ℂ) * (S_prod : ℂ)) * weightedErgAvg N w' (orbitProd SY T f' z) =
      weightedErgAvg N w (orbitProd SY T f z)
    unfold weightedErgAvg
    rw [show orbitProd SY T f z = fun n => (S_prod : ℂ) * orbitProd SY T f' z n from
      funext (horb_scale z)]
    have hBne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    rw [← mul_assoc, mul_comm ((B : ℂ) * (S_prod : ℂ)) ((N : ℂ))⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [w']
    field_simp [hBne]


private lemma engelX_zero {G : Type*} [Group G] (U V : G) :
    ∀ j : ℕ, engelX U V j (0 : Fin (j + 1) → ℤ) = 1
  | 0 => by simp [engelX]
  | j + 1 => by
      change ⁅U ^ (0 : ℤ), engelX U V j 0⁆ = 1
      simp [engelX_zero U V j]

private lemma terminalEngelShift_zero {G : Type*} [Group G] (c : ℕ) (U V : G) :
    terminalEngelShift c U V (0 : Fin (engelLength c U V) → ℤ) = 1 := by
  classical
  unfold terminalEngelShift
  by_cases hcomm : Commute U V
  · simp [hcomm]
  · simp only [hcomm, ↓reduceDIte]
    by_cases hr : 1 ≤ engelLength c U V
    · simp only [hr, ↓reduceDIte]
      exact engelX_zero U V (engelLength c U V - 1)
    · simp [hr]

/-- Theorem 8(a) (Case I, `c`-step pairs): Product factor reduction on `Y = X₀ × X_φ`
for arbitrary logarithmic decay `α > 0`, and fixed bounded weights when `α > 2^{r-1}`. -/
theorem thm_gaussian_a_caseI_of.{u, v}
    (h_engel_a : StmtThmEngelA.{u, max u v})
    (h_engel_b : StmtThmEngelB.{u, max u v})
    (h_gowers_a : StmtLemGowersA)
    (h_gowers_b : StmtLemGowersB)
    (h_gowers_c : StmtLemGowersC)
    (h_gowers_d : StmtLemGowersD)
    (h_malcev_a : StmtLemMalcevA.{u})
    (h_malcev_c : StmtLemMalcevC.{u})
    {c : ℕ} {G : Type u} {X₀ : Type v} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (f₁ f₂ : X₀ × (G → ℝ) → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ y, ‖f₂ y‖ ≤ C)
    (hf₁0 : (μ₀.prod μ_φ)[f₁ | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) :
    let SY := prodMPSystem S₀ GS.toMPSystem
    (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y)))
        atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) ∧
    ((2 : ℝ) ^ ((engelLength c U V : ℤ) - 1) < α →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) := by
  obtain ⟨h₀, hh₀⟩ := hy
  have hUne1 : U ≠ 1 := fun h => hU (h ▸ IsOfFinOrder.one)
  have hUV : U ≠ V := by
    intro hEq
    subst hEq
    have h1 : terminalEngelShift c U U h₀ = 1 := by
      unfold terminalEngelShift
      simp
    exact hh₀ (h1 ▸ IsOfFinOrder.one)
  have hr1 : 1 ≤ engelLength c U V := by
    by_contra hlt
    have h1 : terminalEngelShift c U V h₀ = 1 := by
      classical
      unfold terminalEngelShift
      by_cases hcomm : Commute U V
      · exfalso
        have : engelLength c U V = 1 := by unfold engelLength; simp [hcomm]
        omega
      · simp [hcomm, hlt]
    exact hh₀ (h1 ▸ IsOfFinOrder.one)
  let T_pair : Fin 2 → G := ![U, V]
  let f_pair : Fin 2 → X₀ × (G → ℝ) → ℂ := ![f₁, f₂]
  let m_s (s : ℕ) : ℕ := 2 ^ (s + 1)
  have hcard_V : ∀ s : ℕ, Fintype.card ((Fin (s + 1) → Bool) × Bool) = 2 * m_s s := fun s => by
    simp [m_s, mul_comm 2 (2 ^ (s + 1))]
  let eV (s : ℕ) : ((Fin (s + 1) → Bool) × Bool) ≃ Fin (2 * m_s s) :=
    Fintype.equivFinOfCardEq (hcard_V s)
  let w_sign (s : ℕ) (ξ : Fin (2 * m_s s)) : ℕ :=
    bitWeight ((eV s).symm ξ).1 + if ((eV s).symm ξ).2 then 1 else 0
  let g_shift (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin (engelLength c U V) → ℤ)
      (ξ : Fin (2 * m_s s)) : G :=
    U ^ (bitDot ((eV s).symm ξ).1 v) *
      (if ((eV s).symm ξ).2 then terminalEngelShift c U V h else 1)
  have hpoly_y : ∀ (MC : MalcevCoords c G Sgen) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + engelLength c U V) → ℤ =>
        terminalEngelShift c U V (fun j => x (Fin.natAdd (s + 1) j))) := by
    intro MC s
    classical
    unfold terminalEngelShift
    by_cases hcomm : Commute U V
    · simp only [hcomm, ↓reduceDIte]
      exact HasMalcevPoly.zpow (hasMalcevPoly_const MC (U * V⁻¹))
        (MvPolynomial.X (Fin.natAdd (s + 1) ⟨0, by unfold engelLength; simp [hcomm]⟩))
        (fun x => x (Fin.natAdd (s + 1) ⟨0, by unfold engelLength; simp [hcomm]⟩))
        (fun _ => by simp)
    · simp only [hcomm, ↓reduceDIte, hr1]
      exact hasMalcevPoly_engelX MC U V (engelLength c U V - 1)
        (fun k => Fin.natAdd (s + 1) (Fin.cast (by omega) k))
  have hpoly : ∀ (MC : MalcevCoords c G Sgen) (s : ℕ) (ξ₁ ξ₂ : Fin (2 * m_s s)), ξ₁ ≠ ξ₂ →
      HasMalcevPoly MC (fun x : Fin ((s + 1) + engelLength c U V) → ℤ =>
        g_shift s (fun i => x (Fin.castAdd _ i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ₁ *
          (g_shift s (fun i => x (Fin.castAdd _ i))
            (fun j => x (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) := by
    intro MC s ξ₁ ξ₂ _
    have hg1 : ∀ ξ : Fin (2 * m_s s),
        HasMalcevPoly MC (fun x : Fin ((s + 1) + engelLength c U V) → ℤ =>
          g_shift s (fun i => x (Fin.castAdd _ i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ) := by
      intro ξ
      dsimp [g_shift]
      refine HasMalcevPoly.mul ?_ ?_
      · refine HasMalcevPoly.zpow (hasMalcevPoly_const MC U)
          (∑ i : Fin (s + 1), if ((eV s).symm ξ).1 i then
            MvPolynomial.X (Fin.castAdd (engelLength c U V) i) else 0)
          (fun x => bitDot ((eV s).symm ξ).1 (fun i => x (Fin.castAdd _ i)))
          fun x => ?_
        unfold bitDot; rw [map_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      · split_ifs
        · exact hpoly_y MC s
        · exact hasMalcevPoly_const MC 1
    exact (hg1 ξ₁).mul (hg1 ξ₂).inv
  have hnonconst : ∀ (MC : MalcevCoords c G Sgen) (s : ℕ) (ξ₁ ξ₂ : Fin (2 * m_s s)), ξ₁ ≠ ξ₂ →
      ∃ x y : Fin ((s + 1) + engelLength c U V) → ℤ,
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => x (Fin.castAdd _ i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ₁ *
            (g_shift s (fun i => x (Fin.castAdd _ i))
              (fun j => x (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) ≠
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => y (Fin.castAdd _ i)) (fun j => y (Fin.natAdd (s + 1) j)) ξ₁ *
            (g_shift s (fun i => y (Fin.castAdd _ i))
              (fun j => y (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) := by
    intro MC s ξ₁ ξ₂ hne
    have : MC.torSub.Normal := MC.tor_normal
    let p₁ := (eV s).symm ξ₁
    let p₂ := (eV s).symm ξ₂
    have hp_ne : p₁ ≠ p₂ := fun h => hne ((eV s).symm.injective h)
    have h0_val : ∀ ξ : Fin (2 * m_s s), g_shift s 0 0 ξ = 1 := by
      intro ξ; dsimp [g_shift]
      have hb : bitDot ((eV s).symm ξ).1 0 = 0 := by unfold bitDot; simp
      rw [hb, terminalEngelShift_zero]; split_ifs <;> simp
    by_cases hω : p₁.1 ≠ p₂.1
    · have hex : ∃ i₀ : Fin (s + 1), p₁.1 i₀ ≠ p₂.1 i₀ := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨0, @Fin.addCases (s + 1) _ (fun _ => ℤ) (Pi.single i₀ (1 : ℤ)) 0, ?_⟩
      have hx0 : (fun i => (0 : Fin ((s + 1) + engelLength c U V) → ℤ) (Fin.castAdd _ i)) = 0 ∧
          (fun j => (0 : Fin ((s + 1) + engelLength c U V) → ℤ) (Fin.natAdd (s + 1) j)) = 0 :=
        ⟨rfl, rfl⟩
      rw [hx0.1, hx0.2, h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
      have hy_l : (fun i => @Fin.addCases (s + 1) (engelLength c U V) (fun _ => ℤ)
          (Pi.single i₀ (1 : ℤ)) 0 (Fin.castAdd _ i)) = Pi.single i₀ (1 : ℤ) := by
        ext i; simp [Fin.addCases_left]
      have hy_r : (fun j => @Fin.addCases (s + 1) (engelLength c U V) (fun _ => ℤ)
          (Pi.single i₀ (1 : ℤ)) 0 (Fin.natAdd (s + 1) j)) = 0 := by
        ext j; simp [Fin.addCases_right]
      rw [hy_l, hy_r]
      intro hEq
      have htor : g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹ ∈
          MC.torSub := by
        have hEq' := hEq.symm
        rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
      have hfin : IsOfFinOrder
          (g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹) := by
        have hmem : g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹ ∈
            (MC.torSub : Set G) := htor
        rwa [MC.tor_carrier] at hmem
      have hgs : ∀ ξ : Fin (2 * m_s s),
          g_shift s (Pi.single i₀ 1) 0 ξ =
            U ^ (if ((eV s).symm ξ).1 i₀ then (1 : ℤ) else 0) := by
        intro ξ; dsimp [g_shift]
        rw [terminalEngelShift_zero, ite_self, mul_one]
        congr 1; unfold bitDot
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hgs ξ₁, hgs ξ₂] at hfin
      change IsOfFinOrder (U ^ (if p₁.1 i₀ then (1 : ℤ) else 0) *
        (U ^ (if p₂.1 i₀ then (1 : ℤ) else 0))⁻¹) at hfin
      cases hb1 : p₁.1 i₀ <;> cases hb2 : p₂.1 i₀
      · exact hi₀ (hb1.trans hb2.symm)
      · simp [hb1, hb2] at hfin; exact hU hfin
      · simp [hb1, hb2] at hfin; exact hU hfin
      · exact hi₀ (hb1.trans hb2.symm)
    · push Not at hω
      have hε : p₁.2 ≠ p₂.2 := fun h => hp_ne (Prod.ext hω h)
      refine ⟨0, @Fin.addCases (s + 1) _ (fun _ => ℤ) 0 h₀, ?_⟩
      have hx0 : (fun i => (0 : Fin ((s + 1) + engelLength c U V) → ℤ) (Fin.castAdd _ i)) = 0 ∧
          (fun j => (0 : Fin ((s + 1) + engelLength c U V) → ℤ) (Fin.natAdd (s + 1) j)) = 0 :=
        ⟨rfl, rfl⟩
      rw [hx0.1, hx0.2, h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
      have hy_l : (fun i => @Fin.addCases (s + 1) (engelLength c U V) (fun _ => ℤ)
          0 h₀ (Fin.castAdd _ i)) = 0 := by
        ext i; simp [Fin.addCases_left]
      have hy_r : (fun j => @Fin.addCases (s + 1) (engelLength c U V) (fun _ => ℤ)
          0 h₀ (Fin.natAdd (s + 1) j)) = h₀ := by
        ext j; simp [Fin.addCases_right]
      rw [hy_l, hy_r]
      intro hEq
      have htor : g_shift s 0 h₀ ξ₁ * (g_shift s 0 h₀ ξ₂)⁻¹ ∈ MC.torSub := by
        have hEq' := hEq.symm
        rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
      have hfin : IsOfFinOrder (g_shift s 0 h₀ ξ₁ * (g_shift s 0 h₀ ξ₂)⁻¹) := by
        have hmem : g_shift s 0 h₀ ξ₁ * (g_shift s 0 h₀ ξ₂)⁻¹ ∈ (MC.torSub : Set G) := htor
        rwa [MC.tor_carrier] at hmem
      have hgs : ∀ ξ : Fin (2 * m_s s),
          g_shift s 0 h₀ ξ = if ((eV s).symm ξ).2 then terminalEngelShift c U V h₀ else 1 := by
        intro ξ; dsimp [g_shift]
        have hb : bitDot ((eV s).symm ξ).1 0 = 0 := by unfold bitDot; simp
        rw [hb, zpow_zero, one_mul]
      rw [hgs ξ₁, hgs ξ₂] at hfin
      change IsOfFinOrder ((if p₁.2 then terminalEngelShift c U V h₀ else 1) *
        (if p₂.2 then terminalEngelShift c U V h₀ else 1)⁻¹) at hfin
      cases hb1 : p₁.2 <;> cases hb2 : p₂.2
      · exact hε (hb1.trans hb2.symm)
      · simp [hb1, hb2] at hfin; exact hh₀ hfin
      · simp [hb1, hb2] at hfin; exact hh₀ hfin
      · exact hε (hb1.trans hb2.symm)
  let SY := prodMPSystem S₀ GS.toMPSystem
  have heng_eq : ∀ (f_l : X₀ × (G → ℝ) → ℂ) (s : ℕ) (v : Fin (s + 1) → ℤ)
      (h : Fin (engelLength c U V) → ℤ),
      engelBoxIntegral SY c U V s f_l v h =
        ∫ w, (∏ ξ : Fin (2 * m_s s),
          conjPow (w_sign s ξ) (f_l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ) := by
    intro f_l s v h
    unfold engelBoxIntegral
    congr 1; ext w
    let fn_p : ((Fin (s + 1) → Bool) × Bool) → ℂ := fun p =>
      conjPow (bitWeight p.1 + if p.2 then 1 else 0)
        (f_l (SY.act (U ^ (bitDot p.1 v) *
          (if p.2 then terminalEngelShift c U V h else 1)) w))
    change (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool, fn_p (ω, ε)) =
      ∏ ξ : Fin (2 * m_s s), fn_p ((eV s).symm ξ)
    rw [← Fintype.prod_prod_type fn_p]
    exact (Equiv.prod_comp (eV s).symm fn_p).symm
  have horb_pair : ∀ (g : Fin 2 → X₀ × (G → ℝ) → ℂ) (z : X₀ × (G → ℝ)),
      orbitProd SY T_pair g z = fun n => g 0 (SY.act (U ^ n) z) * g 1 (SY.act (V ^ n) z) := by
    intro g z; ext n
    unfold orbitProd
    simp [Fin.prod_univ_two, T_pair]
  have hboost := gaussian_boosting_of_box_bound h_gowers_a h_gowers_b h_gowers_c h_gowers_d
    h_malcev_a h_malcev_c hG Sgen hSgen S₀ GS C_φ α hC hα hdecay
    T_pair 0 (by simpa [T_pair] using hU) (engelLength c U V) (engelLength c U V) hr1
    m_s (fun _ => le_rfl) w_sign g_shift hpoly hnonconst
    (by
      intro _SY_in g hgm hgb s N hN
      change ∫ z, (gowersNorm (s + 1) N (orbitProd SY T_pair g z)) ^ (2 ^ (s + 1)) ∂(μ₀.prod μ_φ) ≤
        (2 : ℝ) ^ (s + 2) *
          (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
              ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                conjPow (w_sign s ξ)
                  (g 0 (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ)‖))) ^
            ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))
      simp_rw [horb_pair g, ← heng_eq]
      exact h_engel_a hG SY U V hUne1 hUV (g 0) (g 1) (hgm 0) (hgm 1) (hgb 0) (hgb 1) s N hN)
    (by
      intro _SY_in g hgm hgb w hw N hN
      change ∫ z, ‖weightedErgAvg N w (orbitProd SY T_pair g z)‖ ^ 2 ∂(μ₀.prod μ_φ) ≤
        2 *
          (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
              ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                conjPow (w_sign 0 ξ)
                  (g 0 (SY.act (g_shift 0 v₁ h ξ) w'))) ∂(μ₀.prod μ_φ)‖ ^ 2))) ^
            ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))
      simp_rw [horb_pair g, ← heng_eq]
      exact h_engel_b hG SY U V hUne1 hUV (g 0) (g 1) (hgm 0) (hgm 1) (hgb 0) (hgb 1) w hw N hN)
    f_pair
    (fun m => by
      fin_cases m
      · exact hf₁m
      · exact hf₂m)
    (fun m => by
      fin_cases m
      · exact hf₁b
      · exact hf₂b)
    hf₁0
  have hpair_f : ∀ y : X₀ × (G → ℝ),
      orbitProd (prodMPSystem S₀ GS.toMPSystem) T_pair f_pair y =
        fun n => f₁ ((prodMPSystem S₀ GS.toMPSystem).act (U ^ n) y) *
          f₂ ((prodMPSystem S₀ GS.toMPSystem).act (V ^ n) y) :=
    fun y => horb_pair f_pair y
  intro SY_out
  change (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N
        (orbitProd (prodMPSystem S₀ GS.toMPSystem) T_pair f_pair y)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (orbitProd (prodMPSystem S₀ GS.toMPSystem) T_pair f_pair y)) atTop (𝓝 0)) ∧
    ((2 : ℝ) ^ ((engelLength c U V : ℤ) - 1) < α →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w
          (orbitProd (prodMPSystem S₀ GS.toMPSystem) T_pair f_pair y)) atTop (𝓝 0)) at hboost
  simp_rw [hpair_f] at hboost
  exact hboost

/-- Theorem 8(a) (Case II, `2`-step `k`-tuples): Product factor reduction on `Y = X₀ × X_φ`
for arbitrary logarithmic decay `α > 0`, and fixed bounded weights when `α > 2^{R-1}`. -/
theorem thm_gaussian_a_caseII_of.{u, v}
    (h_2step : StmtThm2Step.{u, max u v})
    (h_gowers_a : StmtLemGowersA)
    (h_gowers_b : StmtLemGowersB)
    (h_gowers_c : StmtLemGowersC)
    (h_gowers_d : StmtLemGowersD)
    (h_malcev_a : StmtLemMalcevA.{u})
    (h_malcev_c : StmtLemMalcevC.{u})
    {G : Type u} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ (X₀ : Type v) [MeasurableSpace X₀] (μ₀ : Measure X₀)
        (φ : G → ℝ) (μ_φ : Measure (G → ℝ))
        (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
        (C_φ α : ℝ), 0 < C_φ → 0 < α →
        (∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α)) →
        ∀ (f : Fin k → X₀ × (G → ℝ) → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C) →
          ((μ₀.prod μ_φ)[f l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) →
          let SY := prodMPSystem S₀ GS.toMPSystem
          (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N => gowersNorm q N (orbitProd SY T f y)) atTop (𝓝 0)) ∧
          (HostKraNilsequenceCriterion →
            ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
              Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T f y)) atTop (𝓝 0)) ∧
          ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
            ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w (orbitProd SY T f y))
                atTop (𝓝 0)) := by
  have hTl_ne1 : T l ≠ 1 := fun h => hTlinf (h ▸ IsOfFinOrder.one)
  obtain ⟨M₁, t₀, L, R, p, ht₀, hp, d, z, b, hR1, hcases, hd_struct, hz_struct, hbounds⟩ :=
    h_2step hG hk T hT l hTl_ne1
  have htL_pos : 1 ≤ t₀ + L := by
    by_cases hN : ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
    · by_cases hC : ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
      · have := hcases.2.1 ⟨hC, hN⟩; omega
      · have := hcases.1 hC; omega
    · have := hcases.2.2 hN; omega
  refine ⟨R, hR1, ?_⟩
  intro X₀ instMeasX₀ μ₀ φ μ_φ S₀ GS C_φ α hC hα hdecay f hfm hfb hfl0
  let m_s (s : ℕ) : ℕ := 2 ^ (s + t₀ + L)
  have hm_s_ge : ∀ s : ℕ, 2 ^ (s + 1) ≤ m_s s := fun s =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard_V : ∀ s : ℕ,
      Fintype.card ((Fin (s + 1) → Bool) × (Fin t₀ → Bool) × (Fin L → Bool)) = 2 * m_s s := by
    intro s
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, m_s]
    calc 2 ^ (s + 1) * (2 ^ t₀ * 2 ^ L) = 2 ^ (s + 1 + t₀ + L) := by
          rw [← pow_add, ← pow_add, ← add_assoc]
      _ = 2 * 2 ^ (s + t₀ + L) := by
          have hexp : s + 1 + t₀ + L = (s + t₀ + L) + 1 := by omega
          rw [hexp, pow_succ']
  let eV (s : ℕ) :
      ((Fin (s + 1) → Bool) × (Fin t₀ → Bool) × (Fin L → Bool)) ≃ Fin (2 * m_s s) :=
    Fintype.equivFinOfCardEq (hcard_V s)
  let w_sign (s : ℕ) (ξ : Fin (2 * m_s s)) : ℕ :=
    let tri := (eV s).symm ξ
    bitWeight tri.1 + bitWeight tri.2.1 + bitWeight tri.2.2
  let g_shift (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ) (ξ : Fin (2 * m_s s)) : G :=
    let tri := (eV s).symm ξ
    twoStepVertexShift (T l) d z v h tri.1 tri.2.1 tri.2.2
  have hpoly_b : ∀ (MC : MalcevCoords 2 G Sgen) (j : Fin L) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        b j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) =>
          x (Fin.natAdd (s + 1) ⟨i.1, by omega⟩)))) := by
    intro MC j s
    let proj_x (x : Fin ((s + 1) + p) → ℤ) : Fin (M₁ + 1) → ℤ :=
      fun i => x (Fin.natAdd (s + 1) ⟨i.1, by omega⟩)
    have hsum_single : ∀ u : Fin (M₁ + 1) → ℤ,
        b j (Multiplicative.ofAdd u) =
          orderedBitProd (fun r : Fin (M₁ + 1) =>
            (b j (Multiplicative.ofAdd (Pi.single r 1))) ^ (u r)) (fun _ => true) := by
      intro u
      have hrec : ∀ (n : ℕ) (fn : Multiplicative (Fin n → ℤ) →* G) (v : Fin n → ℤ),
          fn (Multiplicative.ofAdd v) =
            orderedBitProd (fun r : Fin n =>
              (fn (Multiplicative.ofAdd (Pi.single r 1))) ^ (v r)) (fun _ => true) := by
        intro n
        induction n with
        | zero =>
            intro fn v
            have hv0 : v = 0 := Subsingleton.elim v 0
            rw [hv0, ofAdd_zero, map_one]; rfl
        | succ n ih =>
            intro fn v
            let fn_init : Multiplicative (Fin n → ℤ) →* G :=
              { toFun := fun w => fn (Multiplicative.ofAdd (@Fin.snoc n (fun _ => ℤ) (Multiplicative.toAdd w) 0))
                map_one' := by
                  have h0s : @Fin.snoc n (fun _ => ℤ) 0 0 = 0 := by
                    ext k; cases k using Fin.lastCases <;> simp
                  change fn (Multiplicative.ofAdd (@Fin.snoc n (fun _ => ℤ) 0 0)) = 1
                  rw [h0s, ofAdd_zero, map_one]
                map_mul' := fun w₁ w₂ => by
                  have hadd : @Fin.snoc n (fun _ => ℤ)
                      (Multiplicative.toAdd w₁ + Multiplicative.toAdd w₂) 0 =
                      @Fin.snoc n (fun _ => ℤ) (Multiplicative.toAdd w₁) 0 +
                        @Fin.snoc n (fun _ => ℤ) (Multiplicative.toAdd w₂) 0 := by
                    ext k; cases k using Fin.lastCases <;> simp
                  change fn (Multiplicative.ofAdd (@Fin.snoc n (fun _ => ℤ)
                    (Multiplicative.toAdd (w₁ * w₂)) 0)) = _
                  rw [toAdd_mul, hadd, ofAdd_add, map_mul] }
            have hv_split : v = @Fin.snoc n (fun _ => ℤ) (fun i : Fin n => v i.castSucc) 0 +
                Pi.single (Fin.last n) (v (Fin.last n)) := by
              ext k
              cases k using Fin.lastCases with
              | last => simp
              | cast i => simp
            let e_last : Fin (n + 1) → ℤ := Pi.single (Fin.last n) (1 : ℤ)
            have hsingle_zsmul :
                Multiplicative.ofAdd (Pi.single (Fin.last n) (v (Fin.last n)) : Fin (n + 1) → ℤ) =
                  (Multiplicative.ofAdd e_last) ^ (v (Fin.last n)) := by
              rw [← ofAdd_zsmul]
              congr 1; ext k
              dsimp [e_last]
              by_cases hk : k = Fin.last n
              · subst hk; simp
              · simp [hk]
            have h1 : fn (Multiplicative.ofAdd v) =
                fn_init (Multiplicative.ofAdd (fun i => v i.castSucc)) *
                  (fn (Multiplicative.ofAdd e_last)) ^ (v (Fin.last n)) := by
              conv_lhs => rw [hv_split]
              rw [ofAdd_add, map_mul, hsingle_zsmul, map_zpow]
              rfl
            rw [h1, ih fn_init (fun i => v i.castSucc)]
            conv_rhs => unfold orderedBitProd
            simp only [↓reduceIte]
            have hF_eq :
                (fun r : Fin n => (fn_init (Multiplicative.ofAdd (Pi.single r (1 : ℤ)))) ^ (v r.castSucc)) =
                (fun r : Fin n => (fn (Multiplicative.ofAdd (Pi.single r.castSucc (1 : ℤ)))) ^ (v r.castSucc)) := by
              funext i
              have hsnoc : @Fin.snoc n (fun _ => ℤ) (Pi.single i (1 : ℤ)) 0 =
                  Pi.single i.castSucc (1 : ℤ) := by
                ext k
                cases k using Fin.lastCases with
                | last => simp
                | cast i' =>
                    by_cases hii : i' = i
                    · subst hii; simp
                    · have hne : i'.castSucc ≠ i.castSucc :=
                        fun h => hii (Fin.castSucc_inj.mp h)
                      simp [Pi.single_eq_of_ne hii, Pi.single_eq_of_ne hne]
              dsimp [fn_init]
              rw [hsnoc]
            rw [hF_eq]
            rfl
      exact hrec (M₁ + 1) (b j) u
    have hEq : (fun x : Fin ((s + 1) + p) → ℤ => b j (Multiplicative.ofAdd (proj_x x))) =
        fun x => orderedBitProd (fun r : Fin (M₁ + 1) =>
          (b j (Multiplicative.ofAdd (Pi.single r 1))) ^ (proj_x x r)) (fun _ => true) :=
      funext fun x => hsum_single (proj_x x)
    rw [hEq]
    refine hasMalcevPoly_orderedBitProd
      (fun r x => (b j (Multiplicative.ofAdd (Pi.single r 1))) ^ (proj_x x r))
      (fun _ => true) fun r => ?_
    exact HasMalcevPoly.zpow (hasMalcevPoly_const MC _)
      (MvPolynomial.X (Fin.natAdd (s + 1) ⟨r.1, by omega⟩))
      (fun x => proj_x x r) (fun _ => by simp [proj_x])
  have hpoly_d : ∀ (MC : MalcevCoords 2 G Sgen) (t : Fin t₀) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        d t (fun k_p => x (Fin.natAdd (s + 1) k_p))) := by
    intro MC t s
    obtain ⟨_, _, m_t, _, _, _, _, _, hq_poly⟩ := hd_struct t
    obtain ⟨m_q, idx₁, idx₂, P_q, val_q, _, hP_eval, hq_eq⟩ := hq_poly
    let tIdx : Fin p := ⟨t.1, by omega⟩
    let q_fn (x : Fin ((s + 1) + p) → ℤ) : G :=
      orderedBitProd (fun r : Fin m_q =>
        ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p))))
        (fun _ => true)
    have hq_mal : HasMalcevPoly MC q_fn := by
      refine hasMalcevPoly_orderedBitProd (fun r x => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p)))) (fun _ => true) fun r => ?_
      refine HasMalcevPoly.zpow (hasMalcevPoly_const MC _)
        (MvPolynomial.rename (Fin.natAdd (s + 1)) (P_q r))
        (fun x => val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p)))
        fun x => ?_
      rw [MvPolynomial.eval_rename]
      exact hP_eval r _
    have hd_eq : (fun x : Fin ((s + 1) + p) → ℤ =>
        d t (fun k_p => x (Fin.natAdd (s + 1) k_p))) =
        fun x => q_fn x * (T l * (T m_t)⁻¹) ^ (x (Fin.natAdd (s + 1) tIdx)) := by
      ext x
      have h1 := hq_eq (fun k_p => x (Fin.natAdd (s + 1) k_p))
      dsimp [q_fn, tIdx] at h1 ⊢
      rw [← h1]; group
    rw [hd_eq]
    refine hq_mal.mul ?_
    exact HasMalcevPoly.zpow (hasMalcevPoly_const MC _)
      (MvPolynomial.X (Fin.natAdd (s + 1) tIdx))
      (fun x => x (Fin.natAdd (s + 1) tIdx)) (fun _ => by simp)
  have hpoly_z : ∀ (MC : MalcevCoords 2 G Sgen) (j : Fin L) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        z j (fun k_p => x (Fin.natAdd (s + 1) k_p))) := by
    intro MC j s
    obtain ⟨_, hz_eq, _, _⟩ := hz_struct j
    have heq : (fun x : Fin ((s + 1) + p) → ℤ =>
        z j (fun k_p => x (Fin.natAdd (s + 1) k_p))) =
        fun x => (b j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) =>
          x (Fin.natAdd (s + 1) ⟨i.1, by omega⟩)))) ^
          (x (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩)) :=
      funext fun x => hz_eq _
    rw [heq]
    exact (hpoly_b MC j s).zpow
      (MvPolynomial.X (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩))
      (fun x => x (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩))
      (fun _ => by simp)
  have hpoly : ∀ (MC : MalcevCoords 2 G Sgen) (s : ℕ) (ξ₁ ξ₂ : Fin (2 * m_s s)), ξ₁ ≠ ξ₂ →
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        g_shift s (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ₁ *
          (g_shift s (fun i => x (Fin.castAdd p i))
            (fun j => x (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) := by
    intro MC s ξ₁ ξ₂ _
    have hg1 : ∀ ξ : Fin (2 * m_s s),
        HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
          g_shift s (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ) := by
      intro ξ
      dsimp [g_shift, twoStepVertexShift]
      refine ((HasMalcevPoly.zpow (hasMalcevPoly_const MC (T l))
        (∑ i : Fin (s + 1), if ((eV s).symm ξ).1 i then
          MvPolynomial.X (Fin.castAdd p i) else 0)
        (fun x => bitDot ((eV s).symm ξ).1 (fun i => x (Fin.castAdd p i)))
        fun x => by
          unfold bitDot; rw [map_sum]; push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp).mul
        (hasMalcevPoly_orderedBitProd (fun t x => d t (fun k_p => x (Fin.natAdd (s + 1) k_p)))
          ((eV s).symm ξ).2.1 fun t => hpoly_d MC t s)).mul
        (hasMalcevPoly_orderedBitProd (fun j x => z j (fun k_p => x (Fin.natAdd (s + 1) k_p)))
          ((eV s).symm ξ).2.2 fun j => hpoly_z MC j s)
    exact (hg1 ξ₁).mul (hg1 ξ₂).inv
  have hord_one : ∀ {n : ℕ} (τ : Fin n → Bool),
      orderedBitProd (fun _ : Fin n => (1 : G)) τ = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro τ; unfold orderedBitProd; rw [ih]; split_ifs <;> simp
  have hord_single : ∀ {n : ℕ} (i₀ : Fin n) (g₀ : G) (f_g : Fin n → G) (τ : Fin n → Bool),
      f_g i₀ = g₀ → (∀ i, i ≠ i₀ → f_g i = 1) →
      orderedBitProd f_g τ = if τ i₀ then g₀ else 1 := by
    intro n
    induction n with
    | zero => intro i₀; exact Fin.elim0 i₀
    | succ n ih =>
        intro i₀ g₀ f_g τ h0 hother
        unfold orderedBitProd
        by_cases hlast : i₀ = ⟨n, Nat.lt_succ_self n⟩
        · subst hlast
          have hinit_one : (fun i : Fin n => f_g i.castSucc) = fun _ => 1 := by
            ext i; exact hother i.castSucc (Fin.castSucc_ne_last i)
          rw [hinit_one, hord_one, one_mul, h0]
        · have hi₀_lt : i₀.1 < n := by
            have := i₀.2
            have : i₀.1 ≠ n := fun h => hlast (Fin.ext h)
            omega
          let i₀' : Fin n := ⟨i₀.1, hi₀_lt⟩
          have hi₀_eq : i₀'.castSucc = i₀ := Fin.ext rfl
          rw [ih i₀' g₀ (fun i => f_g i.castSucc) (fun i => τ i.castSucc)
            (by rw [hi₀_eq, h0])
            (fun i hi => hother i.castSucc (by rw [← hi₀_eq]; exact fun h => hi (Fin.castSucc_inj.mp h)))]
          rw [hother ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hlast), ite_self, mul_one, hi₀_eq]
  have hord_center : ∀ {n : ℕ} (f_g : Fin n → G) (τ : Fin n → Bool),
      (∀ i, f_g i ∈ Subgroup.center G) →
      orderedBitProd f_g τ ∈ Subgroup.center G := by
    intro n
    induction n with
    | zero => intro _ _ _; exact Subgroup.one_mem _
    | succ n ih =>
        intro f_g τ hc
        unfold orderedBitProd
        refine Subgroup.mul_mem _ (ih _ _ fun i => hc i.castSucc) ?_
        split_ifs
        · exact hc _
        · exact Subgroup.one_mem _
  have hnonconst : ∀ (MC : MalcevCoords 2 G Sgen) (s : ℕ) (ξ₁ ξ₂ : Fin (2 * m_s s)), ξ₁ ≠ ξ₂ →
      ∃ x y : Fin ((s + 1) + p) → ℤ,
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j)) ξ₁ *
            (g_shift s (fun i => x (Fin.castAdd p i))
              (fun j => x (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) ≠
        QuotientGroup.mk (s := MC.torSub)
          (g_shift s (fun i => y (Fin.castAdd p i)) (fun j => y (Fin.natAdd (s + 1) j)) ξ₁ *
            (g_shift s (fun i => y (Fin.castAdd p i))
              (fun j => y (Fin.natAdd (s + 1) j)) ξ₂)⁻¹) := by
    intro MC s ξ₁ ξ₂ hne
    have : MC.torSub.Normal := MC.tor_normal
    let tri₁ := (eV s).symm ξ₁
    let tri₂ := (eV s).symm ξ₂
    have htri_ne : tri₁ ≠ tri₂ := fun h => hne ((eV s).symm.injective h)
    have hd_zero : ∀ t : Fin t₀, d t 0 = 1 := fun t => (hd_struct t).2.2.choose_spec.2.2.1 0 rfl
    have hz_zero : ∀ j : Fin L, z j 0 = 1 := fun j => by rw [(hz_struct j).2.1 0]; simp
    have h0_val : ∀ ξ : Fin (2 * m_s s), g_shift s 0 0 ξ = 1 := by
      intro ξ; dsimp [g_shift, twoStepVertexShift]
      have hb : bitDot ((eV s).symm ξ).1 0 = 0 := by unfold bitDot; simp
      have hd1 : (fun t => d t 0) = fun _ => 1 := funext hd_zero
      have hz1 : (fun j => z j 0) = fun _ => 1 := funext hz_zero
      rw [hb, zpow_zero, hd1, hz1, hord_one, hord_one, mul_one, mul_one]
    by_cases hω : tri₁.1 ≠ tri₂.1
    · -- Subcase A: ω ≠ ω'
      have hex : ∃ i₀ : Fin (s + 1), tri₁.1 i₀ ≠ tri₂.1 i₀ := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨0, @Fin.addCases (s + 1) _ (fun _ => ℤ) (Pi.single i₀ (1 : ℤ)) 0, ?_⟩
      have hx0 : (fun i => (0 : Fin ((s + 1) + p) → ℤ) (Fin.castAdd p i)) = 0 ∧
          (fun j => (0 : Fin ((s + 1) + p) → ℤ) (Fin.natAdd (s + 1) j)) = 0 := ⟨rfl, rfl⟩
      rw [hx0.1, hx0.2, h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
      have hy_l : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ)
          (Pi.single i₀ (1 : ℤ)) 0 (Fin.castAdd p i)) = Pi.single i₀ (1 : ℤ) := by
        ext i; simp [Fin.addCases_left]
      have hy_r : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ)
          (Pi.single i₀ (1 : ℤ)) 0 (Fin.natAdd (s + 1) j)) = 0 := by
        ext j; simp [Fin.addCases_right]
      rw [hy_l, hy_r]
      intro hEq
      have htor : g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹ ∈
          MC.torSub := by
        have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
      have hfin : IsOfFinOrder
          (g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹) := by
        have hmem : g_shift s (Pi.single i₀ 1) 0 ξ₁ * (g_shift s (Pi.single i₀ 1) 0 ξ₂)⁻¹ ∈
            (MC.torSub : Set G) := htor
        rwa [MC.tor_carrier] at hmem
      have hgs : ∀ ξ : Fin (2 * m_s s),
          g_shift s (Pi.single i₀ 1) 0 ξ =
            (T l) ^ (if ((eV s).symm ξ).1 i₀ then (1 : ℤ) else 0) := by
        intro ξ; dsimp [g_shift, twoStepVertexShift]
        have hd1 : (fun t => d t 0) = fun _ => 1 := funext hd_zero
        have hz1 : (fun j => z j 0) = fun _ => 1 := funext hz_zero
        rw [hd1, hz1, hord_one, hord_one, mul_one, mul_one]
        congr 1; unfold bitDot
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hgs ξ₁, hgs ξ₂] at hfin
      change IsOfFinOrder ((T l) ^ (if tri₁.1 i₀ then (1 : ℤ) else 0) *
        ((T l) ^ (if tri₂.1 i₀ then (1 : ℤ) else 0))⁻¹) at hfin
      cases hb1 : tri₁.1 i₀ <;> cases hb2 : tri₂.1 i₀
      · exact hi₀ (hb1.trans hb2.symm)
      · simp [hb1, hb2] at hfin; exact hTlinf hfin
      · simp [hb1, hb2] at hfin; exact hTlinf hfin
      · exact hi₀ (hb1.trans hb2.symm)
    · push Not at hω
      by_cases hτ : tri₁.2.1 ≠ tri₂.2.1
      · -- Subcase B: ω = ω' and τ ≠ τ'
        have hex : ∃ t₀_idx : Fin t₀, tri₁.2.1 t₀_idx ≠ tri₂.2.1 t₀_idx := by
          by_contra hall; push Not at hall; exact hτ (funext hall)
        obtain ⟨t₀_idx, ht₀_idx⟩ := hex
        obtain ⟨_, _, m_t, hm_ne, hm_comm, _, hd_single_t, _, _⟩ := hd_struct t₀_idx
        let tIdx : Fin p := ⟨t₀_idx.1, by omega⟩
        let h₁ : Fin p → ℤ := Pi.single tIdx 1
        refine ⟨0, @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁, ?_⟩
        have hx0 : (fun i => (0 : Fin ((s + 1) + p) → ℤ) (Fin.castAdd p i)) = 0 ∧
            (fun j => (0 : Fin ((s + 1) + p) → ℤ) (Fin.natAdd (s + 1) j)) = 0 := ⟨rfl, rfl⟩
        rw [hx0.1, hx0.2, h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
        have hy_l : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ)
            0 h₁ (Fin.castAdd p i)) = 0 := by
          ext i; simp [Fin.addCases_left]
        have hy_r : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ)
            0 h₁ (Fin.natAdd (s + 1) j)) = h₁ := by
          ext j; simp [Fin.addCases_right]
        rw [hy_l, hy_r]
        intro hEq
        have htor : g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹ ∈ MC.torSub := by
          have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
        have hfin : IsOfFinOrder (g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹) := by
          have hmem : g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹ ∈ (MC.torSub : Set G) := htor
          rwa [MC.tor_carrier] at hmem
        have hz_h1 : ∀ j : Fin L, z j h₁ = 1 := by
          intro j
          rw [(hz_struct j).2.1 h₁]
          have hne_u : (⟨M₁ + 1 + j.1, by omega⟩ : Fin p) ≠ tIdx := by
            intro h; have := congrArg Fin.val h; dsimp [tIdx] at this; omega
          simp [h₁, Pi.single_eq_of_ne hne_u]
        have hd_other : ∀ t : Fin t₀, t ≠ t₀_idx → d t h₁ = 1 := by
          intro t hne_t
          apply (hd_struct t).2.2.choose_spec.2.2.1 h₁
          have hne_idx : (⟨t.1, by omega⟩ : Fin p) ≠ tIdx := by
            intro h; exact hne_t (Fin.ext (congrArg (@Fin.val p) h))
          exact Pi.single_eq_of_ne hne_idx 1
        have hd_at : d t₀_idx h₁ = T l * (T m_t)⁻¹ := by
          simpa [h₁, tIdx] using hd_single_t 1
        have hgs : ∀ ξ : Fin (2 * m_s s),
            g_shift s 0 h₁ ξ =
              if ((eV s).symm ξ).2.1 t₀_idx then T l * (T m_t)⁻¹ else 1 := by
          intro ξ; dsimp [g_shift, twoStepVertexShift]
          have hb : bitDot ((eV s).symm ξ).1 0 = 0 := by unfold bitDot; simp
          have hz1 : (fun j => z j h₁) = fun _ => 1 := funext hz_h1
          rw [hb, zpow_zero, one_mul, hz1, hord_one, mul_one]
          exact hord_single t₀_idx (T l * (T m_t)⁻¹) (fun t => d t h₁) _ hd_at hd_other
        rw [hgs ξ₁, hgs ξ₂] at hfin
        change IsOfFinOrder ((if tri₁.2.1 t₀_idx then T l * (T m_t)⁻¹ else 1) *
          (if tri₂.2.1 t₀_idx then T l * (T m_t)⁻¹ else 1)⁻¹) at hfin
        cases hb1 : tri₁.2.1 t₀_idx <;> cases hb2 : tri₂.2.1 t₀_idx
        · exact ht₀_idx (hb1.trans hb2.symm)
        · rw [hb1, hb2] at hfin
          simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [one_mul, isOfFinOrder_inv_iff] at hfin
          exact hCinf m_t hm_ne hm_comm hfin
        · rw [hb1, hb2] at hfin
          simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [inv_one, mul_one] at hfin
          exact hCinf m_t hm_ne hm_comm hfin
        · exact ht₀_idx (hb1.trans hb2.symm)
      · -- Subcase C: ω = ω', τ = τ', and ε ≠ ε'
        push Not at hτ
        have hε : tri₁.2.2 ≠ tri₂.2.2 := fun h => htri_ne (Prod.ext hω (Prod.ext hτ h))
        have hex : ∃ j₀ : Fin L, tri₁.2.2 j₀ ≠ tri₂.2.2 j₀ := by
          by_contra hall; push Not at hall; exact hε (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨_, hz_j₀_eq, _, hz_j₀_cases⟩ := hz_struct j₀
        have hex_r : ∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
            (sgn = 1 ∨ sgn = -1) ∧ m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
            b j₀ (Multiplicative.ofAdd (Pi.single r 1)) = ⁅T l, T m_r⁆ ^ sgn := by
          rcases hz_j₀_cases with ⟨m_star, hm_ne, hm_nc, hm_eq⟩ |
              ⟨r, m_r, sgn, _, _, hsgn, hm_ne, hm_nc, hm_eq⟩
          · refine ⟨⟨M₁, Nat.lt_succ_self M₁⟩, m_star, -1, Or.inr rfl, hm_ne, hm_nc, ?_⟩
            simpa using hm_eq 1
          · refine ⟨r, m_r, sgn, hsgn, hm_ne, hm_nc, ?_⟩
            simpa using hm_eq 1
        obtain ⟨r, m_r, sgn, hsgn, hm_ne, hm_nc, hb_r⟩ := hex_r
        let rIdx : Fin p := ⟨r.1, by omega⟩
        let uIdx₀ : Fin p := ⟨M₁ + 1 + j₀.1, by omega⟩
        let h₁ : Fin p → ℤ := Pi.single rIdx 1 + Pi.single uIdx₀ 1
        refine ⟨0, @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁, ?_⟩
        have hx0 : (fun i => (0 : Fin ((s + 1) + p) → ℤ) (Fin.castAdd p i)) = 0 ∧
            (fun j => (0 : Fin ((s + 1) + p) → ℤ) (Fin.natAdd (s + 1) j)) = 0 := ⟨rfl, rfl⟩
        rw [hx0.1, hx0.2, h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
        have hy_l : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ)
            0 h₁ (Fin.castAdd p i)) = 0 := by
          ext i; simp [Fin.addCases_left]
        have hy_r : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ)
            0 h₁ (Fin.natAdd (s + 1) j)) = h₁ := by
          ext j; simp [Fin.addCases_right]
        rw [hy_l, hy_r]
        intro hEq
        have htor : g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹ ∈ MC.torSub := by
          have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
        have hfin : IsOfFinOrder (g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹) := by
          have hmem : g_shift s 0 h₁ ξ₁ * (g_shift s 0 h₁ ξ₂)⁻¹ ∈ (MC.torSub : Set G) := htor
          rwa [MC.tor_carrier] at hmem
        have hz_other : ∀ j : Fin L, j ≠ j₀ → z j h₁ = 1 := by
          intro j hne_j
          rw [(hz_struct j).2.1 h₁]
          have hne1 : (⟨M₁ + 1 + j.1, by omega⟩ : Fin p) ≠ rIdx := by
            intro h; have := congrArg Fin.val h; dsimp [rIdx] at this; omega
          have hne2 : (⟨M₁ + 1 + j.1, by omega⟩ : Fin p) ≠ uIdx₀ := by
            intro h; have := congrArg Fin.val h; dsimp [uIdx₀] at this
            exact hne_j (Fin.ext (by omega))
          have hval0 : h₁ ⟨M₁ + 1 + j.1, by omega⟩ = 0 := by
            simp [h₁, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
          rw [hval0, zpow_zero]
        have hz_at : z j₀ h₁ = ⁅T l, T m_r⁆ ^ sgn := by
          rw [hz_j₀_eq h₁]
          have hne_ru : uIdx₀ ≠ rIdx := by
            intro h; have := congrArg Fin.val h; dsimp [uIdx₀, rIdx] at this; omega
          have hu_val : h₁ uIdx₀ = 1 := by
            simp [h₁, Pi.single_eq_of_ne hne_ru]
          have hproj_val : (fun i : Fin (M₁ + 1) => h₁ ⟨i.1, by omega⟩) = Pi.single r 1 := by
            ext i
            have hne_iu : (⟨i.1, by omega⟩ : Fin p) ≠ uIdx₀ := by
              intro h; have := congrArg Fin.val h; dsimp [uIdx₀] at this; omega
            dsimp [h₁]
            rw [Pi.single_eq_of_ne hne_iu, add_zero]
            by_cases hir : i = r
            · subst hir; simp [rIdx]
            · have hne_ir : (⟨i.1, by omega⟩ : Fin p) ≠ rIdx := by
                intro h; exact hir (Fin.ext (congrArg (@Fin.val p) h))
              simp [Pi.single_eq_of_ne hir, Pi.single_eq_of_ne hne_ir]
          dsimp only
          rw [hu_val, zpow_one, hproj_val, hb_r]
        let A_pref : G := (T l) ^ (bitDot tri₁.1 0) * orderedBitProd (fun t => d t h₁) tri₁.2.1
        let Z₁ : G := orderedBitProd (fun j => z j h₁) tri₁.2.2
        let Z₂ : G := orderedBitProd (fun j => z j h₁) tri₂.2.2
        have hgs1 : g_shift s 0 h₁ ξ₁ = A_pref * Z₁ := rfl
        have hgs2 : g_shift s 0 h₁ ξ₂ = A_pref * Z₂ := by
          dsimp [g_shift, twoStepVertexShift, A_pref, Z₂]
          change (T l) ^ (bitDot tri₂.1 0) * orderedBitProd (fun t => d t h₁) tri₂.2.1 * Z₂ = _
          rw [← hω, ← hτ]
        have hZ₁_c : Z₁ ∈ Subgroup.center G :=
          hord_center _ _ fun j => (hz_struct j).2.2.1 h₁
        have hZ₂_c : Z₂ ∈ Subgroup.center G :=
          hord_center _ _ fun j => (hz_struct j).2.2.1 h₁
        have hZ_diff_c : Z₁ * Z₂⁻¹ ∈ Subgroup.center G :=
          Subgroup.mul_mem _ hZ₁_c (Subgroup.inv_mem _ hZ₂_c)
        have hcancel : (A_pref * Z₁) * (A_pref * Z₂)⁻¹ = Z₁ * Z₂⁻¹ := by
          have hcommA : A_pref * (Z₁ * Z₂⁻¹) = (Z₁ * Z₂⁻¹) * A_pref :=
            Subgroup.mem_center_iff.mp hZ_diff_c A_pref
          calc (A_pref * Z₁) * (A_pref * Z₂)⁻¹ = A_pref * (Z₁ * Z₂⁻¹) * A_pref⁻¹ := by group
            _ = (Z₁ * Z₂⁻¹) * A_pref * A_pref⁻¹ := by rw [hcommA]
            _ = Z₁ * Z₂⁻¹ := by group
        rw [hgs1, hgs2, hcancel] at hfin
        have hZ₁_eq : Z₁ = if tri₁.2.2 j₀ then ⁅T l, T m_r⁆ ^ sgn else 1 :=
          hord_single j₀ _ _ _ hz_at hz_other
        have hZ₂_eq : Z₂ = if tri₂.2.2 j₀ then ⁅T l, T m_r⁆ ^ sgn else 1 :=
          hord_single j₀ _ _ _ hz_at hz_other
        rw [hZ₁_eq, hZ₂_eq] at hfin
        have hcomm_inf : ¬ IsOfFinOrder (⁅T l, T m_r⁆ ^ sgn) := by
          rcases hsgn with rfl | rfl
          · rw [zpow_one]; exact hNinf m_r hm_ne hm_nc
          · rw [zpow_neg_one, isOfFinOrder_inv_iff]; exact hNinf m_r hm_ne hm_nc
        cases hb1 : tri₁.2.2 j₀ <;> cases hb2 : tri₂.2.2 j₀
        · exact hj₀ (hb1.trans hb2.symm)
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [one_mul, isOfFinOrder_inv_iff] at hfin; exact hcomm_inf hfin
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [inv_one, mul_one] at hfin; exact hcomm_inf hfin
        · exact hj₀ (hb1.trans hb2.symm)
  let SY := prodMPSystem S₀ GS.toMPSystem
  have h2step_eq : ∀ (f_l : X₀ × (G → ℝ) → ℂ) (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ),
      twoStepBoxIntegral SY (T l) d z f_l v h =
        ∫ w, (∏ ξ : Fin (2 * m_s s),
          conjPow (w_sign s ξ) (f_l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ) := by
    intro f_l s v h
    unfold twoStepBoxIntegral
    congr 1; ext w
    let fn_tri : ((Fin (s + 1) → Bool) × (Fin t₀ → Bool) × (Fin L → Bool)) → ℂ := fun tri =>
      conjPow (bitWeight tri.1 + bitWeight tri.2.1 + bitWeight tri.2.2)
        (f_l (SY.act (twoStepVertexShift (T l) d z v h tri.1 tri.2.1 tri.2.2) w))
    change (∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
        fn_tri (ω, (τ, ε))) = ∏ ξ : Fin (2 * m_s s), fn_tri ((eV s).symm ξ)
    have hinner : ∀ ω : Fin (s + 1) → Bool,
        (∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool, fn_tri (ω, (τ, ε))) =
          ∏ q_p : (Fin t₀ → Bool) × (Fin L → Bool), fn_tri (ω, q_p) :=
      fun ω => (Fintype.prod_prod_type (fun q_p => fn_tri (ω, q_p))).symm
    simp_rw [hinner]
    rw [← Fintype.prod_prod_type fn_tri]
    exact (Equiv.prod_comp (eV s).symm fn_tri).symm
  exact gaussian_boosting_of_box_bound h_gowers_a h_gowers_b h_gowers_c h_gowers_d
    h_malcev_a h_malcev_c hG Sgen hSgen S₀ GS C_φ α hC hα hdecay
    T l hTlinf R p hR1 m_s hm_s_ge w_sign g_shift hpoly hnonconst
    (by
      intro _SY_in g hgm hgb s N hN
      change ∫ z, (gowersNorm (s + 1) N (orbitProd SY T g z)) ^ (2 ^ (s + 1)) ∂(μ₀.prod μ_φ) ≤
        (2 : ℝ) ^ (s + 2) *
          (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin p → ℤ =>
              ‖∫ w, (∏ ξ : Fin (2 * m_s s),
                conjPow (w_sign s ξ)
                  (g l (SY.act (g_shift s v h ξ) w))) ∂(μ₀.prod μ_φ)‖))) ^
            ((2 : ℝ) ^ (-(R : ℤ)))
      simp_rw [← h2step_eq]
      exact (hbounds (X₀ × (G → ℝ)) (μ₀.prod μ_φ) SY g hgm hgb).1 s N hN)
    (by
      intro _SY_in g hgm hgb w hw N hN
      change ∫ z, ‖weightedErgAvg N w (orbitProd SY T g z)‖ ^ 2 ∂(μ₀.prod μ_φ) ≤
        2 *
          (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin p → ℤ =>
              ‖∫ w', (∏ ξ : Fin (2 * m_s 0),
                conjPow (w_sign 0 ξ)
                  (g l (SY.act (g_shift 0 v₁ h ξ) w'))) ∂(μ₀.prod μ_φ)‖ ^ 2))) ^
            ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ)))
      simp_rw [← h2step_eq]
      exact (hbounds (X₀ × (G → ℝ)) (μ₀.prod μ_φ) SY g hgm hgb).2 w hw N hN)
    f hfm hfb hfl0

private lemma exists_terminalEngelShift_ne_one {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (U V : G) (hUV : U ≠ V) :
    ∃ h₀ : Fin (engelLength c U V) → ℤ, terminalEngelShift c U V h₀ ≠ 1 := by
  classical
  by_cases hcomm : Commute U V
  · refine ⟨fun _ => 1, ?_⟩
    unfold terminalEngelShift
    simp only [hcomm, ↓reduceDIte, zpow_one]
    exact fun h1 => hUV (mul_inv_eq_one.mp h1)
  · have hc2 : 2 ≤ c := by
      have hc1 := hG.1
      by_contra hlt
      have hc_eq : c = 1 := by omega
      have hlcs1 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 = ⊥ := hc_eq ▸ hG.2
      have hlcs_def : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 =
          ⁅(⊤ : Subgroup G), ⊤⁆ := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
        rfl
      have hmem : ⁅U, V⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 := by
        rw [hlcs_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top U) (Subgroup.mem_top V)
      rw [hlcs1, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
      exact hcomm hmem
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
      exact Nat.findGreatest_spec hc2 hP2
    rcases hPr with ⟨hr2, h₀, hne⟩
    refine ⟨h₀, ?_⟩
    unfold terminalEngelShift
    have hr1 : 1 ≤ engelLength c U V := by omega
    simp only [hcomm, ↓reduceDIte, hr1]
    exact hne

private lemma isNilpotentOfStep_two_of_le_two {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (hc2 : c ≤ 2) :
    IsNilpotentOfStep 2 G := by
  have hc1 := hG.1
  refine ⟨by norm_num, ?_⟩
  have hcases : c = 1 ∨ c = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, hG.2,
      Subgroup.commutator_bot_left]
  · exact hG.2

/-- Theorem 8(b): Unconditional simultaneous-nilsequence convergence (eq. (14)) on `X_φ` for
torsion-free finitely generated `c`-step nilpotent `G` (`k = 2` arbitrary `c`, or `c ≤ 2`
arbitrary `k ≥ 2`) with any logarithmic decay `α > 0`. -/
theorem thm_gaussian_b_of.{u}
    (h_engel_a : StmtThmEngelA.{u, u})
    (h_engel_b : StmtThmEngelB.{u, u})
    (h_2step : StmtThm2Step.{u, u})
    (h_gowers_a : StmtLemGowersA)
    (h_gowers_b : StmtLemGowersB)
    (h_gowers_c : StmtLemGowersC)
    (h_gowers_d : StmtLemGowersD)
    (h_malcev_a : StmtLemMalcevA.{u})
    (h_malcev_c : StmtLemMalcevC.{u})
    (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G : Type u} [Group G] {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    {k : ℕ} (hk : k = 2 ∨ (c ≤ 2 ∧ 2 ≤ k))
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (f : Fin k → (G → ℝ) → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)) := by
  have : IsProbabilityMeasure μ_φ := GS.isProb
  -- Trivial base system X₀ = PUnit.{u + 1} : Type u
  let μ₀ : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
  let S₀ : MPSystem G PUnit.{u + 1} μ₀ :=
    { isProb := inferInstance
      act := fun _ _ => PUnit.unit
      act_one := fun _ => rfl
      act_mul := fun _ _ _ => rfl
      mp := fun _ => ⟨measurable_const, by simp [μ₀]⟩ }
  let SY := prodMPSystem S₀ GS.toMPSystem
  -- Helper transferring a.e. statement on μ₀.prod μ_φ of a snd-function to μ_φ
  have hae_snd : ∀ {P : (G → ℝ) → Prop},
      (∀ᵐ z ∂(μ₀.prod μ_φ), P z.2) → (∀ᵐ x ∂μ_φ, P x) := by
    intro P hae
    rw [ae_iff] at hae ⊢
    have hpre : { z : PUnit.{u + 1} × (G → ℝ) | ¬ P z.2 } =
        Set.univ ×ˢ { x : G → ℝ | ¬ P x } := by ext ⟨_, _⟩; simp
    let E := toMeasurable (μ₀.prod μ_φ) (Set.univ ×ˢ { x : G → ℝ | ¬ P x })
    have hE_zero : (μ₀.prod μ_φ) E = 0 := by
      rw [measure_toMeasurable, ← hpre]; exact hae
    have hsub_slice : { x : G → ℝ | ¬ P x } ⊆ Prod.mk PUnit.unit ⁻¹' E :=
      fun x hx => subset_toMeasurable (μ₀.prod μ_φ) _ ⟨trivial, hx⟩
    have hE_eq : E = Set.univ ×ˢ (Prod.mk PUnit.unit ⁻¹' E) := by
      ext ⟨u, x⟩
      have : u = PUnit.unit := Subsingleton.elim u PUnit.unit
      subst this; simp
    have hμ₀_univ : μ₀ Set.univ = 1 := @measure_univ _ _ μ₀ S₀.isProb
    have hmeas_eq : (μ₀.prod μ_φ) E = μ_φ (Prod.mk PUnit.unit ⁻¹' E) := by
      conv_lhs => rw [hE_eq]
      rw [Measure.prod_prod, hμ₀_univ, one_mul]
    exact le_antisymm ((measure_mono hsub_slice).trans (by rw [← hmeas_eq, hE_zero])) zero_le
  -- Helper showing mean-0 function lifted to PUnit × (G → ℝ) has E[· | PUnit] = 0
  have hcond_zero : ∀ (g : (G → ℝ) → ℂ),
      Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) → ∫ y, g y ∂μ_φ = 0 →
      (μ₀.prod μ_φ)[(fun z : PUnit.{u + 1} × (G → ℝ) => g z.2) |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0 := by
    intro g hgm ⟨C, hCb⟩ hg0
    have hgi : Integrable (fun z : PUnit.{u + 1} × (G → ℝ) => g z.2) (μ₀.prod μ_φ) :=
      Integrable.of_bound (hgm.comp measurable_snd).aestronglyMeasurable C
        (ae_of_all _ fun z => hCb z.2)
    have hle : MeasurableSpace.comap (Prod.fst : PUnit.{u + 1} × (G → ℝ) → PUnit.{u + 1})
        (inferInstance : MeasurableSpace PUnit.{u + 1}) ≤
        (inferInstance : MeasurableSpace (PUnit.{u + 1} × (G → ℝ))) := measurable_fst.comap_le
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hgi
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
    rcases hs with ⟨A, _, rfl⟩
    by_cases hunit : PUnit.unit ∈ A
    · have huniv : (Prod.fst ⁻¹' A : Set (PUnit.{u + 1} × (G → ℝ))) = Set.univ := by
        ext ⟨u, _⟩; simpa [Subsingleton.elim u PUnit.unit] using hunit
      rw [huniv, setIntegral_univ, setIntegral_univ]
      simp only [Pi.zero_apply, integral_zero]
      rw [integral_prod _ hgi]
      simp [hg0]
    · have hemp : (Prod.fst ⁻¹' A : Set (PUnit.{u + 1} × (G → ℝ))) = ∅ := by
        ext ⟨u, _⟩; simpa [Subsingleton.elim u PUnit.unit] using hunit
      simp [hemp]
  -- Core vanishing lemma on X_φ when at least one slot l has mean 0
  have hslot_zero : ∀ (g : Fin k → (G → ℝ) → ℂ) (l : Fin k),
      (∀ m, Measurable (g m)) →
      (∀ m, ∃ C : ℝ, ∀ x, ‖g m x‖ ≤ C) →
      ∫ y, g l y ∂μ_φ = 0 →
      ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T g x)) atTop (𝓝 0) := by
    intro g l hgm hgb hgl0
    let g_lift : Fin k → PUnit.{u + 1} × (G → ℝ) → ℂ := fun m z => g m z.2
    have hgm_lift : ∀ m, Measurable (g_lift m) := fun m => (hgm m).comp measurable_snd
    have hgb_lift : ∀ m, ∃ C : ℝ, ∀ z, ‖g_lift m z‖ ≤ C := fun m =>
      let ⟨C, hC⟩ := hgb m; ⟨C, fun z => hC z.2⟩
    have hgl0_lift := hcond_zero (g l) (hgm l) (hgb l) hgl0
    have horb_lift : ∀ z : PUnit.{u + 1} × (G → ℝ),
        orbitProd SY T g_lift z = orbitProd GS.toMPSystem T g z.2 := by
      intro z; ext n; unfold orbitProd; rfl
    rcases hk with hk2 | ⟨hc2, hk_ge2⟩
    · subst hk2
      fin_cases l
      · have hUinf : ¬ IsOfFinOrder (T 0) := htf (T 0) (hTne 0)
        have hUV_ne : T 0 ≠ T 1 := fun h => absurd (hTinj h) (by decide)
        obtain ⟨h₀, hh₀_ne⟩ := exists_terminalEngelShift_ne_one hG (T 0) (T 1) hUV_ne
        have hy : ∃ h₀, ¬ IsOfFinOrder (terminalEngelShift c (T 0) (T 1) h₀) :=
          ⟨h₀, htf _ hh₀_ne⟩
        have hres := (thm_gaussian_a_caseI_of h_engel_a h_engel_b h_gowers_a h_gowers_b
          h_gowers_c h_gowers_d h_malcev_a h_malcev_c hG Sgen hSgen S₀ GS C_φ α hC hα hdecay
          (T 0) (T 1) hUinf hy (g_lift 0) (g_lift 1) (hgm_lift 0) (hgm_lift 1)
          (hgb_lift 0) (hgb_lift 1) hgl0_lift).2.1 hHK
        refine hae_snd ?_
        filter_upwards [hres] with z hz d₀ ψ hψ
        rw [← horb_lift z]
        have hpair : orbitProd SY T g_lift z =
            fun n => g_lift 0 (SY.act ((T 0) ^ n) z) * g_lift 1 (SY.act ((T 1) ^ n) z) := by
          ext n; unfold orbitProd; simp [Fin.prod_univ_two]
        rw [hpair]
        exact hz d₀ ψ hψ
      · have hUinf : ¬ IsOfFinOrder (T 1) := htf (T 1) (hTne 1)
        have hUV_ne : T 1 ≠ T 0 := fun h => absurd (hTinj h) (by decide)
        obtain ⟨h₀, hh₀_ne⟩ := exists_terminalEngelShift_ne_one hG (T 1) (T 0) hUV_ne
        have hy : ∃ h₀, ¬ IsOfFinOrder (terminalEngelShift c (T 1) (T 0) h₀) :=
          ⟨h₀, htf _ hh₀_ne⟩
        have hres := (thm_gaussian_a_caseI_of h_engel_a h_engel_b h_gowers_a h_gowers_b
          h_gowers_c h_gowers_d h_malcev_a h_malcev_c hG Sgen hSgen S₀ GS C_φ α hC hα hdecay
          (T 1) (T 0) hUinf hy (g_lift 1) (g_lift 0) (hgm_lift 1) (hgm_lift 0)
          (hgb_lift 1) (hgb_lift 0) hgl0_lift).2.1 hHK
        refine hae_snd ?_
        filter_upwards [hres] with z hz d₀ ψ hψ
        rw [← horb_lift z]
        have hpair : orbitProd SY T g_lift z =
            fun n => g_lift 1 (SY.act ((T 1) ^ n) z) * g_lift 0 (SY.act ((T 0) ^ n) z) := by
          ext n; unfold orbitProd; simp [Fin.prod_univ_two, mul_comm]
        rw [hpair]
        exact hz d₀ ψ hψ
    · have hG2 : IsNilpotentOfStep 2 G := isNilpotentOfStep_two_of_le_two hG hc2
      have hTlinf : ¬ IsOfFinOrder (T l) := htf (T l) (hTne l)
      have hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) →
          ¬ IsOfFinOrder (T l * (T m)⁻¹) := fun m hne _ =>
        htf _ (fun h1 => hne (hTinj (mul_inv_eq_one.mp h1)).symm)
      have hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) →
          ¬ IsOfFinOrder ⁅T l, T m⁆ := fun m _ hnc =>
        htf _ (fun h1 => hnc (commutatorElement_eq_one_iff_commute.mp h1))
      obtain ⟨_, _, hcaseII⟩ := thm_gaussian_a_caseII_of h_2step h_gowers_a h_gowers_b
        h_gowers_c h_gowers_d h_malcev_a h_malcev_c hG2 Sgen hSgen hk_ge2 T hTinj l
        hTlinf hCinf hNinf
      have hres := (hcaseII PUnit.{u + 1} μ₀ φ μ_φ S₀ GS C_φ α hC hα hdecay
        g_lift hgm_lift hgb_lift hgl0_lift).2.1 hHK
      refine hae_snd ?_
      filter_upwards [hres] with z hz d₀ ψ hψ
      rw [← horb_lift z]
      exact hz d₀ ψ hψ
  -- Multilinear expansion f m = μ_m + (f m - μ_m) over subsets S ⊆ Fin k
  let μ_m (m : Fin k) : ℂ := ∫ y, f m y ∂μ_φ
  let g_m (m : Fin k) : (G → ℝ) → ℂ := fun x => f m x - μ_m m
  have hgm_meas : ∀ m, Measurable (g_m m) := fun m => (hfm m).sub measurable_const
  have hgm_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖g_m m x‖ ≤ C := fun m => by
    obtain ⟨C, hC⟩ := hfb m
    exact ⟨C + ‖μ_m m‖, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) le_rfl)⟩
  have hgm_zero : ∀ m, ∫ y, g_m m y ∂μ_φ = 0 := fun m => by
    obtain ⟨C, hC⟩ := hfb m
    have hfi : Integrable (f m) μ_φ :=
      Integrable.of_bound (hfm m).aestronglyMeasurable C (ae_of_all _ hC)
    dsimp [g_m, μ_m]
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  let f_S (S : Finset (Fin k)) : Fin k → (G → ℝ) → ℂ := fun m x =>
    if m ∈ S then g_m m x else μ_m m
  have hae_nonempty : ∀ᵐ x ∂μ_φ,
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T (f_S S) x))
            atTop (𝓝 0) := by
    refine (ae_ball_iff
      (Finset.countable_toSet ((Finset.univ : Finset (Finset (Fin k))).erase ∅))).mpr ?_
    intro S hS
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
    obtain ⟨l, hl⟩ := hSne
    refine hslot_zero (f_S S) l
      (fun m => by
        by_cases hm : m ∈ S
        · simpa [f_S, hm] using hgm_meas m
        · simp [f_S, hm, measurable_const])
      (fun m => by
        by_cases hm : m ∈ S
        · simpa [f_S, hm] using hgm_bdd m
        · exact ⟨‖μ_m m‖, fun _ => by simp [f_S, hm]⟩)
      (by simp [f_S, hl, hgm_zero l])
  filter_upwards [hae_nonempty] with x hx d₀ ψ hψ
  obtain ⟨L, hL⟩ := hLeib d₀ ψ hψ
  refine ⟨L, hL, ?_⟩
  have horb_expand : ∀ n : ℤ,
      orbitProd GS.toMPSystem T f x n =
        (∏ m : Fin k, μ_m m) +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            orbitProd GS.toMPSystem T (f_S S) x n := by
    intro n
    unfold orbitProd
    have hpt : ∀ m : Fin k,
        f m (GS.toMPSystem.act ((T m) ^ n) x) =
          g_m m (GS.toMPSystem.act ((T m) ^ n) x) + μ_m m := fun m => by
      dsimp [g_m]; ring
    simp_rw [hpt]
    rw [Finset.prod_add, Finset.powerset_univ]
    have hsum_eq :
        (∑ S : Finset (Fin k),
          (∏ m ∈ S, g_m m (GS.toMPSystem.act ((T m) ^ n) x)) *
            (∏ m ∈ (Finset.univ : Finset (Fin k)) \ S, μ_m m)) =
        ∑ S : Finset (Fin k),
          ∏ m : Fin k, f_S S m (GS.toMPSystem.act ((T m) ^ n) x) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun m => f_S S m (GS.toMPSystem.act ((T m) ^ n) x))
        (Finset.subset_univ S)).symm
      have hp1 : (∏ m ∈ S, f_S S m (GS.toMPSystem.act ((T m) ^ n) x)) =
          ∏ m ∈ S, g_m m (GS.toMPSystem.act ((T m) ^ n) x) :=
        Finset.prod_congr rfl fun m hm => by simp [f_S, hm]
      have hp2 : (∏ m ∈ (Finset.univ : Finset (Fin k)) \ S,
          f_S S m (GS.toMPSystem.act ((T m) ^ n) x)) =
          ∏ m ∈ (Finset.univ : Finset (Fin k)) \ S, μ_m m :=
        Finset.prod_congr rfl fun m hm => by simp [f_S, (Finset.mem_sdiff.mp hm).2]
      rw [hsplit, hp1, hp2, mul_comm]
    rw [hsum_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    simp [f_S]
  have hw_expand : ∀ N : ℕ,
      weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x) =
        (∏ m : Fin k, μ_m m) * ergAvg N ψ +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            weightedErgAvg N ψ (orbitProd GS.toMPSystem T (f_S S) x) := by
    intro N
    unfold weightedErgAvg ergAvg
    simp_rw [horb_expand, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    · have h1 : ∀ n : ℤ, ψ n * (∏ m : Fin k, μ_m m) = (∏ m : Fin k, μ_m m) * ψ n :=
        fun _ => mul_comm _ _
      simp_rw [h1, ← Finset.mul_sum]
      ring
    · have h2 : ∀ n : ℤ,
          ψ n * (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            orbitProd GS.toMPSystem T (f_S S) x n) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            ψ n * orbitProd GS.toMPSystem T (f_S S) x n := fun _ => Finset.mul_sum _ _ _
      simp_rw [h2]
      rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [hw_expand]
  have hconst_tend : Tendsto (fun N => (∏ m : Fin k, μ_m m) * ergAvg N ψ)
      atTop (𝓝 ((∏ m : Fin k, μ_m m) * L)) := hL.const_mul _
  have hrem_tend : Tendsto
      (fun N => ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        weightedErgAvg N ψ (orbitProd GS.toMPSystem T (f_S S) x))
      atTop (𝓝 0) := by
    exact tendsto_sum_zero _ _ fun S hS => hx S hS d₀ ψ hψ
  simpa [μ_m] using hconst_tend.add hrem_tend

end NilpotentGowers.Proofs.Gaussian
