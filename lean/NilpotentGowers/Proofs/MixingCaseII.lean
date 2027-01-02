-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
public import NilpotentGowers.Proofs.Gowers
public import NilpotentGowers.Proofs.Malcev
public import NilpotentGowers.Proofs.TwoStepPET
public import NilpotentGowers.Proofs.BirkhoffMartingale
public import NilpotentGowers.Proofs.MixingSharpness

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.MixingCaseII

open NilpotentGowers.Proofs.MixingSharpness

attribute [local instance] MalcevCoords.tor_normal

/-! ## Section 1: Elementary helpers for Mal'cev polynomiality and box averaging -/

private theorem mvEval_aeval {σ τ : Type*} (f : τ → ℚ) (g : σ → MvPolynomial τ ℚ)
    (φ : MvPolynomial σ ℚ) :
    MvPolynomial.eval f (MvPolynomial.aeval g φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval f (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem hasMalcevPoly_const {c d : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (g₀ : G) :
    HasMalcevPoly MC (fun _ : Fin d → ℤ => g₀) := by
  intro i
  exact ⟨MvPolynomial.C (MC.coord (QuotientGroup.mk g₀) i : ℚ), fun _ => by simp⟩

private theorem hasMalcevPoly_mul {c d : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) {P₁ P₂ : (Fin d → ℤ) → G}
    (h₁ : HasMalcevPoly MC P₁) (h₂ : HasMalcevPoly MC P₂) :
    HasMalcevPoly MC (fun x => P₁ x * P₂ x) := by
  choose Q₁ hQ₁ using h₁
  choose Q₂ hQ₂ using h₂
  intro i
  refine ⟨MvPolynomial.aeval (Sum.elim Q₁ Q₂) (MC.mulPoly i), fun x => ?_⟩
  rw [mvEval_aeval]
  have hsum : (fun s : Fin MC.D ⊕ Fin MC.D =>
      MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q₁ Q₂ s)) =
      Sum.elim (fun j => (MC.coord (QuotientGroup.mk (P₁ x)) j : ℚ))
        (fun j => (MC.coord (QuotientGroup.mk (P₂ x)) j : ℚ)) := by
    ext s; cases s <;> simp [hQ₁, hQ₂]
  rw [hsum, MC.mul_eq, ← QuotientGroup.mk_mul]

private theorem hasMalcevPoly_inv {c d : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) {P : (Fin d → ℤ) → G} (h : HasMalcevPoly MC P) :
    HasMalcevPoly MC (fun x => (P x)⁻¹) := by
  choose Q hQ using h
  intro i
  refine ⟨MvPolynomial.aeval Q (MC.invPoly i), fun x => ?_⟩
  rw [mvEval_aeval]
  simp_rw [hQ]
  rw [MC.inv_eq, ← QuotientGroup.mk_inv]

private theorem hasMalcevPoly_zpow {c d : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) {P : (Fin d → ℤ) → G} (h : HasMalcevPoly MC P)
    (QE : MvPolynomial (Fin d) ℚ) (E : (Fin d → ℤ) → ℤ)
    (hE : ∀ x : Fin d → ℤ, MvPolynomial.eval (fun j => (x j : ℚ)) QE = (E x : ℚ)) :
    HasMalcevPoly MC (fun x => (P x) ^ (E x)) := by
  choose Q hQ using h
  intro i
  refine ⟨MvPolynomial.aeval (Sum.elim Q (fun _ => QE)) (MC.powPoly i), fun x => ?_⟩
  rw [mvEval_aeval]
  have hsum : (fun s : Fin MC.D ⊕ Unit =>
      MvPolynomial.eval (fun j => (x j : ℚ)) (Sum.elim Q (fun _ => QE) s)) =
      Sum.elim (fun j => (MC.coord (QuotientGroup.mk (P x)) j : ℚ))
        (fun _ => (E x : ℚ)) := by
    ext s; cases s <;> simp [hQ, hE]
  rw [hsum, MC.pow_eq, ← QuotientGroup.mk_zpow]

private theorem hasMalcevPoly_orderedBitProd {c d n : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (F : Fin n → (Fin d → ℤ) → G) (τ : Fin n → Bool)
    (hF : ∀ r : Fin n, HasMalcevPoly MC (F r)) :
    HasMalcevPoly MC (fun x => orderedBitProd (fun r => F r x) τ) := by
  induction n with
  | zero => exact hasMalcevPoly_const MC 1
  | succ n ih =>
    have hprev := ih (fun r => F r.castSucc) (fun r => τ r.castSucc) (fun r => hF r.castSucc)
    have hlast : HasMalcevPoly MC
        (fun x => if τ ⟨n, Nat.lt_succ_self n⟩ then F ⟨n, Nat.lt_succ_self n⟩ x else 1) := by
      by_cases ht : τ ⟨n, Nat.lt_succ_self n⟩ = true
      · simp only [ht]; exact hF ⟨n, Nat.lt_succ_self n⟩
      · simp only [ht]; exact hasMalcevPoly_const MC 1
    exact hasMalcevPoly_mul MC hprev hlast

private theorem wordLength_one {G : Type*} [Group G] (S : Finset G) :
    wordLength S (1 : G) = 0 := by
  unfold wordLength
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨[], rfl, by simp, rfl⟩

private theorem add_rpow_le_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow hp0.ne']
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow hp0.ne']
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hs : 0 < a + b := add_pos hap hbp
      have hsp : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hs p
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hap hs)
          (div_le_one_of_le₀ (by linarith) hs.le) hp1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hbp hs)
          (div_le_one_of_le₀ (by linarith) hs.le) hp1
      have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
        have h11 : 1 = a / (a + b) + b / (a + b) := by
          rw [← add_div, div_self hs.ne']
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := h11
          _ ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := add_le_add h1 h2
          _ = a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := by
              rw [Real.div_rpow ha hs.le, Real.div_rpow hb hs.le]
          _ = (a ^ p + b ^ p) / (a + b) ^ p := by rw [add_div]
      linarith [(le_div_iff₀ hsp).mp hsum]

private theorem ae_tendsto_zero_of_summable_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → X → ℝ}
    (hmeas : ∀ j, Measurable (u j))
    (hnn : ∀ j x, 0 ≤ u j x)
    (hint : ∀ j, Integrable (u j) μ)
    (hsum : Summable (fun j => ∫ x, u j x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 0) := by
  have hlin : ∀ j, ∫⁻ x, ENNReal.ofReal (u j x) ∂μ = ENNReal.ofReal (∫ x, u j x ∂μ) :=
    fun j => (ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ (hnn j))).symm
  have htsum_lt : (∫⁻ x, (∑' j, ENNReal.ofReal (u j x)) ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun j => (hmeas j).ennreal_ofReal.aemeasurable)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hnn j)) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, (∑' j, ENNReal.ofReal (u j x)) < ⊤ :=
    ae_lt_top (by fun_prop) htsum_lt.ne
  filter_upwards [hae_fin] with x hx
  have hsummable_x : Summable (fun j => u j x) := by
    refine summable_of_sum_range_le (c := (∑' j, ENNReal.ofReal (u j x)).toReal)
      (fun j => hnn j x) (fun K => ?_)
    have hle : (∑ j ∈ Finset.range K, ENNReal.ofReal (u j x)) ≤
        ∑' j, ENNReal.ofReal (u j x) :=
      sum_le_tsum (Finset.range K)
    have hrew : ENNReal.ofReal (∑ j ∈ Finset.range K, u j x) =
        ∑ j ∈ Finset.range K, ENNReal.ofReal (u j x) :=
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j x)
    rw [← hrew] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hle
  exact hsummable_x.tendsto_atTop_zero

private theorem avgSymBox_nested {d₁ d₂ : ℕ} (N : ℕ)
    (F : (Fin d₁ → ℤ) → (Fin d₂ → ℤ) → ℝ) :
    avgSymBox N (fun v => avgSymBox N (fun h => F v h)) =
      avgSymBox N (fun x : Fin (d₁ + d₂) → ℤ =>
        F (fun i => x (Fin.castAdd d₂ i)) (fun j => x (Fin.natAdd d₁ j))) := by
  unfold avgSymBox
  let e : ((Fin d₁ → ℤ) × (Fin d₂ → ℤ)) ≃ (Fin (d₁ + d₂) → ℤ) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd d₂ i), fun j => x (Fin.natAdd d₁ j))
      left_inv := fun p => by
        ext i <;> simp [Fin.addCases_left, Fin.addCases_right]
      right_inv := fun x => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right] }
  have hsum : (∑ v ∈ Fintype.piFinset (fun _ : Fin d₁ => symBox N),
      ∑ h ∈ Fintype.piFinset (fun _ : Fin d₂ => symBox N), F v h) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (d₁ + d₂) => symBox N),
        F (fun i => x (Fin.castAdd d₂ i)) (fun j => x (Fin.natAdd d₁ j)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [e, Fin.addCases_left] using hp.1 i
      · simpa [e, Fin.addCases_right] using hp.2 j
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun i => hx (Fin.castAdd d₂ i), fun j => hx (Fin.natAdd d₁ j)⟩
    · intro p _
      have h1 : (fun i => (e p) (Fin.castAdd d₂ i)) = p.1 := by ext i; simp [e, Fin.addCases_left]
      have h2 : (fun j => (e p) (Fin.natAdd d₁ j)) = p.2 := by ext j; simp [e, Fin.addCases_right]
      rw [h1, h2]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, ← mul_inv, ← pow_add, hsum]

private theorem measurable_gowersNorm_orbitProd {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (q N : ℕ) :
    Measurable (fun x => gowersNorm q N (orbitProd S T f x)) := by
  have horb : ∀ n : ℤ, Measurable (fun x => orbitProd S T f x n) := fun n =>
    Finset.measurable_prod _ fun m _ => (hfm m).comp (S.mp ((T m) ^ n)).measurable
  have hterm : ∀ m : ℤ, Measurable (fun x => onInterval N (orbitProd S T f x) m) := by
    intro m; unfold onInterval; split_ifs
    · exact horb m
    · exact measurable_const
  have hconj : ∀ (j : ℕ) {g : X → ℂ}, Measurable g → Measurable (fun x => conjPow j (g x)) := by
    intro j g hg; unfold conjPow; split_ifs
    · exact hg
    · exact Complex.continuous_conj.measurable.comp hg
  have hpow : Measurable (fun x => gowersPow q N (orbitProd S T f x)) := by
    unfold gowersPow gowersInner
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun v _ =>
      Finset.measurable_prod _ fun ω _ => hconj _ (hterm (n + bitDot ω v))
  unfold gowersNorm
  exact ((continuous_const.max Complex.continuous_re).measurable.comp hpow).pow_const _

private theorem measurable_weightedErgAvg_orbitProd {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (w : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x => weightedErgAvg N w (orbitProd S T f x)) := by
  unfold weightedErgAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun n _ => ?_
  exact (Finset.measurable_prod _ fun m _ =>
    (hfm m).comp (S.mp ((T m) ^ n)).measurable).const_mul _

private theorem gowersNorm_trivial_bound (q N : ℕ) (M : ℝ) (hM : 0 ≤ M) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) := by
  unfold gowersNorm
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have h0 : gowersPow q 0 a = 0 := by simp [gowersPow, gowersInner]
    rw [h0, Complex.zero_re, max_self, Real.zero_rpow (by positivity)]
    positivity
  · have hpow_norm : (gowersPow q N a).re ≤ (2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q) := by
      calc (gowersPow q N a).re ≤ ‖gowersPow q N a‖ := Complex.re_le_norm _
        _ ≤ (2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q) := by
            unfold gowersPow gowersInner
            rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
            have hterm : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∀ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                  ‖∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖ ≤
                    (1 + M) ^ (2 ^ q) := by
              intro n _ v _
              rw [norm_prod]
              calc (∏ ω : Fin q → Bool, ‖conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖)
                  ≤ ∏ _ω : Fin q → Bool, (1 + M) := by
                    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
                    rw [norm_conjPow]; unfold onInterval; split_ifs
                    · linarith [ha (n + bitDot ω v)]
                    · rw [norm_zero]; linarith
                _ = (1 + M) ^ (2 ^ q) := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun,
                      Fintype.card_fin, Fintype.card_bool]
            have hsum_le :
                ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                    ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖ ≤
                  (N : ℝ) * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) := by
              calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), _‖
                  ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                      ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                        ‖∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))‖ :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                      ∑ _v ∈ Fintype.piFinset (fun _ : Fin q => symBox N), (1 + M) ^ (2 ^ q) :=
                    Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun v hv => hterm n hn v hv
                _ ≤ (N : ℝ) * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) := by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                    have hc1 : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
                      rw [Int.card_Icc]
                      have htn : ((N : ℤ) + 1 - 1).toNat = N := by omega
                      rw [htn]
                    have hc2 : (((Fintype.piFinset (fun _ : Fin q => symBox N)).card : ℕ) : ℝ) ≤
                        (2 * (N : ℝ)) ^ q := by
                      rw [Fintype.card_piFinset_const]; push_cast
                      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ q
                      have hs : (symBox N).card = 2 * N - 1 := by unfold symBox; rw [Int.card_Ioo]; omega
                      rw [hs]; exact_mod_cast (Nat.sub_le (2 * N) 1)
                    rw [hc1]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 (by positivity))
                      (Nat.cast_nonneg N)
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
            calc ((N : ℝ) ^ (q + 1))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), _‖
                ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q))) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = ((N : ℝ) ^ q)⁻¹ * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) := by
                  rw [pow_succ', mul_inv_rev, mul_assoc (((N : ℝ) ^ q)⁻¹),
                    inv_mul_cancel_left₀ hN_pos.ne']
              _ ≤ 1 * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) :=
                  mul_le_mul_of_nonneg_right
                    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN1))) (by positivity)
              _ = (2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q) := one_mul _
    have hmax_le : max 0 (gowersPow q N a).re ≤ (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) :=
      max_le (by positivity) (hpow_norm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have hge1 : 1 ≤ (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) := by
      have h1 : 1 ≤ 1 + (2 * (N : ℝ)) ^ q := le_add_of_nonneg_right (by positivity)
      have h2 : 1 ≤ (1 + M) ^ (2 ^ q) := one_le_pow₀ (by linarith)
      nlinarith
    have hexp_le1 : (1 : ℝ) / ((2 ^ q : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
    calc (max 0 (gowersPow q N a).re) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ))
        ≤ ((1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q)) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (le_max_left 0 _) hmax_le (by positivity)
      _ ≤ ((1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 hexp_le1
      _ = (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) := Real.rpow_one _

private theorem act_zpow_nat_eq_iterate {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (U : G) :
    ∀ (n : ℕ) (x : X), S.act (U ^ (n : ℤ)) x = (S.act U)^[n] x
  | 0, x => by simp [S.act_one]
  | n + 1, x => by
    rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_add, zpow_one,
      S.act_mul, act_zpow_nat_eq_iterate S U n x, Function.iterate_succ_apply']

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa using ha0.add hs0

private theorem orbitProd_update_eq {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G) (l : Fin k)
    (f : Fin k → X → ℂ) (g : X → ℂ) (x : X) (n : ℤ) :
    orbitProd S T (Function.update f l g) x n =
      g (S.act ((T l) ^ n) x) *
        ∏ m ∈ Finset.univ.erase l, f m (S.act ((T m) ^ n) x) := by
  unfold orbitProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

private theorem lacunary_summable (ρ : ℝ) (hρ1 : 1 < ρ) (γ η C₁ C₂ : ℝ)
    (hγ1 : 1 < γ) (hη0 : 0 < η) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ J₀ : ℕ, (∀ j, J₀ ≤ j → 3 ≤ ⌊ρ ^ j⌋₊) ∧
      Summable (fun k : ℕ =>
        C₁ * (Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ) +
          C₂ * (⌊ρ ^ (k + J₀)⌋₊ : ℝ) ^ (-η)) := by
  have hρ0 : 0 < ρ := by linarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (Real.log 4 / Real.log ρ + 1)
  have hJ₀_log : Real.log 4 + Real.log ρ < (J₀ : ℝ) * Real.log ρ := by
    have h2 := mul_lt_mul_of_pos_right hJ₀ hlogρ
    rw [add_mul, div_mul_cancel₀ _ hlogρ.ne', one_mul] at h2
    exact h2
  have hρJ₀ : ∀ j, J₀ ≤ j → (4 : ℝ) ≤ ρ ^ j := by
    intro j hj
    have hj_log : Real.log 4 < (j : ℝ) * Real.log ρ := by
      have hle : (J₀ : ℝ) * Real.log ρ ≤ (j : ℝ) * Real.log ρ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hlogρ.le
      linarith
    rw [← Real.log_pow] at hj_log
    exact ((Real.log_lt_log_iff (by norm_num) (pow_pos hρ0 j)).mp hj_log).le
  have hfloor3 : ∀ j, J₀ ≤ j → 3 ≤ ⌊ρ ^ j⌋₊ := fun j hj =>
    Nat.le_floor (by have := hρJ₀ j hj; norm_num at *; linarith)
  have hfloor_half : ∀ j, J₀ ≤ j → (ρ ^ j) / 2 ≤ (⌊ρ ^ j⌋₊ : ℝ) := fun j hj => by
    have h4 := hρJ₀ j hj
    have hlt := Nat.lt_floor_add_one (ρ ^ j)
    linarith
  refine ⟨J₀, hfloor3, ?_⟩
  have hsum1 : Summable (fun k : ℕ => C₁ * (Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ)) := by
    have hp_base : Summable (fun n : ℕ => (n : ℝ) ^ (-γ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hp_shift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-γ)) :=
      (_root_.summable_nat_add_iff 1).mpr hp_base
    have hp_scaled : Summable (fun k : ℕ =>
        (C₁ * (Real.log ρ) ^ (-γ)) * (((k + 1 : ℕ) : ℝ)) ^ (-γ)) :=
      hp_shift.mul_left _
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg hC₁ (Real.rpow_nonneg
        (Real.log_nonneg (by
          have : 3 ≤ ⌊ρ ^ (k + J₀)⌋₊ := hfloor3 _ (Nat.le_add_left _ _)
          exact_mod_cast (by omega : 1 ≤ ⌊ρ ^ (k + J₀)⌋₊))) _))
      (fun k => ?_) hp_scaled
    have hhalf := hfloor_half (k + J₀) (Nat.le_add_left J₀ k)
    have hpos_half : 0 < ρ ^ (k + J₀) / 2 := by positivity
    have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log ρ ≤ Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ) := by
      have h1 : Real.log (ρ ^ (k + J₀) / 2) ≤ Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ) :=
        Real.log_le_log hpos_half hhalf
      have h2 : Real.log (ρ ^ (k + J₀) / 2) =
          ((k : ℝ) + (J₀ : ℝ)) * Real.log ρ - Real.log 2 := by
        rw [Real.log_div (pow_pos hρ0 _).ne' (by norm_num), Real.log_pow]
        push_cast; rfl
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      push_cast; linarith
    have hlb_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log ρ := by positivity
    have hrpow := Real.rpow_le_rpow_of_nonpos hlb_pos hlog_ge (by linarith : -γ ≤ 0)
    calc C₁ * (Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ)
        ≤ C₁ * (((k + 1 : ℕ) : ℝ) * Real.log ρ) ^ (-γ) :=
          mul_le_mul_of_nonneg_left hrpow hC₁
      _ = (C₁ * (Real.log ρ) ^ (-γ)) * (((k + 1 : ℕ) : ℝ)) ^ (-γ) := by
          rw [Real.mul_rpow (by positivity) hlogρ.le]; ring
  have hsum2 : Summable (fun k : ℕ => C₂ * (⌊ρ ^ (k + J₀)⌋₊ : ℝ) ^ (-η)) := by
    have hr_pos : 0 < ρ ^ (-η) := Real.rpow_pos_of_pos hρ0 _
    have hr_lt1 : ρ ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ1 (by linarith)
    have hgeom : Summable (fun k : ℕ => C₂ * (ρ ^ (-η)) ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left C₂
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
    have hhalf := hfloor_half (k + J₀) (Nat.le_add_left J₀ k)
    have hJ4 := hρJ₀ J₀ (le_refl J₀)
    have hge_pow : ρ ^ k ≤ (⌊ρ ^ (k + J₀)⌋₊ : ℝ) := by
      have : ρ ^ (k + J₀) / 2 = ρ ^ k * (ρ ^ J₀ / 2) := by rw [pow_add]; ring
      have h2 : (2 : ℝ) ≤ ρ ^ J₀ / 2 := by linarith
      have hpk : 0 < ρ ^ k := pow_pos hρ0 k
      nlinarith
    have hrpow := Real.rpow_le_rpow_of_nonpos (pow_pos hρ0 k) hge_pow (by linarith : -η ≤ 0)
    calc C₂ * (⌊ρ ^ (k + J₀)⌋₊ : ℝ) ^ (-η)
        ≤ C₂ * (ρ ^ k) ^ (-η) := mul_le_mul_of_nonneg_left hrpow hC₂
      _ = C₂ * (ρ ^ (-η)) ^ k := by
          rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul hρ0.le, mul_comm (k : ℝ) (-η),
            Real.rpow_mul hρ0.le, Real.rpow_natCast]
  exact hsum1.add hsum2

/-! ## Section 2: Main Theorem 9(a) Case II (`2`-step `k`-tuples) -/

/-- Theorem 9(a) (Case II, `2`-step `k`-tuples): Quantitative multiple mixing at order
`2^{s+1+t₀+L}` with `β > 2^{r₀}` implies fixed-weight a.e. vanishing (`s = 0`),
Gowers `U^{s+1}` a.e. vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase
a.e. vanishing when satisfied for infinitely many `s ≥ 1`. -/
theorem thm_mixing_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ (r₀ t₀ L : ℕ), 1 ≤ r₀ ∧ 1 ≤ t₀ + L ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (D : Set (X → ℂ)),
        (∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0) →
        (∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
          ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
            (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε) →
        ∀ (f : Fin k → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
          ∫ x, f l x ∂μ = 0 →
          let qMixAt (s : ℕ) : Prop :=
            ∃ β : ℝ, (2 : ℝ) ^ r₀ < β ∧
              ∀ g₀ ∈ D, ∃ C_g : ℝ, 0 < C_g ∧
                ∀ (F : Finset G), F.card = 2 ^ (s + 1 + t₀ + L) →
                  ∀ (Δ : ℕ), 1 ≤ Δ →
                    (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
                    ∀ (σ : G → Bool),
                      ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ‖ ≤
                        C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
          (qMixAt 0 →
            ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x))
                atTop (𝓝 0)) ∧
          (∀ s : ℕ, 1 ≤ s → qMixAt s →
            ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N (orbitProd S T f x))
              atTop (𝓝 0)) ∧
          ((∃ᶠ s : ℕ in atTop, qMixAt s) →
            (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
              Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
            (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
              Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
                (orbitProd S T f x)) atTop (𝓝 0))) := by
  have hTl_ne1 : T l ≠ 1 := fun h => hTlinf (h ▸ IsOfFinOrder.one)
  obtain ⟨M₁, t₀, L, R, p, ht₀, hp, d, z, b, hR1, hcases, hd_struct, hz_struct, hbounds⟩ :=
    NilpotentGowers.Proofs.TwoStepPET.thm_2step hG hk T hT l hTl_ne1
  have htL_pos : 1 ≤ t₀ + L := by
    by_cases hN : ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
    · by_cases hC : ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
      · have := hcases.2.1 ⟨hC, hN⟩; omega
      · have := hcases.1 hC; omega
    · have := hcases.2.2 hN; omega
  obtain ⟨MC⟩ := (NilpotentGowers.Proofs.lem_malcev_a hG Sgen hSgen).2
  -- Vertex index type and shift map for `twoStepBoxIntegral`
  let Idx (s : ℕ) := (Fin (s + 1) → Bool) × (Fin t₀ → Bool) × (Fin L → Bool)
  let vShift (s : ℕ) (ξ : Idx s) (x : Fin ((s + 1) + p) → ℤ) : G :=
    twoStepVertexShift (T l) d z (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j))
      ξ.1 ξ.2.1 ξ.2.2
  -- Mal'cev polynomiality of `b`, `d`, `z`, and vertex differences
  have hpoly_b : ∀ (j : Fin L) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        b j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) =>
          x (Fin.natAdd (s + 1) ⟨i.1, by omega⟩)))) := by
    intro j s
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
            { toFun := fun w => fn (Multiplicative.ofAdd
                (@Fin.snoc n (fun _ => ℤ) (Multiplicative.toAdd w) 0))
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
            ext k; cases k using Fin.lastCases <;> simp
          let e_last : Fin (n + 1) → ℤ := Pi.single (Fin.last n) (1 : ℤ)
          have hsingle_zsmul :
              Multiplicative.ofAdd (Pi.single (Fin.last n) (v (Fin.last n)) : Fin (n + 1) → ℤ) =
                (Multiplicative.ofAdd e_last) ^ (v (Fin.last n)) := by
            rw [← ofAdd_zsmul]; congr 1; ext k; dsimp [e_last]
            by_cases hk : k = Fin.last n
            · subst hk; simp
            · simp [hk]
          have h1 : fn (Multiplicative.ofAdd v) =
              fn_init (Multiplicative.ofAdd (fun i => v i.castSucc)) *
                (fn (Multiplicative.ofAdd e_last)) ^ (v (Fin.last n)) := by
            conv_lhs => rw [hv_split]
            rw [ofAdd_add, map_mul, hsingle_zsmul, map_zpow]; rfl
          rw [h1, ih fn_init (fun i => v i.castSucc)]
          conv_rhs => unfold orderedBitProd
          simp only [↓reduceIte]
          have hF_eq :
              (fun r : Fin n => (fn_init (Multiplicative.ofAdd (Pi.single r (1 : ℤ)))) ^ (v r.castSucc)) =
              (fun r : Fin n => (fn (Multiplicative.ofAdd (Pi.single r.castSucc (1 : ℤ)))) ^ (v r.castSucc)) := by
            funext i
            have hsnoc : @Fin.snoc n (fun _ => ℤ) (Pi.single i (1 : ℤ)) 0 =
                Pi.single i.castSucc (1 : ℤ) := by
              ext k; cases k using Fin.lastCases with
              | last => simp
              | cast i' =>
                by_cases hii : i' = i
                · subst hii; simp
                · have hne : i'.castSucc ≠ i.castSucc := fun h => hii (Fin.castSucc_inj.mp h)
                  simp [Pi.single_eq_of_ne hii, Pi.single_eq_of_ne hne]
            dsimp [fn_init]; rw [hsnoc]
          rw [hF_eq]; rfl
      exact hrec (M₁ + 1) (b j) u
    have hEq : (fun x : Fin ((s + 1) + p) → ℤ => b j (Multiplicative.ofAdd (proj_x x))) =
        fun x => orderedBitProd (fun r : Fin (M₁ + 1) =>
          (b j (Multiplicative.ofAdd (Pi.single r 1))) ^ (proj_x x r)) (fun _ => true) :=
      funext fun x => hsum_single (proj_x x)
    rw [hEq]
    refine hasMalcevPoly_orderedBitProd MC
      (fun r x => (b j (Multiplicative.ofAdd (Pi.single r 1))) ^ (proj_x x r))
      (fun _ => true) fun r => ?_
    exact hasMalcevPoly_zpow MC (hasMalcevPoly_const MC _)
      (MvPolynomial.X (Fin.natAdd (s + 1) ⟨r.1, by omega⟩))
      (fun x => proj_x x r) (fun _ => by simp [proj_x])
  have hpoly_d : ∀ (t : Fin t₀) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        d t (fun k_p => x (Fin.natAdd (s + 1) k_p))) := by
    intro t s
    obtain ⟨_, _, m_t, _, _, _, _, _, hq_poly⟩ := hd_struct t
    obtain ⟨m_q, idx₁, idx₂, P_q, val_q, _, hP_eval, hq_eq⟩ := hq_poly
    let tIdx : Fin p := ⟨t.1, by omega⟩
    let q_fn (x : Fin ((s + 1) + p) → ℤ) : G :=
      orderedBitProd (fun r : Fin m_q =>
        ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p))))
        (fun _ => true)
    have hq_mal : HasMalcevPoly MC q_fn := by
      refine hasMalcevPoly_orderedBitProd MC
        (fun r x => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p))))
        (fun _ => true) fun r => ?_
      refine hasMalcevPoly_zpow MC (hasMalcevPoly_const MC _)
        (MvPolynomial.rename (Fin.natAdd (s + 1)) (P_q r))
        (fun x => val_q r (fun k_p => x (Fin.natAdd (s + 1) k_p))) fun x => ?_
      rw [MvPolynomial.eval_rename]; exact hP_eval r _
    have hd_eq : (fun x : Fin ((s + 1) + p) → ℤ =>
        d t (fun k_p => x (Fin.natAdd (s + 1) k_p))) =
        fun x => q_fn x * (T l * (T m_t)⁻¹) ^ (x (Fin.natAdd (s + 1) tIdx)) := by
      ext x
      have h1 := hq_eq (fun k_p => x (Fin.natAdd (s + 1) k_p))
      dsimp [q_fn, tIdx] at h1 ⊢
      rw [← h1]; group
    rw [hd_eq]
    exact hasMalcevPoly_mul MC hq_mal
      (hasMalcevPoly_zpow MC (hasMalcevPoly_const MC _)
        (MvPolynomial.X (Fin.natAdd (s + 1) tIdx))
        (fun x => x (Fin.natAdd (s + 1) tIdx)) (fun _ => by simp))
  have hpoly_z : ∀ (j : Fin L) (s : ℕ),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ =>
        z j (fun k_p => x (Fin.natAdd (s + 1) k_p))) := by
    intro j s
    obtain ⟨_, hz_eq, _, _⟩ := hz_struct j
    have heq : (fun x : Fin ((s + 1) + p) → ℤ =>
        z j (fun k_p => x (Fin.natAdd (s + 1) k_p))) =
        fun x => (b j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) =>
          x (Fin.natAdd (s + 1) ⟨i.1, by omega⟩)))) ^
          (x (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩)) :=
      funext fun x => hz_eq _
    rw [heq]
    exact hasMalcevPoly_zpow MC (hpoly_b j s)
      (MvPolynomial.X (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩))
      (fun x => x (Fin.natAdd (s + 1) ⟨M₁ + 1 + j.1, by omega⟩)) (fun _ => by simp)
  have hpoly_diff : ∀ (s : ℕ) (ξ₁ ξ₂ : Idx s),
      HasMalcevPoly MC (fun x : Fin ((s + 1) + p) → ℤ => vShift s ξ₁ x * (vShift s ξ₂ x)⁻¹) := by
    intro s ξ₁ ξ₂
    have hv : ∀ ξ : Idx s, HasMalcevPoly MC (vShift s ξ) := fun ξ => by
      dsimp [vShift, twoStepVertexShift]
      exact hasMalcevPoly_mul MC
        (hasMalcevPoly_mul MC
          (hasMalcevPoly_zpow MC (hasMalcevPoly_const MC (T l))
            (∑ i : Fin (s + 1), if ξ.1 i then MvPolynomial.X (Fin.castAdd p i) else 0)
            (fun x => bitDot ξ.1 (fun i => x (Fin.castAdd p i)))
            fun x => by
              unfold bitDot; rw [map_sum]; push_cast
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp)
          (hasMalcevPoly_orderedBitProd MC
            (fun t x => d t (fun k_p => x (Fin.natAdd (s + 1) k_p))) ξ.2.1
            fun t => hpoly_d t s))
        (hasMalcevPoly_orderedBitProd MC
          (fun j x => z j (fun k_p => x (Fin.natAdd (s + 1) k_p))) ξ.2.2
          fun j => hpoly_z j s)
    exact hasMalcevPoly_mul MC (hv ξ₁) (hasMalcevPoly_inv MC (hv ξ₂))
  -- Non-constancy modulo `MC.torSub` of every distinct vertex pair ratio
  have hord_one : ∀ {n : ℕ} (τ : Fin n → Bool),
      orderedBitProd (fun _ : Fin n => (1 : G)) τ = 1 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro τ; unfold orderedBitProd; rw [ih]; split_ifs <;> simp
  have hord_single : ∀ {n : ℕ} (i₀ : Fin n) (g₀ : G) (f_g : Fin n → G) (τ : Fin n → Bool),
      f_g i₀ = g₀ → (∀ i, i ≠ i₀ → f_g i = 1) →
      orderedBitProd f_g τ = if τ i₀ then g₀ else 1 := by
    intro n; induction n with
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
          have := i₀.2; have : i₀.1 ≠ n := fun h => hlast (Fin.ext h); omega
        let i₀' : Fin n := ⟨i₀.1, hi₀_lt⟩
        have hi₀_eq : i₀'.castSucc = i₀ := Fin.ext rfl
        rw [ih i₀' g₀ (fun i => f_g i.castSucc) (fun i => τ i.castSucc)
          (by rw [hi₀_eq, h0])
          (fun i hi => hother i.castSucc (by
            rw [← hi₀_eq]; exact fun h => hi (Fin.castSucc_inj.mp h)))]
        rw [hother ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hlast), ite_self, mul_one, hi₀_eq]
  have hord_center : ∀ {n : ℕ} (f_g : Fin n → G) (τ : Fin n → Bool),
      (∀ i, f_g i ∈ Subgroup.center G) →
      orderedBitProd f_g τ ∈ Subgroup.center G := by
    intro n; induction n with
    | zero => intro _ _ _; exact Subgroup.one_mem _
    | succ n ih =>
      intro f_g τ hc; unfold orderedBitProd
      refine Subgroup.mul_mem _ (ih _ _ fun i => hc i.castSucc) ?_
      split_ifs
      · exact hc _
      · exact Subgroup.one_mem _
  have hnonconst_diff : ∀ (s : ℕ) (ξ₁ ξ₂ : Idx s), ξ₁ ≠ ξ₂ →
      ∃ x y : Fin ((s + 1) + p) → ℤ,
        QuotientGroup.mk (s := MC.torSub) (vShift s ξ₁ x * (vShift s ξ₂ x)⁻¹) ≠
        QuotientGroup.mk (s := MC.torSub) (vShift s ξ₁ y * (vShift s ξ₂ y)⁻¹) := by
    intro s ξ₁ ξ₂ hne
    have hd_zero : ∀ t : Fin t₀, d t 0 = 1 := fun t => (hd_struct t).2.2.choose_spec.2.2.1 0 rfl
    have hz_zero : ∀ j : Fin L, z j 0 = 1 := fun j => by rw [(hz_struct j).2.1 0]; simp
    have h0_val : ∀ ξ : Idx s, vShift s ξ 0 = 1 := fun ξ => by
      dsimp [vShift, twoStepVertexShift]
      have hb : bitDot ξ.1 0 = 0 := by unfold bitDot; simp
      have hd1 : (fun t => d t 0) = fun _ => 1 := funext hd_zero
      have hz1 : (fun j => z j 0) = fun _ => 1 := funext hz_zero
      change (T l) ^ (bitDot ξ.1 0) * orderedBitProd (fun t => d t 0) ξ.2.1 *
        orderedBitProd (fun j => z j 0) ξ.2.2 = 1
      rw [hb, zpow_zero, hd1, hz1, hord_one, hord_one, mul_one, mul_one]
    by_cases hω : ξ₁.1 ≠ ξ₂.1
    · have hex : ∃ i₀ : Fin (s + 1), ξ₁.1 i₀ ≠ ξ₂.1 i₀ := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨0, @Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ (1 : ℤ)) 0, ?_⟩
      rw [h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
      intro hEq
      have htor : vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0) *
          (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0))⁻¹ ∈ MC.torSub := by
        have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
      have hfin : IsOfFinOrder
          (vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0) *
            (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0))⁻¹) := by
        have hmem : _ ∈ (MC.torSub : Set G) := htor
        rwa [MC.tor_carrier] at hmem
      have hvs : ∀ ξ : Idx s,
          vShift s ξ (@Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0) =
            (T l) ^ (if ξ.1 i₀ then (1 : ℤ) else 0) := by
        intro ξ; dsimp [vShift, twoStepVertexShift]
        have hl : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0
            (Fin.castAdd p i)) = Pi.single i₀ 1 := by ext i; simp [Fin.addCases_left]
        have hr : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ) (Pi.single i₀ 1) 0
            (Fin.natAdd (s + 1) j)) = 0 := by ext j; simp [Fin.addCases_right]
        rw [hl, hr]
        have hd1 : (fun t => d t 0) = fun _ => 1 := funext hd_zero
        have hz1 : (fun j => z j 0) = fun _ => 1 := funext hz_zero
        rw [hd1, hz1, hord_one, hord_one, mul_one, mul_one]
        congr 1; unfold bitDot
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hvs ξ₁, hvs ξ₂] at hfin
      cases hb1 : ξ₁.1 i₀ <;> cases hb2 : ξ₂.1 i₀
      · exact hi₀ (hb1.trans hb2.symm)
      · simp [hb1, hb2] at hfin; exact hTlinf hfin
      · simp [hb1, hb2] at hfin; exact hTlinf hfin
      · exact hi₀ (hb1.trans hb2.symm)
    · push Not at hω
      by_cases hτ : ξ₁.2.1 ≠ ξ₂.2.1
      · have hex : ∃ t₀_idx : Fin t₀, ξ₁.2.1 t₀_idx ≠ ξ₂.2.1 t₀_idx := by
          by_contra hall; push Not at hall; exact hτ (funext hall)
        obtain ⟨t₀_idx, ht₀_idx⟩ := hex
        obtain ⟨_, _, m_t, hm_ne, hm_comm, _, hd_single_t, _, _⟩ := hd_struct t₀_idx
        let tIdx : Fin p := ⟨t₀_idx.1, by omega⟩
        let h₁ : Fin p → ℤ := Pi.single tIdx 1
        refine ⟨0, @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁, ?_⟩
        rw [h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
        intro hEq
        have htor : vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) *
            (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁))⁻¹ ∈ MC.torSub := by
          have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
        have hfin : IsOfFinOrder
            (vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) *
              (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁))⁻¹) := by
          have hmem : _ ∈ (MC.torSub : Set G) := htor
          rwa [MC.tor_carrier] at hmem
        have hz_h1 : ∀ j : Fin L, z j h₁ = 1 := fun j => by
          rw [(hz_struct j).2.1 h₁]
          have hne_u : (⟨M₁ + 1 + j.1, by omega⟩ : Fin p) ≠ tIdx := by
            intro h; have := congrArg Fin.val h; dsimp [tIdx] at this; omega
          simp [h₁, Pi.single_eq_of_ne hne_u]
        have hd_other : ∀ t : Fin t₀, t ≠ t₀_idx → d t h₁ = 1 := fun t hne_t => by
          apply (hd_struct t).2.2.choose_spec.2.2.1 h₁
          have hne_idx : (⟨t.1, by omega⟩ : Fin p) ≠ tIdx := by
            intro h; exact hne_t (Fin.ext (congrArg (@Fin.val p) h))
          exact Pi.single_eq_of_ne hne_idx 1
        have hd_at : d t₀_idx h₁ = T l * (T m_t)⁻¹ := by simpa [h₁, tIdx] using hd_single_t 1
        have hvs : ∀ ξ : Idx s,
            vShift s ξ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) =
              if ξ.2.1 t₀_idx then T l * (T m_t)⁻¹ else 1 := by
          intro ξ; dsimp [vShift, twoStepVertexShift]
          have hl : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁
              (Fin.castAdd p i)) = 0 := by ext i; simp [Fin.addCases_left]
          have hr : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁
              (Fin.natAdd (s + 1) j)) = h₁ := by ext j; simp [Fin.addCases_right]
          rw [hl, hr]
          have hb : bitDot ξ.1 0 = 0 := by unfold bitDot; simp
          have hz1 : (fun j => z j h₁) = fun _ => 1 := funext hz_h1
          rw [hb, zpow_zero, one_mul, hz1, hord_one, mul_one]
          exact hord_single t₀_idx (T l * (T m_t)⁻¹) (fun t => d t h₁) _ hd_at hd_other
        rw [hvs ξ₁, hvs ξ₂] at hfin
        cases hb1 : ξ₁.2.1 t₀_idx <;> cases hb2 : ξ₂.2.1 t₀_idx
        · exact ht₀_idx (hb1.trans hb2.symm)
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [one_mul, isOfFinOrder_inv_iff] at hfin; exact hCinf m_t hm_ne hm_comm hfin
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [inv_one, mul_one] at hfin; exact hCinf m_t hm_ne hm_comm hfin
        · exact ht₀_idx (hb1.trans hb2.symm)
      · push Not at hτ
        have hε : ξ₁.2.2 ≠ ξ₂.2.2 := fun h => hne (Prod.ext hω (Prod.ext hτ h))
        have hex : ∃ j₀ : Fin L, ξ₁.2.2 j₀ ≠ ξ₂.2.2 j₀ := by
          by_contra hall; push Not at hall; exact hε (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨_, hz_j₀_eq, _, hz_j₀_cases⟩ := hz_struct j₀
        have hex_r : ∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
            (sgn = 1 ∨ sgn = -1) ∧ m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
            b j₀ (Multiplicative.ofAdd (Pi.single r 1)) = ⁅T l, T m_r⁆ ^ sgn := by
          rcases hz_j₀_cases with ⟨m_star, hm_ne, hm_nc, hm_eq⟩ |
              ⟨r, m_r, sgn, _, _, hsgn, hm_ne, hm_nc, hm_eq⟩
          · exact ⟨⟨M₁, Nat.lt_succ_self M₁⟩, m_star, -1, Or.inr rfl, hm_ne, hm_nc, by simpa using hm_eq 1⟩
          · exact ⟨r, m_r, sgn, hsgn, hm_ne, hm_nc, by simpa using hm_eq 1⟩
        obtain ⟨r, m_r, sgn, hsgn, hm_ne, hm_nc, hb_r⟩ := hex_r
        let rIdx : Fin p := ⟨r.1, by omega⟩
        let uIdx₀ : Fin p := ⟨M₁ + 1 + j₀.1, by omega⟩
        let h₁ : Fin p → ℤ := Pi.single rIdx 1 + Pi.single uIdx₀ 1
        refine ⟨0, @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁, ?_⟩
        rw [h0_val ξ₁, h0_val ξ₂, inv_one, mul_one]
        intro hEq
        have htor : vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) *
            (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁))⁻¹ ∈ MC.torSub := by
          have hEq' := hEq.symm; rwa [QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hEq'
        have hfin : IsOfFinOrder
            (vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) *
              (vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁))⁻¹) := by
          have hmem : _ ∈ (MC.torSub : Set G) := htor
          rwa [MC.tor_carrier] at hmem
        have hz_other : ∀ j : Fin L, j ≠ j₀ → z j h₁ = 1 := fun j hne_j => by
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
          have hu_val : h₁ uIdx₀ = 1 := by simp [h₁, Pi.single_eq_of_ne hne_ru]
          have hproj_val : (fun i : Fin (M₁ + 1) => h₁ ⟨i.1, by omega⟩) = Pi.single r 1 := by
            ext i
            have hne_iu : (⟨i.1, by omega⟩ : Fin p) ≠ uIdx₀ := by
              intro h; have := congrArg Fin.val h; dsimp [uIdx₀] at this; omega
            dsimp [h₁]; rw [Pi.single_eq_of_ne hne_iu, add_zero]
            by_cases hir : i = r
            · subst hir; simp [rIdx]
            · have hne_ir : (⟨i.1, by omega⟩ : Fin p) ≠ rIdx := by
                intro h; exact hir (Fin.ext (congrArg (@Fin.val p) h))
              simp [Pi.single_eq_of_ne hir, Pi.single_eq_of_ne hne_ir]
          dsimp only; rw [hu_val, zpow_one, hproj_val, hb_r]
        let A_pref : G := (T l) ^ (bitDot ξ₁.1 0) * orderedBitProd (fun t => d t h₁) ξ₁.2.1
        let Z₁ : G := orderedBitProd (fun j => z j h₁) ξ₁.2.2
        let Z₂ : G := orderedBitProd (fun j => z j h₁) ξ₂.2.2
        have hvs_eq : ∀ ξ : Idx s,
            vShift s ξ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) =
              (T l) ^ (bitDot ξ.1 0) * orderedBitProd (fun t => d t h₁) ξ.2.1 *
                orderedBitProd (fun j => z j h₁) ξ.2.2 := fun ξ => by
          dsimp [vShift, twoStepVertexShift]
          have hl : (fun i => @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁
              (Fin.castAdd p i)) = 0 := by ext i; simp [Fin.addCases_left]
          have hr : (fun j => @Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁
              (Fin.natAdd (s + 1) j)) = h₁ := by ext j; simp [Fin.addCases_right]
          rw [hl, hr]
        have hgs1 : vShift s ξ₁ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) = A_pref * Z₁ := hvs_eq ξ₁
        have hgs2 : vShift s ξ₂ (@Fin.addCases (s + 1) p (fun _ => ℤ) 0 h₁) = A_pref * Z₂ := by
          rw [hvs_eq ξ₂]; dsimp [A_pref, Z₂]; rw [← hω, ← hτ]
        have hZ_diff_c : Z₁ * Z₂⁻¹ ∈ Subgroup.center G :=
          Subgroup.mul_mem _ (hord_center _ _ fun j => (hz_struct j).2.2.1 h₁)
            (Subgroup.inv_mem _ (hord_center _ _ fun j => (hz_struct j).2.2.1 h₁))
        have hcancel : (A_pref * Z₁) * (A_pref * Z₂)⁻¹ = Z₁ * Z₂⁻¹ := by
          have hcommA : A_pref * (Z₁ * Z₂⁻¹) = (Z₁ * Z₂⁻¹) * A_pref :=
            Subgroup.mem_center_iff.mp hZ_diff_c A_pref
          calc (A_pref * Z₁) * (A_pref * Z₂)⁻¹ = A_pref * (Z₁ * Z₂⁻¹) * A_pref⁻¹ := by group
            _ = (Z₁ * Z₂⁻¹) * A_pref * A_pref⁻¹ := by rw [hcommA]
            _ = Z₁ * Z₂⁻¹ := by group
        rw [hgs1, hgs2, hcancel] at hfin
        have hZ₁_eq : Z₁ = if ξ₁.2.2 j₀ then ⁅T l, T m_r⁆ ^ sgn else 1 :=
          hord_single j₀ _ _ _ hz_at hz_other
        have hZ₂_eq : Z₂ = if ξ₂.2.2 j₀ then ⁅T l, T m_r⁆ ^ sgn else 1 :=
          hord_single j₀ _ _ _ hz_at hz_other
        rw [hZ₁_eq, hZ₂_eq] at hfin
        have hcomm_inf : ¬ IsOfFinOrder (⁅T l, T m_r⁆ ^ sgn) := by
          rcases hsgn with rfl | rfl
          · rw [zpow_one]; exact hNinf m_r hm_ne hm_nc
          · rw [zpow_neg_one, isOfFinOrder_inv_iff]; exact hNinf m_r hm_ne hm_nc
        cases hb1 : ξ₁.2.2 j₀ <;> cases hb2 : ξ₂.2.2 j₀
        · exact hj₀ (hb1.trans hb2.symm)
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [one_mul, isOfFinOrder_inv_iff] at hfin; exact hcomm_inf hfin
        · rw [hb1, hb2] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          rw [inv_one, mul_one] at hfin; exact hcomm_inf hfin
        · exact hj₀ (hb1.trans hb2.symm)
  -- Now instantiate `r₀ := R`, `t₀ := t₀`, `L := L`
  refine ⟨R, t₀, L, hR1, htL_pos, ?_⟩
  intro X instMeasX μ S D hD_meas hD_dense f hfm hfb hfl0
  have : IsProbabilityMeasure μ := S.isProb
  let qMixAt (s : ℕ) : Prop :=
    ∃ β : ℝ, (2 : ℝ) ^ R < β ∧
      ∀ g₀ ∈ D, ∃ C_g : ℝ, 0 < C_g ∧
        ∀ (F : Finset G), F.card = 2 ^ (s + 1 + t₀ + L) →
          ∀ (Δ : ℕ), 1 ≤ Δ →
            (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
            ∀ (σ : G → Bool),
              ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ‖ ≤
                C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
  -- Uniform bounds on each `f m`
  choose C_f_raw hC_f_raw using hfb
  let M_f : Fin k → ℝ := fun m => max 1 (C_f_raw m)
  have hM_f_pos : ∀ m, 0 < M_f m := fun m => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_f_bound : ∀ m x, ‖f m x‖ ≤ M_f m := fun m x =>
    le_trans (hC_f_raw m x) (le_max_right 1 _)
  let M_other : ℝ := ∏ m ∈ Finset.univ.erase l, M_f m
  have hM_other_pos : 0 < M_other := Finset.prod_pos fun m _ => hM_f_pos m
  have hother_bound : ∀ (x : X) (n : ℤ),
      ‖∏ m ∈ Finset.univ.erase l, f m (S.act ((T m) ^ n) x)‖ ≤ M_other := by
    intro x n
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => hM_f_bound m _
  -- Step 1: Single element `g₀ ∈ D` in slot `l`
  have hsingle : ∀ g₀ ∈ D,
      (qMixAt 0 →
        ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
          ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
            (orbitProd S T (Function.update f l g₀) x)) atTop (𝓝 0)) ∧
      (∀ (s : ℕ), qMixAt s →
        ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
          (orbitProd S T (Function.update f l g₀) x)) atTop (𝓝 0)) := by
    intro g₀ hg₀
    obtain ⟨hg₀m, ⟨Cg_raw, hCg_raw⟩, _⟩ := hD_meas g₀ hg₀
    let Mg : ℝ := max 1 Cg_raw
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hMg_bound : ∀ x, ‖g₀ x‖ ≤ Mg := fun x => le_trans (hCg_raw x) (le_max_right 1 _)
    let g₀' : X → ℂ := fun x => ((Mg⁻¹ : ℝ) : ℂ) * g₀ x
    have hg₀'m : Measurable g₀' := hg₀m.const_mul _
    have hg₀'1 : ∀ x, ‖g₀' x‖ ≤ 1 := fun x => by
      simp only [g₀', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hMg_pos)]
      exact (inv_mul_le_iff₀ hMg_pos).mpr (by simpa using hMg_bound x)
    let f_sc : Fin k → X → ℂ := fun m x =>
      if m = l then g₀' x else ((M_f m)⁻¹ : ℝ) * f m x
    have hf_sc_m : ∀ m, Measurable (f_sc m) := fun m => by
      dsimp [f_sc]; split_ifs
      · exact hg₀'m
      · exact (hfm m).const_mul _
    have hf_sc_1 : ∀ m x, ‖f_sc m x‖ ≤ 1 := fun m x => by
      dsimp [f_sc]; split_ifs
      · exact hg₀'1 x
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hM_f_pos m))]
        exact (inv_mul_le_iff₀ (hM_f_pos m)).mpr (by simpa using hM_f_bound m x)
    have hf_sc_l : f_sc l = g₀' := by funext x; simp [f_sc]
    have horb_scale : ∀ (x : X) (n : ℤ),
        orbitProd S T (Function.update f l g₀) x n =
          (((Mg * M_other : ℝ)) : ℂ) * orbitProd S T f_sc x n := by
      intro x n
      rw [orbitProd_update_eq]
      unfold orbitProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [hf_sc_l, g₀']
      have hprod_other :
          (∏ m ∈ Finset.univ.erase l, f_sc m (S.act ((T m) ^ n) x)) =
            (((M_other⁻¹ : ℝ)) : ℂ) *
              ∏ m ∈ Finset.univ.erase l, f m (S.act ((T m) ^ n) x) := by
        have hcongr : (∏ m ∈ Finset.univ.erase l, f_sc m (S.act ((T m) ^ n) x)) =
            ∏ m ∈ Finset.univ.erase l, (((M_f m)⁻¹ : ℝ) : ℂ) * f m (S.act ((T m) ^ n) x) :=
          Finset.prod_congr rfl fun m hm => by simp [f_sc, Finset.ne_of_mem_erase hm]
        rw [hcongr, Finset.prod_mul_distrib]
        congr 1
        simp only [M_other]
        push_cast
        rw [Finset.prod_inv_distrib]
      rw [hprod_other]
      have hMg_ne : ((Mg : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMg_pos.ne'
      have hMo_ne : ((M_other : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_other_pos.ne'
      push_cast
      field_simp
    -- Good/bad box decay for `twoStepBoxIntegral`
    have hbox_decay : ∀ (s : ℕ), qMixAt s →
        ∃ (β C_good C_bad : ℝ), (2 : ℝ) ^ R < β ∧ 0 < C_good ∧ 0 < C_bad ∧
          ∀ (N : ℕ), 3 ≤ N →
            (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
              avgSymBox N (fun h : Fin p → ℤ =>
                ‖twoStepBoxIntegral S (T l) d z g₀' v h‖)) ≤
              C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ∧
            (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
              avgSymBox N (fun h : Fin p → ℤ =>
                ‖twoStepBoxIntegral S (T l) d z g₀' v h‖ ^ 2)) ≤
              C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
      intro s ⟨β, hβ, hDf⟩
      classical
      obtain ⟨C_g, hCg_pos, hmix⟩ := hDf g₀ hg₀
      let d_dim := (s + 1) + p
      let pairs : Finset (Idx s × Idx s) := Finset.univ.filter (fun q => q.1 ≠ q.2)
      have hpair_mc : ∀ q : Idx s × Idx s, q ∈ pairs →
          ∃ C_q : ℝ, 0 < C_q ∧ ∀ (N : ℕ), 2 ≤ N →
            (((Fintype.piFinset (fun _ : Fin d_dim => symBox N)).filter
              (fun x => (wordLength Sgen (vShift s q.1 x * (vShift s q.2 x)⁻¹) : ℝ) ≤
                (N : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ))))).card : ℝ) /
                ((2 * (N : ℝ) - 1) ^ d_dim) ≤
              C_q * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        intro q hq
        have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
        simpa using NilpotentGowers.Proofs.lem_malcev_c hG Sgen hSgen MC
          (fun x => vShift s q.1 x * (vShift s q.2 x)⁻¹)
          (hpoly_diff s q.1 q.2) (hnonconst_diff s q.1 q.2 hne)
      choose C_pair hC_pair using fun (q : pairs) => hpair_mc q.1 q.2
      let C_bad : ℝ := 1 + ∑ q : pairs, C_pair q
      have hCbad_pos : 0 < C_bad := by
        have : 0 ≤ ∑ q : pairs, C_pair q := Finset.sum_nonneg fun q _ => (hC_pair q).1.le
        linarith
      let θ₀ : ℝ := (1 : ℝ) / (2 * (2 : ℝ))
      have hθ₀_pos : 0 < θ₀ := by positivity
      let C_good : ℝ := C_g * θ₀ ^ (-β)
      have hCgood_pos : 0 < C_good := mul_pos hCg_pos (Real.rpow_pos_of_pos hθ₀_pos _)
      refine ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, fun N hN3 => ?_⟩
      have hN2 : 2 ≤ N := by omega
      have hbox_pos : 0 < (2 * (N : ℝ) - 1) ^ d_dim := by
        apply pow_pos; have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
      have hbox_le1 : ∀ (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ),
          ‖twoStepBoxIntegral S (T l) d z g₀' v h‖ ≤ 1 := by
        intro v h
        unfold twoStepBoxIntegral
        calc ‖∫ w, _ ∂μ‖
            ≤ ∫ w, ‖∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
                conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
                  (g₀' (S.act (twoStepVertexShift (T l) d z v h ω τ ε) w))‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const 1) (ae_of_all _ fun w => ?_)
              dsimp only
              rw [norm_prod]
              refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
              rw [norm_prod]
              refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
              rw [norm_prod]
              refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => ?_
              rw [norm_conjPow]; exact hg₀'1 _
          _ = 1 := by simp
      let B : Finset (Fin d_dim → ℤ) := Fintype.piFinset (fun _ : Fin d_dim => symBox N)
      let badSet : Finset (Fin d_dim → ℤ) :=
        B.filter (fun x => ∃ q ∈ pairs,
          (wordLength Sgen (vShift s q.1 x * (vShift s q.2 x)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)
      have hbad_frac : (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d_dim) ≤
          C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        have hsub : badSet ⊆ pairs.attach.biUnion (fun q =>
            B.filter (fun x =>
              (wordLength Sgen (vShift s q.1.1 x * (vShift s q.1.2 x)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)) := by
          intro x hx
          simp only [badSet, Finset.mem_filter] at hx
          obtain ⟨hxB, q, hq, hle⟩ := hx
          rw [Finset.mem_biUnion]
          exact ⟨⟨q, hq⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hxB, hle⟩⟩
        have hcard_le : (badSet.card : ℝ) ≤
            ∑ q : pairs, ((B.filter (fun x =>
              (wordLength Sgen (vShift s q.1.1 x * (vShift s q.1.2 x)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d_dim)
            ≤ (∑ q : pairs, ((B.filter (fun x =>
                (wordLength Sgen (vShift s q.1.1 x * (vShift s q.1.2 x)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ)) /
                ((2 * (N : ℝ) - 1) ^ d_dim) :=
              div_le_div_of_nonneg_right hcard_le hbox_pos.le
          _ = ∑ q : pairs, (((B.filter (fun x =>
                (wordLength Sgen (vShift s q.1.1 x * (vShift s q.1.2 x)⁻¹) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ) /
                ((2 * (N : ℝ) - 1) ^ d_dim)) := by rw [Finset.sum_div]
          _ ≤ ∑ q : pairs, C_pair q * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
              Finset.sum_le_sum fun q _ => (hC_pair q).2 N hN2
          _ = (∑ q : pairs, C_pair q) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Finset.sum_mul]
          _ ≤ C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by simp [C_bad]) (by positivity)
      have hgood_pt : ∀ x ∈ B, x ∉ badSet →
          ‖twoStepBoxIntegral S (T l) d z g₀'
              (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j))‖ ≤
            C_good * (Real.log (N : ℝ)) ^ (-β) := by
        intro x hxB hxGood
        simp only [badSet, Finset.mem_filter, hxB, true_and, not_exists, not_and, not_le] at hxGood
        let Δ : ℕ := ⌊(N : ℝ) ^ θ₀⌋₊ + 1
        have hΔ1 : 1 ≤ Δ := Nat.le_add_left 1 _
        have hΔ_all : ∀ ξ ξ' : Idx s, ξ ≠ ξ' →
            Δ ≤ wordLength Sgen (vShift s ξ x * (vShift s ξ' x)⁻¹) := by
          intro ξ ξ' hne
          have hgt := hxGood (ξ, ξ') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          exact (Nat.floor_lt (by positivity)).mpr hgt
        have hinj : Function.Injective (fun ξ : Idx s => vShift s ξ x) := by
          intro ξ ξ' heq; dsimp only at heq
          by_contra hne
          have hle := hΔ_all ξ ξ' hne
          rw [heq, mul_inv_cancel, wordLength_one] at hle
          omega
        let Fset : Finset G := Finset.univ.image (fun ξ : Idx s => vShift s ξ x)
        have hFcard : Fset.card = 2 ^ (s + 1 + t₀ + L) := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
            Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_bool]
          rw [← pow_add, ← pow_add, ← add_assoc]
        have hFsep : ∀ g ∈ Fset, ∀ g' ∈ Fset, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹) := by
          intro g hg g' hg' hgg'
          obtain ⟨ξ, _, rfl⟩ := Finset.mem_image.mp hg
          obtain ⟨ξ', _, rfl⟩ := Finset.mem_image.mp hg'
          exact hΔ_all ξ ξ' (fun h => hgg' (h ▸ rfl))
        let σ : G → Bool := fun g =>
          if h : ∃ ξ : Idx s, vShift s ξ x = g then
            let ξ := Classical.choose h
            decide (¬ Even (bitWeight ξ.1 + bitWeight ξ.2.1 + bitWeight ξ.2.2))
          else false
        have hσ_eq : ∀ ξ : Idx s,
            σ (vShift s ξ x) =
              decide (¬ Even (bitWeight ξ.1 + bitWeight ξ.2.1 + bitWeight ξ.2.2)) := by
          intro ξ
          have hex : ∃ η : Idx s, vShift s η x = vShift s ξ x := ⟨ξ, rfl⟩
          simp only [σ, hex, ↓reduceDIte]
          rw [hinj (Classical.choose_spec hex)]
        have hconj_parity : ∀ (n : ℕ) (z : ℂ),
            conjPow (if decide (¬ Even n) then 1 else 0) z = conjPow n z := by
          intro n z; by_cases hn : Even n <;> simp [conjPow, hn]
        have hscale :
            twoStepBoxIntegral S (T l) d z g₀'
                (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j)) =
              (((Mg⁻¹ ^ (2 ^ (s + 1 + t₀ + L)) : ℝ)) : ℂ) *
                ∫ w, (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ := by
          unfold twoStepBoxIntegral
          have hrew : ∀ w : X,
              (∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
                conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
                  (g₀' (S.act (twoStepVertexShift (T l) d z
                    (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j)) ω τ ε) w))) =
              (((Mg⁻¹ ^ (2 ^ (s + 1 + t₀ + L)) : ℝ)) : ℂ) *
                (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) := by
            intro w
            rw [Finset.prod_image (fun ξ _ ξ' _ h => hinj h)]
            simp_rw [hσ_eq, hconj_parity]
            have hpull : ∀ ξ : Idx s,
                conjPow (bitWeight ξ.1 + bitWeight ξ.2.1 + bitWeight ξ.2.2)
                  (g₀' (S.act (vShift s ξ x) w)) =
                ((Mg⁻¹ : ℝ) : ℂ) *
                  conjPow (bitWeight ξ.1 + bitWeight ξ.2.1 + bitWeight ξ.2.2)
                    (g₀ (S.act (vShift s ξ x) w)) := fun ξ => by
              simp only [g₀', conjPow_mul, conjPow_ofReal]
            let F_fn : Idx s → ℂ := fun ξ =>
              conjPow (bitWeight ξ.1 + bitWeight ξ.2.1 + bitWeight ξ.2.2)
                (g₀' (S.act (vShift s ξ x) w))
            have hinner : ∀ ω : Fin (s + 1) → Bool,
                (∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool, F_fn (ω, (τ, ε))) =
                  ∏ q_p : (Fin t₀ → Bool) × (Fin L → Bool), F_fn (ω, q_p) :=
              fun ω => (Fintype.prod_prod_type (fun q_p => F_fn (ω, q_p))).symm
            change (∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
                F_fn (ω, (τ, ε))) = _
            simp_rw [hinner]
            rw [← Fintype.prod_prod_type F_fn]
            dsimp only [F_fn]
            simp_rw [hpull, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
            have hcard_idx : Fintype.card (Idx s) = 2 ^ (s + 1 + t₀ + L) := by
              simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
              rw [← pow_add, ← pow_add, ← add_assoc]
            rw [hcard_idx]
            push_cast
            rfl
          simp_rw [hrew]
          exact integral_const_mul _ _
        have hMg_inv_le1 : Mg⁻¹ ^ (2 ^ (s + 1 + t₀ + L)) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hMg_pos.le) (inv_le_one_of_one_le₀ (le_max_left 1 Cg_raw))
        rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hMg_pos.le) _)]
        have hβ_pos : 0 < β := lt_trans (by positivity) hβ
        calc Mg⁻¹ ^ (2 ^ (s + 1 + t₀ + L)) *
              ‖∫ w, (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ‖
            ≤ 1 * (C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)) :=
              mul_le_mul hMg_inv_le1 (hmix Fset hFcard Δ hΔ1 hFsep σ) (norm_nonneg _) zero_le_one
          _ = C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β) := one_mul _
          _ ≤ C_good * (Real.log (N : ℝ)) ^ (-β) := by
              have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
                have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
              have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
              have hΔ_ge : (N : ℝ) ^ θ₀ ≤ 2 + (Δ : ℝ) := by
                have hlt : (N : ℝ) ^ θ₀ < (⌊(N : ℝ) ^ θ₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have hcast : (Δ : ℝ) = (⌊(N : ℝ) ^ θ₀⌋₊ : ℝ) + 1 := by simp [Δ]
                linarith
              have hlog_ge : θ₀ * Real.log (N : ℝ) ≤ Real.log (2 + (Δ : ℝ)) := by
                rw [← Real.log_rpow (by linarith : (0 : ℝ) < (N : ℝ))]
                exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hΔ_ge
              have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hθ₀_pos hlogN_pos) hlog_ge
                (by linarith : -β ≤ 0)
              calc C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
                  ≤ C_g * (θ₀ * Real.log (N : ℝ)) ^ (-β) :=
                    mul_le_mul_of_nonneg_left hrpow hCg_pos.le
                _ = C_good * (Real.log (N : ℝ)) ^ (-β) := by
                    rw [Real.mul_rpow hθ₀_pos.le hlogN_pos.le]; simp only [C_good]; ring
      have hBcard : (B.card : ℝ) = (2 * (N : ℝ) - 1) ^ d_dim := by
        have hsym : (symBox N).card = 2 * N - 1 := by unfold symBox; rw [Int.card_Ioo]; omega
        rw [Fintype.card_piFinset_const, hsym]; push_cast
        have h1 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [h1]
      constructor
      · rw [avgSymBox_nested]
        unfold avgSymBox
        have hsum_split :
            (∑ x ∈ B, ‖twoStepBoxIntegral S (T l) d z g₀'
                (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j))‖) ≤
              (B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1 := by
          calc (∑ x ∈ B, _)
              ≤ ∑ x ∈ B, (if x ∈ badSet then (1 : ℝ) else C_good * (Real.log (N : ℝ)) ^ (-β)) := by
                refine Finset.sum_le_sum fun x hx => ?_
                split_ifs with hbad
                · exact hbox_le1 _ _
                · exact hgood_pt x hx hbad
            _ ≤ ∑ x ∈ B, (C_good * (Real.log (N : ℝ)) ^ (-β) + if x ∈ badSet then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun x _ => ?_
                have hnn : 0 ≤ C_good * (Real.log (N : ℝ)) ^ (-β) :=
                  mul_nonneg hCgood_pos.le
                    (Real.rpow_nonneg (Real.log_nonneg (by
                      have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3; linarith)) _)
                split_ifs <;> linarith
            _ = (B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
                have hfilt : B.filter (fun x => x ∈ badSet) = badSet := by
                  ext x; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
                rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        calc ((2 * (N : ℝ) - 1) ^ d_dim)⁻¹ * ∑ x ∈ B, _
            ≤ ((2 * (N : ℝ) - 1) ^ d_dim)⁻¹ *
                ((B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hbox_pos.le)
          _ = C_good * (Real.log (N : ℝ)) ^ (-β) + (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d_dim) := by
              rw [hBcard, mul_add, inv_mul_cancel_left₀ hbox_pos.ne', mul_one, div_eq_inv_mul]
          _ ≤ C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
              add_le_add_right hbad_frac _
      · rw [avgSymBox_nested]
        unfold avgSymBox
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
          have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
        have hsum_split :
            (∑ x ∈ B, ‖twoStepBoxIntegral S (T l) d z g₀'
                (fun i => x (Fin.castAdd p i)) (fun j => x (Fin.natAdd (s + 1) j))‖ ^ 2) ≤
              (B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1 := by
          calc (∑ x ∈ B, _)
              ≤ ∑ x ∈ B, (if x ∈ badSet then (1 : ℝ) else C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) := by
                refine Finset.sum_le_sum fun x hx => ?_
                split_ifs with hbad
                · exact pow_le_one₀ (norm_nonneg _) (hbox_le1 _ _)
                · have h1 := hgood_pt x hx hbad
                  calc _ ≤ (C_good * (Real.log (N : ℝ)) ^ (-β)) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) h1 2
                    _ = C_good ^ 2 * ((Real.log (N : ℝ)) ^ (-β)) ^ (2 : ℕ) := mul_pow _ _ 2
                    _ = C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) := by
                        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (-β)) 2,
                          ← Real.rpow_mul hlogN_pos.le]; congr 2; ring
            _ ≤ ∑ x ∈ B, (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + if x ∈ badSet then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun x _ => ?_
                have hnn : 0 ≤ C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) := by positivity
                split_ifs <;> linarith
            _ = (B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
                have hfilt : B.filter (fun x => x ∈ badSet) = badSet := by
                  ext x; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
                rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        calc ((2 * (N : ℝ) - 1) ^ d_dim)⁻¹ * ∑ x ∈ B, _
            ≤ ((2 * (N : ℝ) - 1) ^ d_dim)⁻¹ *
                ((B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hbox_pos.le)
          _ = C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d_dim) := by
              rw [hBcard, mul_add, inv_mul_cancel_left₀ hbox_pos.ne', mul_one, div_eq_inv_mul]
          _ ≤ C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
              add_le_add_right hbad_frac _
    let RatIn : Type := {ρ : ℚ // 1 < ρ ∧ ρ < 2}
    have : Countable RatIn := Subtype.countable
    have h1bdd_sc : ∀ x n, ‖orbitProd S T f_sc x n‖ ≤ 1 := fun x n => by
      unfold orbitProd; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf_sc_1 m _
    constructor
    · -- s = 0 weighted averages
      intro hq0 w ⟨B_raw, hB_raw⟩
      let Bw : ℝ := max 1 B_raw
      have hBw_pos : 0 < Bw := lt_of_lt_of_le zero_lt_one (le_max_left 1 B_raw)
      let w' : ℤ → ℂ := fun n => ((Bw⁻¹ : ℝ) : ℂ) * w n
      have hw'1 : ∀ n : ℤ, ‖w' n‖ ≤ 1 := fun n => by
        simp only [w', norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hBw_pos)]
        exact (inv_mul_le_iff₀ hBw_pos).mpr
          (by rw [mul_one]; exact le_trans (hB_raw n) (le_max_right 1 B_raw))
      obtain ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, hdecay0⟩ := hbox_decay 0 hq0
      let p_exp : ℝ := (2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))
      have hp_pos : 0 < p_exp := zpow_pos (by norm_num) _
      have hp_le1 : p_exp ≤ 1 := by
        simpa only [zpow_zero] using
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -((R + 1 : ℕ) : ℤ) ≤ 0)
      have hp_eq : p_exp = (2 * (2 : ℝ) ^ R)⁻¹ := by
        simp only [p_exp, zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, mul_comm]
      let γ : ℝ := β / (2 : ℝ) ^ R
      have hγ1 : 1 < γ := (one_lt_div (by positivity)).mpr hβ
      let η : ℝ := p_exp / 2
      have hη0 : 0 < η := by positivity
      have hae_rat : ∀ ρ : RatIn, ∀ᵐ x ∂μ,
          Tendsto (fun j : ℕ => gowersNorm 1 ⌊((ρ.1 : ℚ) : ℝ) ^ j⌋₊
            (fun n => w' n * orbitProd S T f_sc x n)) atTop (𝓝 0) := by
        intro ⟨ρ, hρ1, _⟩
        have hρ1' : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
        obtain ⟨J₀, hJ₀3, hsum_lac⟩ := lacunary_summable (ρ : ℝ) hρ1' γ η
          (2 * (C_good ^ 2) ^ p_exp) (2 * C_bad ^ p_exp) hγ1 hη0 (by positivity) (by positivity)
        let u : ℕ → X → ℝ := fun j x =>
          ‖weightedErgAvg ⌊(ρ : ℝ) ^ (j + J₀)⌋₊ w' (orbitProd S T f_sc x)‖ ^ 2
        have hu_meas : ∀ j, Measurable (u j) := fun j =>
          ((measurable_weightedErgAvg_orbitProd S T f_sc hf_sc_m w' _).norm).pow_const 2
        have hu_nn : ∀ j x, 0 ≤ u j x := fun _ _ => sq_nonneg _
        have hu_bdd : ∀ j x, u j x ≤ 1 := fun j x => by
          have hN3 := hJ₀3 (j + J₀) (Nat.le_add_left J₀ j)
          set N := ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
          have hN1 : 1 ≤ N := by omega
          have hle1 : ‖weightedErgAvg N w' (orbitProd S T f_sc x)‖ ≤ 1 := by
            unfold weightedErgAvg
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
            rw [inv_mul_le_iff₀ hNpos, mul_one]
            calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w' n * orbitProd S T f_sc x n‖
                ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w' n * orbitProd S T f_sc x n‖ := norm_sum_le _ _
              _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  rw [norm_mul]
                  nlinarith [hw'1 n, h1bdd_sc x n, norm_nonneg (w' n),
                    norm_nonneg (orbitProd S T f_sc x n)]
              _ = (N : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
                  have htn : ((N : ℤ) + 1 - 1).toNat = N := by omega
                  rw [htn]
          exact pow_le_one₀ (norm_nonneg _) hle1
        have hu_int : ∀ j, Integrable (u j) μ := fun j =>
          Integrable.of_bound (hu_meas j).aestronglyMeasurable 1
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn j x)]; exact hu_bdd j x)
        have hu_int_le : ∀ j, ∫ x, u j x ∂μ ≤
            (2 * (C_good ^ 2) ^ p_exp) * (Real.log (⌊(ρ : ℝ) ^ (j + J₀)⌋₊ : ℝ)) ^ (-γ) +
              (2 * C_bad ^ p_exp) * (⌊(ρ : ℝ) ^ (j + J₀)⌋₊ : ℝ) ^ (-η) := fun j => by
          set N := ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
          have hN3 : 3 ≤ N := hJ₀3 (j + J₀) (Nat.le_add_left J₀ j)
          have hN1 : 1 ≤ N := by omega
          have h2st := (hbounds X μ S f_sc hf_sc_m hf_sc_1).2 w' hw'1 N hN1
          rw [hf_sc_l] at h2st
          have hdec := (hdecay0 N hN3).2
          have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
            have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
          have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
          have havg_nn : 0 ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
              avgSymBox N (fun h : Fin p → ℤ => ‖twoStepBoxIntegral S (T l) d z g₀' v₁ h‖ ^ 2)) := by
            unfold avgSymBox
            exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _))
              (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
          calc ∫ x, u j x ∂μ
              ≤ 2 * (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                  avgSymBox N (fun h : Fin p → ℤ =>
                    ‖twoStepBoxIntegral S (T l) d z g₀' v₁ h‖ ^ 2))) ^ p_exp := h2st
            _ ≤ 2 * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) +
                  C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p_exp :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg_nn hdec hp_pos.le) (by norm_num)
            _ ≤ 2 * ((C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) ^ p_exp +
                  (C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p_exp) :=
                mul_le_mul_of_nonneg_left
                  (add_rpow_le_rpow_add
                    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlogN_pos.le _))
                    (mul_nonneg hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                    hp_pos hp_le1) (by norm_num)
            _ = (2 * (C_good ^ 2) ^ p_exp) * (Real.log (N : ℝ)) ^ (-γ) +
                  (2 * C_bad ^ p_exp) * (N : ℝ) ^ (-η) := by
                rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hlogN_pos.le _),
                  Real.mul_rpow hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
                  ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul (Nat.cast_nonneg N)]
                have he1 : -2 * β * p_exp = -γ := by rw [hp_eq]; simp only [γ]; field_simp
                have he2 : -(1 : ℝ) / 2 * p_exp = -η := by simp only [η]; ring
                rw [he1, he2]; ring
        have hu_sum : Summable (fun j => ∫ x, u j x ∂μ) :=
          Summable.of_nonneg_of_le (fun j => integral_nonneg (hu_nn j)) hu_int_le hsum_lac
        have hae_u := ae_tendsto_zero_of_summable_integral hu_meas hu_nn hu_int hu_sum
        filter_upwards [hae_u] with x hx
        have hx_sqrt : Tendsto (fun j => Real.sqrt (u j x)) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hx
        have hx_gn : Tendsto (fun j => gowersNorm 1 ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
            (fun n => w' n * orbitProd S T f_sc x n)) atTop (𝓝 0) := by
          refine hx_sqrt.congr fun j => ?_
          have hN3 := hJ₀3 (j + J₀) (Nat.le_add_left J₀ j)
          simp only [u, Real.sqrt_sq (norm_nonneg _),
            gowersNorm_one_weighted_eq_norm (by omega : 1 ≤ ⌊(ρ : ℝ) ^ (j + J₀)⌋₊)]
        exact (tendsto_add_atTop_iff_nat J₀).mp hx_gn
      rw [← ae_all_iff] at hae_rat
      filter_upwards [hae_rat] with x hx
      have h1bdd : ∀ n : ℤ, ‖w' n * orbitProd S T f_sc x n‖ ≤ 1 := fun n => by
        rw [norm_mul]
        nlinarith [hw'1 n, h1bdd_sc x n, norm_nonneg (w' n), norm_nonneg (orbitProd S T f_sc x n)]
      have hgn_all : Tendsto (fun N : ℕ => gowersNorm 1 N
          (fun n => w' n * orbitProd S T f_sc x n)) atTop (𝓝 0) :=
        (NilpotentGowers.Proofs.Gowers.lem_gowers_c (q := 1) le_rfl _ h1bdd).2
          fun ρ hρ1 hρ2 => hx ⟨ρ, hρ1, hρ2⟩
      have hnorm_w' : Tendsto (fun N : ℕ =>
          ‖weightedErgAvg N w' (orbitProd S T f_sc x)‖) atTop (𝓝 0) := by
        refine hgn_all.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN1
        exact gowersNorm_one_weighted_eq_norm hN1 w' _
      have hw'_zero := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_w'
      have hscale_w : ∀ N : ℕ,
          weightedErgAvg N w (orbitProd S T (Function.update f l g₀) x) =
            (((Bw * (Mg * M_other) : ℝ)) : ℂ) * weightedErgAvg N w' (orbitProd S T f_sc x) := by
        intro N
        unfold weightedErgAvg
        rw [← mul_assoc, mul_comm (((Bw * (Mg * M_other) : ℝ)) : ℂ) ((N : ℂ)⁻¹), mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [horb_scale x n]
        simp only [w']
        have hBwne : ((Bw : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBw_pos.ne'
        push_cast; field_simp
      simp_rw [hscale_w]
      simpa using hw'_zero.const_mul (((Bw * (Mg * M_other) : ℝ)) : ℂ)
    · -- Arbitrary s ≥ 0 Gowers U^{s+1} norm
      intro s hqs
      obtain ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, hdecays⟩ := hbox_decay s hqs
      let p_exp : ℝ := (2 : ℝ) ^ (-(R : ℤ))
      have hp_pos : 0 < p_exp := zpow_pos (by norm_num) _
      have hp_le1 : p_exp ≤ 1 := by
        simpa only [zpow_zero] using
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(R : ℤ) ≤ 0)
      have hp_eq : p_exp = ((2 : ℝ) ^ R)⁻¹ := by simp [p_exp, zpow_neg]
      let γ : ℝ := β / (2 : ℝ) ^ R
      have hγ1 : 1 < γ := (one_lt_div (by positivity)).mpr hβ
      let η : ℝ := p_exp / 2
      have hη0 : 0 < η := by positivity
      have hae_rat : ∀ ρ : RatIn, ∀ᵐ x ∂μ,
          Tendsto (fun j : ℕ => gowersNorm (s + 1) ⌊((ρ.1 : ℚ) : ℝ) ^ j⌋₊
            (orbitProd S T f_sc x)) atTop (𝓝 0) := by
        intro ⟨ρ, hρ1, _⟩
        have hρ1' : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
        obtain ⟨J₀, hJ₀3, hsum_lac⟩ := lacunary_summable (ρ : ℝ) hρ1' γ η
          ((2 : ℝ) ^ (s + 2) * C_good ^ p_exp) ((2 : ℝ) ^ (s + 2) * C_bad ^ p_exp)
          hγ1 hη0 (by positivity) (by positivity)
        let u : ℕ → X → ℝ := fun j x =>
          (gowersNorm (s + 1) ⌊(ρ : ℝ) ^ (j + J₀)⌋₊ (orbitProd S T f_sc x)) ^ (2 ^ (s + 1))
        have hu_meas : ∀ j, Measurable (u j) := fun j =>
          (measurable_gowersNorm_orbitProd S T f_sc hf_sc_m (s + 1) _).pow_const _
        have hu_nn : ∀ j x, 0 ≤ u j x := fun _ _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
        have hu_int : ∀ j, Integrable (u j) μ := fun j => by
          set N := ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
          let B_j : ℝ := ((1 + (2 * (N : ℝ)) ^ (s + 1)) * (1 + 1) ^ (2 ^ (s + 1))) ^ (2 ^ (s + 1))
          refine Integrable.of_bound (hu_meas j).aestronglyMeasurable B_j (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn j x)]
          exact pow_le_pow_left₀ (gowersNorm_nonneg _ _ _)
            (gowersNorm_trivial_bound (s + 1) N 1 zero_le_one _ (h1bdd_sc x)) _
        have hu_int_le : ∀ j, ∫ x, u j x ∂μ ≤
            ((2 : ℝ) ^ (s + 2) * C_good ^ p_exp) * (Real.log (⌊(ρ : ℝ) ^ (j + J₀)⌋₊ : ℝ)) ^ (-γ) +
              ((2 : ℝ) ^ (s + 2) * C_bad ^ p_exp) * (⌊(ρ : ℝ) ^ (j + J₀)⌋₊ : ℝ) ^ (-η) := fun j => by
          set N := ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
          have hN3 : 3 ≤ N := hJ₀3 (j + J₀) (Nat.le_add_left J₀ j)
          have hN1 : 1 ≤ N := by omega
          have h2st := (hbounds X μ S f_sc hf_sc_m hf_sc_1).1 s N hN1
          rw [hf_sc_l] at h2st
          have hdec := (hdecays N hN3).1
          have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
            have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
          have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
          have havg_nn : 0 ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
              avgSymBox N (fun h : Fin p → ℤ => ‖twoStepBoxIntegral S (T l) d z g₀' v h‖)) := by
            unfold avgSymBox
            exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _))
              (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _))
                (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
          calc ∫ x, u j x ∂μ
              ≤ (2 : ℝ) ^ (s + 2) * (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                  avgSymBox N (fun h : Fin p → ℤ =>
                    ‖twoStepBoxIntegral S (T l) d z g₀' v h‖))) ^ p_exp := h2st
            _ ≤ (2 : ℝ) ^ (s + 2) *
                  (C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p_exp :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg_nn hdec hp_pos.le) (by positivity)
            _ ≤ (2 : ℝ) ^ (s + 2) *
                  ((C_good * (Real.log (N : ℝ)) ^ (-β)) ^ p_exp +
                    (C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p_exp) :=
                mul_le_mul_of_nonneg_left
                  (add_rpow_le_rpow_add
                    (mul_nonneg hCgood_pos.le (Real.rpow_nonneg hlogN_pos.le _))
                    (mul_nonneg hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                    hp_pos hp_le1) (by positivity)
            _ = ((2 : ℝ) ^ (s + 2) * C_good ^ p_exp) * (Real.log (N : ℝ)) ^ (-γ) +
                  ((2 : ℝ) ^ (s + 2) * C_bad ^ p_exp) * (N : ℝ) ^ (-η) := by
                rw [Real.mul_rpow hCgood_pos.le (Real.rpow_nonneg hlogN_pos.le _),
                  Real.mul_rpow hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
                  ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul (Nat.cast_nonneg N)]
                have he1 : -β * p_exp = -γ := by rw [hp_eq]; simp only [γ]; ring
                have he2 : -(1 : ℝ) / 2 * p_exp = -η := by simp only [η]; ring
                rw [he1, he2]; ring
        have hu_sum : Summable (fun j => ∫ x, u j x ∂μ) :=
          Summable.of_nonneg_of_le (fun j => integral_nonneg (hu_nn j)) hu_int_le hsum_lac
        have hae_u := ae_tendsto_zero_of_summable_integral hu_meas hu_nn hu_int hu_sum
        filter_upwards [hae_u] with x hx
        let e_inv : ℝ := (1 : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ)
        have he_pos : 0 < e_inv := by positivity
        have hx_root : Tendsto (fun j => (u j x) ^ e_inv) atTop (𝓝 0) := by
          have hcont := (Real.continuous_rpow_const he_pos.le).tendsto 0
          rw [Real.zero_rpow he_pos.ne'] at hcont
          exact hcont.comp hx
        have hx_gn : Tendsto (fun j => gowersNorm (s + 1) ⌊(ρ : ℝ) ^ (j + J₀)⌋₊
            (orbitProd S T f_sc x)) atTop (𝓝 0) := by
          refine hx_root.congr fun j => ?_
          simp only [u, e_inv]
          rw [← Real.rpow_natCast _ (2 ^ (s + 1)), ← Real.rpow_mul (gowersNorm_nonneg _ _ _),
            mul_one_div_cancel (by positivity), Real.rpow_one]
        exact (tendsto_add_atTop_iff_nat J₀).mp hx_gn
      rw [← ae_all_iff] at hae_rat
      filter_upwards [hae_rat] with x hx
      have hgn_all : Tendsto (fun N : ℕ => gowersNorm (s + 1) N (orbitProd S T f_sc x))
          atTop (𝓝 0) :=
        (NilpotentGowers.Proofs.Gowers.lem_gowers_c (by omega) _ (h1bdd_sc x)).2
          fun ρ hρ1 hρ2 => hx ⟨ρ, hρ1, hρ2⟩
      have hscale_gn : ∀ N : ℕ,
          gowersNorm (s + 1) N (orbitProd S T (Function.update f l g₀) x) =
            (Mg * M_other) * gowersNorm (s + 1) N (orbitProd S T f_sc x) := by
        intro N
        have heq_seq : orbitProd S T (Function.update f l g₀) x =
            fun n => (((Mg * M_other : ℝ)) : ℂ) * orbitProd S T f_sc x n :=
          funext fun n => horb_scale x n
        rw [congrArg (gowersNorm (s + 1) N) heq_seq, gowersNorm_const_mul (by omega),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hMg_pos hM_other_pos)]
      simp_rw [hscale_gn]
      simpa using hgn_all.const_mul (Mg * M_other)
  -- Step 2: Finite linear combinations of `D` in slot `l`
  have hlincomb : ∀ (m : ℕ) (cs : Fin m → ℂ) (gs : Fin m → X → ℂ), (∀ i, gs i ∈ D) →
      (Measurable (fun x => ∑ i : Fin m, cs i * gs i x)) ∧
      (∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ x, ‖∑ i : Fin m, cs i * gs i x‖ ≤ M_h) ∧
      (qMixAt 0 →
        ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
          ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
            (orbitProd S T (Function.update f l (fun x => ∑ i : Fin m, cs i * gs i x)) x))
            atTop (𝓝 0)) ∧
      (∀ (s : ℕ), 1 ≤ s → qMixAt s →
        ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
          (orbitProd S T (Function.update f l (fun x => ∑ i : Fin m, cs i * gs i x)) x))
          atTop (𝓝 0)) := by
    intro m cs gs hgs
    have hgm : ∀ i, Measurable (gs i) := fun i => (hD_meas (gs i) (hgs i)).1
    choose C_i hC_i using fun i => (hD_meas (gs i) (hgs i)).2.1
    refine ⟨Finset.measurable_sum _ fun i _ => (hgm i).const_mul (cs i), ?_, ?_, ?_⟩
    · refine ⟨∑ i : Fin m, ‖cs i‖ * max 0 (C_i i),
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (le_max_left 0 _), fun x => ?_⟩
      calc ‖∑ i : Fin m, cs i * gs i x‖
          ≤ ∑ i : Fin m, ‖cs i * gs i x‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ‖cs i‖ * max 0 (C_i i) :=
            Finset.sum_le_sum fun i _ => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (le_trans (hC_i i x) (le_max_right 0 _)) (norm_nonneg _)
    · intro hq0 w hw
      have hae_i : ∀ i : Fin m, ∀ᵐ x ∂μ,
          Tendsto (fun N => weightedErgAvg N w (orbitProd S T (Function.update f l (gs i)) x))
            atTop (𝓝 0) := fun i => (hsingle (gs i) (hgs i)).1 hq0 w hw
      rw [← ae_all_iff] at hae_i
      filter_upwards [hae_i] with x hx
      have hlin_w : ∀ N : ℕ,
          weightedErgAvg N w
            (orbitProd S T (Function.update f l (fun y => ∑ i : Fin m, cs i * gs i y)) x) =
          ∑ i : Fin m, cs i * weightedErgAvg N w (orbitProd S T (Function.update f l (gs i)) x) := by
        intro N; unfold weightedErgAvg
        simp_rw [orbitProd_update_eq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        ring
      simp_rw [hlin_w]
      exact tendsto_finset_sum_zero Finset.univ fun i _ => by simpa using (hx i).const_mul (cs i)
    · intro s hs1 hqs
      have hae_i : ∀ i : Fin m, ∀ᵐ x ∂μ,
          Tendsto (fun N => gowersNorm (s + 1) N (orbitProd S T (Function.update f l (gs i)) x))
            atTop (𝓝 0) := fun i => (hsingle (gs i) (hgs i)).2 s hqs
      rw [← ae_all_iff] at hae_i
      filter_upwards [hae_i] with x hx
      have hsum_s : ∀ (S_idx : Finset (Fin m)),
          Tendsto (fun N => gowersNorm (s + 1) N
            (orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x))
            atTop (𝓝 0) := by
        intro S_idx; classical
        induction S_idx using Finset.induction_on with
        | empty =>
          have hzero : ∀ N : ℕ,
              gowersNorm (s + 1) N
                (orbitProd S T (Function.update f l (fun _ => (0 : ℂ))) x) = 0 := fun N => by
            have heq : orbitProd S T (Function.update f l (fun _ => (0 : ℂ))) x =
                fun _ => (0 : ℂ) * 1 := by
              funext n; rw [orbitProd_update_eq]; simp
            rw [heq, gowersNorm_const_mul (by omega)]; simp
          simp_rw [Finset.sum_empty, hzero]; exact tendsto_const_nhds
        | @insert j S_idx hj ih =>
          have hterm : Tendsto (fun N =>
              ‖cs j‖ * gowersNorm (s + 1) N (orbitProd S T (Function.update f l (gs j)) x) +
              gowersNorm (s + 1) N
                (orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x))
              atTop (𝓝 0) := by simpa using ((hx j).const_mul ‖cs j‖).add ih
          refine squeeze_zero' (Eventually.of_forall fun _ => gowersNorm_nonneg _ _ _) ?_ hterm
          filter_upwards [eventually_ge_atTop 1] with N hN1
          have htri := (NilpotentGowers.Proofs.Gowers.lem_gowers_a hN1).2.2.1 (s + 1) (by omega)
            (fun n => cs j * orbitProd S T (Function.update f l (gs j)) x n)
            (orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x)
          have heq_fn :
              orbitProd S T (Function.update f l (fun y => ∑ i ∈ insert j S_idx, cs i * gs i y)) x =
              fun n => cs j * orbitProd S T (Function.update f l (gs j)) x n +
                orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x n := by
            funext n; simp_rw [orbitProd_update_eq, Finset.sum_insert hj]; ring
          rw [congrArg (gowersNorm (s + 1) N) heq_fn]
          calc gowersNorm (s + 1) N _
              ≤ gowersNorm (s + 1) N (fun n => cs j * orbitProd S T (Function.update f l (gs j)) x n) +
                  gowersNorm (s + 1) N
                    (orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x) := htri
            _ = ‖cs j‖ * gowersNorm (s + 1) N (orbitProd S T (Function.update f l (gs j)) x) +
                  gowersNorm (s + 1) N
                    (orbitProd S T (Function.update f l (fun y => ∑ i ∈ S_idx, cs i * gs i y)) x) := by
                rw [gowersNorm_const_mul (by omega)]
      exact hsum_s Finset.univ
  -- Step 3: Birkhoff L¹ density transfer from `span(D)` to `f l`
  have happrox_ex : ∀ j : ℕ, ∃ (m : ℕ) (cs : Fin m → ℂ) (gs : Fin m → X → ℂ),
      (∀ i, gs i ∈ D) ∧ ∫ x, ‖f l x - ∑ i : Fin m, cs i * gs i x‖ ^ 2 ∂μ < ((8 : ℝ) ^ j)⁻¹ :=
    fun j => hD_dense (f l) (hfm l) ⟨M_f l, hM_f_bound l⟩ hfl0 (((8 : ℝ) ^ j)⁻¹) (by positivity)
  choose m_k cs_k gs_k hgs_k hL2_k using happrox_ex
  let h_k : ℕ → X → ℂ := fun j x => ∑ i : Fin (m_k j), cs_k j i * gs_k j i x
  let e_k : ℕ → X → ℝ := fun j x => ‖f l x - h_k j x‖
  have he_prop : ∀ j : ℕ, Measurable (e_k j) ∧ (∃ C_e : ℝ, ∀ x, 0 ≤ e_k j x ∧ e_k j x ≤ C_e) ∧
      Integrable (e_k j) μ ∧ ∫ x, e_k j x ∂μ ≤ 2 * ((2 : ℝ)⁻¹) ^ j := by
    intro j
    obtain ⟨hhm, ⟨Mh, _, hMhb⟩, _, _⟩ := hlincomb (m_k j) (cs_k j) (gs_k j) (hgs_k j)
    have hem : Measurable (e_k j) := ((hfm l).sub hhm).norm
    have heb : ∀ x, 0 ≤ e_k j x ∧ e_k j x ≤ M_f l + Mh := fun x =>
      ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add (hM_f_bound l x) (hMhb x))⟩
    have he_int : Integrable (e_k j) μ :=
      Integrable.of_bound hem.aestronglyMeasurable (M_f l + Mh)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (heb x).1]; exact (heb x).2)
    have he2_int : Integrable (fun x => (e_k j x) ^ 2) μ :=
      Integrable.of_bound (hem.pow_const 2).aestronglyMeasurable ((M_f l + Mh) ^ 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (heb x).1 (heb x).2 2)
    have hpt_ineq : ∀ x, e_k j x ≤ (2 : ℝ) ^ j * (e_k j x) ^ 2 + ((2 : ℝ) ^ j)⁻¹ := fun x => by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hu : (2 : ℝ) ^ j * e_k j x ≤ ((2 : ℝ) ^ j * e_k j x) ^ 2 + 1 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ j * e_k j x - (1 : ℝ) / 2)]
      calc e_k j x = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * e_k j x) := by
            rw [inv_mul_cancel_left₀ h2j_pos.ne']
        _ ≤ ((2 : ℝ) ^ j)⁻¹ * (((2 : ℝ) ^ j * e_k j x) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (2 : ℝ) ^ j * (e_k j x) ^ 2 + ((2 : ℝ) ^ j)⁻¹ := by
            rw [mul_pow, mul_add, mul_one, ← mul_assoc, sq ((2 : ℝ) ^ j),
              inv_mul_cancel_left₀ h2j_pos.ne']
    have hint_le : ∫ x, e_k j x ∂μ ≤ 2 * ((2 : ℝ)⁻¹) ^ j := by
      have hmono := integral_mono he_int
        ((he2_int.const_mul ((2 : ℝ) ^ j)).add (integrable_const (((2 : ℝ) ^ j)⁻¹))) hpt_ineq
      change ∫ x, e_k j x ∂μ ≤
        ∫ x, ((2 : ℝ) ^ j * (e_k j x) ^ 2 + ((2 : ℝ) ^ j)⁻¹) ∂μ at hmono
      rw [integral_add (he2_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const] at hmono
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
      have h8 : (2 : ℝ) ^ j * ((8 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [← inv_pow, ← inv_pow, ← mul_pow]
        have : (2 : ℝ) * (8 : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
        rw [this]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have hprod : (2 : ℝ) ^ j * ∫ x, (e_k j x) ^ 2 ∂μ ≤ ((2 : ℝ) ^ j)⁻¹ :=
        (mul_le_mul_of_nonneg_left (hL2_k j).le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)).trans h8
      calc ∫ x, e_k j x ∂μ
          ≤ (2 : ℝ) ^ j * ∫ x, (e_k j x) ^ 2 ∂μ + ((2 : ℝ) ^ j)⁻¹ := hmono
        _ ≤ ((2 : ℝ) ^ j)⁻¹ + ((2 : ℝ) ^ j)⁻¹ := add_le_add hprod le_rfl
        _ = 2 * ((2 : ℝ)⁻¹) ^ j := by rw [inv_pow]; ring
    exact ⟨hem, ⟨M_f l + Mh, heb⟩, he_int, hint_le⟩
  have hbirk_ex : ∀ j : ℕ, ∃ e_star : X → ℝ,
      Measurable e_star ∧ ∫ x, e_star x ∂μ = ∫ x, e_k j x ∂μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[n] x))
        atTop (𝓝 (e_star x)) := by
    intro j
    obtain ⟨hem, ⟨Ce, heb⟩, _, _⟩ := he_prop j
    rcases NilpotentGowers.Proofs.BirkhoffMartingale.birkhoff_ae_bounded (S.mp (T l)) hem
      (fun x => (heb x).1) (fun x => (heb x).2) with ⟨fs, hfsm, _, hint, hae⟩
    exact ⟨fs, hfsm, hint, hae⟩
  choose e_star he_star_m he_star_int he_star_ae using hbirk_ex
  have he_star_nn : ∀ j : ℕ, ∀ᵐ x ∂μ, 0 ≤ e_star j x := fun j => by
    obtain ⟨_, ⟨_, heb⟩, _, _⟩ := he_prop j
    filter_upwards [he_star_ae j] with x hx
    exact ge_of_tendsto' hx fun N =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (heb _).1)
  have he_star_integrable : ∀ j : ℕ, Integrable (e_star j) μ := fun j => by
    obtain ⟨_, ⟨Ce, heb⟩, _, _⟩ := he_prop j
    have hae_le : ∀ᵐ x ∂μ, ‖e_star j x‖ ≤ Ce := by
      filter_upwards [he_star_ae j, he_star_nn j] with x hx hnn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine le_of_tendsto hx ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hN1)]
      calc (∑ n ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[n] x))
          ≤ ∑ _n ∈ Finset.Icc 1 N, Ce := Finset.sum_le_sum fun _ _ => (heb _).2
        _ = (N : ℝ) * Ce := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have htn : N + 1 - 1 = N := by omega
            rw [htn]
    exact Integrable.of_bound (he_star_m j).aestronglyMeasurable Ce hae_le
  let e_star_pos : ℕ → X → ℝ := fun j x => max 0 (e_star j x)
  have hae_estar_zero : ∀ᵐ x ∂μ, Tendsto (fun j => e_star j x) atTop (𝓝 0) := by
    have hpos_ae : ∀ j, e_star_pos j =ᵐ[μ] e_star j := fun j => by
      filter_upwards [he_star_nn j] with x hx; exact max_eq_right hx
    have hpos_m : ∀ j, Measurable (e_star_pos j) := fun j => measurable_const.max (he_star_m j)
    have hpos_nn : ∀ j x, 0 ≤ e_star_pos j x := fun _ _ => le_max_left 0 _
    have hpos_int : ∀ j, Integrable (e_star_pos j) μ := fun j =>
      (he_star_integrable j).congr (hpos_ae j).symm
    have hpos_sum : Summable (fun j => ∫ x, e_star_pos j x ∂μ) := by
      have hgeom : Summable (fun j : ℕ => 2 * ((2 : ℝ)⁻¹) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hpos_nn j)) (fun j => ?_) hgeom
      rw [integral_congr_ae (hpos_ae j), he_star_int j]; exact (he_prop j).2.2.2
    have hae_pos := ae_tendsto_zero_of_summable_integral hpos_m hpos_nn hpos_int hpos_sum
    have hae_all_nn : ∀ᵐ x ∂μ, ∀ j, 0 ≤ e_star j x := ae_all_iff.mpr he_star_nn
    filter_upwards [hae_pos, hae_all_nn] with x hx hnn
    exact hx.congr fun j => max_eq_right (hnn j)
  have hdiff_sum_le : ∀ (j N : ℕ) (x : X),
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖orbitProd S T f x n - orbitProd S T (Function.update f l (h_k j)) x n‖) ≤
        M_other * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x) := by
    intro j N x
    have hbij : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), e_k j (S.act ((T l) ^ n) x)) =
        ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x) := by
      symm
      refine Finset.sum_bij (fun (m : ℕ) _ => (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; exact Int.ofNat.inj h
      · intro n hn; rw [Finset.mem_Icc] at hn
        exact ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
      · intro m _; rw [act_zpow_nat_eq_iterate]
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hf_eq : orbitProd S T f x n =
        f l (S.act ((T l) ^ n) x) * ∏ m ∈ Finset.univ.erase l, f m (S.act ((T m) ^ n) x) := by
      simpa [Function.update_eq_self] using orbitProd_update_eq S T l f (f l) x n
    rw [hf_eq, orbitProd_update_eq, ← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hother_bound x n) (norm_nonneg _)
  have hae_birk_all : ∀ᵐ x ∂μ, ∀ j : ℕ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[n] x))
        atTop (𝓝 (e_star j x)) := ae_all_iff.mpr he_star_ae
  -- Part 1: s = 0 bounded weights
  have hpart1 : qMixAt 0 →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0) := by
    intro hq0 w ⟨B_raw, hB_raw⟩
    let Bw : ℝ := max 1 B_raw
    have hBw_pos : 0 < Bw := lt_of_lt_of_le zero_lt_one (le_max_left 1 B_raw)
    have hBw_bound : ∀ n, ‖w n‖ ≤ Bw := fun n => le_trans (hB_raw n) (le_max_right 1 B_raw)
    have hae_w_hk : ∀ᵐ x ∂μ, ∀ j : ℕ,
        Tendsto (fun N => weightedErgAvg N w (orbitProd S T (Function.update f l (h_k j)) x))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun j =>
        (hlincomb (m_k j) (cs_k j) (gs_k j) (hgs_k j)).2.2.1 hq0 w ⟨B_raw, hB_raw⟩
    filter_upwards [hae_w_hk, hae_birk_all, hae_estar_zero] with x hwk hbirk he0
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := Bw * M_other
    have hK_pos : 0 < K := mul_pos hBw_pos hM_other_pos
    obtain ⟨j, hj_ge⟩ := Metric.tendsto_atTop.mp he0 (ε / (3 * K)) (by positivity)
    have hj_mul : K * e_star j x < ε / 3 := by
      have hd : |e_star j x| < ε / (3 * K) := by simpa [Real.dist_eq] using hj_ge j (le_refl j)
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) hd) hK_pos
      field_simp at hlt; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hwk j) (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hbirk j) (ε / (3 * K)) (by positivity)
    refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
    have hN_geN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hN
    have hN_geN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hN
    have hwk_lt : ‖weightedErgAvg N w (orbitProd S T (Function.update f l (h_k j)) x)‖ < ε / 3 := by
      simpa [dist_zero_right] using hN₁ N hN_geN₁
    have hbirk_lt : (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x) <
        e_star j x + ε / (3 * K) := by
      have hd := hN₂ N hN_geN₂; rw [Real.dist_eq] at hd
      exact sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hd)
    have hdiff_w :
        ‖weightedErgAvg N w (orbitProd S T f x) -
          weightedErgAvg N w (orbitProd S T (Function.update f l (h_k j)) x)‖ ≤
        K * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x)) := by
      unfold weightedErgAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (w n * orbitProd S T f x n -
              w n * orbitProd S T (Function.update f l (h_k j)) x n)‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              (Bw * ‖orbitProd S T f x n - orbitProd S T (Function.update f l (h_k j)) x n‖) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_right (hBw_bound n) (norm_nonneg _)
        _ ≤ (N : ℝ)⁻¹ * (Bw * (M_other * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hdiff_sum_le j N x) hBw_pos.le) (by positivity)
        _ = K * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x)) := by
            simp only [K]; ring
    rw [dist_zero_right]
    calc ‖weightedErgAvg N w (orbitProd S T f x)‖
        ≤ ‖weightedErgAvg N w (orbitProd S T f x) -
            weightedErgAvg N w (orbitProd S T (Function.update f l (h_k j)) x)‖ +
          ‖weightedErgAvg N w (orbitProd S T (Function.update f l (h_k j)) x)‖ :=
          norm_le_norm_sub_add _ _
      _ < K * (e_star j x + ε / (3 * K)) + ε / 3 :=
          add_lt_add (lt_of_le_of_lt hdiff_w (mul_lt_mul_of_pos_left hbirk_lt hK_pos)) hwk_lt
      _ = K * e_star j x + 2 * ε / 3 := by rw [mul_add]; field_simp; ring
      _ < ε := by linarith
  -- Part 2: s ≥ 1 Gowers U^{s+1} norm
  have hpart2 : ∀ s : ℕ, 1 ≤ s → qMixAt s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N (orbitProd S T f x)) atTop (𝓝 0) := by
    intro s hs1 hqs
    set q := s + 1
    have hq : 1 ≤ q := by omega
    have hae_gn_hk : ∀ᵐ x ∂μ, ∀ j : ℕ,
        Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l (h_k j)) x))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun j =>
        (hlincomb (m_k j) (cs_k j) (gs_k j) (hgs_k j)).2.2.2 s hs1 hqs
    filter_upwards [hae_gn_hk, hae_birk_all, hae_estar_zero] with x hgn hbirk he0
    let M : ℝ := M_f l * M_other
    have hM_pos : 0 < M := mul_pos (hM_f_pos l) hM_other_pos
    let a : ℤ → ℂ := orbitProd S T f x
    have ha_bdd : ∀ n : ℤ, ‖a n‖ ≤ M := fun n => by
      have hfl_self : Function.update f l (f l) = f := Function.update_eq_self l f
      change ‖orbitProd S T f x n‖ ≤ M
      rw [← hfl_self, orbitProd_update_eq, norm_mul]
      exact mul_le_mul (hM_f_bound l _) (hother_bound x n) (norm_nonneg _) (hM_f_pos l).le
    have hpow_zero : Tendsto (fun N => (gowersNorm q N a) ^ (2 ^ q)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K₁ : ℝ := (2 * M) ^ (2 ^ q - 1)
      let K₂ : ℝ := ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) * M_other
      have hK₁_pos : 0 < K₁ := by positivity
      have hK₂_pos : 0 < K₂ := by positivity
      obtain ⟨j, hj_ge⟩ := Metric.tendsto_atTop.mp he0 (ε / (3 * K₂)) (by positivity)
      have hj_mul : K₂ * e_star j x < ε / 3 := by
        have hj_bound : |e_star j x| < ε / (3 * K₂) := by
          simpa [Real.dist_eq] using hj_ge j (le_refl j)
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) hj_bound) hK₂_pos
        field_simp at hlt; linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hgn j) (ε / (3 * K₁)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hbirk j) (ε / (3 * K₂)) (by positivity)
      refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
      have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 _) hN
      have hN_geN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hN
      have hN_geN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hN
      let b_j : ℤ → ℂ := orbitProd S T (Function.update f l (h_k j)) x
      obtain ⟨hub_a, hstab⟩ := NilpotentGowers.Proofs.Gowers.lem_gowers_b hN_ge1 hq hM_pos.le
        a b_j (fun n _ _ => ha_bdd n)
      have hub_2M : gowersNorm q N a ≤ 2 * M := by
        have hexp_le1 : (q : ℝ) / ((2 ^ q : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
        have hrpow_le2 : (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ))
              ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
            _ = 2 := Real.rpow_one 2
        exact hub_a.trans (mul_le_mul_of_nonneg_right hrpow_le2 hM_pos.le)
      have hgn_lt : gowersNorm q N b_j < ε / (3 * K₁) := by
        have hd := hN₁ N hN_geN₁
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg _ _ _)] at hd; exact hd
      have hbirk_lt : (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x) <
          e_star j x + ε / (3 * K₂) := by
        have hd := hN₂ N hN_geN₂; rw [Real.dist_eq] at hd
        exact sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hd)
      have hterm1 : gowersNorm q N b_j * (gowersNorm q N a) ^ (2 ^ q - 1) < ε / 3 := by
        calc gowersNorm q N b_j * (gowersNorm q N a) ^ (2 ^ q - 1)
            ≤ gowersNorm q N b_j * K₁ :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hub_2M _) (gowersNorm_nonneg _ _ _)
          _ < (ε / (3 * K₁)) * K₁ := mul_lt_mul_of_pos_right hgn_lt hK₁_pos
          _ = ε / 3 := by field_simp
      have hterm2 : ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
          (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b_j n‖) < 2 * ε / 3 := by
        calc ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
              (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b_j n‖)
            ≤ ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
                (((N : ℝ))⁻¹ * (M_other * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hdiff_sum_le j N x) (by positivity)) (by positivity)
          _ = K₂ * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k j ((S.act (T l))^[m] x)) := by
              simp only [K₂]; ring
          _ < K₂ * (e_star j x + ε / (3 * K₂)) := mul_lt_mul_of_pos_left hbirk_lt hK₂_pos
          _ = K₂ * e_star j x + ε / 3 := by rw [mul_add]; field_simp
          _ < 2 * ε / 3 := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (gowersNorm_nonneg _ _ _) _)]
      linarith
    let e_inv : ℝ := (1 : ℝ) / ((2 ^ q : ℕ) : ℝ)
    have he_pos : 0 < e_inv := by positivity
    have hroot : Tendsto (fun N => ((gowersNorm q N a) ^ (2 ^ q)) ^ e_inv) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const he_pos.le).tendsto 0
      rw [Real.zero_rpow he_pos.ne'] at hcont; exact hcont.comp hpow_zero
    refine hroot.congr fun N => ?_
    simp only [e_inv]
    rw [← Real.rpow_natCast _ (2 ^ q), ← Real.rpow_mul (gowersNorm_nonneg _ _ _),
      mul_one_div_cancel (by positivity), Real.rpow_one]
  -- Part 3: Infinitely many s → simultaneous U^q and polynomial-phase vanishing
  refine ⟨hpart1, hpart2, fun hfreq => ?_⟩
  rw [Filter.frequently_atTop] at hfreq
  choose s_of hs_ge hs_qmix using fun q : ℕ => hfreq (max 1 q)
  have hae_sq : ∀ᵐ x ∂μ, ∀ q : ℕ,
      Tendsto (fun N => gowersNorm (s_of q + 1) N (orbitProd S T f x)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun q => hpart2 (s_of q) (le_trans (le_max_left 1 q) (hs_ge q)) (hs_qmix q)
  have hconc_all_q : ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0) := by
    filter_upwards [hae_sq] with x hx q hq
    let d_gap : ℕ := (s_of q + 1) - q
    have hqd : q + d_gap = s_of q + 1 := by
      have : q ≤ s_of q := le_trans (le_max_right 1 q) (hs_ge q); omega
    have hupper : Tendsto (fun N =>
        ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d_gap *
          gowersNorm (s_of q + 1) N (orbitProd S T f x)) atTop (𝓝 0) := by
      simpa using (hx q).const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d_gap)
    refine squeeze_zero' (Eventually.of_forall fun _ => gowersNorm_nonneg _ _ _) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hmono_d := gowersNorm_le_add_of_mono hq
      (fun r hr b => (NilpotentGowers.Proofs.Gowers.lem_gowers_a hN1).2.2.2.2 r hr b) d_gap
      (orbitProd S T f x)
    rwa [hqd] at hmono_d
  refine ⟨hconc_all_q, ?_⟩
  filter_upwards [hconc_all_q] with x hx P
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun N =>
      ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree *
        gowersNorm (P.natDegree + 1) N (orbitProd S T f x)) atTop (𝓝 0) := by
    simpa using (hx (P.natDegree + 1) (by omega)).const_mul
      (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact weightedErgAvg_ePhase_poly_le hN1
    (fun q hq b => (NilpotentGowers.Proofs.Gowers.lem_gowers_a hN1).2.2.2.2 q hq b) P _

end NilpotentGowers.Proofs.MixingCaseII
