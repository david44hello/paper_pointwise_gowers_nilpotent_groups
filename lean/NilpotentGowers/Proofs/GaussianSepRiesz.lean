-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
public import NilpotentGowers.Proofs.Gaussian
public import NilpotentGowers.Proofs.Solenoid

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace NilpotentGowers.Proofs.GaussianSepRiesz

/-! ## Section 1: Volume and Fourier monomials on `AddCircle (1 : ℝ)` -/

theorem volume_addCircle_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

instance instIsProbVolumeAddCircle : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [volume_addCircle_eq_haar]; infer_instance

theorem integral_fourier_volume (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂volume = if n = 0 then 1 else 0 := by
  rw [volume_addCircle_eq_haar]
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    have h2 : (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂AddCircle.haarAddCircle) =
        AddCircle.fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) (-n) := by
      simp [AddCircle.fourierCoeff]
    rw [h2, AddCircle.fourierCoeff_const]
    simp [hn]

theorem fourier_neg_eq_star (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    AddCircle.fourier (-n) θ = starRingEnd ℂ (AddCircle.fourier n θ) := by
  have h1 : AddCircle.fourier (n + -n) θ = AddCircle.fourier n θ * AddCircle.fourier (-n) θ :=
    AddCircle.fourier_add
  rw [add_neg_cancel, AddCircle.fourier_zero] at h1
  have hnorm : ‖AddCircle.fourier n θ‖ = 1 := by
    rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
  have hmul : AddCircle.fourier n θ * starRingEnd ℂ (AddCircle.fourier n θ) = 1 := by
    rw [Complex.mul_conj', hnorm]; norm_num
  have hne : AddCircle.fourier n θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (h1.symm.trans hmul.symm)

theorem fourier_re_eq_half_sum (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    ((AddCircle.fourier n θ).re : ℂ) =
      (2 : ℂ)⁻¹ * (AddCircle.fourier n θ + AddCircle.fourier (-n) θ) := by
  rw [fourier_neg_eq_star, Complex.add_conj]
  push_cast
  ring

theorem norm_fourier_one (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    ‖AddCircle.fourier n θ‖ = 1 := by
  rw [AddCircle.fourier_apply]; exact Circle.norm_coe _

theorem abs_fourier_re_le_one (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    |(AddCircle.fourier n θ).re| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans_eq (norm_fourier_one n θ)

theorem torusFourierCoeff_eq_fourier (ν : Measure (AddCircle (1 : ℝ))) (n : ℤ) :
    torusFourierCoeff ν n = ∫ θ, AddCircle.fourier (-n) θ ∂ν := by
  unfold torusFourierCoeff
  congr 1; ext θ
  rw [AddCircle.fourier_apply, neg_zsmul]

/-! ## Section 2: Signed base-3 representations and Riesz-product measure `ν` -/

/-- Signed ternary digit `0 ↦ 0, 1 ↦ 1, 2 ↦ -1`. -/
def triDigit : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

private theorem abs_triDigit_le_one (d : Fin 3) : |triDigit d| ≤ 1 := by
  fin_cases d <;> norm_num [triDigit]

/-- Signed base-3 value `∑_{j ∈ [1, M]} triDigit(σ j) * 3^j`. -/
def triVal (M : ℕ) (σ : Fin M → Fin 3) : ℤ :=
  ∑ j : Fin M, triDigit (σ j) * (3 : ℤ) ^ (j.1 + 1)

private theorem abs_triVal_le (M : ℕ) (σ : Fin M → Fin 3) :
    2 * |triVal M σ| ≤ (3 : ℤ) ^ (M + 1) - 3 := by
  induction M with
  | zero => simp [triVal]
  | succ M ih =>
    have hsplit : triVal (M + 1) σ =
        triVal M (fun i => σ i.castSucc) + triDigit (σ (Fin.last M)) * (3 : ℤ) ^ (M + 1) := by
      unfold triVal; rw [Fin.sum_univ_castSucc]; rfl
    have htri : |triVal (M + 1) σ| ≤
        |triVal M (fun i => σ i.castSucc)| + (3 : ℤ) ^ (M + 1) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (M + 1))]
      have hd := abs_triDigit_le_one (σ (Fin.last M))
      nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) (M + 1)]
    have hih := ih (fun i => σ i.castSucc)
    have hpow : (3 : ℤ) ^ (M + 1 + 1) = 3 * (3 : ℤ) ^ (M + 1) := by rw [pow_succ]; ring
    linarith

theorem triVal_injective (M : ℕ) : Function.Injective (triVal M) := by
  induction M with
  | zero =>
    intro σ₁ σ₂ _; ext i; exact Fin.elim0 i
  | succ M ih =>
    intro σ₁ σ₂ hEq
    have hlast : σ₁ (Fin.last M) = σ₂ (Fin.last M) := by
      by_contra hne
      have hdiff : 1 ≤ |triDigit (σ₁ (Fin.last M)) - triDigit (σ₂ (Fin.last M))| := by
        revert hne; generalize σ₁ (Fin.last M) = d₁; generalize σ₂ (Fin.last M) = d₂
        fin_cases d₁ <;> fin_cases d₂ <;> simp [triDigit]
      have hval1 : triVal (M + 1) σ₁ = triVal M (fun i => σ₁ i.castSucc) +
          triDigit (σ₁ (Fin.last M)) * (3 : ℤ) ^ (M + 1) := by
        unfold triVal; rw [Fin.sum_univ_castSucc]; rfl
      have hval2 : triVal (M + 1) σ₂ = triVal M (fun i => σ₂ i.castSucc) +
          triDigit (σ₂ (Fin.last M)) * (3 : ℤ) ^ (M + 1) := by
        unfold triVal; rw [Fin.sum_univ_castSucc]; rfl
      have hsub : (triDigit (σ₁ (Fin.last M)) - triDigit (σ₂ (Fin.last M))) * (3 : ℤ) ^ (M + 1) =
          triVal M (fun i => σ₂ i.castSucc) - triVal M (fun i => σ₁ i.castSucc) := by
        linarith [hval1, hval2, hEq]
      have hlhs : (3 : ℤ) ^ (M + 1) ≤
          |(triDigit (σ₁ (Fin.last M)) - triDigit (σ₂ (Fin.last M))) * (3 : ℤ) ^ (M + 1)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (M + 1))]
        nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) (M + 1)]
      have hrhs : |triVal M (fun i => σ₂ i.castSucc) - triVal M (fun i => σ₁ i.castSucc)| ≤
          (3 : ℤ) ^ (M + 1) - 3 := by
        have h1 := abs_triVal_le M (fun i => σ₁ i.castSucc)
        have h2 := abs_triVal_le M (fun i => σ₂ i.castSucc)
        have h3 := abs_sub (triVal M (fun i => σ₂ i.castSucc)) (triVal M (fun i => σ₁ i.castSucc))
        linarith
      rw [hsub] at hlhs; linarith
    have hinit : triVal M (fun i => σ₁ i.castSucc) = triVal M (fun i => σ₂ i.castSucc) := by
      have hval1 : triVal (M + 1) σ₁ = triVal M (fun i => σ₁ i.castSucc) +
          triDigit (σ₁ (Fin.last M)) * (3 : ℤ) ^ (M + 1) := by
        unfold triVal; rw [Fin.sum_univ_castSucc]; rfl
      have hval2 : triVal (M + 1) σ₂ = triVal M (fun i => σ₂ i.castSucc) +
          triDigit (σ₂ (Fin.last M)) * (3 : ℤ) ^ (M + 1) := by
        unfold triVal; rw [Fin.sum_univ_castSucc]; rfl
      rw [hlast] at hval1; linarith
    have hinit_eq := ih hinit
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit_eq j) i

/-- Riesz weight `a_j = (j+1)^{-α} ∈ (0, 1]` for `j : ℕ` (representing frequency `3^{j+1}`). -/
def rieszA (α : ℝ) (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) ^ (-α)

theorem rieszA_pos (α : ℝ) (j : ℕ) : 0 < rieszA α j := by
  unfold rieszA; positivity

theorem rieszA_le_one {α : ℝ} (hα : 0 < α) (j : ℕ) : rieszA α j ≤ 1 := by
  unfold rieszA
  have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  calc ((j + 1 : ℕ) : ℝ) ^ (-α) ≤ ((j + 1 : ℕ) : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    _ = 1 := Real.rpow_zero _

/-- Factor weight `1` for digit `0`, `a_j / 2` for digits `±1`. -/
def rieszFactor (α : ℝ) (j : ℕ) (d : Fin 3) : ℝ :=
  if d = 0 then 1 else rieszA α j / 2

theorem rieszFactor_nonneg (α : ℝ) (j : ℕ) (d : Fin 3) : 0 ≤ rieszFactor α j d := by
  unfold rieszFactor; split_ifs
  · exact zero_le_one
  · exact div_nonneg (rieszA_pos α j).le (by norm_num)

theorem rieszFactor_le_one {α : ℝ} (hα : 0 < α) (j : ℕ) (d : Fin 3) : rieszFactor α j d ≤ 1 := by
  unfold rieszFactor; split_ifs
  · exact le_rfl
  · linarith [rieszA_le_one hα j]

/-- Product coefficient `∏_{j < M} rieszFactor α j (σ j)`. -/
def rieszProdCoeff (α : ℝ) (M : ℕ) (σ : Fin M → Fin 3) : ℝ :=
  ∏ j : Fin M, rieszFactor α j.1 (σ j)

/-- Finite Riesz-product density `∏_{j < M} (1 + a_j cos(2π 3^{j+1} θ))`. -/
def rieszDensity (α : ℝ) (M : ℕ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∏ j : Fin M, (1 + rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re)

theorem rieszDensity_nonneg {α : ℝ} (hα : 0 < α) (M : ℕ) (θ : AddCircle (1 : ℝ)) :
    0 ≤ rieszDensity α M θ := by
  unfold rieszDensity
  refine Finset.prod_nonneg fun j _ => ?_
  have h1 : |rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (rieszA_pos α j.1)]
    calc rieszA α j.1 * |(AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re|
        ≤ 1 * 1 := mul_le_mul (rieszA_le_one hα j.1) (abs_fourier_re_le_one _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith [(abs_le.mp h1).1]

theorem continuous_rieszDensity (α : ℝ) (M : ℕ) : Continuous (rieszDensity α M) := by
  unfold rieszDensity
  fun_prop

theorem rieszDensity_complex_expand (α : ℝ) (M : ℕ) (θ : AddCircle (1 : ℝ)) :
    (rieszDensity α M θ : ℂ) =
      ∑ σ : Fin M → Fin 3,
        (rieszProdCoeff α M σ : ℂ) * AddCircle.fourier (triVal M σ) θ := by
  unfold rieszDensity rieszProdCoeff triVal
  rw [Complex.ofReal_prod]
  have hterm : ∀ j : Fin M,
      ((1 + rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re : ℝ) : ℂ) =
        ∑ d : Fin 3, (rieszFactor α j.1 d : ℂ) *
          AddCircle.fourier (triDigit d * (3 : ℤ) ^ (j.1 + 1)) θ := by
    intro j
    rw [Fin.sum_univ_three]
    simp only [rieszFactor, triDigit, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      zero_mul, AddCircle.fourier_zero, one_mul, mul_one, neg_one_mul]
    have h20 : ((2 : Fin 3) ≠ 0) := by decide
    simp only [h20, ↓reduceIte]
    push_cast
    rw [fourier_re_eq_half_sum]
    ring
  simp_rw [hterm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  have hprod_fourier : ∀ (s : Finset (Fin M)) (f : Fin M → ℤ),
      (∏ j ∈ s, AddCircle.fourier (f j) θ) = AddCircle.fourier (∑ j ∈ s, f j) θ := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddCircle.fourier_add]
  exact hprod_fourier Finset.univ _

theorem integral_rieszDensity_mul_fourier (α : ℝ) (M : ℕ) (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), (rieszDensity α M θ : ℂ) * AddCircle.fourier (-n) θ ∂volume =
      if h : ∃ σ : Fin M → Fin 3, triVal M σ = n then
        (rieszProdCoeff α M (Classical.choose h) : ℂ)
      else 0 := by
  have hrew : ∀ θ : AddCircle (1 : ℝ),
      (rieszDensity α M θ : ℂ) * AddCircle.fourier (-n) θ =
        ∑ σ : Fin M → Fin 3,
          (rieszProdCoeff α M σ : ℂ) * AddCircle.fourier (triVal M σ - n) θ := fun θ => by
    rw [rieszDensity_complex_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, ← AddCircle.fourier_add, sub_eq_add_neg]
  simp_rw [hrew]
  rw [integral_finsetSum Finset.univ
    (f := fun σ θ => (rieszProdCoeff α M σ : ℂ) * AddCircle.fourier (triVal M σ - n) θ)
    fun σ _ => ((AddCircle.fourier (triVal M σ - n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  have hterm : ∀ σ : Fin M → Fin 3,
      ∫ θ : AddCircle (1 : ℝ), (rieszProdCoeff α M σ : ℂ) * AddCircle.fourier (triVal M σ - n) θ ∂volume =
        if triVal M σ = n then (rieszProdCoeff α M σ : ℂ) else 0 := fun σ => by
    rw [integral_const_mul, integral_fourier_volume]
    by_cases h : triVal M σ = n
    · simp [h, sub_self]
    · have hne : triVal M σ - n ≠ 0 := sub_ne_zero.mpr h
      simp [h, hne]
  simp_rw [hterm]
  by_cases hex : ∃ σ : Fin M → Fin 3, triVal M σ = n
  · simp only [hex, ↓reduceDIte]
    set σ₀ := Classical.choose hex
    have hσ₀ : triVal M σ₀ = n := Classical.choose_spec hex
    rw [Finset.sum_eq_single σ₀]
    · simp [hσ₀]
    · intro σ _ hne
      have hne' : triVal M σ ≠ n := fun heq => hne (triVal_injective M (heq.trans hσ₀.symm))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  · simp only [hex, ↓reduceDIte]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hne : triVal M σ ≠ n := fun heq => hex ⟨σ, heq⟩
    simp [hne]

theorem integral_rieszDensity_one (α : ℝ) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), rieszDensity α M θ ∂volume = 1 := by
  have h0 := integral_rieszDensity_mul_fourier α M 0
  have hzero_ex : ∃ σ : Fin M → Fin 3, triVal M σ = 0 := ⟨fun _ => 0, by simp [triVal, triDigit]⟩
  simp only [hzero_ex, ↓reduceDIte, neg_zero, AddCircle.fourier_zero, mul_one] at h0
  have hch : Classical.choose hzero_ex = fun _ => 0 :=
    triVal_injective M ((Classical.choose_spec hzero_ex).trans (by simp [triVal, triDigit]))
  rw [hch] at h0
  have hprod1 : rieszProdCoeff α M (fun _ => 0) = 1 := by simp [rieszProdCoeff, rieszFactor]
  rw [hprod1, Complex.ofReal_one, integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- The `M`-th Riesz-product probability measure on `AddCircle (1 : ℝ)`. -/
def rieszApproxMeasure (α : ℝ) (M : ℕ) : Measure (AddCircle (1 : ℝ)) :=
  volume.withDensity (fun θ => ENNReal.ofReal (rieszDensity α M θ))

theorem isProb_rieszApproxMeasure {α : ℝ} (hα : 0 < α) (M : ℕ) :
    IsProbabilityMeasure (rieszApproxMeasure α M) := by
  constructor
  unfold rieszApproxMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (rieszDensity α M) volume :=
    (continuous_rieszDensity α M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (rieszDensity_nonneg hα M)),
    integral_rieszDensity_one, ENNReal.ofReal_one]

/-- If `n = triVal M σ` with `M ≤ M'`, extending `σ` by `0` gives the same `triVal` and `rieszProdCoeff`. -/
private theorem triVal_extend {α : ℝ} {M M' : ℕ} (hMM' : M ≤ M') (σ : Fin M → Fin 3) :
    let σ' : Fin M' → Fin 3 := fun j => if h : j.1 < M then σ ⟨j.1, h⟩ else 0
    triVal M' σ' = triVal M σ ∧ rieszProdCoeff α M' σ' = rieszProdCoeff α M σ := by
  intro σ'
  constructor
  · unfold triVal
    let f : ℕ → ℤ := fun j => if h : j < M then triDigit (σ ⟨j, h⟩) * (3 : ℤ) ^ (j + 1) else 0
    have h1 : (∑ j : Fin M', triDigit (σ' j) * (3 : ℤ) ^ (j.1 + 1)) =
        ∑ j ∈ Finset.range M', f j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [σ', f]; split_ifs <;> simp [triDigit]
    have h2 : (∑ j : Fin M, triDigit (σ j) * (3 : ℤ) ^ (j.1 + 1)) =
        ∑ j ∈ Finset.range M, f j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    rw [h1, h2]
    symm
    refine Finset.sum_subset (Finset.range_mono hMM') fun j _ hjM => ?_
    rw [Finset.mem_range] at hjM
    simp [f, hjM]
  · unfold rieszProdCoeff
    let g : ℕ → ℝ := fun j => if h : j < M then rieszFactor α j (σ ⟨j, h⟩) else 1
    have h1 : (∏ j : Fin M', rieszFactor α j.1 (σ' j)) = ∏ j ∈ Finset.range M', g j := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [σ', g]; split_ifs <;> simp [rieszFactor]
    have h2 : (∏ j : Fin M, rieszFactor α j.1 (σ j)) = ∏ j ∈ Finset.range M, g j := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, j.2]
    rw [h1, h2]
    symm
    refine Finset.prod_subset (Finset.range_mono hMM') fun j _ hjM => ?_
    rw [Finset.mem_range] at hjM
    simp [g, hjM]

/-- Any signed base-3 representation of `n` has all nonzero digits strictly below `n.natAbs + 1`. -/
private theorem triVal_zero_above {M : ℕ} {σ : Fin M → Fin 3} (j : Fin M)
    (hge : (triVal M σ).natAbs ≤ j.1) : σ j = 0 := by
  by_contra hne
  -- Let `k` be the largest index `< M` with `σ k ≠ 0`.
  have hex : ∃ k : Fin M, σ k ≠ 0 := ⟨j, hne⟩
  let S : Finset (Fin M) := Finset.univ.filter (fun i => σ i ≠ 0)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
  let k : Fin M := S.max' hS
  have hk_ne : σ k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hjk : j.1 ≤ k.1 := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have habove : ∀ i : Fin M, k.1 < i.1 → σ i = 0 := fun i hi => by
    by_contra hi0
    have hle : i ≤ k := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)
    exact not_lt.mpr hle hi
  -- Split `triVal M σ = triVal k.1 (prefix) + triDigit (σ k) * 3^(k+1)`
  let σ_pre : Fin k.1 → Fin 3 := fun i => σ ⟨i.1, lt_trans i.2 k.2⟩
  have hsplit : triVal M σ = triVal k.1 σ_pre + triDigit (σ k) * (3 : ℤ) ^ (k.1 + 1) := by
    unfold triVal
    have hsub : (∑ i : Fin M, triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 ≤ k.1),
          triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [habove i hi]; simp [triDigit]
    rw [hsub]
    have hker : Finset.univ.filter (fun i : Fin M => i.1 ≤ k.1) =
        insert k (Finset.univ.filter (fun i : Fin M => i.1 < k.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; rcases eq_or_lt_of_le h with h1 | h2
        · left; exact Fin.ext h1
        · right; exact h2
      · rintro (rfl | h2); exact le_rfl; exact le_of_lt h2
    rw [hker, Finset.sum_insert (by simp), add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun (i : Fin k.1) _ => (⟨i.1, lt_trans i.2 k.2⟩ : Fin M)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (@Fin.val M) h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  have hdk : |triDigit (σ k)| = 1 := by
    revert hk_ne; generalize σ k = d; fin_cases d <;> simp [triDigit]
  have hpre := abs_triVal_le k.1 σ_pre
  have hlb : (3 : ℤ) ^ (k.1 + 1) + 3 ≤ 2 * |triVal M σ| := by
    have h1 := abs_add_le (triVal M σ) (-triVal k.1 σ_pre)
    rw [hsplit, add_neg_cancel_comm, abs_neg, abs_mul, hdk, one_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (k.1 + 1)), ← hsplit] at h1
    linarith
  have hpow_gt : 2 * (k.1 : ℤ) < (3 : ℤ) ^ (k.1 + 1) := by
    have : ∀ m : ℕ, 2 * (m : ℤ) < (3 : ℤ) ^ (m + 1) := fun m => by
      induction m with
      | zero => norm_num
      | succ m ih => push_cast; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (m + 1)]
    exact this k.1
  have habs_eq : (|triVal M σ| : ℤ) = ((triVal M σ).natAbs : ℤ) := Int.abs_eq_natAbs _
  have : ((triVal M σ).natAbs : ℤ) ≤ (k.1 : ℤ) := by exact_mod_cast le_trans hge hjk
  linarith

/-- Canonical Riesz Fourier coefficient at `n : ℤ`. -/
def rieszCoeff (α : ℝ) (n : ℤ) : ℝ :=
  let M := n.natAbs
  if h : ∃ σ : Fin M → Fin 3, triVal M σ = n then
    rieszProdCoeff α M (Classical.choose h)
  else 0

theorem rieszApprox_fourier_eq_of_ge {α : ℝ} (hα : 0 < α) (n : ℤ) {M : ℕ} (hM : n.natAbs ≤ M) :
    torusFourierCoeff (rieszApproxMeasure α M) n = (rieszCoeff α n : ℂ) := by
  rw [torusFourierCoeff_eq_fourier]
  unfold rieszApproxMeasure
  have hint_fn : Integrable (fun θ : AddCircle (1 : ℝ) =>
      (rieszDensity α M θ : ℂ) * AddCircle.fourier (-n) θ) volume :=
    ((Complex.continuous_ofReal.comp (continuous_rieszDensity α M)).mul
      (AddCircle.fourier (-n)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hwd : ∫ θ, AddCircle.fourier (-n) θ ∂(volume.withDensity (fun θ => ENNReal.ofReal (rieszDensity α M θ))) =
      ∫ θ, (rieszDensity α M θ : ℂ) * AddCircle.fourier (-n) θ ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul
      ((continuous_rieszDensity α M).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rieszDensity_nonneg hα M θ), Complex.real_smul]
  rw [hwd, integral_rieszDensity_mul_fourier]
  unfold rieszCoeff
  dsimp only
  by_cases hex0 : ∃ σ : Fin n.natAbs → Fin 3, triVal n.natAbs σ = n
  · simp only [hex0, ↓reduceDIte]
    set σ₀ := Classical.choose hex0
    have hσ₀ : triVal n.natAbs σ₀ = n := Classical.choose_spec hex0
    have hext := triVal_extend (α := α) hM σ₀
    have hexM : ∃ σ : Fin M → Fin 3, triVal M σ = n := ⟨_, hext.1.trans hσ₀⟩
    simp only [hexM, ↓reduceDIte]
    have hch : Classical.choose hexM = fun j : Fin M => if h : j.1 < n.natAbs then σ₀ ⟨j.1, h⟩ else 0 :=
      triVal_injective M ((Classical.choose_spec hexM).trans (hext.1.trans hσ₀).symm)
    rw [hch, hext.2]
  · simp only [hex0, ↓reduceDIte]
    have hnotM : ¬ ∃ σ : Fin M → Fin 3, triVal M σ = n := by
      rintro ⟨σ, hσ⟩
      let σ₀ : Fin n.natAbs → Fin 3 := fun j => σ ⟨j.1, lt_of_lt_of_le j.2 hM⟩
      have hzero : ∀ j : Fin M, n.natAbs ≤ j.1 → σ j = 0 := fun j hj =>
        triVal_zero_above j (by rw [hσ]; exact hj)
      have heq_σ : σ = fun j : Fin M => if h : j.1 < n.natAbs then σ₀ ⟨j.1, h⟩ else 0 := by
        funext j; dsimp only [σ₀]; split_ifs with h
        · rfl
        · exact hzero j (not_lt.mp h)
      have hext := triVal_extend (α := α) hM σ₀
      dsimp only at hext
      rw [← heq_σ, hσ] at hext
      exact hex0 ⟨σ₀, hext.1.symm⟩
    simp [hnotM]

theorem rieszCoeff_neg (α : ℝ) (n : ℤ) : rieszCoeff α (-n) = rieszCoeff α n := by
  unfold rieszCoeff
  have hnat : (-n).natAbs = n.natAbs := Int.natAbs_neg n
  rw [hnat]
  let flip : Fin 3 → Fin 3
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  have hflip_val : ∀ d : Fin 3, triDigit (flip d) = -triDigit d := by
    intro d; fin_cases d <;> rfl
  have hflip_fac : ∀ j d, rieszFactor α j (flip d) = rieszFactor α j d := by
    intro j d; fin_cases d <;> simp [flip, rieszFactor]
  have hflip_tri : ∀ σ : Fin n.natAbs → Fin 3,
      triVal n.natAbs (fun j => flip (σ j)) = -triVal n.natAbs σ := fun σ => by
    unfold triVal; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hflip_val]; ring
  have hflip_prod : ∀ σ : Fin n.natAbs → Fin 3,
      rieszProdCoeff α n.natAbs (fun j => flip (σ j)) = rieszProdCoeff α n.natAbs σ := fun σ => by
    unfold rieszProdCoeff; refine Finset.prod_congr rfl fun j _ => hflip_fac j.1 (σ j)
  by_cases hex : ∃ σ : Fin n.natAbs → Fin 3, triVal n.natAbs σ = n
  · have hex_neg : ∃ σ : Fin n.natAbs → Fin 3, triVal n.natAbs σ = -n :=
      ⟨fun j => flip (Classical.choose hex j), by rw [hflip_tri, Classical.choose_spec hex]⟩
    simp only [hex, hex_neg, ↓reduceDIte]
    have hch : Classical.choose hex_neg = fun j => flip (Classical.choose hex j) :=
      triVal_injective n.natAbs ((Classical.choose_spec hex_neg).trans
        (by rw [hflip_tri, Classical.choose_spec hex]))
    rw [hch, hflip_prod]
  · have hnot_neg : ¬ ∃ σ : Fin n.natAbs → Fin 3, triVal n.natAbs σ = -n := by
      rintro ⟨σ, hσ⟩
      exact hex ⟨fun j => flip (σ j), by rw [hflip_tri, hσ, neg_neg]⟩
    simp only [hex, hnot_neg, ↓reduceDIte]

theorem rieszCoeff_nonneg (α : ℝ) (n : ℤ) : 0 ≤ rieszCoeff α n := by
  unfold rieszCoeff; dsimp only; split_ifs
  · exact Finset.prod_nonneg fun j _ => rieszFactor_nonneg α j.1 _
  · exact le_rfl

theorem rieszCoeff_le_one {α : ℝ} (hα : 0 < α) (n : ℤ) : rieszCoeff α n ≤ 1 := by
  unfold rieszCoeff; dsimp only; split_ifs
  · exact Finset.prod_le_one₀ (fun j _ => rieszFactor_nonneg α j.1 _)
      (fun j _ => rieszFactor_le_one hα j.1 _)
  · exact zero_le_one

theorem rieszCoeff_zero (α : ℝ) : rieszCoeff α 0 = 1 := by
  unfold rieszCoeff
  simp [triVal, rieszProdCoeff]

theorem rieszCoeff_pow3 (α : ℝ) (j : ℕ) :
    rieszCoeff α ((3 : ℤ) ^ (j + 1)) = rieszA α j / 2 := by
  set n : ℤ := (3 : ℤ) ^ (j + 1)
  have hj_lt : j < n.natAbs := by
    have hpow : (j : ℤ) < (3 : ℤ) ^ (j + 1) := by
      induction j with
      | zero => norm_num
      | succ j ih => push_cast; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (j + 1)]
    have hnn : 0 ≤ n := by positivity
    have hcast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnn
    omega
  let σ : Fin n.natAbs → Fin 3 := fun i => if i.1 = j then 1 else 0
  have htri : triVal n.natAbs σ = n := by
    unfold triVal
    rw [Finset.sum_eq_single (⟨j, hj_lt⟩ : Fin n.natAbs)]
    · simp [σ, triDigit, n]
    · intro i _ hi
      have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
      simp [σ, hne, triDigit]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold rieszCoeff
  have hex : ∃ τ : Fin n.natAbs → Fin 3, triVal n.natAbs τ = n := ⟨σ, htri⟩
  simp only [hex, ↓reduceDIte]
  rw [triVal_injective n.natAbs ((Classical.choose_spec hex).trans htri.symm)]
  unfold rieszProdCoeff
  rw [Finset.prod_eq_single (⟨j, hj_lt⟩ : Fin n.natAbs)]
  · simp [σ, rieszFactor]
  · intro i _ hi
    have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
    simp [σ, hne, rieszFactor]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rieszCoeff_pow3_add_sub (α : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    rieszCoeff α ((3 : ℤ) ^ (j + 1) + (3 : ℤ) ^ (k + 1)) = (rieszA α j / 2) * (rieszA α k / 2) ∧
    rieszCoeff α ((3 : ℤ) ^ (j + 1) - (3 : ℤ) ^ (k + 1)) = (rieszA α j / 2) * (rieszA α k / 2) := by
  have hhelper : ∀ (d_k : Fin 3), d_k ≠ 0 →
      rieszCoeff α ((3 : ℤ) ^ (j + 1) + triDigit d_k * (3 : ℤ) ^ (k + 1)) =
        (rieszA α j / 2) * (rieszA α k / 2) := by
    intro d_k hdk0
    set n : ℤ := (3 : ℤ) ^ (j + 1) + triDigit d_k * (3 : ℤ) ^ (k + 1)
    let M := max (max j k + 1) n.natAbs
    have hjM : j < M := by omega
    have hkM : k < M := by omega
    let σ : Fin M → Fin 3 := fun i => if i.1 = j then 1 else if i.1 = k then d_k else 0
    have htri : triVal M σ = n := by
      unfold triVal
      have hsub : (∑ i : Fin M, triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1)) =
          ∑ i ∈ ({⟨j, hjM⟩, ⟨k, hkM⟩} : Finset (Fin M)), triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hij : i.1 ≠ j := fun h => hi.1 (Fin.ext h)
        have hik : i.1 ≠ k := fun h => hi.2 (Fin.ext h)
        simp [σ, hij, hik, triDigit]
      rw [hsub, Finset.sum_pair (fun h => hjk (congrArg Fin.val h))]
      simp [σ, hjk.symm, triDigit, n]
    have hprod : rieszProdCoeff α M σ = (rieszA α j / 2) * (rieszA α k / 2) := by
      unfold rieszProdCoeff
      have hsub : (∏ i : Fin M, rieszFactor α i.1 (σ i)) =
          ∏ i ∈ ({⟨j, hjM⟩, ⟨k, hkM⟩} : Finset (Fin M)), rieszFactor α i.1 (σ i) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hij : i.1 ≠ j := fun h => hi.1 (Fin.ext h)
        have hik : i.1 ≠ k := fun h => hi.2 (Fin.ext h)
        simp [σ, hij, hik, rieszFactor]
      rw [hsub, Finset.prod_pair (fun h => hjk (congrArg Fin.val h))]
      simp [σ, hjk.symm, rieszFactor, hdk0]
    -- Relate `M` back to `n.natAbs`
    have hM_ge : n.natAbs ≤ M := le_max_right _ _
    have hzero : ∀ i : Fin M, n.natAbs ≤ i.1 → σ i = 0 := fun i hi =>
      triVal_zero_above i (by rw [htri]; exact hi)
    let σ₀ : Fin n.natAbs → Fin 3 := fun i => σ ⟨i.1, lt_of_lt_of_le i.2 hM_ge⟩
    have heq_σ : σ = fun i : Fin M => if h : i.1 < n.natAbs then σ₀ ⟨i.1, h⟩ else 0 := by
      funext i; dsimp only [σ₀]; split_ifs with h
      · rfl
      · exact hzero i (not_lt.mp h)
    have hext := triVal_extend (α := α) hM_ge σ₀
    dsimp only at hext
    rw [← heq_σ, htri, hprod] at hext
    unfold rieszCoeff
    have hex : ∃ τ : Fin n.natAbs → Fin 3, triVal n.natAbs τ = n := ⟨σ₀, hext.1.symm⟩
    simp only [hex, ↓reduceDIte]
    rw [triVal_injective n.natAbs ((Classical.choose_spec hex).trans hext.1)]
    exact hext.2.symm
  constructor
  · simpa [triDigit] using hhelper 1 (by decide)
  · simpa [triDigit, sub_eq_add_neg] using hhelper 2 (by decide)

theorem rieszCoeff_decay {α : ℝ} (hα : 0 < α) :
    ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ n : ℤ,
      rieszCoeff α n ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α) := by
  let C_ν : ℝ := max ((Real.log 2) ^ α) ((3 * Real.log 3) ^ α)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCpos : 0 < C_ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog2 α) (le_max_left _ _)
  refine ⟨C_ν, hCpos, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [rieszCoeff_zero, Int.cast_zero, abs_zero, add_zero]
    have h1 : (Real.log 2) ^ α * (Real.log 2) ^ (-α) = 1 := by
      rw [← Real.rpow_add hlog2, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ) = (Real.log 2) ^ α * (Real.log 2) ^ (-α) := h1.symm
      _ ≤ C_ν * (Real.log 2) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog2.le _)
  · unfold rieszCoeff
    dsimp only
    by_cases hex : ∃ σ : Fin n.natAbs → Fin 3, triVal n.natAbs σ = n
    · simp only [hex, ↓reduceDIte]
      set σ := Classical.choose hex
      have hσ : triVal n.natAbs σ = n := Classical.choose_spec hex
      let S : Finset (Fin n.natAbs) := Finset.univ.filter (fun i => σ i ≠ 0)
      have hS : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ i : Fin n.natAbs, σ i = 0 := fun i => by
          by_contra hi
          have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        have h0 : triVal n.natAbs σ = 0 := by
          unfold triVal; exact Finset.sum_eq_zero fun i _ => by rw [hall i]; simp [triDigit]
        exact hn0 (hσ.symm.trans h0)
      let J : Fin n.natAbs := S.max' hS
      have hJ_ne : σ J ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have habove : ∀ i : Fin n.natAbs, J.1 < i.1 → σ i = 0 := fun i hi => by
        by_contra hi0
        exact not_lt.mpr (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)) hi
      -- Bound `|n|` by `(3^(J+2) - 3) / 2`
      let σ_cut : Fin (J.1 + 1) → Fin 3 := fun i => σ ⟨i.1, by omega⟩
      have hcut_eq : triVal (J.1 + 1) σ_cut = triVal n.natAbs σ := by
        unfold triVal
        have hsub : (∑ i : Fin n.natAbs, triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n.natAbs => i.1 < J.1 + 1),
              triDigit (σ i) * (3 : ℤ) ^ (i.1 + 1) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          rw [habove i (by omega)]; simp [triDigit]
        rw [hsub]
        refine Finset.sum_bij (fun (i : Fin (J.1 + 1)) _ => (⟨i.1, by omega⟩ : Fin n.natAbs)) ?_ ?_ ?_ ?_
        · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (@Fin.val n.natAbs) h)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; rfl
      have hcut_val : triVal (J.1 + 1) σ_cut = n := hcut_eq.trans hσ
      have habs_le : 2 * |n| ≤ (3 : ℤ) ^ (J.1 + 2) - 3 := by
        have h1 := abs_triVal_le (J.1 + 1) σ_cut
        rwa [hcut_val] at h1
      have h2n_le : (2 : ℝ) + (|n| : ℝ) ≤ (3 : ℝ) ^ (J.1 + 2) := by
        have h1 : (2 : ℝ) * (|n| : ℝ) ≤ (3 : ℝ) ^ (J.1 + 2) - 3 := by exact_mod_cast habs_le
        have h2 : (1 : ℝ) ≤ (|n| : ℝ) := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
          exact_mod_cast this
        linarith
      have hlog_le : Real.log (2 + (|n| : ℝ)) ≤ (3 * Real.log 3) * ((J.1 + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (2 + (|n| : ℝ)) ≤ Real.log ((3 : ℝ) ^ (J.1 + 2)) :=
          Real.log_le_log (by positivity) h2n_le
        rw [Real.log_pow] at h1
        have hJ_le : ((J.1 + 2 : ℕ) : ℝ) ≤ 3 * ((J.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc Real.log (2 + (|n| : ℝ)) ≤ ((J.1 + 2 : ℕ) : ℝ) * Real.log 3 := h1
          _ ≤ (3 * ((J.1 + 1 : ℕ) : ℝ)) * Real.log 3 :=
              mul_le_mul_of_nonneg_right hJ_le hlog3.le
          _ = (3 * Real.log 3) * ((J.1 + 1 : ℕ) : ℝ) := by ring
      have hprod_le : rieszProdCoeff α n.natAbs σ ≤ rieszA α J.1 := by
        unfold rieszProdCoeff
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ J)]
        have hrest : ∏ i ∈ Finset.univ.erase J, rieszFactor α i.1 (σ i) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ => rieszFactor_nonneg α i.1 _)
            (fun i _ => rieszFactor_le_one hα i.1 _)
        have hJf : rieszFactor α J.1 (σ J) ≤ rieszA α J.1 := by
          simp only [rieszFactor, hJ_ne, ↓reduceIte]; linarith [rieszA_pos α J.1]
        calc rieszFactor α J.1 (σ J) * ∏ i ∈ Finset.univ.erase J, rieszFactor α i.1 (σ i)
            ≤ rieszFactor α J.1 (σ J) * 1 :=
              mul_le_mul_of_nonneg_left hrest (rieszFactor_nonneg α J.1 _)
          _ = rieszFactor α J.1 (σ J) := mul_one _
          _ ≤ rieszA α J.1 := hJf
      have hlog_pos : 0 < Real.log (2 + (|n| : ℝ)) := by
        refine Real.log_pos ?_
        have : (0 : ℝ) ≤ (|n| : ℝ) := by positivity
        linarith
      have hrpow_le : ((J.1 + 1 : ℕ) : ℝ) ^ (-α) ≤
          (3 * Real.log 3) ^ α * (Real.log (2 + (|n| : ℝ))) ^ (-α) := by
        have hdiv : Real.log (2 + (|n| : ℝ)) / (3 * Real.log 3) ≤ ((J.1 + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hlog_pos (by positivity)) hdiv (by linarith : -α ≤ 0)
        rw [Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 * Real.log 3), neg_neg, mul_comm] at h1
        exact h1
      calc rieszProdCoeff α n.natAbs σ ≤ rieszA α J.1 := hprod_le
        _ = ((J.1 + 1 : ℕ) : ℝ) ^ (-α) := rfl
        _ ≤ (3 * Real.log 3) ^ α * (Real.log (2 + (|n| : ℝ))) ^ (-α) := hrpow_le
        _ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog_pos.le _)
    · simp only [hex, ↓reduceDIte]
      have h2n_ge1 : (1 : ℝ) ≤ 2 + (|n| : ℝ) := by
        have : (0 : ℝ) ≤ (|n| : ℝ) := by positivity
        linarith
      exact mul_nonneg hCpos.le (Real.rpow_nonneg (Real.log_nonneg h2n_ge1) _)

private theorem fourier_re_mul_re (p q : ℤ) (θ : AddCircle (1 : ℝ)) :
    (AddCircle.fourier p θ).re * (AddCircle.fourier q θ).re =
      (1 / 2 : ℝ) * ((AddCircle.fourier (p + q) θ).re + (AddCircle.fourier (p - q) θ).re) := by
  have hc : (((AddCircle.fourier p θ).re * (AddCircle.fourier q θ).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * (((AddCircle.fourier (p + q) θ).re + (AddCircle.fourier (p - q) θ).re : ℝ) : ℂ) := by
    push_cast
    simp_rw [fourier_re_eq_half_sum]
    have h1 : AddCircle.fourier p θ * AddCircle.fourier q θ = AddCircle.fourier (p + q) θ := by
      rw [← AddCircle.fourier_add]
    have h2 : AddCircle.fourier p θ * AddCircle.fourier (-q) θ = AddCircle.fourier (p - q) θ := by
      rw [← AddCircle.fourier_add, sub_eq_add_neg]
    have h3 : AddCircle.fourier (-p) θ * AddCircle.fourier q θ = AddCircle.fourier (-(p - q)) θ := by
      have he : -p + q = -(p - q) := by ring
      rw [← he, ← AddCircle.fourier_add]
    have h4 : AddCircle.fourier (-p) θ * AddCircle.fourier (-q) θ = AddCircle.fourier (-(p + q)) θ := by
      have he : -p + -q = -(p + q) := by ring
      rw [← he, ← AddCircle.fourier_add]
    linear_combination (1 / 4 : ℂ) * (h1 + h2 + h3 + h4)
  exact_mod_cast hc

private theorem integrable_fourier_re (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ]
    (m : ℤ) : Integrable (fun θ : AddCircle (1 : ℝ) => (AddCircle.fourier m θ).re) μ :=
  (Complex.continuous_re.comp (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem riesz_vol_L2 (α : ℝ) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ),
        (∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) ^ 2 ∂volume =
      (1 / 2 : ℝ) * ∑ j : Fin M, (rieszA α j.1) ^ 2 := by
  have hre_int : ∀ m : ℤ, ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier m θ).re ∂volume =
      if m = 0 then 1 else 0 := fun m => by
    have hint : Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier m θ) volume :=
      (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    change ∫ θ : AddCircle (1 : ℝ), Complex.reCLM (AddCircle.fourier m θ) ∂volume = _
    rw [hcomm, Complex.reCLM_apply, integral_fourier_volume]; split_ifs <;> simp
  have hterm_int : ∀ i j : Fin M, Integrable (fun θ : AddCircle (1 : ℝ) =>
      (rieszA α i.1 * rieszA α j.1) *
        ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re *
          (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re)) volume := fun i j => by
    simp_rw [fourier_re_mul_re]
    exact (((integrable_fourier_re volume _).add (integrable_fourier_re volume _)).const_mul _).const_mul _
  have hsq : ∀ θ : AddCircle (1 : ℝ),
      (∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, (rieszA α i.1 * rieszA α j.1) *
        ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re *
          (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) := fun θ => by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hterm_int i j]
  have hinner : ∀ i : Fin M,
      ∫ θ : AddCircle (1 : ℝ), (∑ j : Fin M, (rieszA α i.1 * rieszA α j.1) *
          ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re *
            (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re)) ∂volume =
        (1 / 2 : ℝ) * (rieszA α i.1) ^ 2 := fun i => by
    rw [integral_finsetSum Finset.univ fun j _ => hterm_int i j, Finset.sum_eq_single i]
    · simp_rw [fourier_re_mul_re, integral_const_mul]
      rw [integral_add (integrable_fourier_re volume _) (integrable_fourier_re volume _), hre_int, hre_int]
      have hne : (3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (i.1 + 1) ≠ 0 := by positivity
      simp [hne, sq]; ring
    · intro j _ hji
      simp_rw [fourier_re_mul_re, integral_const_mul]
      rw [integral_add (integrable_fourier_re volume _) (integrable_fourier_re volume _), hre_int, hre_int]
      have hne1 : (3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (j.1 + 1) ≠ 0 := by positivity
      have hne2 : (3 : ℤ) ^ (i.1 + 1) - (3 : ℤ) ^ (j.1 + 1) ≠ 0 := by
        intro hsub
        have heq_nat : 3 ^ (i.1 + 1) = 3 ^ (j.1 + 1) := by exact_mod_cast sub_eq_zero.mp hsub
        have : i.1 + 1 = j.1 + 1 := Nat.pow_right_injective (by norm_num) heq_nat
        exact hji (Fin.ext (by omega)).symm
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner, ← Finset.mul_sum]

private theorem riesz_nu_var (α : ℝ) (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hcoeff : ∀ n : ℤ, torusFourierCoeff ν n = (rieszCoeff α n : ℂ)) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ),
        ((∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) -
          (∑ j : Fin M, (rieszA α j.1) ^ 2) / 2) ^ 2 ∂ν ≤
      ∑ j : Fin M, (rieszA α j.1) ^ 2 := by
  have hre_nu : ∀ m : ℤ, ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier m θ).re ∂ν = rieszCoeff α m := fun m => by
    have hint : Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier m θ) ν :=
      (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := hcoeff (-m)
    rw [torusFourierCoeff_eq_fourier, neg_neg, rieszCoeff_neg] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.ofReal_re] at hre
    exact (Complex.reCLM.integral_comp_comm hint).trans hre
  let Z : Fin M → AddCircle (1 : ℝ) → ℝ :=
    fun j θ => rieszA α j.1 * ((AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re - rieszA α j.1 / 2)
  have hZ_cont : ∀ j : Fin M, Continuous (Z j) := fun j =>
    continuous_const.mul ((Complex.continuous_re.comp (AddCircle.fourier _).continuous).sub continuous_const)
  have hZ_mul_int : ∀ i j : Fin M, Integrable (fun θ => Z i θ * Z j θ) ν := fun i j =>
    ((hZ_cont i).mul (hZ_cont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_orth : ∀ i j : Fin M, i ≠ j → ∫ θ, Z i θ * Z j θ ∂ν = 0 := fun i j hij => by
    have hexp : ∀ θ, Z i θ * Z j θ = (rieszA α i.1 * rieszA α j.1) *
        ((1 / 2 : ℝ) * ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (j.1 + 1)) θ).re +
            (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) - (3 : ℤ) ^ (j.1 + 1)) θ).re) -
          (rieszA α j.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re -
          (rieszA α i.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re +
          (rieszA α i.1 / 2) * (rieszA α j.1 / 2)) := fun θ => by
      have hpr := fourier_re_mul_re ((3 : ℤ) ^ (i.1 + 1)) ((3 : ℤ) ^ (j.1 + 1)) θ
      dsimp only [Z]
      rw [← hpr]
      ring
    simp_rw [hexp, integral_const_mul]
    have h1 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (1 / 2 : ℝ) * ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (j.1 + 1)) θ).re +
          (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) - (3 : ℤ) ^ (j.1 + 1)) θ).re)) ν :=
      ((integrable_fourier_re ν _).add (integrable_fourier_re ν _)).const_mul _
    have h2 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (rieszA α j.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re) ν :=
      (integrable_fourier_re ν _).const_mul _
    have h3 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (rieszA α i.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) ν :=
      (integrable_fourier_re ν _).const_mul _
    have h12 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (1 / 2 : ℝ) * ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (j.1 + 1)) θ).re +
          (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) - (3 : ℤ) ^ (j.1 + 1)) θ).re) -
        (rieszA α j.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re) ν := h1.sub h2
    have h123 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (1 / 2 : ℝ) * ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) + (3 : ℤ) ^ (j.1 + 1)) θ).re +
          (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1) - (3 : ℤ) ^ (j.1 + 1)) θ).re) -
        (rieszA α j.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re -
        (rieszA α i.1 / 2) * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) ν := h12.sub h3
    rw [integral_add h123 (integrable_const _), integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_add (integrable_fourier_re ν _) (integrable_fourier_re ν _),
      integral_const_mul, integral_const_mul, integral_const,
      hre_nu, hre_nu, hre_nu, hre_nu]
    have hp2 := rieszCoeff_pow3_add_sub α (fun h => hij (Fin.ext h))
    rw [hp2.1, hp2.2, rieszCoeff_pow3, rieszCoeff_pow3]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hZ_diag : ∀ i : Fin M, ∫ θ, (Z i θ) ^ 2 ∂ν ≤ (rieszA α i.1) ^ 2 := fun i => by
    have hexp : ∀ θ, (Z i θ) ^ 2 = (rieszA α i.1) ^ 2 *
        ((AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re ^ 2 -
          rieszA α i.1 * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re +
          (rieszA α i.1 / 2) ^ 2) := fun θ => by simp only [Z]; ring
    simp_rw [hexp, integral_const_mul]
    have hsq_int : Integrable (fun θ : AddCircle (1 : ℝ) => (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re ^ 2) ν :=
      ((Complex.continuous_re.comp (AddCircle.fourier _).continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlin_int : Integrable (fun θ : AddCircle (1 : ℝ) =>
        rieszA α i.1 * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re) ν :=
      (integrable_fourier_re ν ((3 : ℤ) ^ (i.1 + 1))).const_mul (rieszA α i.1)
    have hsub_int : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re ^ 2 -
          rieszA α i.1 * (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re) ν := hsq_int.sub hlin_int
    rw [integral_add hsub_int (integrable_const _), integral_sub hsq_int hlin_int,
      integral_const_mul, integral_const, hre_nu, rieszCoeff_pow3]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hcos2 : ∫ θ, (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re ^ 2 ∂ν ≤ 1 := by
      calc ∫ θ, (AddCircle.fourier ((3 : ℤ) ^ (i.1 + 1)) θ).re ^ 2 ∂ν
          ≤ ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂ν :=
            integral_mono hsq_int (integrable_const 1) fun θ => by
              have h := abs_fourier_re_le_one ((3 : ℤ) ^ (i.1 + 1)) θ
              nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]
        _ = 1 := by simp
    have hnonpos : -rieszA α i.1 * (rieszA α i.1 / 2) + (rieszA α i.1 / 2) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (rieszA α i.1)]
    nlinarith [sq_nonneg (rieszA α i.1)]
  have hdiff_eq : ∀ θ,
      ((∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) -
        (∑ j : Fin M, (rieszA α j.1) ^ 2) / 2) ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, Z i θ * Z j θ := fun θ => by
    have h1 : (∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) -
        (∑ j : Fin M, (rieszA α j.1) ^ 2) / 2 = ∑ j : Fin M, Z j θ := by
      simp only [Z, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hdiff_eq]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hZ_mul_int i j]
  calc ∑ i : Fin M, ∫ θ, (∑ j : Fin M, Z i θ * Z j θ) ∂ν
      = ∑ i : Fin M, ∫ θ, (Z i θ) ^ 2 ∂ν := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => hZ_mul_int i j, Finset.sum_eq_single i]
        · simp_rw [sq]
        · intro j _ hji; exact hZ_orth i j hji.symm
        · intro h; exact absurd (Finset.mem_univ i) h
    _ ≤ ∑ i : Fin M, (rieszA α i.1) ^ 2 := Finset.sum_le_sum fun i _ => hZ_diag i

private theorem riesz_borel_cantelli (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ]
    (u : ℕ → AddCircle (1 : ℝ) → ℝ)
    (huc : ∀ k, Continuous (u k)) (hunn : ∀ k θ, 0 ≤ u k θ)
    (hsum : Summable (fun k => ∫ θ, u k θ ∂μ)) :
    ∀ᵐ θ ∂μ, Tendsto (fun k => u k θ) atTop (𝓝 0) := by
  have hint : ∀ k, Integrable (u k) μ := fun k =>
    (huc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htsum_lt : (∫⁻ θ, (∑' k, ENNReal.ofReal (u k θ)) ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun k => (huc k).measurable.ennreal_ofReal.aemeasurable)]
    have hlin : ∀ k, ∫⁻ θ, ENNReal.ofReal (u k θ) ∂μ = ENNReal.ofReal (∫ θ, u k θ ∂μ) :=
      fun k => (ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all _ (hunn k))).symm
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hunn k)) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ θ ∂μ, (∑' k, ENNReal.ofReal (u k θ)) < ⊤ :=
    ae_lt_top (by fun_prop) htsum_lt.ne
  filter_upwards [hae_fin] with θ hθ
  have hsum_θ : Summable (fun k => u k θ) := by
    refine summable_of_sum_range_le (c := (∑' k, ENNReal.ofReal (u k θ)).toReal)
      (fun k => hunn k θ) fun K => ?_
    have hle := sum_le_tsum (Finset.range K) (f := fun k => ENNReal.ofReal (u k θ))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hunn k θ)] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hθ.ne).mp hle
  exact hsum_θ.tendsto_atTop_zero

private theorem riesz_mutuallySingular_of_seq {α : ℝ}
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hcoeff : ∀ n : ℤ, torusFourierCoeff ν n = (rieszCoeff α n : ℂ))
    (Mk : ℕ → ℕ) (hMk1 : ∀ k, 1 ≤ Mk k)
    (hBMk : ∀ k, ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ∑ j : Fin (Mk k), (rieszA α j.1) ^ 2) :
    ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) := by
  let S : ℕ → AddCircle (1 : ℝ) → ℝ :=
    fun M θ => ∑ j : Fin M, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re
  let B : ℕ → ℝ := fun M => ∑ j : Fin M, (rieszA α j.1) ^ 2
  have hBMk_pos : ∀ k, 0 < B (Mk k) := fun k => by
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le hpos (hBMk k)
  have hinv_sq : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      have h := Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)
      exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
    exact h2.comp_injective Nat.succ_injective
  have hS_cont : ∀ M, Continuous (S M) := fun M => by
    dsimp only [S]
    have hfin : ∀ s : Finset (Fin M), Continuous (fun θ : AddCircle (1 : ℝ) =>
        ∑ j ∈ s, rieszA α j.1 * (AddCircle.fourier ((3 : ℤ) ^ (j.1 + 1)) θ).re) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (Complex.continuous_re.comp (AddCircle.fourier _).continuous)).add ih
    exact hfin Finset.univ
  have hae_vol : ∀ᵐ θ ∂(volume : Measure (AddCircle (1 : ℝ))),
      Tendsto (fun k => S (Mk k) θ / B (Mk k)) atTop (𝓝 0) := by
    have hsum : Summable (fun k => ∫ θ, (S (Mk k) θ / B (Mk k)) ^ 2 ∂volume) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => sq_nonneg _)
        (fun k => ?_) hinv_sq
      have hrew : ∀ θ, (S (Mk k) θ / B (Mk k)) ^ 2 = ((B (Mk k)) ^ 2)⁻¹ * (S (Mk k) θ) ^ 2 :=
        fun θ => by ring
      simp_rw [hrew, integral_const_mul]
      have hvol_k : ∫ θ, (S (Mk k) θ) ^ 2 ∂volume = (1 / 2 : ℝ) * B (Mk k) := riesz_vol_L2 α (Mk k)
      rw [hvol_k]
      have hBp := hBMk_pos k
      have h1 : ((B (Mk k)) ^ 2)⁻¹ * ((1 / 2 : ℝ) * B (Mk k)) ≤ (B (Mk k))⁻¹ := by
        rw [sq, mul_inv_rev]
        have h2 : (B (Mk k))⁻¹ * (B (Mk k))⁻¹ * ((1 / 2 : ℝ) * B (Mk k)) =
            (1 / 2 : ℝ) * (B (Mk k))⁻¹ := by
          calc (B (Mk k))⁻¹ * (B (Mk k))⁻¹ * ((1 / 2 : ℝ) * B (Mk k))
              = (1 / 2 : ℝ) * ((B (Mk k))⁻¹ * (B (Mk k) * (B (Mk k))⁻¹)) := by ring
            _ = (1 / 2 : ℝ) * (B (Mk k))⁻¹ := by rw [mul_inv_cancel₀ hBp.ne', mul_one]
        rw [h2]; linarith [inv_pos.mpr hBp]
      exact h1.trans (inv_anti₀ (by positivity) (hBMk k))
    have hae_sq := riesz_borel_cantelli volume (fun k θ => (S (Mk k) θ / B (Mk k)) ^ 2)
      (fun k => ((hS_cont (Mk k)).div_const _).pow 2) (fun _ _ => sq_nonneg _) hsum
    filter_upwards [hae_sq] with θ hθ
    have hsqrt : Tendsto (fun k => Real.sqrt ((S (Mk k) θ / B (Mk k)) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hθ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hsqrt.congr fun k => by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  have hae_nu : ∀ᵐ θ ∂ν, Tendsto (fun k => S (Mk k) θ / B (Mk k)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hsum : Summable (fun k => ∫ θ, (S (Mk k) θ / B (Mk k) - 1 / 2) ^ 2 ∂ν) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => sq_nonneg _)
        (fun k => ?_) hinv_sq
      have hBp := hBMk_pos k
      have hrew : ∀ θ, (S (Mk k) θ / B (Mk k) - 1 / 2) ^ 2 =
          ((B (Mk k)) ^ 2)⁻¹ * (S (Mk k) θ - B (Mk k) / 2) ^ 2 := fun θ => by
        have h1 : S (Mk k) θ / B (Mk k) - 1 / 2 = (S (Mk k) θ - B (Mk k) / 2) / B (Mk k) := by
          rw [sub_div, div_div, mul_comm (2 : ℝ), ← div_div, div_self hBp.ne']
        rw [h1, div_pow, div_eq_inv_mul]
      simp_rw [hrew, integral_const_mul]
      calc ((B (Mk k)) ^ 2)⁻¹ * ∫ θ, (S (Mk k) θ - B (Mk k) / 2) ^ 2 ∂ν
          ≤ ((B (Mk k)) ^ 2)⁻¹ * B (Mk k) :=
            mul_le_mul_of_nonneg_left (riesz_nu_var α ν hcoeff (Mk k)) (by positivity)
        _ = (B (Mk k))⁻¹ := by rw [sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hBp.ne', mul_one]
        _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (hBMk k)
    have hae_sq := riesz_borel_cantelli ν (fun k θ => (S (Mk k) θ / B (Mk k) - 1 / 2) ^ 2)
      (fun k => (((hS_cont (Mk k)).div_const _).sub continuous_const).pow 2)
      (fun _ _ => sq_nonneg _) hsum
    filter_upwards [hae_sq] with θ hθ
    have hsqrt : Tendsto (fun k => Real.sqrt ((S (Mk k) θ / B (Mk k) - 1 / 2) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hθ
    have hsub : Tendsto (fun k => S (Mk k) θ / B (Mk k) - 1 / 2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hsqrt.congr fun k => by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    have hadd := hsub.add_const (1 / 2 : ℝ)
    rw [zero_add] at hadd
    exact hadd.congr fun k => sub_add_cancel _ _
  let A : Set (AddCircle (1 : ℝ)) :=
    {θ | Tendsto (fun k => S (Mk k) θ / B (Mk k)) atTop (𝓝 (1 / 2 : ℝ))}
  have hA_meas : MeasurableSet A :=
    measurableSet_tendsto (𝓝 (1 / 2 : ℝ)) fun k => ((hS_cont (Mk k)).div_const _).measurable
  have hnu_Ac : ν Aᶜ = 0 := ae_iff.mp hae_nu
  have hvol_A : (volume : Measure (AddCircle (1 : ℝ))) A = 0 := by
    have hae_not : ∀ᵐ θ ∂(volume : Measure (AddCircle (1 : ℝ))), θ ∉ A := by
      filter_upwards [hae_vol] with θ hθ hmem
      have : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hθ hmem
      norm_num at this
    have h0 : (volume : Measure (AddCircle (1 : ℝ))) {θ | ¬ θ ∉ A} = 0 := ae_iff.mp hae_not
    have hset : A = {θ | ¬ θ ∉ A} := by ext θ; exact not_not.symm
    rw [hset]; exact h0
  have _ := hMk1
  exact ⟨Aᶜ, hA_meas.compl, hnu_Ac, by rw [compl_compl]; exact hvol_A⟩

private theorem riesz_mutuallySingular {α : ℝ} (hα1 : α < (1 : ℝ) / 2)
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hcoeff : ∀ n : ℤ, torusFourierCoeff ν n = (rieszCoeff α n : ℂ)) :
    ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) := by
  have hB_tendsto : Tendsto (fun M : ℕ => ∑ j : Fin M, (rieszA α j.1) ^ 2) atTop atTop := by
    have hnot : ¬ Summable (fun j : ℕ => (rieszA α j) ^ 2) := by
      have hcomp : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ)⁻¹ ≤ (rieszA α j) ^ 2 := fun j => by
        unfold rieszA
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
        have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        exact Real.rpow_le_rpow_of_exponent_le hge1 (by push_cast; linarith)
      intro hsum
      have hharm : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹) :=
        Summable.of_nonneg_of_le (fun _ => by positivity) hcomp hsum
      have hharm0 : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
        (_root_.summable_nat_add_iff 1).mp (by simpa using hharm)
      exact Real.not_summable_natCast_inv hharm0
    have hfn : (fun M : ℕ => ∑ j : Fin M, (rieszA α j.1) ^ 2) =
        fun M => ∑ j ∈ Finset.range M, (rieszA α j) ^ 2 :=
      funext fun M => Fin.sum_univ_eq_sum_range (fun j => (rieszA α j) ^ 2) M
    rw [hfn]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => sq_nonneg _)).mp hnot
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧ ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ∑ j : Fin M, (rieszA α j.1) ^ 2 := fun k => by
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.mp hB_tendsto (((k + 1 : ℕ) : ℝ) ^ 2)).exists_forall_of_atTop
    exact ⟨max 1 M, le_max_left 1 M, hM (max 1 M) (le_max_right 1 M)⟩
  choose Mk hMk1 hBMk using hex_M
  exact riesz_mutuallySingular_of_seq ν hcoeff Mk hMk1 hBMk

/-- Existence of the Riesz-product probability measure `ν ⟂ₘ volume` with exact Fourier coefficients. -/
theorem exists_riesz_measure (α : ℝ) (hα0 : 0 < α) (hα1 : α < (1 : ℝ) / 2) :
    ∃ (ν : Measure (AddCircle (1 : ℝ))) (C_ν : ℝ),
      IsProbabilityMeasure ν ∧
      ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) ∧
      0 < C_ν ∧
      (∀ n : ℤ, torusFourierCoeff ν n = (rieszCoeff α n : ℂ)) ∧
      (∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n ∧
        (torusFourierCoeff ν n).im = 0 ∧
        ‖torusFourierCoeff ν n‖ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α)) := by
  let Pseq : ℕ → ProbabilityMeasure (AddCircle (1 : ℝ)) :=
    fun M => ⟨rieszApproxMeasure α M, isProb_rieszApproxMeasure hα0 M⟩
  obtain ⟨P, hP_cl⟩ := exists_clusterPt_of_compactSpace (f := Filter.map Pseq atTop)
  let ν : Measure (AddCircle (1 : ℝ)) := (P : Measure (AddCircle (1 : ℝ)))
  have hν_prob : IsProbabilityMeasure ν := P.prop
  have hcoeff : ∀ n : ℤ, torusFourierCoeff ν n = (rieszCoeff α n : ℂ) := by
    intro n
    let f_re : BoundedContinuousFunction (AddCircle (1 : ℝ)) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun θ => (AddCircle.fourier (-n) θ).re,
        Complex.continuous_re.comp (AddCircle.fourier (-n)).continuous⟩
    let f_im : BoundedContinuousFunction (AddCircle (1 : ℝ)) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun θ => (AddCircle.fourier (-n) θ).im,
        Complex.continuous_im.comp (AddCircle.fourier (-n)).continuous⟩
    have hre_ev : ∀ᶠ M in atTop, ∫ θ, f_re θ ∂(rieszApproxMeasure α M) = rieszCoeff α n := by
      filter_upwards [eventually_ge_atTop n.natAbs] with M hM
      have hM_eq := rieszApprox_fourier_eq_of_ge hα0 n hM
      rw [torusFourierCoeff_eq_fourier] at hM_eq
      have hre := congrArg Complex.re hM_eq
      rw [Complex.ofReal_re] at hre
      have hint : Integrable (fun θ => AddCircle.fourier (-n) θ) (rieszApproxMeasure α M) :=
        haveI := isProb_rieszApproxMeasure hα0 M
        (AddCircle.fourier (-n)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := Complex.reCLM.integral_comp_comm hint
      change ∫ θ, (AddCircle.fourier (-n) θ).re ∂(rieszApproxMeasure α M) = rieszCoeff α n
      exact hcomm.trans hre
    have him_ev : ∀ᶠ M in atTop, ∫ θ, f_im θ ∂(rieszApproxMeasure α M) = 0 := by
      filter_upwards [eventually_ge_atTop n.natAbs] with M hM
      have hM_eq := rieszApprox_fourier_eq_of_ge hα0 n hM
      rw [torusFourierCoeff_eq_fourier] at hM_eq
      have him := congrArg Complex.im hM_eq
      rw [Complex.ofReal_im] at him
      have hint : Integrable (fun θ => AddCircle.fourier (-n) θ) (rieszApproxMeasure α M) :=
        haveI := isProb_rieszApproxMeasure hα0 M
        (AddCircle.fourier (-n)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := Complex.imCLM.integral_comp_comm hint
      change ∫ θ, (AddCircle.fourier (-n) θ).im ∂(rieszApproxMeasure α M) = 0
      exact hcomm.trans him
    have hcl_eq : ∀ (f : BoundedContinuousFunction (AddCircle (1 : ℝ)) ℝ) (L : ℝ),
        (∀ᶠ M in atTop, ∫ θ, f θ ∂(rieszApproxMeasure α M) = L) →
        ∫ θ, f θ ∂ν = L := by
      intro f L hev
      have hcont : Continuous (fun Q : ProbabilityMeasure (AddCircle (1 : ℝ)) =>
          ∫ θ, f θ ∂(Q : Measure (AddCircle (1 : ℝ)))) :=
        ProbabilityMeasure.continuous_integral f
      have hcl : ClusterPt (∫ θ, f θ ∂ν) (Filter.map (fun M => ∫ θ, f θ ∂(rieszApproxMeasure α M)) atTop) := by
        have h1 := hP_cl.map hcont.continuousAt tendsto_map
        rw [Filter.map_map] at h1
        exact h1
      have htend : Filter.map (fun M => ∫ θ, f θ ∂(rieszApproxMeasure α M)) atTop ≤ 𝓝 L :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      exact eq_of_nhds_neBot (hcl.mono htend)
    have hre_ν := hcl_eq f_re (rieszCoeff α n) hre_ev
    have him_ν := hcl_eq f_im 0 him_ev
    have hint_ν : Integrable (fun θ => AddCircle.fourier (-n) θ) ν :=
      (AddCircle.fourier (-n)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [torusFourierCoeff_eq_fourier]
    apply Complex.ext
    · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_ν]
      exact hre_ν
    · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_ν]
      exact him_ν
  -- Singularity `ν ⟂ₘ volume` via `S_M / B_M`
  have hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) :=
    riesz_mutuallySingular hα1 ν hcoeff
  obtain ⟨C_ν, hC_ν_pos, hdecay⟩ := rieszCoeff_decay hα0
  refine ⟨ν, C_ν, hν_prob, hsing, hC_ν_pos, hcoeff, fun n => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff (-n), hcoeff n, rieszCoeff_neg]
  · rw [hcoeff n, Complex.ofReal_im]
  · rw [hcoeff n, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rieszCoeff_nonneg α n)]
    exact hdecay n

/-! ## Section 3: `heisRieszCov ν` positive-definiteness and word-metric decay -/

theorem isSymmPosDef_heisRieszCov (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0) :
    IsSymmPosDef (heisRieszCov ν) := by
  constructor
  · intro g
    unfold heisRieszCov
    change (if -g.a = 0 then (torusFourierCoeff ν (-g.b)).re * (torusFourierCoeff ν (-g.c - g.a * g.b)).re
      else 0) = if g.a = 0 then (torusFourierCoeff ν g.b).re * (torusFourierCoeff ν g.c).re else 0
    by_cases ha : g.a = 0
    · simp [ha, hsym]
    · have hna : -g.a ≠ 0 := neg_ne_zero.mpr ha
      simp [ha, hna]
  · intro n g c
    have hcoeff_eq : ∀ m : ℤ, ((torusFourierCoeff ν m).re : ℂ) = torusFourierCoeff ν m := fun m =>
      Complex.ext rfl (by simp [hreal m])
    have hinv_mul : ∀ i j : Fin n,
        ((g i)⁻¹ * g j).a = (g j).a - (g i).a ∧
        ((g i)⁻¹ * g j).b = (g j).b - (g i).b ∧
        ((g i)⁻¹ * g j).c = (g j).c - (g i).c + (g i).b * ((g j).a - (g i).a) := fun i j => by
      refine ⟨?_, ?_, ?_⟩
      · change -(g i).a + (g j).a = (g j).a - (g i).a; ring
      · change -(g i).b + (g j).b = (g j).b - (g i).b; ring
      · change (-(g i).c - (g i).a * (g i).b) + (g j).c - (-(g i).b) * (g j).a =
          (g j).c - (g i).c + (g i).b * ((g j).a - (g i).a); ring
    -- Group sum by `a ∈ Aset := Finset.univ.image (fun i => (g i).a)`
    classical
    let Aset : Finset ℤ := Finset.univ.image (fun i => (g i).a)
    let fiber (a : ℤ) : Finset (Fin n) := Finset.univ.filter (fun i => (g i).a = a)
    have hsum_eq :
        (∑ i : Fin n, ∑ j : Fin n, c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ)) =
        ∑ a ∈ Aset, ∫ p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
          (((‖∑ i ∈ fiber a, c i * (AddCircle.fourier (g i).b p.1 * AddCircle.fourier (g i).c p.2)‖ ^ 2 : ℝ)) : ℂ)
            ∂(ν.prod ν) := by
      have hterm_fiber : ∀ a ∈ Aset,
          ∫ p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
            (((‖∑ i ∈ fiber a, c i * (AddCircle.fourier (g i).b p.1 * AddCircle.fourier (g i).c p.2)‖ ^ 2 : ℝ)) : ℂ)
              ∂(ν.prod ν) =
          ∑ i ∈ fiber a, ∑ j ∈ fiber a,
            c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ) := by
        intro a _
        have hnorm2 : ∀ p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
            (((‖∑ i ∈ fiber a, c i * (AddCircle.fourier (g i).b p.1 * AddCircle.fourier (g i).c p.2)‖ ^ 2 : ℝ)) : ℂ) =
            ∑ i ∈ fiber a, ∑ j ∈ fiber a,
              (c i * starRingEnd ℂ (c j)) *
                (AddCircle.fourier ((g i).b - (g j).b) p.1 * AddCircle.fourier ((g i).c - (g j).c) p.2) := by
          intro p
          rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, ← fourier_neg_eq_star, ← fourier_neg_eq_star]
          have hb : AddCircle.fourier (g i).b p.1 * AddCircle.fourier (-(g j).b) p.1 =
              AddCircle.fourier ((g i).b - (g j).b) p.1 := by rw [← AddCircle.fourier_add, sub_eq_add_neg]
          have hc : AddCircle.fourier (g i).c p.2 * AddCircle.fourier (-(g j).c) p.2 =
              AddCircle.fourier ((g i).c - (g j).c) p.2 := by rw [← AddCircle.fourier_add, sub_eq_add_neg]
          calc c i * (AddCircle.fourier (g i).b p.1 * AddCircle.fourier (g i).c p.2) *
                (starRingEnd ℂ (c j) * (AddCircle.fourier (-(g j).b) p.1 * AddCircle.fourier (-(g j).c) p.2))
              = (c i * starRingEnd ℂ (c j)) *
                  ((AddCircle.fourier (g i).b p.1 * AddCircle.fourier (-(g j).b) p.1) *
                    (AddCircle.fourier (g i).c p.2 * AddCircle.fourier (-(g j).c) p.2)) := by ring
            _ = _ := by rw [hb, hc]
        simp_rw [hnorm2]
        have hInt : ∀ (u v : ℤ), Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
            AddCircle.fourier u p.1 * AddCircle.fourier v p.2) (ν.prod ν) := fun u v =>
          (((AddCircle.fourier u).continuous.comp continuous_fst).mul
            ((AddCircle.fourier v).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hInt _ _).const_mul _]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_finsetSum _ fun j _ => (hInt _ _).const_mul _]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [integral_const_mul, integral_prod_mul]
        have hia : (g i).a = a := (Finset.mem_filter.mp hi).2
        have hja : (g j).a = a := (Finset.mem_filter.mp hj).2
        have him := hinv_mul i j
        have ha0 : ((g i)⁻¹ * g j).a = 0 := by rw [him.1, hia, hja, sub_self]
        have hb_eq : ((g i)⁻¹ * g j).b = (g j).b - (g i).b := him.2.1
        have hc_eq : ((g i)⁻¹ * g j).c = (g j).c - (g i).c := by rw [him.2.2, hia, hja, sub_self, mul_zero, add_zero]
        have hint_b : ∫ θ, AddCircle.fourier ((g i).b - (g j).b) θ ∂ν = torusFourierCoeff ν ((g j).b - (g i).b) := by
          rw [torusFourierCoeff_eq_fourier]
          have he : -((g j).b - (g i).b) = (g i).b - (g j).b := by ring
          rw [he]
        have hint_c : ∫ θ, AddCircle.fourier ((g i).c - (g j).c) θ ∂ν = torusFourierCoeff ν ((g j).c - (g i).c) := by
          rw [torusFourierCoeff_eq_fourier]
          have he : -((g j).c - (g i).c) = (g i).c - (g j).c := by ring
          rw [he]
        rw [hint_b, hint_c]
        unfold heisRieszCov
        simp only [ha0, ↓reduceIte, hb_eq, hc_eq, Complex.ofReal_mul, hcoeff_eq]
      rw [Finset.sum_congr rfl hterm_fiber]
      -- Partition `Finset.univ` by `(g i).a`
      have hpart : ∀ i : Fin n,
          (∑ j : Fin n, c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ)) =
          ∑ j ∈ fiber (g i).a, c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ) := fun i => by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : ((g i)⁻¹ * g j).a ≠ 0 := by rw [(hinv_mul i j).1]; exact sub_ne_zero.mpr hj
        simp [heisRieszCov, hne]
      simp_rw [hpart]
      have hrhs : (∑ a ∈ Aset, ∑ i ∈ fiber a, ∑ j ∈ fiber a,
          c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ)) =
          ∑ a ∈ Aset, ∑ i ∈ fiber a, ∑ j ∈ fiber (g i).a,
            c i * starRingEnd ℂ (c j) * (heisRieszCov ν ((g i)⁻¹ * g j) : ℂ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2]
      rw [hrhs, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun i _ => rfl
        ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, Aset,
          Finset.mem_image, true_and, true_iff]
        exact ⟨(g i).a, ⟨i, rfl⟩, rfl⟩
      · intro a₁ _ a₂ _ hne
        show Disjoint (fiber a₁) (fiber a₂)
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [hsum_eq, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _

/-- Word-length bound `wordLength stdGenSet ⟨0, b, c⟩ ≤ |b| + 6 √|c|`. -/
theorem wordLength_heisenberg3_a0 (b c : ℤ) :
    wordLength Heisenberg3.stdGenSet ⟨0, b, c⟩ ≤ b.natAbs + 6 * Nat.sqrt c.natAbs := by
  have hS : IsSymmetricGenSet Heisenberg3.stdGenSet := by
    refine ⟨?_, ?_⟩
    · intro g hg
      simp only [Heisenberg3.stdGenSet, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [Subgroup.eq_top_iff']
      intro g
      have hg_eq : g = Heisenberg3.U ^ g.a * Heisenberg3.V ^ g.b * Heisenberg3.Z ^ g.c := by
        rw [NilpotentGowers.Proofs.Solenoid.heisenberg3_U_zpow,
          NilpotentGowers.Proofs.Solenoid.heisenberg3_V_zpow,
          NilpotentGowers.Proofs.Solenoid.heisenberg3_Z_zpow]
        apply Heisenberg3.ext
        · change g.a = (g.a + 0) + 0; ring
        · change g.b = (0 + g.b) + 0; ring
        · change g.c = (0 + 0 - 0 * 0) + g.c - (0 + g.b) * 0; ring
      rw [hg_eq]
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _
      · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _
  have hgen_le1 : ∀ s ∈ Heisenberg3.stdGenSet, wordLength Heisenberg3.stdGenSet s ≤ 1 := fun s hs => by
    unfold wordLength
    exact Nat.sInf_le ⟨[s], rfl, fun x hx => by simpa using (List.mem_singleton.mp hx ▸ hs), by simp⟩
  have hzpow_le : ∀ s ∈ Heisenberg3.stdGenSet, ∀ m : ℤ,
      wordLength Heisenberg3.stdGenSet (s ^ m) ≤ m.natAbs := by
    intro s hs m
    have hnat : ∀ n : ℕ, wordLength Heisenberg3.stdGenSet (s ^ (n : ℤ)) ≤ n := fun n => by
      induction n with
      | zero => rw [Int.ofNat_zero, zpow_zero, NilpotentGowers.Proofs.Gaussian.wordLength_one]
      | succ n ih =>
        rw [Nat.cast_succ, zpow_add, zpow_one]
        exact (NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS _ _).trans
          (Nat.add_le_add ih (hgen_le1 s hs))
    rcases Int.natAbs_eq m with hm | hm
    · conv_lhs => rw [hm]
      exact hnat m.natAbs
    · have hinv : s ^ m = (s ^ (m.natAbs : ℤ))⁻¹ := by rw [← zpow_neg, ← hm]
      rw [hinv, NilpotentGowers.Proofs.Gaussian.wordLength_inv hS]
      exact hnat m.natAbs
  have hcomm_sq : ∀ q : ℕ,
      Heisenberg3.Z ^ ((q ^ 2 : ℕ) : ℤ) =
        Heisenberg3.U ^ (q : ℤ) * Heisenberg3.V ^ (q : ℤ) *
          Heisenberg3.U ^ (-(q : ℤ)) * Heisenberg3.V ^ (-(q : ℤ)) := fun q => by
    rw [NilpotentGowers.Proofs.Solenoid.heisenberg3_U_zpow,
      NilpotentGowers.Proofs.Solenoid.heisenberg3_V_zpow,
      NilpotentGowers.Proofs.Solenoid.heisenberg3_Z_zpow,
      NilpotentGowers.Proofs.Solenoid.heisenberg3_U_zpow,
      NilpotentGowers.Proofs.Solenoid.heisenberg3_V_zpow]
    apply Heisenberg3.ext
    · change 0 = (((q : ℤ) + 0) + -(q : ℤ)) + 0; ring
    · change 0 = ((0 + (q : ℤ)) + 0) + -(q : ℤ); ring
    · change ((q ^ 2 : ℕ) : ℤ) =
        (((0 + 0 - 0 * 0) + 0 - (0 + (q : ℤ)) * -(q : ℤ)) + 0 - ((0 + (q : ℤ)) + 0) * 0)
      push_cast; ring
  have hZ_bound : wordLength Heisenberg3.stdGenSet (Heisenberg3.Z ^ c) ≤ 6 * Nat.sqrt c.natAbs := by
    let q := Nat.sqrt c.natAbs
    let r := c.natAbs - q ^ 2
    have hq2_le : q ^ 2 ≤ c.natAbs := Nat.sqrt_le' c.natAbs
    have hr_le : r ≤ 2 * q := by
      have hlt : c.natAbs < (q + 1) ^ 2 := Nat.lt_succ_sqrt' c.natAbs
      have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    have hZ_nat : wordLength Heisenberg3.stdGenSet (Heisenberg3.Z ^ (c.natAbs : ℤ)) ≤ 6 * q := by
      have hdecomp : Heisenberg3.Z ^ (c.natAbs : ℤ) =
          Heisenberg3.Z ^ ((q ^ 2 : ℕ) : ℤ) * Heisenberg3.Z ^ (r : ℤ) := by
        rw [← zpow_add]
        congr 1
        have hsum : c.natAbs = q ^ 2 + r := by omega
        exact_mod_cast hsum
      rw [hdecomp]
      have h1 : wordLength Heisenberg3.stdGenSet (Heisenberg3.Z ^ ((q ^ 2 : ℕ) : ℤ)) ≤ 4 * q := by
        rw [hcomm_sq q]
        have hU : Heisenberg3.U ∈ Heisenberg3.stdGenSet := by simp [Heisenberg3.stdGenSet]
        have hV : Heisenberg3.V ∈ Heisenberg3.stdGenSet := by simp [Heisenberg3.stdGenSet]
        have w1 := NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS
          (Heisenberg3.U ^ (q : ℤ) * Heisenberg3.V ^ (q : ℤ) * Heisenberg3.U ^ (-(q : ℤ)))
          (Heisenberg3.V ^ (-(q : ℤ)))
        have w2 := NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS
          (Heisenberg3.U ^ (q : ℤ) * Heisenberg3.V ^ (q : ℤ)) (Heisenberg3.U ^ (-(q : ℤ)))
        have w3 := NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS
          (Heisenberg3.U ^ (q : ℤ)) (Heisenberg3.V ^ (q : ℤ))
        have b1 := hzpow_le _ hU (q : ℤ)
        have b2 := hzpow_le _ hV (q : ℤ)
        have b3 := hzpow_le _ hU (-(q : ℤ))
        have b4 := hzpow_le _ hV (-(q : ℤ))
        simp only [Int.natAbs_natCast, Int.natAbs_neg] at b1 b2 b3 b4
        omega
      have h2 : wordLength Heisenberg3.stdGenSet (Heisenberg3.Z ^ (r : ℤ)) ≤ 2 * q := by
        have hZ : Heisenberg3.Z ∈ Heisenberg3.stdGenSet := by simp [Heisenberg3.stdGenSet]
        exact (hzpow_le _ hZ (r : ℤ)).trans (by simpa using hr_le)
      exact (NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS _ _).trans (by omega)
    rcases Int.natAbs_eq c with hc | hc
    · conv_lhs => rw [hc]
      exact hZ_nat
    · have hinv : Heisenberg3.Z ^ c = (Heisenberg3.Z ^ (c.natAbs : ℤ))⁻¹ := by rw [← zpow_neg, ← hc]
      rw [hinv, NilpotentGowers.Proofs.Gaussian.wordLength_inv hS]
      exact hZ_nat
  have hprod : (⟨0, b, c⟩ : Heisenberg3) = Heisenberg3.V ^ b * Heisenberg3.Z ^ c := by
    rw [NilpotentGowers.Proofs.Solenoid.heisenberg3_V_zpow,
      NilpotentGowers.Proofs.Solenoid.heisenberg3_Z_zpow]
    apply Heisenberg3.ext
    · change (0 : ℤ) = 0 + 0; ring
    · change b = b + 0; ring
    · change c = 0 + c - b * 0; ring
  rw [hprod]
  have hV : Heisenberg3.V ∈ Heisenberg3.stdGenSet := by simp [Heisenberg3.stdGenSet]
  exact (NilpotentGowers.Proofs.Gaussian.wordLength_mul_le hS _ _).trans
    (Nat.add_le_add (hzpow_le _ hV b) hZ_bound)

theorem heisRieszCov_wordLength_decay {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    {C_ν α : ℝ} (hC_ν : 0 < C_ν) (hα : 0 < α)
    (hdecay : ∀ n : ℤ, ‖torusFourierCoeff ν n‖ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α)) :
    ∃ C_φ : ℝ, 0 < C_φ ∧ ∀ g : Heisenberg3,
      |heisRieszCov ν g| ≤
        C_φ * (Real.log (2 + (wordLength Heisenberg3.stdGenSet g : ℝ))) ^ (-α) := by
  -- Use `|ν̂(n)| ≤ 1` for all `n`
  have hle1 : ∀ n : ℤ, |(torusFourierCoeff ν n).re| ≤ 1 := fun n => by
    calc |(torusFourierCoeff ν n).re| ≤ ‖torusFourierCoeff ν n‖ := Complex.abs_re_le_norm _
      _ = ‖∫ θ, AddCircle.fourier (-n) θ ∂ν‖ := by rw [torusFourierCoeff_eq_fourier]
      _ ≤ ∫ θ, ‖AddCircle.fourier (-n) θ‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂ν := by simp_rw [norm_fourier_one]
      _ = 1 := by simp
  -- Constant `C_φ` large enough for both small `L ≤ 24` and large `L > 24`
  let C_φ : ℝ := max (Real.log 26 ^ α) (C_ν * (4 : ℝ) ^ α)
  have hlog26 : 0 < Real.log 26 := Real.log_pos (by norm_num)
  have hCφ_pos : 0 < C_φ := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog26 α) (le_max_left _ _)
  refine ⟨C_φ, hCφ_pos, fun g => ?_⟩
  set L := wordLength Heisenberg3.stdGenSet g
  have hlogL_pos : 0 < Real.log (2 + (L : ℝ)) :=
    Real.log_pos (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
  unfold heisRieszCov
  by_cases ha : g.a = 0
  · simp only [ha, ↓reduceIte, abs_mul]
    by_cases hL_small : L ≤ 24
    · have h2L : 2 + (L : ℝ) ≤ 26 := by
        have : (L : ℝ) ≤ 24 := Nat.cast_le.mpr hL_small; linarith
      have hlog_le : Real.log (2 + (L : ℝ)) ≤ Real.log 26 := Real.log_le_log (by positivity) h2L
      have hrpow := Real.rpow_le_rpow_of_nonpos hlogL_pos hlog_le (by linarith : -α ≤ 0)
      have h1 : (Real.log 26) ^ α * (Real.log 26) ^ (-α) = 1 := by
        rw [← Real.rpow_add hlog26, add_neg_cancel, Real.rpow_zero]
      calc |(torusFourierCoeff ν g.b).re| * |(torusFourierCoeff ν g.c).re|
          ≤ 1 * 1 := mul_le_mul (hle1 g.b) (hle1 g.c) (abs_nonneg _) zero_le_one
        _ = (Real.log 26) ^ α * (Real.log 26) ^ (-α) := by rw [one_mul, h1]
        _ ≤ (Real.log 26) ^ α * (Real.log (2 + (L : ℝ))) ^ (-α) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hlog26 α).le
        _ ≤ C_φ * (Real.log (2 + (L : ℝ))) ^ (-α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogL_pos.le _)
    · push Not at hL_small
      have hwl : L ≤ g.b.natAbs + 6 * Nat.sqrt g.c.natAbs := by
        have hg : g = ⟨0, g.b, g.c⟩ := by cases g; simp_all
        conv_lhs => simp only [L]; rw [hg]
        exact wordLength_heisenberg3_a0 g.b g.c
      have hcase : L / 2 ≤ g.b.natAbs ∨ L / 2 ≤ 6 * Nat.sqrt g.c.natAbs := by omega
      rcases hcase with hb | hc
      · have h2L_le : (2 + (L : ℝ)) ≤ (2 + (|g.b| : ℝ)) ^ (4 : ℕ) := by
          have hb' : (L : ℝ) / 2 - 1 ≤ (|g.b| : ℝ) := by
            have h1 : ((L / 2 : ℕ) : ℝ) ≤ (g.b.natAbs : ℝ) := Nat.cast_le.mpr hb
            have h2 : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : L ≤ 2 * (L / 2) + 1)
            have h3 : (|g.b| : ℝ) = (g.b.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            linarith
          have hL25 : (25 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_small
          have hx : (2 : ℝ) ≤ 2 + (|g.b| : ℝ) := by linarith
          have hx2 : 2 * (2 + (|g.b| : ℝ)) ≤ (2 + (|g.b| : ℝ)) ^ 2 := by nlinarith
          have hx4 : (2 * (2 + (|g.b| : ℝ))) ^ 2 ≤ ((2 + (|g.b| : ℝ)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hx2 2
          have hpow4 : ((2 + (|g.b| : ℝ)) ^ 2) ^ 2 = (2 + (|g.b| : ℝ)) ^ (4 : ℕ) := by ring
          rw [hpow4] at hx4
          nlinarith
        have hlog_le : Real.log (2 + (L : ℝ)) ≤ 4 * Real.log (2 + (|g.b| : ℝ)) := by
          have h1 := Real.log_le_log (by positivity) h2L_le
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hlogb_pos : 0 < Real.log (2 + (|g.b| : ℝ)) := by
          refine Real.log_pos ?_
          have : (0 : ℝ) ≤ (|g.b| : ℝ) := by positivity
          linarith
        have hrpow : (Real.log (2 + (|g.b| : ℝ))) ^ (-α) ≤
            (4 : ℝ) ^ α * (Real.log (2 + (L : ℝ))) ^ (-α) := by
          have hdiv : Real.log (2 + (L : ℝ)) / 4 ≤ Real.log (2 + (|g.b| : ℝ)) := by linarith
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (by linarith : -α ≤ 0)
          rw [Real.div_rpow hlogL_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm] at h1
          exact h1
        calc |(torusFourierCoeff ν g.b).re| * |(torusFourierCoeff ν g.c).re|
            ≤ ‖torusFourierCoeff ν g.b‖ * 1 :=
              mul_le_mul (Complex.abs_re_le_norm _) (hle1 g.c) (abs_nonneg _) (norm_nonneg _)
          _ = ‖torusFourierCoeff ν g.b‖ := mul_one _
          _ ≤ C_ν * (Real.log (2 + (|g.b| : ℝ))) ^ (-α) := hdecay g.b
          _ ≤ C_ν * ((4 : ℝ) ^ α * (Real.log (2 + (L : ℝ))) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hrpow hC_ν.le
          _ = (C_ν * (4 : ℝ) ^ α) * (Real.log (2 + (L : ℝ))) ^ (-α) := by ring
          _ ≤ C_φ * (Real.log (2 + (L : ℝ))) ^ (-α) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlogL_pos.le _)
      · have hc_ge : (L / 12) ^ 2 ≤ g.c.natAbs := by
          have h1 : L / 12 ≤ Nat.sqrt g.c.natAbs := by omega
          exact (Nat.pow_le_pow_left h1 2).trans (Nat.sqrt_le' g.c.natAbs)
        have h2L_le : (2 + (L : ℝ)) ≤ (2 + (|g.c| : ℝ)) ^ (4 : ℕ) := by
          have hL25 : (25 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_small
          have hq_ge : (L : ℝ) / 12 - 1 ≤ ((L / 12 : ℕ) : ℝ) := by
            have : L ≤ 12 * (L / 12) + 11 := by omega
            have h' : (L : ℝ) ≤ 12 * ((L / 12 : ℕ) : ℝ) + 11 := by exact_mod_cast this
            linarith
          have hc' : (((L / 12 : ℕ) : ℝ) ^ 2) ≤ (|g.c| : ℝ) := by
            have h1 : (((L / 12) ^ 2 : ℕ) : ℝ) ≤ (g.c.natAbs : ℝ) := Nat.cast_le.mpr hc_ge
            have h2 : (|g.c| : ℝ) = (g.c.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            push_cast at h1; linarith
          have hq1 : (1 : ℝ) ≤ ((L / 12 : ℕ) : ℝ) := by linarith
          have hc_lb : ((L : ℝ) / 24) ^ 2 ≤ (|g.c| : ℝ) := by nlinarith
          have hx : (2 : ℝ) ≤ 2 + (|g.c| : ℝ) := by linarith [sq_nonneg ((L : ℝ) / 24)]
          have hsq1 : 2 + ((L : ℝ) / 24) ^ 2 ≤ 2 + (|g.c| : ℝ) := by linarith
          have hsq2 : (2 + ((L : ℝ) / 24) ^ 2) ^ 2 ≤ (2 + (|g.c| : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsq1 2
          have hsq4 : ((2 + ((L : ℝ) / 24) ^ 2) ^ 2) ^ 2 ≤ ((2 + (|g.c| : ℝ)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsq2 2
          have hpow4 : ((2 + (|g.c| : ℝ)) ^ 2) ^ 2 = (2 + (|g.c| : ℝ)) ^ (4 : ℕ) := by ring
          rw [hpow4] at hsq4
          have hL_bound : 2 + (L : ℝ) ≤ ((2 + ((L : ℝ) / 24) ^ 2) ^ 2) ^ 2 := by
            have ht : (1 : ℝ) ≤ (L : ℝ) / 24 := by linarith
            have ht2 : (3 : ℝ) ≤ 2 + ((L : ℝ) / 24) ^ 2 := by nlinarith
            have hstep1 : 3 * (2 + ((L : ℝ) / 24) ^ 2) ≤ (2 + ((L : ℝ) / 24) ^ 2) ^ 2 := by nlinarith
            have hstep2 : (3 * (2 + ((L : ℝ) / 24) ^ 2)) ^ 2 ≤ ((2 + ((L : ℝ) / 24) ^ 2) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hstep1 2
            have hstep3 : 2 + (L : ℝ) ≤ (3 * (2 + ((L : ℝ) / 24) ^ 2)) ^ 2 := by
              have hquad : 0 ≤ (L : ℝ) * ((L : ℝ) - 25) + 320 := by nlinarith
              nlinarith [sq_nonneg ((L : ℝ) / 24)]
            exact hstep3.trans hstep2
          exact hL_bound.trans hsq4
        have hlog_le : Real.log (2 + (L : ℝ)) ≤ 4 * Real.log (2 + (|g.c| : ℝ)) := by
          have h1 := Real.log_le_log (by positivity) h2L_le
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hlogc_pos : 0 < Real.log (2 + (|g.c| : ℝ)) := by
          refine Real.log_pos ?_
          have : (0 : ℝ) ≤ (|g.c| : ℝ) := by positivity
          linarith
        have hrpow : (Real.log (2 + (|g.c| : ℝ))) ^ (-α) ≤
            (4 : ℝ) ^ α * (Real.log (2 + (L : ℝ))) ^ (-α) := by
          have hdiv : Real.log (2 + (L : ℝ)) / 4 ≤ Real.log (2 + (|g.c| : ℝ)) := by linarith
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (by linarith : -α ≤ 0)
          rw [Real.div_rpow hlogL_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm] at h1
          exact h1
        calc |(torusFourierCoeff ν g.b).re| * |(torusFourierCoeff ν g.c).re|
            ≤ 1 * ‖torusFourierCoeff ν g.c‖ :=
              mul_le_mul (hle1 g.b) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
          _ = ‖torusFourierCoeff ν g.c‖ := one_mul _
          _ ≤ C_ν * (Real.log (2 + (|g.c| : ℝ))) ^ (-α) := hdecay g.c
          _ ≤ C_ν * ((4 : ℝ) ^ α * (Real.log (2 + (L : ℝ))) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hrpow hC_ν.le
          _ = (C_ν * (4 : ℝ) ^ α) * (Real.log (2 + (L : ℝ))) ^ (-α) := by ring
          _ ≤ C_φ * (Real.log (2 + (L : ℝ))) ^ (-α) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlogL_pos.le _)
  · simp only [ha, ↓reduceIte, abs_zero]
    exact mul_nonneg hCφ_pos.le (Real.rpow_nonneg hlogL_pos.le _)

/-! ## Section 4: Existence of a stationary centered Gaussian `G`-system via Kolmogorov extension -/

/-- For any group `G` and symmetric positive-definite `φ : G → ℝ`, there exists a stationary
centered Gaussian left `G`-system `(μ_φ, StationaryGaussianSystem G φ μ_φ)`. -/
theorem exists_stationaryGaussianSystem {G : Type*} [Group G] [DecidableEq G]
    (φ : G → ℝ) (hφ : IsSymmPosDef φ) :
    ∃ (μ_φ : Measure (G → ℝ)), Nonempty (StationaryGaussianSystem G φ μ_φ) := by
  let covMat (I : Finset G) : Matrix I I ℝ := fun i j => φ (i.1⁻¹ * j.1)
  have hcov_psd : ∀ I : Finset G, (covMat I).PosSemidef := fun I => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      change φ (j.1⁻¹ * i.1) = φ (i.1⁻¹ * j.1)
      have hinv : (i.1⁻¹ * j.1)⁻¹ = j.1⁻¹ * i.1 := by group
      rw [← hinv, hφ.1]
    · intro x
      let eI : Fin I.card ≃ I := (Finset.equivFin I).symm
      have hpd := hφ.2 I.card (fun k => (eI k).1) (fun k => (x (eI k) : ℂ))
      have heq : (∑ k : Fin I.card, ∑ l : Fin I.card,
          (x (eI k) : ℂ) * starRingEnd ℂ (x (eI l) : ℂ) * (φ ((eI k).1⁻¹ * (eI l).1) : ℂ)).re =
          star x ⬝ᵥ (covMat I).mulVec x := by
        simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
        have hsum1 : (∑ k : Fin I.card, ∑ l : Fin I.card, x (eI k) * x (eI l) * φ ((eI k).1⁻¹ * (eI l).1)) =
            ∑ i : I, ∑ j : I, x i * x j * φ (i.1⁻¹ * j.1) := by
          rw [Equiv.sum_comp eI (fun i => ∑ l : Fin I.card, x i * x (eI l) * φ (i.1⁻¹ * (eI l).1))]
          refine Finset.sum_congr rfl fun i _ =>
            Equiv.sum_comp eI (fun j => x i * x j * φ (i.1⁻¹ * j.1))
        rw [hsum1]
        simp only [dotProduct, Matrix.mulVec, star_trivial, covMat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [heq] at hpd
  let eLp (I : Finset G) : EuclideanSpace ℝ I ≃L[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ (I → ℝ) |>.toContinuousLinearEquiv
  let P (I : Finset G) : Measure (∀ j : I, (fun _ : G => ℝ) j.1) :=
    (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I)).map (eLp I)
  have hP_prob : ∀ I : Finset G, IsProbabilityMeasure (P I) := fun I =>
    ⟨by rw [Measure.map_apply (eLp I).continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_proj : IsProjectiveMeasureFamily (α := fun _ : G => ℝ) P := by
    intro I J hJI
    have hmp := measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
      (hcov_psd I) hJI
    have hcomm : (Finset.restrict₂ (π := fun _ : G => ℝ) hJI) ∘ (eLp I) =
        (eLp J) ∘ EuclideanSpace.restrict₂ hJI := by
      ext x j; rfl
    have hsub : (covMat I).submatrix (fun i : J => ⟨i.1, hJI i.2⟩) (fun i : J => ⟨i.1, hJI i.2⟩) = covMat J := rfl
    have h0 : (0 : EuclideanSpace ℝ I).restrict₂ hJI = 0 := rfl
    rw [hsub, h0] at hmp
    symm
    change (P I).map (Finset.restrict₂ (π := fun _ : G => ℝ) hJI) = P J
    dsimp only [P]
    have hmeas_eI : Measurable (fun x : EuclideanSpace ℝ I => (eLp I x : ∀ j : I, (fun _ : G => ℝ) j.1)) :=
      (eLp I).continuous.measurable
    have hmeas_eJ : Measurable (fun x : EuclideanSpace ℝ J => (eLp J x : ∀ j : J, (fun _ : G => ℝ) j.1)) :=
      (eLp J).continuous.measurable
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : G => ℝ) hJI) hmeas_eI,
      hcomm, ← Measure.map_map hmeas_eJ hmp.measurable, hmp.map_eq]
  let μ_φ : Measure (G → ℝ) := projectiveLimit P hP_proj
  have hlim : IsProjectiveLimit μ_φ P := isProjectiveLimit_projectiveLimit hP_proj
  have hprob : IsProbabilityMeasure μ_φ := isProbabilityMeasure_projectiveLimit hP_proj
  have hgauss : IsGaussianProcess (fun (u : G) (y : G → ℝ) => y u) μ_φ := by
    refine ⟨fun I => ?_⟩
    have hmap : μ_φ.map (fun y => I.restrict y) = P I := hlim I
    have hP_gauss : IsGaussian (P I) := by
      dsimp only [P]; infer_instance
    exact ⟨I.measurable_restrict.aemeasurable, by rw [hmap]; exact hP_gauss⟩
  have hcent : ∀ u : G, ∫ y, y u ∂μ_φ = 0 := fun u => by
    have h1 := hlim {u}
    have hmap_int := integral_map (μ := μ_φ)
      (φ := ({u} : Finset G).restrict (π := fun _ : G => ℝ))
      (f := fun x : ({u} : Finset G) → ℝ => x ⟨u, Finset.mem_singleton_self u⟩)
      ({u} : Finset G).measurable_restrict.aemeasurable
      (continuous_apply _).aestronglyMeasurable
    change ∫ x : G → ℝ, ({u} : Finset G).restrict x ⟨u, Finset.mem_singleton_self u⟩ ∂μ_φ = 0
    rw [← hmap_int, h1]
    dsimp only [P]
    rw [integral_map (eLp {u}).continuous.measurable.aemeasurable (continuous_apply _).aestronglyMeasurable]
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ({u} : Finset G)))
      (hcov_psd {u}) (i := ⟨u, Finset.mem_singleton_self u⟩)
    change ∫ x, (id : ℝ → ℝ) (x ⟨u, Finset.mem_singleton_self u⟩)
        ∂multivariateGaussian (0 : EuclideanSpace ℝ ({u} : Finset G)) (covMat {u}) = 0
    rw [← integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
    simp [integral_id_gaussianReal]
  have hcov : ∀ u v : G, ∫ y, y u * y v ∂μ_φ = φ (u⁻¹ * v) := fun u v => by
    let I : Finset G := {u, v}
    let iu : I := ⟨u, Finset.mem_insert_self u {v}⟩
    let iv : I := ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have h1 := hlim I
    have hmap_int := integral_map (μ := μ_φ)
      (φ := I.restrict (π := fun _ : G => ℝ))
      (f := fun x : I → ℝ => x iu * x iv)
      I.measurable_restrict.aemeasurable
      ((continuous_apply iu).mul (continuous_apply iv)).aestronglyMeasurable
    change ∫ x : G → ℝ, I.restrict x iu * I.restrict x iv ∂μ_φ = φ (u⁻¹ * v)
    rw [← hmap_int, h1]
    dsimp only [P]
    rw [integral_map (f := fun y : I → ℝ => y iu * y iv)
      (eLp I).continuous.measurable.aemeasurable
      ((continuous_apply iu).mul (continuous_apply iv)).aestronglyMeasurable]
    have hcov_ev := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) (hcov_psd I) iu iv
    have hzero_u : ∫ x, x iu ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I) = 0 := by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) (hcov_psd I) (i := iu)
      change ∫ x, (id : ℝ → ℝ) (x iu) ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I) = 0
      rw [← integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
      simp [integral_id_gaussianReal]
    have hzero_v : ∫ x, x iv ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I) = 0 := by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) (hcov_psd I) (i := iv)
      change ∫ x, (id : ℝ → ℝ) (x iv) ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I) = 0
      rw [← integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
      simp [integral_id_gaussianReal]
    have hmem_u : MemLp (fun x : EuclideanSpace ℝ I => x iu) 2
        (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I)) := by
      have hg : HasGaussianLaw (fun x : EuclideanSpace ℝ I => (EuclideanSpace.proj iu) x)
          (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I)) :=
        ⟨(EuclideanSpace.proj iu).continuous.measurable.aemeasurable, inferInstance⟩
      exact hg.memLp_two
    have hmem_v : MemLp (fun x : EuclideanSpace ℝ I => x iv) 2
        (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I)) := by
      have hg : HasGaussianLaw (fun x : EuclideanSpace ℝ I => (EuclideanSpace.proj iv) x)
          (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMat I)) :=
        ⟨(EuclideanSpace.proj iv).continuous.measurable.aemeasurable, inferInstance⟩
      exact hg.memLp_two
    rw [covariance_eq_sub hmem_u hmem_v, hzero_u, hzero_v, mul_zero, sub_zero] at hcov_ev
    exact hcov_ev
  have hmp : ∀ g : G, MeasurePreserving (fun (y : G → ℝ) (u : G) => y (g⁻¹ * u)) μ_φ μ_φ := fun g => by
    let shift : (G → ℝ) → (G → ℝ) := fun y u => y (g⁻¹ * u)
    have hmeas_shift : Measurable shift := measurable_pi_iff.mpr fun u => measurable_pi_apply (g⁻¹ * u)
    refine ⟨hmeas_shift, ?_⟩
    refine IsProjectiveLimit.unique (P := P) ?_ hlim
    intro I
    let J : Finset G := I.image (fun u => g⁻¹ * u)
    let fIJ : (J → ℝ) → (I → ℝ) := fun x u => x ⟨g⁻¹ * u.1, Finset.mem_image_of_mem _ u.2⟩
    have hfIJ_meas : Measurable fIJ := measurable_pi_iff.mpr fun u => measurable_pi_apply _
    have hcomp : I.restrict ∘ shift = fIJ ∘ J.restrict := rfl
    rw [Measure.map_map I.measurable_restrict hmeas_shift, hcomp,
      ← Measure.map_map hfIJ_meas J.measurable_restrict, hlim J]
    let L_euc : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
      ((eLp I).symm.toContinuousLinearMap).comp
        ((LinearMap.toContinuousLinearMap
          { toFun := fIJ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }).comp (eLp J).toContinuousLinearMap)
    have hmap_eq : (P J).map fIJ =
        ((multivariateGaussian (0 : EuclideanSpace ℝ J) (covMat J)).map L_euc).map (eLp I) := by
      dsimp only [P]
      rw [Measure.map_map hfIJ_meas (eLp J).continuous.measurable,
        Measure.map_map (eLp I).continuous.measurable L_euc.continuous.measurable]
      rfl
    rw [hmap_eq]
    dsimp only [P]
    congr 1
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map (IsGaussian.integrable_id),
        integral_id_multivariateGaussian, integral_id_multivariateGaussian, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j => ?_
      have hmeas_inner : ∀ k : I, AEStronglyMeasurable
          (fun u : EuclideanSpace ℝ I => ⟪(EuclideanSpace.basisFun I ℝ).toBasis k, u⟫)
          ((multivariateGaussian (0 : EuclideanSpace ℝ J) (covMat J)).map L_euc) := fun k =>
        (continuous_const.inner continuous_id).aestronglyMeasurable
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (hmeas_inner i) (hmeas_inner j) L_euc.continuous.measurable.aemeasurable,
        covarianceBilin_multivariateGaussian (hcov_psd I)]
      have hcomp_eval : ∀ k : I,
          (fun u : EuclideanSpace ℝ I => ⟪(EuclideanSpace.basisFun I ℝ).toBasis k, u⟫) ∘ L_euc =
            fun x : EuclideanSpace ℝ J => x ⟨g⁻¹ * k.1, Finset.mem_image_of_mem _ k.2⟩ := fun k => by
        ext x; simp [L_euc, eLp, fIJ, PiLp.inner_apply]
      rw [hcomp_eval i, hcomp_eval j, covariance_eval_multivariateGaussian (hcov_psd J)]
      simp only [covMat, EuclideanSpace.basisFun_toBasis, dotProduct, Matrix.mulVec]
      simp
  exact ⟨μ_φ, ⟨⟨hprob, hgauss, hcent, hcov, hmp⟩⟩⟩

end NilpotentGowers.Proofs.GaussianSepRiesz
