-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
public import NilpotentGowers.Proofs.GaussianSepRiesz
public import NilpotentGowers.Proofs.Solenoid

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open NilpotentGowers.Proofs.GaussianSepRiesz
open NilpotentGowers.Proofs.Solenoid
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace NilpotentGowers.Proofs.GaussianSepSzego

/-! ## Section 1: Szegő / Singular Prediction on `AddCircle (1 : ℝ)` -/

/-- A function `f : AddCircle 1 → ℂ` is a strictly negative-frequency trigonometric polynomial
of degree `≤ K` if it is a finite `ℂ`-linear combination of `AddCircle.fourier (-(j+1))` for `j < K`. -/
private def IsNegTrigPoly (K : ℕ) (f : AddCircle (1 : ℝ) → ℂ) : Prop :=
  ∃ c : Fin K → ℂ, ∀ θ, f θ = ∑ j : Fin K, c j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ

private lemma isNegTrigPoly_add {K₁ K₂ : ℕ} {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : IsNegTrigPoly K₁ f) (hg : IsNegTrigPoly K₂ g) :
    IsNegTrigPoly (max K₁ K₂) (fun θ => f θ + g θ) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  refine ⟨fun j =>
      (if h₁ : j.1 < K₁ then cf ⟨j.1, h₁⟩ else 0) +
      (if h₂ : j.1 < K₂ then cg ⟨j.1, h₂⟩ else 0), fun θ => ?_⟩
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hcf θ, hcg θ]
  congr 1
  · symm
    have hsub : (∑ j : Fin (max K₁ K₂),
        (if h₁ : j.1 < K₁ then cf ⟨j.1, h₁⟩ else 0) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (max K₁ K₂) => j.1 < K₁),
          (if h₁ : j.1 < K₁ then cf ⟨j.1, h₁⟩ else 0) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun (j : Fin K₁) _ => (⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩ : Fin (max K₁ K₂)))
      ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val (max K₁ K₂)) h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [j.2]
  · symm
    have hsub : (∑ j : Fin (max K₁ K₂),
        (if h₂ : j.1 < K₂ then cg ⟨j.1, h₂⟩ else 0) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (max K₁ K₂) => j.1 < K₂),
          (if h₂ : j.1 < K₂ then cg ⟨j.1, h₂⟩ else 0) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun (j : Fin K₂) _ => (⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩ : Fin (max K₁ K₂)))
      ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val (max K₁ K₂)) h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [j.2]

private lemma isNegTrigPoly_const_mul {K : ℕ} {f : AddCircle (1 : ℝ) → ℂ}
    (a : ℂ) (hf : IsNegTrigPoly K f) :
    IsNegTrigPoly K (fun θ => a * f θ) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun j => a * c j, fun θ => ?_⟩
  dsimp only
  rw [hc θ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma isNegTrigPoly_mul {K₁ K₂ : ℕ} {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : IsNegTrigPoly K₁ f) (hg : IsNegTrigPoly K₂ g) :
    IsNegTrigPoly (K₁ + K₂) (fun θ => f θ * g θ) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  classical
  refine ⟨fun l =>
      ∑ i : Fin K₁, ∑ j : Fin K₂, if i.1 + j.1 + 1 = l.1 then cf i * cg j else 0, fun θ => ?_⟩
  dsimp only
  rw [hcf θ, hcg θ, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ (i : Fin K₁) (j : Fin K₂),
      cf i * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * (cg j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) =
      (cf i * cg j) * AddCircle.fourier (-((i.1 + j.1 + 1 : ℕ) + 1 : ℤ)) θ := fun i j => by
    have hadd : AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ =
        AddCircle.fourier (-((i.1 + j.1 + 1 : ℕ) + 1 : ℤ)) θ := by
      have hidx : (-(i.1 + 1 : ℤ)) + (-(j.1 + 1 : ℤ)) = -((i.1 + j.1 + 1 : ℕ) + 1 : ℤ) := by
        push_cast; ring
      rw [← AddCircle.fourier_add, hidx]
    calc cf i * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * (cg j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ)
        = (cf i * cg j) * (AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) := by ring
      _ = _ := by rw [hadd]
  simp_rw [hterm]
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : i.1 + j.1 + 1 < K₁ + K₂ := by omega
  rw [Finset.sum_eq_single (⟨i.1 + j.1 + 1, hlt⟩ : Fin (K₁ + K₂))]
  · simp
  · intro l _ hl
    have hne : i.1 + j.1 + 1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isNegTrigPoly_pow_succ {K : ℕ} {f : AddCircle (1 : ℝ) → ℂ}
    (hf : IsNegTrigPoly K f) : ∀ r : ℕ, IsNegTrigPoly ((r + 1) * K) (fun θ => (f θ) ^ (r + 1))
  | 0 => by simpa using hf
  | r + 1 => by
    have ih := isNegTrigPoly_pow_succ hf r
    have hmul := isNegTrigPoly_mul ih hf
    have hdeg : (r + 1) * K + K = (r + 1 + 1) * K := by ring
    rw [hdeg] at hmul
    simpa [pow_succ] using hmul

private lemma isNegTrigPoly_exp_partialSum {K : ℕ} {f : AddCircle (1 : ℝ) → ℂ}
    (hf : IsNegTrigPoly K f) (R : ℕ) :
    ∃ (M : ℕ) (c : Fin M → ℂ), ∀ θ,
      (∑ r ∈ Finset.range (R + 1), (f θ) ^ r / (Nat.factorial r : ℂ)) =
        1 - ∑ j : Fin M, c j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ := by
  have htail : ∀ R : ℕ, ∃ M : ℕ, IsNegTrigPoly M
      (fun θ => ∑ r ∈ Finset.range R, (f θ) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ)) := by
    intro R
    induction R with
    | zero =>
      refine ⟨0, Fin.elim0, fun _ => by simp⟩
    | succ R ih =>
      rcases ih with ⟨M, hM⟩
      have hterm : IsNegTrigPoly ((R + 1) * K)
          (fun θ => ((Nat.factorial (R + 1) : ℂ)⁻¹) * (f θ) ^ (R + 1)) :=
        isNegTrigPoly_const_mul _ (isNegTrigPoly_pow_succ hf R)
      refine ⟨max M ((R + 1) * K), ?_⟩
      have hadd := isNegTrigPoly_add hM hterm
      rcases hadd with ⟨c, hc⟩
      refine ⟨c, fun θ => ?_⟩
      dsimp only
      rw [Finset.sum_range_succ, ← hc θ, div_eq_inv_mul]
  rcases htail R with ⟨M, c, hc⟩
  refine ⟨M, fun j => -c j, fun θ => ?_⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, hc θ, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add, add_comm]

/-- For a symmetric real-Fourier finite measure `μ`, taking real parts of complex coefficients
does not increase the `L²(μ)` norm of `1 - ∑ c_j e(-(j+1)θ)`. -/
private lemma integral_negFreq_real_le (μ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure μ]
    (hreal : ∀ n : ℤ, (∫ θ, AddCircle.fourier n θ ∂μ).im = 0)
    (hsym : ∀ n : ℤ, ∫ θ, AddCircle.fourier (-n) θ ∂μ = ∫ θ, AddCircle.fourier n θ ∂μ)
    (k : ℕ) (c : Fin k → ℂ) :
    ∫ θ, ‖(1 : ℂ) - ∑ j : Fin k, ((c j).re : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂μ ≤
      ∫ θ, ‖(1 : ℂ) - ∑ j : Fin k, c j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂μ := by
  let q : (Fin k → ℂ) → AddCircle (1 : ℝ) → ℂ :=
    fun a θ => (1 : ℂ) - ∑ j : Fin k, a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ
  let cbar : Fin k → ℂ := fun j => starRingEnd ℂ (c j)
  let cre : Fin k → ℂ := fun j => ((c j).re : ℂ)
  have hcont : ∀ a : Fin k → ℂ, Continuous (fun θ => ‖q a θ‖ ^ 2) := fun a => by
    have hq : Continuous (q a) := by
      dsimp only [q]; fun_prop
    exact (continuous_norm.comp hq).pow 2
  have hint : ∀ a : Fin k → ℂ, Integrable (fun θ => ‖q a θ‖ ^ 2) μ := fun a =>
    (hcont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ, ‖q cre θ‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖q c θ‖ ^ 2 + ‖q cbar θ‖ ^ 2) := fun θ => by
    have hmid : q cre θ = (2 : ℂ)⁻¹ * (q c θ + q cbar θ) := by
      dsimp only [q, cre, cbar]
      have hre : ∀ j : Fin k, ((c j).re : ℂ) = (2 : ℂ)⁻¹ * (c j + starRingEnd ℂ (c j)) := fun j => by
        rw [Complex.add_conj]; push_cast; ring
      simp_rw [hre, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      ring
    rw [hmid, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    have htri : ‖q c θ + q cbar θ‖ ^ 2 ≤ 2 * (‖q c θ‖ ^ 2 + ‖q cbar θ‖ ^ 2) := by
      have h1 : ‖q c θ + q cbar θ‖ ≤ ‖q c θ‖ + ‖q cbar θ‖ := norm_add_le _ _
      have h2 : (‖q c θ + q cbar θ‖) ^ 2 ≤ (‖q c θ‖ + ‖q cbar θ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖q c θ‖ - ‖q cbar θ‖)]
    nlinarith
  have heq_conj : ∫ θ, ‖q cbar θ‖ ^ 2 ∂μ = ∫ θ, ‖q c θ‖ ^ 2 ∂μ := by
    have hexpand : ∀ a : Fin k → ℂ,
        ((∫ θ, ‖q a θ‖ ^ 2 ∂μ : ℝ) : ℂ) =
          (∫ _ : AddCircle (1 : ℝ), (1 : ℂ) ∂μ) -
          (∑ j : Fin k, a j * ∫ θ, AddCircle.fourier (-(j.1 + 1 : ℤ)) θ ∂μ) -
          (∑ j : Fin k, starRingEnd ℂ (a j) * ∫ θ, AddCircle.fourier ((j.1 + 1 : ℤ)) θ ∂μ) +
          ∑ i : Fin k, ∑ j : Fin k,
            a i * starRingEnd ℂ (a j) * ∫ θ, AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂μ := by
      intro a
      rw [← integral_complex_ofReal]
      have hpt_a : ∀ θ, ((‖q a θ‖ ^ 2 : ℝ) : ℂ) =
          (1 : ℂ) -
          (∑ j : Fin k, a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) -
          (∑ j : Fin k, starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) +
          ∑ i : Fin k, ∑ j : Fin k,
            a i * starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := fun θ => by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        dsimp only [q]
        rw [map_sub, map_one, map_sum]
        have hbar : ∀ j : Fin k, starRingEnd ℂ (a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) =
            starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ := fun j => by
          rw [map_mul, ← fourier_neg_eq_star, neg_neg]
        simp_rw [hbar]
        have hprod : (∑ i : Fin k, a i * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ) *
            (∑ j : Fin k, starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) =
            ∑ i : Fin k, ∑ j : Fin k,
              a i * starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hf : AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ =
              AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
            rw [← AddCircle.fourier_add]; exact congrArg (fun m => AddCircle.fourier m θ) (by ring)
          calc a i * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ *
                (starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ)
              = a i * starRingEnd ℂ (a j) *
                  (AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) := by ring
            _ = _ := by rw [hf]
        linear_combination hprod
      simp_rw [hpt_a]
      have hf_int : ∀ m : ℤ, Integrable (fun θ => AddCircle.fourier m θ) μ := fun m =>
        (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI1 : Integrable (fun θ => ∑ j : Fin k, a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) μ :=
        integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
      have hI2 : Integrable (fun θ => ∑ j : Fin k, starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) μ :=
        integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
      have hI3 : Integrable (fun θ => ∑ i : Fin k, ∑ j : Fin k,
          a i * starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ) μ :=
        integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
          (hf_int _).const_mul _
      have hI01 : Integrable (fun θ => (1 : ℂ) - ∑ j : Fin k, a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) μ :=
        (integrable_const (1 : ℂ)).sub hI1
      have hI012 : Integrable (fun θ => ((1 : ℂ) - ∑ j : Fin k, a j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) -
          ∑ j : Fin k, starRingEnd ℂ (a j) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) μ :=
        hI01.sub hI2
      rw [integral_add hI012 hI3, integral_sub hI01 hI2, integral_sub (integrable_const (1 : ℂ)) hI1,
        integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _,
        integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _,
        integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
      simp_rw [integral_const_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
      simp_rw [integral_const_mul]
    have hc_eq : ((∫ θ, ‖q cbar θ‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∫ θ, ‖q c θ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [hexpand cbar, hexpand c]
      have hconj_int : ∀ m : ℤ, starRingEnd ℂ (∫ θ, AddCircle.fourier m θ ∂μ) =
          ∫ θ, AddCircle.fourier m θ ∂μ := fun m => Complex.conj_eq_iff_im.mpr (hreal m)
      have h1 : (∑ j : Fin k, cbar j * ∫ θ, AddCircle.fourier (-(j.1 + 1 : ℤ)) θ ∂μ) =
          ∑ j : Fin k, starRingEnd ℂ (c j) * ∫ θ, AddCircle.fourier ((j.1 + 1 : ℤ)) θ ∂μ :=
        Finset.sum_congr rfl fun j _ => by simp only [cbar, hsym]
      have h2 : (∑ j : Fin k, starRingEnd ℂ (cbar j) * ∫ θ, AddCircle.fourier ((j.1 + 1 : ℤ)) θ ∂μ) =
          ∑ j : Fin k, c j * ∫ θ, AddCircle.fourier (-(j.1 + 1 : ℤ)) θ ∂μ :=
        Finset.sum_congr rfl fun j _ => by
          simp only [cbar, starRingEnd_self_apply]
          rw [← hsym]
      have h3 : (∑ i : Fin k, ∑ j : Fin k,
            cbar i * starRingEnd ℂ (cbar j) * ∫ θ, AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂μ) =
          ∑ i : Fin k, ∑ j : Fin k,
            c i * starRingEnd ℂ (c j) * ∫ θ, AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂μ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [cbar, starRingEnd_self_apply]
        have hneg : (i.1 : ℤ) - (j.1 : ℤ) = -((j.1 : ℤ) - (i.1 : ℤ)) := by ring
        rw [hneg, hsym]; ring
      rw [h1, h2, h3]; ring
    exact Complex.ofReal_injective hc_eq
  calc ∫ θ, ‖q cre θ‖ ^ 2 ∂μ
      ≤ ∫ θ, (1 / 2 : ℝ) * (‖q c θ‖ ^ 2 + ‖q cbar θ‖ ^ 2) ∂μ :=
        integral_mono (hint cre) (((hint c).add (hint cbar)).const_mul _) hpt
    _ = (1 / 2 : ℝ) * ((∫ θ, ‖q c θ‖ ^ 2 ∂μ) + (∫ θ, ‖q cbar θ‖ ^ 2 ∂μ)) := by
        rw [integral_const_mul, integral_add (hint c) (hint cbar)]
    _ = ∫ θ, ‖q c θ‖ ^ 2 ∂μ := by rw [heq_conj]; ring

/-- Parseval lower bound under Lebesgue measure: `∫ ‖1 - ∑ b_j e(-(j+1)θ)‖^2 dvolume ≥ 1`. -/
theorem integral_negFreq_poly_volume_ge_one (k : ℕ) (b : Fin k → ℝ) :
    1 ≤ ∫ θ : AddCircle (1 : ℝ),
      ‖(1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume := by
  have hcmplx :
      ((∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume : ℝ) : ℂ) =
      1 + ∑ j : Fin k, ((b j : ℝ) ^ 2 : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ((‖(1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 : ℝ) : ℂ) =
        (1 : ℂ) -
        (∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) -
        (∑ j : Fin k, (b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) +
        ∑ i : Fin k, ∑ j : Fin k,
          (b i : ℂ) * (b j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := fun θ => by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, map_sum]
      have hbar : ∀ j : Fin k, starRingEnd ℂ ((b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) =
          (b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ := fun j => by
        rw [map_mul, Complex.conj_ofReal, ← fourier_neg_eq_star, neg_neg]
      simp_rw [hbar]
      have hprod : (∑ i : Fin k, (b i : ℂ) * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ) *
          (∑ j : Fin k, (b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) =
          ∑ i : Fin k, ∑ j : Fin k,
            (b i : ℂ) * (b j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hf : AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ =
            AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
          rw [← AddCircle.fourier_add]; exact congrArg (fun m => AddCircle.fourier m θ) (by ring)
        calc (b i : ℂ) * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ *
              ((b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ)
            = (b i : ℂ) * (b j : ℂ) *
                (AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) := by ring
          _ = _ := by rw [hf]
      linear_combination hprod
    simp_rw [hpt]
    have hf_int : ∀ m : ℤ, Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier m θ) volume := fun m =>
      (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI1 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) volume :=
      integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
    have hI2 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) volume :=
      integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
    have hI3 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ i : Fin k, ∑ j : Fin k,
        (b i : ℂ) * (b j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ) volume :=
      integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
    have hI01 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        (1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) volume :=
      (integrable_const (1 : ℂ)).sub hI1
    have hI012 : Integrable (fun θ : AddCircle (1 : ℝ) =>
        ((1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ) -
        ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) volume :=
      hI01.sub hI2
    rw [integral_add hI012 hI3, integral_sub hI01 hI2, integral_sub (integrable_const (1 : ℂ)) hI1,
      integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _,
      integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _,
      integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
    simp_rw [integral_const_mul, integral_fourier_volume]
    have hzero1 : (∑ j : Fin k, (b j : ℂ) * (if (-(j.1 + 1 : ℤ)) = 0 then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : (-(j.1 + 1 : ℤ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    have hzero2 : (∑ j : Fin k, (b j : ℂ) * (if ((j.1 + 1 : ℤ)) = 0 then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : ((j.1 + 1 : ℤ)) ≠ 0 := by positivity
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    have hdiag : (∑ i : Fin k, ∫ θ : AddCircle (1 : ℝ), ∑ j : Fin k,
        (b i : ℂ) * (b j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂volume) =
        ∑ i : Fin k, ((b i : ℝ) ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
      simp_rw [integral_const_mul, integral_fourier_volume]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by intro h; exact hji (Fin.ext (by omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hzero1, hzero2, hdiag, integral_const, probReal_univ, one_smul]
    ring
  have hreal_eq := congrArg Complex.re hcmplx
  rw [Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.re_sum] at hreal_eq
  rw [hreal_eq]
  have hnn : 0 ≤ ∑ j : Fin k, (((b j : ℝ) ^ 2 : ℂ)).re :=
    Finset.sum_nonneg fun j _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
  linarith

/-- Szegő / singular prediction theorem on `AddCircle (1 : ℝ)`:
If `ν` is a symmetric real-Fourier Borel probability measure with `ν ⟂ₘ volume`, then for every
`ε ≥ 0` and `δ > 0`, there exists a finite real-coefficient polynomial `1 - ∑ b_j e(-(j+1)θ)`
whose `L²(ν + ε volume)` norm squared is `< ε + δ`. -/
theorem exists_negFreq_poly_L2_lt
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (b : Fin k → ℝ),
      (∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν) +
      ε * (∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ j : Fin k, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume) <
      ε + δ := by
  -- Step 1: Choose large `M > 0`, small `τ > 0`, `η ∈ (0, 1)` so that
  -- `(exp(-2 M) + η) * exp(4 τ + 2 M η) + ε * exp(4 τ + 2 M η) < ε + δ / 2`.
  have hlim : Tendsto (fun M : ℝ =>
      (Real.exp (-2 * M) + (M ^ 2 + 1)⁻¹) * Real.exp (4 / (M + 1) + 2 * M / (M ^ 2 + 1)) +
      ε * Real.exp (4 / (M + 1) + 2 * M / (M ^ 2 + 1))) atTop (𝓝 ε) := by
    have h1 : Tendsto (fun M : ℝ => Real.exp (-2 * M)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have h2 : Tendsto (fun M : ℝ => (M ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun M : ℝ => 4 / (M + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (4 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h4 : Tendsto (fun M : ℝ => 2 * M / (M ^ 2 + 1)) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun M hM => by positivity)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun M hM => ?_)
        (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero)
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp1 : Tendsto (fun M : ℝ => Real.exp (4 / (M + 1) + 2 * M / (M ^ 2 + 1))) atTop (𝓝 1) := by
      have h34 : Tendsto (fun M : ℝ => 4 / (M + 1) + 2 * M / (M ^ 2 + 1)) atTop (𝓝 0) := by
        simpa using h3.add h4
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h34
    have hres := ((h1.add h2).mul hexp1).add ((tendsto_const_nhds (x := ε)).mul hexp1)
    simpa using hres
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℝ, 1 ≤ M ∧
      (Real.exp (-2 * M) + (M ^ 2 + 1)⁻¹) * Real.exp (4 / (M + 1) + 2 * M / (M ^ 2 + 1)) +
      ε * Real.exp (4 / (M + 1) + 2 * M / (M ^ 2 + 1)) < ε + δ / 2 := by
    have hev := (hlim.eventually (gt_mem_nhds (by linarith : ε < ε + δ / 2))).and (eventually_ge_atTop (1 : ℝ))
    obtain ⟨M, h1, h2⟩ := hev.exists
    exact ⟨M, h2, h1⟩
  let τ : ℝ := 1 / (M + 1)
  let η : ℝ := (M ^ 2 + 1)⁻¹
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  -- Step 2: From `ν ⟂ₘ volume`, find compact `K ⊆ U` open with `ν Kᶜ < η` and `volume U < η`.
  rcases hsing with ⟨E, hE_meas, hνE, hvolEc⟩
  let A : Set (AddCircle (1 : ℝ)) := Eᶜ
  have hA_meas : MeasurableSet A := hE_meas.compl
  have hνAc : ν Aᶜ = 0 := by simp [A, hνE]
  have hvolA : (volume : Measure (AddCircle (1 : ℝ))) A = 0 := hvolEc
  have hη_ne : ENNReal.ofReal η ≠ 0 := by simp [hη_pos]
  obtain ⟨K, hKA, hK_comp, hν_diff⟩ :=
    hA_meas.exists_isCompact_sdiff_lt (measure_ne_top ν A) hη_ne
  obtain ⟨F, hFE, hF_comp, hvol_diff⟩ :=
    hE_meas.exists_isCompact_sdiff_lt (measure_ne_top volume E) hη_ne
  let U : Set (AddCircle (1 : ℝ)) := Fᶜ
  have hU_open : IsOpen U := hF_comp.isClosed.isOpen_compl
  have hKU : K ⊆ U := fun x hxK hxF => (hKA hxK) (hFE hxF)
  have hν_Kc : (ν Kᶜ).toReal < η := by
    have hKc_sub : Kᶜ = (A \ K) ∪ Aᶜ := by
      ext x; by_cases hx : x ∈ A <;> by_cases hxK : x ∈ K
      · simp [hx, hxK]
      · simp [hx, hxK]
      · exact absurd (hKA hxK) hx
      · simp [hx, hxK]
    have hle : ν Kᶜ ≤ ν (A \ K) := by
      calc ν Kᶜ = ν ((A \ K) ∪ Aᶜ) := congrArg ν hKc_sub
        _ ≤ ν (A \ K) + ν Aᶜ := measure_union_le _ _
        _ = ν (A \ K) := by rw [hνAc, add_zero]
    have hlt : ν Kᶜ < ENNReal.ofReal η := lt_of_le_of_lt hle hν_diff
    have hto := (ENNReal.toReal_lt_toReal (measure_ne_top ν Kᶜ) ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal hη_pos.le] at hto
  have hvol_U : ((volume : Measure (AddCircle (1 : ℝ))) U).toReal < η := by
    have hU_sub : U = (E \ F) ∪ A := by
      ext x; by_cases hx : x ∈ E <;> by_cases hxF : x ∈ F
      · simp [U, A, hx, hxF]
      · simp [U, A, hx, hxF]
      · exact absurd (hFE hxF) hx
      · simp [U, A, hx, hxF]
    have hle : (volume : Measure (AddCircle (1 : ℝ))) U ≤ volume (E \ F) := by
      calc (volume : Measure (AddCircle (1 : ℝ))) U = volume ((E \ F) ∪ A) := congrArg volume hU_sub
        _ ≤ volume (E \ F) + volume A := measure_union_le _ _
        _ = volume (E \ F) := by rw [hvolA, add_zero]
    have hlt : (volume : Measure (AddCircle (1 : ℝ))) U < ENNReal.ofReal η := lt_of_le_of_lt hle hvol_diff
    have hto := (ENNReal.toReal_lt_toReal (measure_ne_top volume U) ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal hη_pos.le] at hto
  -- Step 3: Urysohn function `f₀` on `AddCircle 1`, `u₀ = -M * f₀`, uniform trig-poly approximation `P` within `τ`.
  have hdisj : Disjoint F K := Set.disjoint_left.mpr fun x hxF hxK => hKU hxK hxF
  obtain ⟨f₀, hf₀_F, hf₀_K, hf₀_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hF_comp.isClosed hK_comp.isClosed hdisj
  let u₀ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ => ((-M * f₀ θ : ℝ) : ℂ), Complex.continuous_ofReal.comp (continuous_const.mul f₀.continuous)⟩
  have hmem_top :
      u₀ ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  change u₀ ∈ closure
    ((Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) :
      Set C(AddCircle (1 : ℝ), ℂ)) at hmem_top
  rw [Metric.mem_closure_iff] at hmem_top
  obtain ⟨P, hP_mem, hP_dist⟩ := hmem_top τ hτ_pos
  have hP_pt : ∀ θ : AddCircle (1 : ℝ), ‖u₀ θ - P θ‖ < τ := fun θ => by
    simpa [dist_eq_norm] using (ContinuousMap.dist_lt_iff hτ_pos).mp hP_dist θ
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
  have hP_eval : ∀ θ : AddCircle (1 : ℝ), P θ = ∑ m ∈ cf.support, cf m * AddCircle.fourier m θ := fun θ => by
    rw [← hcf]
    simp [Finsupp.sum]
  -- Step 4: Construct `c₀ : ℝ` and negative-frequency polynomial `h` with `(h θ).re = (P θ).re - c₀`.
  let c₀ : ℝ := (cf 0).re
  let u : AddCircle (1 : ℝ) → ℝ := fun θ => (P θ).re
  have hu_cont : Continuous u := Complex.continuous_re.comp P.continuous
  have hu_close : ∀ θ, |u θ - (-M * f₀ θ)| < τ := fun θ => by
    have h1 : |((u₀ θ - P θ).re)| ≤ ‖u₀ θ - P θ‖ := Complex.abs_re_le_norm _
    have h2 : (u₀ θ - P θ).re = (-M * f₀ θ) - u θ := by simp [u₀, u]
    rw [h2, abs_sub_comm] at h1
    exact lt_of_le_of_lt h1 (hP_pt θ)
  have hu_le_τ : ∀ θ, u θ ≤ τ := fun θ => by
    have h1 := (abs_lt.mp (hu_close θ)).2
    have hM0 : 0 ≤ M := by linarith
    have hprod : 0 ≤ M * f₀ θ := mul_nonneg hM0 (hf₀_Icc θ).1
    have hneg : -M * f₀ θ = -(M * f₀ θ) := neg_mul M (f₀ θ)
    linarith
  have hu_K : ∀ θ ∈ K, u θ ≤ -M + τ := fun θ hθ => by
    have h1 := (abs_lt.mp (hu_close θ)).2
    have hK1 : f₀ θ = 1 := hf₀_K hθ
    rw [hK1] at h1
    linarith
  have hu_F : ∀ θ ∈ F, -τ ≤ u θ := fun θ hθ => by
    have h1 := (abs_lt.mp (hu_close θ)).1
    have hF0 : f₀ θ = 0 := hf₀_F hθ
    rw [hF0] at h1
    linarith
  have hu_all_lb : ∀ θ, -M - τ ≤ u θ := fun θ => by
    have h1 := (abs_lt.mp (hu_close θ)).1
    have hM0 : 0 ≤ M := by linarith
    have hprod : M * f₀ θ ≤ M := mul_le_of_le_one_right hM0 (hf₀_Icc θ).2
    have hneg : -M * f₀ θ = -(M * f₀ θ) := neg_mul M (f₀ θ)
    linarith
  have hc₀_eq : ∫ θ, u θ ∂volume = c₀ := by
    have hP_int : Integrable (fun θ => P θ) volume :=
      P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre_comm := Complex.reCLM.integral_comp_comm hP_int
    change ∫ θ, Complex.reCLM (P θ) ∂volume = c₀
    rw [hre_comm, Complex.reCLM_apply]
    simp_rw [hP_eval]
    rw [integral_finsetSum cf.support fun m _ =>
      ((AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _]
    simp_rw [integral_const_mul, integral_fourier_volume]
    by_cases h0 : (0 : ℤ) ∈ cf.support
    · rw [Finset.sum_eq_single 0]
      · simp [c₀]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd h0 h
    · have hcf0 : cf 0 = 0 := Finsupp.notMem_support_iff.mp h0
      have hsum0 : (∑ m ∈ cf.support, cf m * (if m = 0 then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
          simp [hm0]
      rw [hsum0]; simp [c₀, hcf0]
  have hc₀_lb : -τ - M * η ≤ c₀ := by
    rw [← hc₀_eq]
    have hpt_lb : ∀ θ, -τ - Set.indicator U (fun _ => M) θ ≤ u θ := fun θ => by
      by_cases hθ : θ ∈ U
      · rw [Set.indicator_of_mem hθ]; linarith [hu_all_lb θ]
      · rw [Set.indicator_of_notMem hθ, sub_zero]
        exact hu_F θ (by simpa [U] using hθ)
    have hint_lb : Integrable (fun θ => -τ - Set.indicator U (fun _ => M) θ) volume :=
      (integrable_const (-τ)).sub ((integrable_const M).indicator hU_open.measurableSet)
    have hint_u : Integrable u volume :=
      hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono hint_lb hint_u hpt_lb
    rw [integral_sub (integrable_const (-τ)) ((integrable_const M).indicator hU_open.measurableSet),
      integral_const, probReal_univ, one_smul, integral_indicator_const M hU_open.measurableSet,
      smul_eq_mul] at hmono
    have hMU : ((volume : Measure (AddCircle (1 : ℝ))).real U) * M ≤ M * η := by
      have : ((volume : Measure (AddCircle (1 : ℝ))).real U) ≤ η := hvol_U.le
      nlinarith
    linarith
  let N : ℕ := cf.support.sup Int.natAbs
  let h : AddCircle (1 : ℝ) → ℂ := fun θ =>
    ∑ m ∈ cf.support,
      if m < 0 then cf m * AddCircle.fourier m θ
      else if 0 < m then starRingEnd ℂ (cf m) * AddCircle.fourier (-m) θ
      else 0
  have hh_re : ∀ θ, (h θ).re = u θ - c₀ := fun θ => by
    dsimp only [h, u]
    rw [hP_eval θ, Complex.re_sum, Complex.re_sum]
    have hsplit : (∑ m ∈ cf.support, (cf m * AddCircle.fourier m θ).re) - c₀ =
        ∑ m ∈ cf.support,
          if m = 0 then (0 : ℝ) else (cf m * AddCircle.fourier m θ).re := by
      by_cases h0 : (0 : ℤ) ∈ cf.support
      · rw [← Finset.add_sum_erase cf.support (fun m => (cf m * AddCircle.fourier m θ).re) h0,
          ← Finset.add_sum_erase cf.support (fun m => if m = 0 then (0 : ℝ) else (cf m * AddCircle.fourier m θ).re) h0]
        simp only [AddCircle.fourier_zero, mul_one, ↓reduceIte, zero_add, c₀, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
      · have hcf0 : c₀ = 0 := by simp [c₀, Finsupp.notMem_support_iff.mp h0]
        rw [hcf0, sub_zero]
        refine Finset.sum_congr rfl fun m hm => by
          have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
          simp [hm0]
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have hne : m ≠ 0 := ne_of_lt hlt
      simp [hlt, hne]
    · simp
    · have hnotlt : ¬ m < 0 := not_lt.mpr hgt.le
      have hne : m ≠ 0 := ne_of_gt hgt
      simp only [hnotlt, hgt, hne, ↓reduceIte]
      rw [fourier_neg_eq_star, ← map_mul, Complex.conj_re]
  have hh_poly : IsNegTrigPoly N h := by
    classical
    refine ⟨fun j =>
        ∑ m ∈ cf.support,
          if m < 0 ∧ m.natAbs = j.1 + 1 then cf m
          else if 0 < m ∧ m.natAbs = j.1 + 1 then starRingEnd ℂ (cf m)
          else 0, fun θ => ?_⟩
    dsimp only [h]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr (ne_of_lt hlt)
      have hleN : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
      let j₀ : Fin N := ⟨m.natAbs - 1, by omega⟩
      have hm_eq : -(j₀.1 + 1 : ℤ) = m := by
        have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hlt.le
        dsimp [j₀]; omega
      simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single j₀]
      · have heq : m.natAbs = j₀.1 + 1 := by dsimp [j₀]; omega
        simp [heq, hm_eq]
      · intro j _ hj
        have hne : m.natAbs ≠ j.1 + 1 := fun heq => hj (Fin.ext (by dsimp [j₀]; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · simp
    · have hnotlt : ¬ m < 0 := not_lt.mpr hgt.le
      have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr (ne_of_gt hgt)
      have hleN : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
      let j₀ : Fin N := ⟨m.natAbs - 1, by omega⟩
      have hm_eq : -(j₀.1 + 1 : ℤ) = -m := by
        have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hgt.le
        dsimp [j₀]; omega
      simp only [hnotlt, hgt, ↓reduceIte]
      rw [Finset.sum_eq_single j₀]
      · have heq : m.natAbs = j₀.1 + 1 := by dsimp [j₀]; omega
        simp [heq, hm_eq]
      · intro j _ hj
        have hne : m.natAbs ≠ j.1 + 1 := fun heq => hj (Fin.ext (by dsimp [j₀]; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  -- Step 5: Bound `∫ ‖exp(h θ)‖^2 dν + ε * ∫ ‖exp(h θ)‖^2 dvolume < ε + δ / 2`.
  let g : AddCircle (1 : ℝ) → ℂ := fun θ => Complex.exp (h θ)
  have hh_cont : Continuous h := by
    rcases hh_poly with ⟨c, hc⟩
    have : h = fun θ => ∑ j : Fin N, c j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ := funext hc
    rw [this]; fun_prop
  have hg_cont : Continuous g := Complex.continuous_exp.comp hh_cont
  have hg_norm_sq : ∀ θ, ‖g θ‖ ^ 2 = Real.exp (2 * (u θ - c₀)) := fun θ => by
    dsimp only [g]
    rw [Complex.norm_exp, hh_re θ, ← Real.exp_natCast_mul]
    simp
  have hexp_all : ∀ θ, ‖g θ‖ ^ 2 ≤ Real.exp (4 * τ + 2 * M * η) := fun θ => by
    rw [hg_norm_sq θ]
    exact Real.exp_le_exp.mpr (by linarith [hu_le_τ θ, hc₀_lb])
  have hexp_K : ∀ θ ∈ K, ‖g θ‖ ^ 2 ≤ Real.exp (-2 * M) * Real.exp (4 * τ + 2 * M * η) := fun θ hθ => by
    rw [hg_norm_sq θ, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hu_K θ hθ, hc₀_lb])
  have hg_ν : ∫ θ, ‖g θ‖ ^ 2 ∂ν ≤
      (Real.exp (-2 * M) + η) * Real.exp (4 * τ + 2 * M * η) := by
    let Ebound : ℝ := Real.exp (4 * τ + 2 * M * η)
    have hpt : ∀ θ, ‖g θ‖ ^ 2 ≤
        Real.exp (-2 * M) * Ebound + Set.indicator Kᶜ (fun _ => Ebound) θ := fun θ => by
      by_cases hθ : θ ∈ K
      · have hnot : θ ∉ Kᶜ := fun h => h hθ
        rw [Set.indicator_of_notMem hnot, add_zero]
        exact hexp_K θ hθ
      · rw [Set.indicator_of_mem hθ]
        have h1 : 0 ≤ Real.exp (-2 * M) * Ebound := by positivity
        linarith [hexp_all θ]
    have hint_g : Integrable (fun θ => ‖g θ‖ ^ 2) ν :=
      ((continuous_norm.comp hg_cont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_dom : Integrable (fun θ => Real.exp (-2 * M) * Ebound + Set.indicator Kᶜ (fun _ => Ebound) θ) ν :=
      (integrable_const _).add ((integrable_const _).indicator hK_comp.isClosed.isOpen_compl.measurableSet)
    calc ∫ θ, ‖g θ‖ ^ 2 ∂ν
        ≤ ∫ θ, (Real.exp (-2 * M) * Ebound + Set.indicator Kᶜ (fun _ => Ebound) θ) ∂ν :=
          integral_mono hint_g hint_dom hpt
      _ = Real.exp (-2 * M) * Ebound + (ν.real Kᶜ) * Ebound := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hK_comp.isClosed.isOpen_compl.measurableSet),
            integral_const, probReal_univ, one_smul,
            integral_indicator_const _ hK_comp.isClosed.isOpen_compl.measurableSet, smul_eq_mul]
      _ ≤ (Real.exp (-2 * M) + η) * Ebound := by
          have hEpos : 0 ≤ Ebound := by positivity
          have : ν.real Kᶜ ≤ η := hν_Kc.le
          nlinarith
  have hg_vol : ∫ θ, ‖g θ‖ ^ 2 ∂volume ≤ Real.exp (4 * τ + 2 * M * η) := by
    have hint_g : Integrable (fun θ => ‖g θ‖ ^ 2) volume :=
      ((continuous_norm.comp hg_cont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ θ, ‖g θ‖ ^ 2 ∂volume
        ≤ ∫ _ : AddCircle (1 : ℝ), Real.exp (4 * τ + 2 * M * η) ∂volume :=
          integral_mono hint_g (integrable_const _) hexp_all
      _ = Real.exp (4 * τ + 2 * M * η) := by simp
  have hg_total : (∫ θ, ‖g θ‖ ^ 2 ∂ν) + ε * (∫ θ, ‖g θ‖ ^ 2 ∂volume) < ε + δ / 2 := by
    have h4τ : 4 * τ + 2 * M * η = 4 / (M + 1) + 2 * M / (M ^ 2 + 1) := by
      dsimp [τ, η]; ring
    have h1 := add_le_add hg_ν (mul_le_mul_of_nonneg_left hg_vol hε)
    rw [h4τ] at h1
    exact lt_of_le_of_lt h1 hM_bound
  -- Step 6: Uniform convergence of Taylor partial sums `P_R` of `exp(h θ)` to `g`.
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖h θ‖ ≤ B := by
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp hh_cont).continuousOn
    exact ⟨‖h θ₀‖, norm_nonneg _, fun θ => hmax (Set.mem_univ θ)⟩
  rcases hB_ex with ⟨B, hB0, hB⟩
  let P_R : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun R θ => ∑ r ∈ Finset.range (R + 1), (h θ) ^ r / (Nat.factorial r : ℂ)
  have hsum_B : Summable (fun r : ℕ => B ^ r / (Nat.factorial r : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp B).summable
  have htail_B : Tendsto (fun R : ℕ => ∑' r : ℕ, B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ))
      atTop (𝓝 0) := by
    have hts : ∀ R : ℕ, (∑' r : ℕ, B ^ (r + R) / (Nat.factorial (r + R) : ℝ)) =
        (∑' r : ℕ, B ^ r / (Nat.factorial r : ℝ)) - ∑ r ∈ Finset.range R, B ^ r / (Nat.factorial r : ℝ) :=
      fun R => eq_sub_of_add_eq' (hsum_B.sum_add_tsum_nat_add R)
    have h2 : Tendsto (fun R : ℕ => ∑' r : ℕ, B ^ (r + R) / (Nat.factorial (r + R) : ℝ)) atTop (𝓝 0) := by
      simp_rw [hts]
      simpa using (tendsto_const_nhds (x := ∑' r : ℕ, B ^ r / (Nat.factorial r : ℝ))).sub
        hsum_B.hasSum.tendsto_sum_nat
    exact h2.comp (tendsto_add_atTop_nat 1)
  have hPR_unif : ∀ R θ, ‖g θ - P_R R θ‖ ≤ ∑' r : ℕ, B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ) := by
    intro R θ
    have hhas : HasSum (fun r : ℕ => (h θ) ^ r / (Nat.factorial r : ℂ)) (g θ) := by
      dsimp only [g]; rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (h θ)
    have hsub : g θ - P_R R θ = ∑' r : ℕ, (h θ) ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℂ) := by
      have hsplit := hhas.summable.sum_add_tsum_nat_add (R + 1)
      rw [hhas.tsum_eq] at hsplit
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [hsub]
    have hsum_tail : Summable (fun r : ℕ => B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ)) :=
      hsum_B.comp_injective (add_left_injective (R + 1))
    have hnorm_le : ∀ r : ℕ, ‖(h θ) ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℂ)‖ ≤
        B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ) := fun r => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB θ) _) (Nat.cast_nonneg _)
    calc ‖∑' r : ℕ, (h θ) ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℂ)‖
        ≤ ∑' r : ℕ, ‖(h θ) ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsum_tail.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le)
      _ ≤ ∑' r : ℕ, B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ) :=
          hsum_tail.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le |>.tsum_le_tsum hnorm_le hsum_tail
  have hPR_bound : ∃ R : ℕ,
      (∫ θ, ‖P_R R θ‖ ^ 2 ∂ν) + ε * (∫ θ, ‖P_R R θ‖ ^ 2 ∂volume) < ε + δ := by
    have hMg : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ θ, ‖g θ‖ ≤ Mg := by
      obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_norm.comp hg_cont).continuousOn
      exact ⟨‖g θ₀‖, norm_nonneg _, fun θ => hmax (Set.mem_univ θ)⟩
    rcases hMg with ⟨Mg, hMg0, hMg⟩
    let ρ₀ : ℝ := min 1 (δ / (2 * (1 + ε) * (2 * Mg + 1) + 1))
    have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (div_pos hδ (by positivity))
    obtain ⟨R, hR⟩ := (htail_B.eventually (Metric.ball_mem_nhds 0 hρ₀_pos)).exists
    have hR_lt : ∑' r : ℕ, B ^ (r + (R + 1)) / (Nat.factorial (r + (R + 1)) : ℝ) < ρ₀ := by
      have h1 := Metric.mem_ball.mp hR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun r => by positivity)] at h1
      exact h1
    have hsq_diff : ∀ θ, ‖P_R R θ‖ ^ 2 ≤ ‖g θ‖ ^ 2 + (2 * Mg + 1) * ρ₀ := fun θ => by
      have hdiff : ‖P_R R θ - g θ‖ ≤ ρ₀ := by
        rw [norm_sub_rev]; exact (hPR_unif R θ).trans hR_lt.le
      have hP_le : ‖P_R R θ‖ ≤ ‖g θ‖ + ρ₀ := by
        have := norm_add_le (g θ) (P_R R θ - g θ)
        rw [add_sub_cancel] at this
        linarith
      have hρ1 : ρ₀ ≤ 1 := min_le_left _ _
      have hsq : ‖P_R R θ‖ ^ 2 ≤ (‖g θ‖ + ρ₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_le 2
      nlinarith [hMg θ, norm_nonneg (g θ)]
    have hPR_cont : Continuous (P_R R) := by
      dsimp only [P_R]; fun_prop
    have hPR_int : ∀ μ : Measure (AddCircle (1 : ℝ)), [IsProbabilityMeasure μ] →
        ∫ θ, ‖P_R R θ‖ ^ 2 ∂μ ≤ (∫ θ, ‖g θ‖ ^ 2 ∂μ) + (2 * Mg + 1) * ρ₀ := fun μ _ => by
      have h1 : Integrable (fun θ => ‖P_R R θ‖ ^ 2) μ :=
        ((continuous_norm.comp hPR_cont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun θ => ‖g θ‖ ^ 2) μ :=
        ((continuous_norm.comp hg_cont).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ θ, ‖P_R R θ‖ ^ 2 ∂μ
          ≤ ∫ θ, (‖g θ‖ ^ 2 + (2 * Mg + 1) * ρ₀) ∂μ :=
            integral_mono h1 (h2.add (integrable_const _)) hsq_diff
        _ = (∫ θ, ‖g θ‖ ^ 2 ∂μ) + (2 * Mg + 1) * ρ₀ := by
            rw [integral_add h2 (integrable_const _), integral_const, probReal_univ, one_smul]
    have herr : (1 + ε) * ((2 * Mg + 1) * ρ₀) < δ / 2 := by
      have hρ_le : ρ₀ ≤ δ / (2 * (1 + ε) * (2 * Mg + 1) + 1) := min_le_right _ _
      have hden_pos : 0 < 2 * (1 + ε) * (2 * Mg + 1) + 1 := by positivity
      calc (1 + ε) * ((2 * Mg + 1) * ρ₀)
          ≤ (1 + ε) * ((2 * Mg + 1) * (δ / (2 * (1 + ε) * (2 * Mg + 1) + 1))) := by
            gcongr
        _ < δ / 2 := by
            rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hden_pos (by norm_num)]
            nlinarith
    refine ⟨R, ?_⟩
    have hνR := hPR_int ν
    have hvolR := hPR_int volume
    nlinarith [hg_total]
  rcases hPR_bound with ⟨R, hR_lt⟩
  rcases isNegTrigPoly_exp_partialSum hh_poly R with ⟨M_deg, c_cmplx, hc_cmplx⟩
  -- Step 7: Replace `c_cmplx` by its real part `b j := (c_cmplx j).re`.
  have hν_real' : ∀ n : ℤ, (∫ θ, AddCircle.fourier n θ ∂ν).im = 0 := fun n => by
    have h1 := hreal (-n)
    rwa [torusFourierCoeff_eq_fourier, neg_neg] at h1
  have hν_sym' : ∀ n : ℤ, ∫ θ, AddCircle.fourier (-n) θ ∂ν = ∫ θ, AddCircle.fourier n θ ∂ν := fun n => by
    have h1 := hsym n
    rw [torusFourierCoeff_eq_fourier, torusFourierCoeff_eq_fourier, neg_neg] at h1
    exact h1.symm
  have hvol_real' : ∀ n : ℤ, (∫ θ, AddCircle.fourier n θ ∂volume).im = 0 := fun n => by
    rw [integral_fourier_volume]; split_ifs <;> simp
  have hvol_sym' : ∀ n : ℤ, ∫ θ, AddCircle.fourier (-n) θ ∂volume = ∫ θ, AddCircle.fourier n θ ∂volume := fun n => by
    rw [integral_fourier_volume, integral_fourier_volume]; simp
  refine ⟨M_deg, fun j => (c_cmplx j).re, ?_⟩
  have h1 := integral_negFreq_real_le ν hν_real' hν_sym' M_deg c_cmplx
  have h2 := integral_negFreq_real_le volume hvol_real' hvol_sym' M_deg c_cmplx
  have h3 : (fun θ => ‖P_R R θ‖ ^ 2) = fun θ =>
      ‖(1 : ℂ) - ∑ j : Fin M_deg, c_cmplx j * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2 :=
    funext fun θ => by dsimp only [P_R]; rw [hc_cmplx θ]
  rw [h3] at hR_lt
  linarith [mul_le_mul_of_nonneg_left h2 hε]

/-! ## Section 2: `L²` isometry along `Z`-orbits and Part (ii-b) -/

/-- `Z` is central in `Heisenberg3`. -/
theorem heisenberg3_Z_zpow_comm (m : ℤ) (g : Heisenberg3) :
    Heisenberg3.Z ^ m * g = g * Heisenberg3.Z ^ m := by
  rw [Solenoid.heisenberg3_Z_zpow]
  apply Heisenberg3.ext
  · change 0 + g.a = g.a + 0; ring
  · change 0 + g.b = g.b + 0; ring
  · change m + g.c - 0 * g.a = g.c + m - g.b * 0; ring

theorem heisenberg3_Z_zpow_inv_mul (u : Heisenberg3) (i j : ℤ) :
    (Heisenberg3.Z ^ i * u)⁻¹ * (Heisenberg3.Z ^ j * u) = Heisenberg3.Z ^ (j - i) := by
  calc (Heisenberg3.Z ^ i * u)⁻¹ * (Heisenberg3.Z ^ j * u)
      = u⁻¹ * ((Heisenberg3.Z ^ (-i) * Heisenberg3.Z ^ j) * u) := by
        rw [mul_inv_rev, ← zpow_neg]; group
    _ = u⁻¹ * (Heisenberg3.Z ^ (j - i) * u) := by
        rw [← zpow_add]; congr 3; ring
    _ = u⁻¹ * (u * Heisenberg3.Z ^ (j - i)) := by rw [heisenberg3_Z_zpow_comm]
    _ = Heisenberg3.Z ^ (j - i) := by rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem heisRieszCov_Z_zpow (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν] (k : ℤ) :
    heisRieszCov ν (Heisenberg3.Z ^ k) = (torusFourierCoeff ν k).re := by
  rw [Solenoid.heisenberg3_Z_zpow]
  unfold heisRieszCov
  have h0 : (torusFourierCoeff ν 0).re = 1 := by
    rw [torusFourierCoeff_eq_fourier, neg_zero]
    simp
  simp [h0]

/-- Square-integrability of any coordinate `y ↦ y u` under a `StationaryGaussianSystem`. -/
theorem memLp_two_coord {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (u : G) :
    MemLp (fun y : G → ℝ => y u) 2 μ := by
  have := GS.isProb
  have hG : HasGaussianLaw (fun y : G → ℝ => ({u} : Finset G).restrict y) μ :=
    GS.isGaussian.hasGaussianLaw {u}
  let L : (({u} : Finset G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨u, Finset.mem_singleton_self u⟩
  exact (hG.map L).memLp_two

private lemma memLp_finset_sum_two {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `L²(μ_φ)` isometry for real linear combinations along any `Z`-orbit. -/
theorem heis_Z_orbit_L2_isometry
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (_hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (u : Heisenberg3) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    {M : ℕ} (w : Fin M → ℝ) (s : Fin M → ℤ) :
    ∫ y, (∑ i : Fin M, w i * y (Heisenberg3.Z ^ (σ * s i) * u)) ^ 2 ∂μ_φ =
      ∫ θ : AddCircle (1 : ℝ),
        ‖∑ i : Fin M, (w i : ℂ) * AddCircle.fourier (-s i) θ‖ ^ 2 ∂ν := by
  have := GS.isProb
  have hprod_int : ∀ i j : Fin M,
      Integrable (fun y : Heisenberg3 → ℝ =>
        (w i * w j) * (y (Heisenberg3.Z ^ (σ * s i) * u) * y (Heisenberg3.Z ^ (σ * s j) * u))) μ_φ :=
    fun i j => ((memLp_two_coord GS _).integrable_mul (memLp_two_coord GS _)).const_mul _
  have hlhs_expand :
      ∫ y, (∑ i : Fin M, w i * y (Heisenberg3.Z ^ (σ * s i) * u)) ^ 2 ∂μ_φ =
        ∑ i : Fin M, ∑ j : Fin M, (w i * w j) * (torusFourierCoeff ν (s j - s i)).re := by
    have hsq : ∀ y : Heisenberg3 → ℝ,
        (∑ i : Fin M, w i * y (Heisenberg3.Z ^ (σ * s i) * u)) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M,
          (w i * w j) * (y (Heisenberg3.Z ^ (σ * s i) * u) * y (Heisenberg3.Z ^ (σ * s j) * u)) := fun y => by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hprod_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hprod_int i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, GS.cov, heisenberg3_Z_zpow_inv_mul, ← mul_sub, heisRieszCov_Z_zpow]
    rcases hσ with rfl | rfl
    · simp
    · rw [neg_one_mul, hsym]
  have hrhs_expand :
      ∫ θ : AddCircle (1 : ℝ), ‖∑ i : Fin M, (w i : ℂ) * AddCircle.fourier (-s i) θ‖ ^ 2 ∂ν =
        ∑ i : Fin M, ∑ j : Fin M, (w i * w j) * (torusFourierCoeff ν (s j - s i)).re := by
    have hcmplx :
        ((∫ θ : AddCircle (1 : ℝ), ‖∑ i : Fin M, (w i : ℂ) * AddCircle.fourier (-s i) θ‖ ^ 2 ∂ν : ℝ) : ℂ) =
        ∑ i : Fin M, ∑ j : Fin M, ((w i * w j : ℝ) : ℂ) * torusFourierCoeff ν (s j - s i) := by
      rw [← integral_complex_ofReal]
      have hpt : ∀ θ : AddCircle (1 : ℝ),
          ((‖∑ i : Fin M, (w i : ℂ) * AddCircle.fourier (-s i) θ‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin M, ∑ j : Fin M,
            ((w i * w j : ℝ) : ℂ) * AddCircle.fourier (s j - s i) θ := fun θ => by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← fourier_neg_eq_star, neg_neg]
        have hf : AddCircle.fourier (-s i) θ * AddCircle.fourier (s j) θ =
            AddCircle.fourier (s j - s i) θ := by
          rw [← AddCircle.fourier_add]; exact congrArg (fun m => AddCircle.fourier m θ) (by ring)
        push_cast
        calc (w i : ℂ) * AddCircle.fourier (-s i) θ * ((w j : ℂ) * AddCircle.fourier (s j) θ)
            = (w i : ℂ) * (w j : ℂ) * (AddCircle.fourier (-s i) θ * AddCircle.fourier (s j) θ) := by ring
          _ = _ := by rw [hf]
      simp_rw [hpt]
      have hf_int : ∀ m : ℤ, Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier m θ) ν := fun m =>
        (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, ← hsym (s j - s i), torusFourierCoeff_eq_fourier, neg_neg]
    have hre := congrArg Complex.re hcmplx
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hlhs_expand, hrhs_expand]

/-- Inductively approximate `y u₀` in `L²(μ_φ)` by finite linear combinations of `y (Z^{σ j} u₀)`
with `j ≥ n + 1`. -/
theorem exists_Z_tail_L2_approx
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ (n : ℕ) (u₀ : Heisenberg3) (δ : ℝ), 0 < δ →
      ∃ (K : ℕ) (w : Fin K → ℝ),
        ∫ y, (y u₀ - ∑ j : Fin K, w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 ∂μ_φ < δ := by
  have := GS.isProb
  -- Base case `n = 0` for arbitrary `u₀`
  have hbase : ∀ (u₀ : Heisenberg3) (δ : ℝ), 0 < δ →
      ∃ (K : ℕ) (w : Fin K → ℝ),
        ∫ y, (y u₀ - ∑ j : Fin K, w j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 ∂μ_φ < δ := by
    intro u₀ δ hδ
    obtain ⟨K, b, hb⟩ := exists_negFreq_poly_L2_lt ν hsing hsym hreal 0 le_rfl δ hδ
    simp only [zero_mul, add_zero, zero_add] at hb
    refine ⟨K, b, ?_⟩
    let w' : Fin (K + 1) → ℝ := Fin.cons 1 (fun j => -b j)
    let s' : Fin (K + 1) → ℤ := Fin.cons 0 (fun j => ((1 + j.1 : ℕ) : ℤ))
    have hiso := heis_Z_orbit_L2_isometry hsym hreal GS u₀ σ hσ w' s'
    have hlhs : (fun y : Heisenberg3 → ℝ =>
        (y u₀ - ∑ j : Fin K, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2) =
        fun y => (∑ i : Fin (K + 1), w' i * y (Heisenberg3.Z ^ (σ * s' i) * u₀)) ^ 2 := by
      funext y; congr 1
      rw [Fin.sum_univ_succ]
      simp only [w', s', Fin.cons_zero, Fin.cons_succ, mul_zero, zpow_zero, one_mul, neg_mul,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    have hrhs : (fun θ : AddCircle (1 : ℝ) =>
        ‖(1 : ℂ) - ∑ j : Fin K, (b j : ℂ) * AddCircle.fourier (-(j.1 + 1 : ℤ)) θ‖ ^ 2) =
        fun θ => ‖∑ i : Fin (K + 1), (w' i : ℂ) * AddCircle.fourier (-s' i) θ‖ ^ 2 := by
      funext θ; congr 2
      rw [Fin.sum_univ_succ]
      simp only [w', s', Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, neg_zero,
        AddCircle.fourier_zero, mul_one, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
        sub_eq_add_neg]
      congr 2; refine Finset.sum_congr rfl fun j _ => ?_; congr 2; push_cast; ring_nf
    rw [hlhs, hiso, ← hrhs]
    exact hb
  intro n
  induction n with
  | zero =>
    intro u₀ δ hδ
    simpa using hbase u₀ δ hδ
  | succ n ih =>
    intro u₀ δ hδ
    obtain ⟨K, w, hw⟩ := ih u₀ (δ / 4) (by positivity)
    cases K with
    | zero =>
      refine ⟨0, Fin.elim0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hw ⊢
      linarith
    | succ K' =>
      let w0 : ℝ := w 0
      let δ₁ : ℝ := δ / (4 * (w0 ^ 2 + 1))
      have hδ₁ : 0 < δ₁ := div_pos hδ (by positivity)
      let u₁ : Heisenberg3 := Heisenberg3.Z ^ (σ * ((n + 1 : ℕ) : ℤ)) * u₀
      obtain ⟨L, b, hb⟩ := hbase u₁ δ₁ hδ₁
      let M : ℕ := max K' L
      let w_new : Fin M → ℝ := fun j =>
        (if h₁ : j.1 < K' then w ⟨j.1 + 1, by omega⟩ else 0) +
        (if h₂ : j.1 < L then w0 * b ⟨j.1, h₂⟩ else 0)
      refine ⟨M, w_new, ?_⟩
      have hcomb : ∀ y : Heisenberg3 → ℝ,
          y u₀ - ∑ j : Fin M, w_new j * y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀) =
          (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) +
          w0 * (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) := by
        intro y
        have hsum_new : (∑ j : Fin M, w_new j * y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀)) =
            (∑ j : Fin K', w j.succ * y (Heisenberg3.Z ^ (σ * ((n + 1 + (j.1 + 1) : ℕ) : ℤ)) * u₀)) +
            w0 * (∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) := by
          simp_rw [w_new, add_mul, Finset.sum_add_distrib]
          congr 1
          · have hsub : (∑ j : Fin M,
                (if h₁ : j.1 < K' then w ⟨j.1 + 1, by omega⟩ else 0) *
                  y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀)) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < K'),
                  (if h₁ : j.1 < K' then w ⟨j.1 + 1, by omega⟩ else 0) *
                    y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
            rw [hsub]
            symm
            refine Finset.sum_bij (fun (j : Fin K') _ => (⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩ : Fin M))
              ?_ ?_ ?_ ?_
            · intro j _; simp [j.2]
            · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val M) h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro j _
              simp only [j.2, ↓reduceDIte]
              congr 3; push_cast; ring_nf
          · rw [Finset.mul_sum]
            have hsub : (∑ j : Fin M,
                (if h₂ : j.1 < L then w0 * b ⟨j.1, h₂⟩ else 0) *
                  y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀)) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < L),
                  (if h₂ : j.1 < L then w0 * b ⟨j.1, h₂⟩ else 0) *
                    y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
            rw [hsub]
            symm
            refine Finset.sum_bij (fun (j : Fin L) _ => (⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩ : Fin M))
              ?_ ?_ ?_ ?_
            · intro j _; simp [j.2]
            · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val M) h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro j _
              simp only [j.2, ↓reduceDIte]
              have hZeq : Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁ =
                  Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀ := by
                dsimp only [u₁]
                rw [← mul_assoc, ← zpow_add]
                congr 2; push_cast; ring
              rw [hZeq]; ring
        rw [hsum_new, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, w0, u₁, Fin.val_succ]
        ring
      have hsq_le : ∀ y : Heisenberg3 → ℝ,
          (y u₀ - ∑ j : Fin M, w_new j * y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 ≤
          2 * (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 +
          2 * w0 ^ 2 * (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2 := by
        intro y
        rw [hcomb y]
        set A := y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)
        set B := y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)
        nlinarith [sq_nonneg (A - w0 * B)]
      have hmem : ∀ (J : ℕ) (v : Fin J → ℝ) (g : Fin J → Heisenberg3),
          MemLp (fun y : Heisenberg3 → ℝ => y u₀ - ∑ j : Fin J, v j * y (g j)) 2 μ_φ := fun J v g =>
        (memLp_two_coord GS u₀).sub (memLp_finset_sum_two Finset.univ fun j _ =>
          (memLp_two_coord GS (g j)).const_mul (v j))
      have hint_lhs : Integrable (fun y : Heisenberg3 → ℝ =>
          (y u₀ - ∑ j : Fin M, w_new j * y (Heisenberg3.Z ^ (σ * ((n + 1 + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2) μ_φ :=
        (hmem M w_new _).integrable_sq
      have hint_A : Integrable (fun y : Heisenberg3 → ℝ =>
          (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2) μ_φ :=
        (hmem (K' + 1) w _).integrable_sq
      have hint_B : Integrable (fun y : Heisenberg3 → ℝ =>
          (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2) μ_φ :=
        ((memLp_two_coord GS u₁).sub (memLp_finset_sum_two Finset.univ fun j _ =>
          (memLp_two_coord GS _).const_mul (b j))).integrable_sq
      have hint_2A : Integrable (fun y : Heisenberg3 → ℝ =>
          2 * (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2) μ_φ :=
        hint_A.const_mul 2
      have hint_2B : Integrable (fun y : Heisenberg3 → ℝ =>
          2 * w0 ^ 2 * (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2) μ_φ :=
        hint_B.const_mul (2 * w0 ^ 2)
      have hint_sum : Integrable (fun y : Heisenberg3 → ℝ =>
          2 * (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 +
          2 * w0 ^ 2 * (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2) μ_φ :=
        hint_2A.add hint_2B
      have hmono := integral_mono hint_lhs hint_sum hsq_le
      have hadd_eq : ∫ y, (2 * (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 +
          2 * w0 ^ 2 * (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2) ∂μ_φ =
          2 * (∫ y, (y u₀ - ∑ j : Fin (K' + 1), w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 ∂μ_φ) +
          2 * w0 ^ 2 * (∫ y, (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2 ∂μ_φ) := by
        rw [integral_add hint_2A hint_2B, integral_const_mul, integral_const_mul]
      rw [hadd_eq] at hmono
      have h2B : 2 * w0 ^ 2 * ∫ y, (y u₁ - ∑ j : Fin L, b j * y (Heisenberg3.Z ^ (σ * ((1 + j.1 : ℕ) : ℤ)) * u₁)) ^ 2 ∂μ_φ ≤
          2 * w0 ^ 2 * δ₁ := mul_le_mul_of_nonneg_left hb.le (by positivity)
      have hδ₁_le : 2 * w0 ^ 2 * δ₁ ≤ δ / 2 := by
        dsimp [δ₁]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg w0]
      linarith

/-- Theorem 8(c), Part (ii-b): Every single coordinate `y u₀` is measurable modulo `μ_φ`-null sets
with respect to the coordinate half-space tail on any subgroup `H` containing `Z` with `φH(Z) ≠ 0`. -/
theorem thm_gaussian_c_part_iib
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (H : Subgroup Heisenberg3) (φH : IntHom H)
    (hZ : Heisenberg3.Z ∈ H) (hφZ : evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0)
    (u₀ : Heisenberg3) :
    SigmaAlgebraLeAE μ_φ
      (MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y u₀) inferInstance)
      (⨅ m : ℤ, ⨆ (g : H) (_ : evalInt φH g ≤ m),
        MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g.1⁻¹ * u₀)) inferInstance) := by
  have := GS.isProb
  let dZ : ℤ := evalInt φH ⟨Heisenberg3.Z, hZ⟩
  let σ : ℤ := if 0 < dZ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσdZ : 1 ≤ σ * dZ := by
    dsimp [σ]
    split_ifs with h
    · omega
    · have : dZ < 0 := lt_of_le_of_ne (not_lt.mp h) hφZ
      omega
  have hex : ∀ n : ℕ, ∃ (K : ℕ) (w : Fin K → ℝ),
      ∫ y, (y u₀ - ∑ j : Fin K, w j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)) ^ 2 ∂μ_φ <
        (1 / 4 : ℝ) ^ (n + 1) := fun n =>
    exists_Z_tail_L2_approx hsing hsym hreal GS σ hσ n u₀ _ (by positivity)
  choose K w hw using hex
  let W : ℕ → (Heisenberg3 → ℝ) → ℝ :=
    fun n y => ∑ j : Fin (K n), w n j * y (Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀)
  let Mtail : ℤ → MeasurableSpace (Heisenberg3 → ℝ) := fun m =>
    ⨆ (g : H) (_ : evalInt φH g ≤ m),
      MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g.1⁻¹ * u₀)) inferInstance
  -- Each `W n` is `Mtail m`-measurable whenever `-(n + 1 : ℤ) ≤ m`.
  have hW_meas_tail : ∀ (m : ℤ) (n : ℕ), -(n + 1 : ℤ) ≤ m → Measurable[Mtail m] (W n) := by
    intro m n hmn
    let _ : MeasurableSpace (Heisenberg3 → ℝ) := Mtail m
    refine Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul ?_
    let g_j : H := ⟨Heisenberg3.Z, hZ⟩ ^ (-(σ * ((n + 1 + j.1 : ℕ) : ℤ)))
    have hg_eval : evalInt φH g_j ≤ m := by
      have h1 : evalInt φH g_j = (-(σ * ((n + 1 + j.1 : ℕ) : ℤ))) * dZ := by
        unfold evalInt dZ g_j
        rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
        rfl
      rw [h1]
      have h2 : (n + 1 : ℤ) ≤ ((n + 1 + j.1 : ℕ) : ℤ) := by omega
      have h3 : ((n + 1 + j.1 : ℕ) : ℤ) ≤ ((n + 1 + j.1 : ℕ) : ℤ) * (σ * dZ) :=
        le_mul_of_one_le_right (by omega) hσdZ
      nlinarith
    have hg_inv : g_j.1⁻¹ * u₀ = Heisenberg3.Z ^ (σ * ((n + 1 + j.1 : ℕ) : ℤ)) * u₀ := by
      have hval : g_j.1 = Heisenberg3.Z ^ (-(σ * ((n + 1 + j.1 : ℕ) : ℤ))) := by
        change ((⟨Heisenberg3.Z, hZ⟩ : H) ^ (-(σ * ((n + 1 + j.1 : ℕ) : ℤ)))).1 = _
        rw [Subgroup.coe_zpow]
      rw [hval, ← zpow_neg, neg_neg]
    have hle : MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g_j.1⁻¹ * u₀)) inferInstance ≤ Mtail m :=
      le_iSup₂_of_le g_j hg_eval le_rfl
    rw [← hg_inv]
    exact (Measurable.of_comap_le le_rfl).mono hle le_rfl
  -- Define `Y_lim y = (limsup (W n y : EReal) atTop).toReal`.
  let Y_lim : (Heisenberg3 → ℝ) → ℝ := fun y =>
    (Filter.limsup (fun n : ℕ => (W n y : EReal)) atTop).toReal
  have hY_meas : Measurable[⨅ m : ℤ, Mtail m] Y_lim := by
    rw [measurable_iff_comap_le, le_iInf_iff]
    intro m
    rw [← measurable_iff_comap_le]
    let N₀ : ℕ := Int.toNat (-m)
    have hshift : Y_lim = fun y => (Filter.limsup (fun k : ℕ => (W (k + N₀) y : EReal)) atTop).toReal := by
      funext y; dsimp only [Y_lim]
      congr 1
      have hmap : Filter.map (fun k : ℕ => (W (k + N₀) y : EReal)) atTop =
          Filter.map (fun n : ℕ => (W n y : EReal)) atTop := by
        rw [← Function.comp_def (fun n : ℕ => (W n y : EReal)) (· + N₀), ← Filter.map_map,
          Filter.map_add_atTop_eq_nat]
      simp only [Filter.limsup, hmap]
    rw [hshift]
    let _ : MeasurableSpace (Heisenberg3 → ℝ) := Mtail m
    refine measurable_ereal_toReal.comp (Measurable.limsup fun k => ?_)
    refine measurable_coe_real_ereal.comp (hW_meas_tail m (k + N₀) ?_)
    dsimp [N₀]; omega
  -- Borel–Cantelli: `W n y → y u₀` `μ_φ`-a.e., hence `Y_lim =ᵐ[μ_φ] fun y => y u₀`.
  have hW_meas : ∀ n : ℕ, Measurable (W n) := fun n =>
    Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply _)
  have hint_sq : ∀ n : ℕ, Integrable (fun y => (y u₀ - W n y) ^ 2) μ_φ := fun n =>
    ((memLp_two_coord GS u₀).sub (memLp_finset_sum_two Finset.univ fun j _ =>
      (memLp_two_coord GS _).const_mul (w n j))).integrable_sq
  have hsum_int : Summable (fun n : ℕ => ∫ y, (y u₀ - W n y) ^ 2 ∂μ_φ) := by
    have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hw n).le) hgeom
  have htsum_lt : (∫⁻ y, (∑' n : ℕ, ENNReal.ofReal ((y u₀ - W n y) ^ 2)) ∂μ_φ) < ⊤ := by
    rw [lintegral_tsum (f := fun n y => ENNReal.ofReal ((y u₀ - W n y) ^ 2))
      (fun n => (((measurable_pi_apply u₀).sub (hW_meas n)).pow_const 2).ennreal_ofReal.aemeasurable)]
    have hlin : ∀ n, ∫⁻ y, ENNReal.ofReal ((y u₀ - W n y) ^ 2) ∂μ_φ =
        ENNReal.ofReal (∫ y, (y u₀ - W n y) ^ 2 ∂μ_φ) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hint_sq n) (ae_of_all _ fun _ => sq_nonneg _)).symm
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ y ∂μ_φ, (∑' n : ℕ, ENNReal.ofReal ((y u₀ - W n y) ^ 2)) < ⊤ :=
    ae_lt_top (by fun_prop) htsum_lt.ne
  have hae_eq : ∀ᵐ y ∂μ_φ, Y_lim y = y u₀ := by
    filter_upwards [hae_fin] with y hy
    have hsum_y : Summable (fun n : ℕ => (y u₀ - W n y) ^ 2) := by
      refine summable_of_sum_range_le (c := (∑' n : ℕ, ENNReal.ofReal ((y u₀ - W n y) ^ 2)).toReal)
        (fun _ => sq_nonneg _) fun N => ?_
      have hle := sum_le_tsum (Finset.range N) (f := fun n => ENNReal.ofReal ((y u₀ - W n y) ^ 2))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp hle
    have htend0 : Tendsto (fun n : ℕ => y u₀ - W n y) atTop (𝓝 0) := by
      have hsq0 := hsum_y.tendsto_atTop_zero
      have hsqrt : Tendsto (fun n => Real.sqrt ((y u₀ - W n y) ^ 2)) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hsqrt.congr fun n => by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    have htendW : Tendsto (fun n : ℕ => W n y) atTop (𝓝 (y u₀)) := by
      have h1 := tendsto_const_nhds (x := y u₀) |>.sub htend0
      rw [sub_zero] at h1
      exact h1.congr fun n => by ring
    have htendE : Tendsto (fun n : ℕ => (W n y : EReal)) atTop (𝓝 (y u₀ : EReal)) :=
      (continuous_coe_real_ereal.tendsto (y u₀)).comp htendW
    dsimp only [Y_lim]
    rw [htendE.limsup_eq, EReal.toReal_coe]
  -- Conclude `SigmaAlgebraLeAE`.
  intro s hs
  rcases hs with ⟨A, hA, rfl⟩
  refine ⟨Y_lim ⁻¹' A, hY_meas hA, ?_⟩
  have hsub : symmDiff ((fun y : Heisenberg3 → ℝ => y u₀) ⁻¹' A) (Y_lim ⁻¹' A) ⊆
      {y | Y_lim y ≠ y u₀} := by
    intro y hy heq
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (by simpa [heq] using h1)
    · exact h2 (by simpa [heq] using h1)
  exact measure_mono_null hsub (ae_iff.mp hae_eq)

/-! ## Section 3: Gram–Schmidt unitriangular decomposition & Data Processing Inequality -/

/-- Product of `withDensity` measures on `Fin L → ℝ` equals `volume.withDensity` of the product density. -/
private lemma pi_withDensity_eq_volume_withDensity {L : ℕ}
    (f : Fin L → ℝ → ℝ) (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, Integrable (f k) volume) :
    Measure.pi (fun k : Fin L => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f k x))) =
      (volume : Measure (Fin L → ℝ)).withDensity (fun v => ENNReal.ofReal (∏ k : Fin L, f k (v k))) := by
  have : ∀ k : Fin L, IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f k x))) :=
    fun k => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int k) (ae_of_all _ (hf_nn k))]
      exact ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs => ?_
  have hprod_meas : Measurable (fun v : Fin L → ℝ => ∏ k : Fin L, f k (v k)) :=
    Finset.measurable_prod Finset.univ fun k _ => (hf_meas k).comp (measurable_pi_apply k)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hset_ind : ∀ v : Fin L → ℝ,
      Set.indicator (Set.univ.pi s) (fun v => ENNReal.ofReal (∏ k : Fin L, f k (v k))) v =
        ENNReal.ofReal (∏ k : Fin L, Set.indicator (s k) (f k) (v k)) := fun v => by
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      congr 1; refine Finset.prod_congr rfl fun k _ => (Set.indicator_of_mem (hv k trivial) _).symm
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
      rcases hv with ⟨k₀, hk₀⟩
      have h0 : ∏ k : Fin L, Set.indicator (s k) (f k) (v k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)
      rw [h0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hset_ind]
  have hind_nn : ∀ k x, 0 ≤ Set.indicator (s k) (f k) x := fun k x =>
    Set.indicator_nonneg (fun y _ => hf_nn k y) x
  have hind_int : ∀ k, Integrable (Set.indicator (s k) (f k)) volume := fun k =>
    (hf_int k).indicator (hs k)
  have hprod_int : Integrable (fun v : Fin L → ℝ => ∏ k : Fin L, Set.indicator (s k) (f k) (v k))
      (Measure.pi (fun _ : Fin L => (volume : Measure ℝ))) :=
    Integrable.fintype_prod hind_int
  change ∫⁻ v, ENNReal.ofReal (∏ k : Fin L, Set.indicator (s k) (f k) (v k))
      ∂(Measure.pi (fun _ : Fin L => (volume : Measure ℝ))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun v => Finset.prod_nonneg fun k _ => hind_nn k (v k)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun k _ => integral_nonneg (hind_nn k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [withDensity_apply _ (hs k), ← lintegral_indicator (hs k),
    ofReal_integral_eq_lintegral_ofReal (hind_int k) (ae_of_all _ (hind_nn k))]
  congr 1; ext x; by_cases hx : x ∈ s k <;> simp [hx]

/-- Lower-triangular unitriangular linear map on `Fin L → ℝ` preserves `volume`. -/
private lemma measurePreserving_unitriangular {L : ℕ}
    (b : (k : Fin L) → Fin k.1 → ℝ) :
    let T : (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ) :=
      { toFun := fun v k => v k - ∑ j : Fin k.1, b k j * v ⟨j.1, lt_trans j.2 k.2⟩
        map_add' := fun u v => by
          ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun r v => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : ∑ j : Fin k.1, b k j * (r * v ⟨j.1, lt_trans j.2 k.2⟩) =
              r * ∑ j : Fin k.1, b k j * v ⟨j.1, lt_trans j.2 k.2⟩ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]; ring }
    MeasurePreserving T volume volume := by
  intro T
  have hM_lt : (LinearMap.toMatrix' T).IsLowerTriangular := by
    intro i j hij
    change T (Pi.single j 1) i = 0
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    have hij' : i ≠ j := ne_of_lt hij
    rw [Pi.single_eq_of_ne hij']
    have hsum0 : ∑ l : Fin i.1, b i l * (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) ⟨l.1, lt_trans l.2 i.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (⟨l.1, lt_trans l.2 i.2⟩ : Fin L) ≠ j := by
        intro heq
        have hlj : l.1 = j.1 := congrArg Fin.val heq
        have hij_nat : i.1 < j.1 := hij
        have hli : l.1 < i.1 := l.2
        omega
      rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hsum0, sub_zero]
  have hM_diag : ∀ i : Fin L, (LinearMap.toMatrix' T) i i = 1 := fun i => by
    change T (Pi.single i 1) i = 1
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_same]
    have hsum0 : ∑ l : Fin i.1, b i l * (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) ⟨l.1, lt_trans l.2 i.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (⟨l.1, lt_trans l.2 i.2⟩ : Fin L) ≠ i := by
        intro heq; have : l.1 = i.1 := congrArg Fin.val heq; exact (ne_of_lt l.2) this
      rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hsum0, sub_zero]
  have hdet : LinearMap.det T = 1 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular _ hM_lt]
    simp [hM_diag]
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero),
    hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

/-- Every lower-triangular unitriangular linear map on `Fin L → ℝ` is a `LinearEquiv`
(in fact a measurable bijection). -/
private lemma bijective_unitriangular {L : ℕ}
    (b : (k : Fin L) → Fin k.1 → ℝ) :
    let T : (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ) :=
      { toFun := fun v k => v k - ∑ j : Fin k.1, b k j * v ⟨j.1, lt_trans j.2 k.2⟩
        map_add' := fun u v => by
          ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun r v => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : ∑ j : Fin k.1, b k j * (r * v ⟨j.1, lt_trans j.2 k.2⟩) =
              r * ∑ j : Fin k.1, b k j * v ⟨j.1, lt_trans j.2 k.2⟩ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]; ring }
    Function.Bijective T := by
  intro T
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hzero : ∀ (m : ℕ) (hm : m < L), v ⟨m, hm⟩ = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hk : T v ⟨m, hm⟩ = 0 := congrFun hv ⟨m, hm⟩
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hk
        have hsum0 : ∑ j : Fin m, b ⟨m, hm⟩ j * v ⟨j.1, lt_trans j.2 hm⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [ih j.1 j.2 (lt_trans j.2 hm), mul_zero]
        linarith
    ext k
    exact hzero k.1 k.2
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Data processing inequality for finite partitions of a joint law `μ_UV = (μ_U × μ_V).withDensity ρ`:
`H(P) + H(Q) - H(P, Q) ≤ ∫ log ρ dμ_UV`. -/
private lemma mutualInfo_le_integral_log_density
    {α β ι₁ ι₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (μ_U : Measure α) [IsProbabilityMeasure μ_U]
    (μ_V : Measure β) [IsProbabilityMeasure μ_V]
    (ρ : α × β → ℝ) (hρ_meas : Measurable ρ) (hρ_pos : ∀ p, 0 < ρ p)
    (P : α → ι₁) (Q : β → ι₂) (hP : Measurable P) (hQ : Measurable Q)
    (hUV_prob : IsProbabilityMeasure ((μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p))))
    (hUV_fst : ((μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p))).map Prod.fst = μ_U)
    (hUV_snd : ((μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p))).map Prod.snd = μ_V)
    (hlog_int : Integrable (fun p => Real.log (ρ p))
      ((μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p)))) :
    let μ_UV := (μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p))
    shannonEntropy μ_UV (fun p => P p.1) + shannonEntropy μ_UV (fun p => Q p.2) -
      shannonEntropy μ_UV (fun p => (P p.1, Q p.2)) ≤
      ∫ p, Real.log (ρ p) ∂μ_UV := by
  intro μ_UV
  let ρ_nn : α × β → ℝ≥0 := fun p => Real.toNNReal (ρ p)
  have hρ_nn_meas : Measurable ρ_nn := hρ_meas.real_toNNReal
  have hρ_nn_coe : ∀ p, (ρ_nn p : ℝ) = ρ p := fun p => Real.coe_toNNReal (ρ p) (hρ_pos p).le
  have hμUV_nn : μ_UV = (μ_U.prod μ_V).withDensity (fun p => (ρ_nn p : ℝ≥0∞)) := rfl
  have hρ_int : Integrable ρ (μ_U.prod μ_V) := by
    have h1 : Integrable (fun _ : α × β => (1 : ℝ)) μ_UV := integrable_const 1
    rw [hμUV_nn, integrable_withDensity_iff_integrable_smul hρ_nn_meas] at h1
    exact h1.congr (ae_of_all _ fun p => by simp [NNReal.smul_def, hρ_nn_coe p])
  have hρlog_int : Integrable (fun p => ρ p * Real.log (ρ p)) (μ_U.prod μ_V) := by
    have h1 : Integrable (fun p => Real.log (ρ p)) μ_UV := hlog_int
    rw [hμUV_nn, integrable_withDensity_iff_integrable_smul hρ_nn_meas] at h1
    exact h1.congr (ae_of_all _ fun p => by simp [NNReal.smul_def, hρ_nn_coe p])
  -- Cell-wise inequality using `Real.log_le_sub_one_of_pos`.
  let cell : ι₁ × ι₂ → Set (α × β) := fun ab => (P ⁻¹' {ab.1}) ×ˢ (Q ⁻¹' {ab.2})
  have hcell_meas : ∀ ab : ι₁ × ι₂, MeasurableSet (cell ab) := fun ab =>
    (hP (measurableSet_singleton ab.1)).prod (hQ (measurableSet_singleton ab.2))
  have hcell_le : ∀ ab : ι₁ × ι₂,
      let pab := (μ_UV (cell ab)).toReal
      let pa := (μ_U (P ⁻¹' {ab.1})).toReal
      let pb := (μ_V (Q ⁻¹' {ab.2})).toReal
      (if pab = 0 then (0 : ℝ) else pab * Real.log (pab / (pa * pb))) ≤
        ∫ p in cell ab, Real.log (ρ p) ∂μ_UV := by
    intro ab pab pa pb
    by_cases hpab0 : pab = 0
    · simp only [hpab0, ↓reduceIte]
      have hμ0 : μ_UV (cell ab) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hpab0 |>.resolve_right (measure_ne_top μ_UV _)
      rw [setIntegral_measure_zero _ hμ0]
    · simp only [hpab0, ↓reduceIte]
      have hpab_pos : 0 < pab := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpab0)
      have hpa_ge : pab ≤ pa := by
        have hsub : cell ab ⊆ Prod.fst ⁻¹' (P ⁻¹' {ab.1}) := fun _ hp => hp.1
        have h1 : μ_UV (cell ab) ≤ μ_U (P ⁻¹' {ab.1}) := by
          rw [← hUV_fst, Measure.map_apply measurable_fst (hP (measurableSet_singleton ab.1))]
          exact measure_mono hsub
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr h1
      have hpb_ge : pab ≤ pb := by
        have hsub : cell ab ⊆ Prod.snd ⁻¹' (Q ⁻¹' {ab.2}) := fun _ hp => hp.2
        have h1 : μ_UV (cell ab) ≤ μ_V (Q ⁻¹' {ab.2}) := by
          rw [← hUV_snd, Measure.map_apply measurable_snd (hQ (measurableSet_singleton ab.2))]
          exact measure_mono hsub
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr h1
      have hpa_pos : 0 < pa := lt_of_lt_of_le hpab_pos hpa_ge
      have hpb_pos : 0 < pb := lt_of_lt_of_le hpab_pos hpb_ge
      let c : ℝ := pab / (pa * pb)
      have hc_pos : 0 < c := div_pos hpab_pos (mul_pos hpa_pos hpb_pos)
      have hpt : ∀ p, ρ p * Real.log c - ρ p * Real.log (ρ p) ≤ c - ρ p := fun p => by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hc_pos (hρ_pos p))
        rw [Real.log_div hc_pos.ne' (hρ_pos p).ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hρ_pos p).le
        have hsimp : ρ p * (c / ρ p - 1) = c - ρ p := by field_simp [(hρ_pos p).ne']
        linarith
      have hint1 : IntegrableOn (fun p => ρ p * Real.log c - ρ p * Real.log (ρ p))
          (cell ab) (μ_U.prod μ_V) :=
        ((hρ_int.mul_const (Real.log c)).sub hρlog_int).integrableOn
      have hint2 : IntegrableOn (fun p => c - ρ p) (cell ab) (μ_U.prod μ_V) :=
        ((integrable_const c).sub hρ_int).integrableOn
      have hmono := setIntegral_mono_on hint1 hint2 (hcell_meas ab) (fun p _ => hpt p)
      have h_int_ρ : ∫ p in cell ab, ρ p ∂(μ_U.prod μ_V) = pab := by
        have h1 : ∫ p in cell ab, (1 : ℝ) ∂μ_UV = pab := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [hμUV_nn, setIntegral_withDensity_eq_setIntegral_smul hρ_nn_meas _ (hcell_meas ab)] at h1
        have heq : (fun p : α × β => ρ_nn p • (1 : ℝ)) = ρ :=
          funext fun p => by simp [NNReal.smul_def, hρ_nn_coe p]
        rwa [heq] at h1
      have h_int_1 : ∫ _ in cell ab, (1 : ℝ) ∂(μ_U.prod μ_V) = pa * pb := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        change ((μ_U.prod μ_V) ((P ⁻¹' {ab.1}) ×ˢ (Q ⁻¹' {ab.2}))).toReal = pa * pb
        rw [Measure.prod_prod, ENNReal.toReal_mul]
      have h_int_log : ∫ p in cell ab, ρ p * Real.log (ρ p) ∂(μ_U.prod μ_V) =
          ∫ p in cell ab, Real.log (ρ p) ∂μ_UV := by
        rw [hμUV_nn, setIntegral_withDensity_eq_setIntegral_smul hρ_nn_meas _ (hcell_meas ab)]
        refine setIntegral_congr_fun (hcell_meas ab) fun p _ => by simp [NNReal.smul_def, hρ_nn_coe p]
      rw [integral_sub ((hρ_int.mul_const _).integrableOn) hρlog_int.integrableOn,
        integral_mul_const, h_int_ρ, h_int_log,
        integral_sub (integrable_const c).integrableOn hρ_int.integrableOn,
        setIntegral_const, smul_eq_mul, h_int_ρ] at hmono
      have hmeas_ab : (μ_U.prod μ_V).real (cell ab) = pa * pb := by
        simpa [Measure.real, setIntegral_const, smul_eq_mul, mul_one] using h_int_1
      rw [hmeas_ab] at hmono
      have hc_cancel : (pa * pb) * c = pab := by dsimp [c]; field_simp [hpa_pos.ne', hpb_pos.ne']
      linarith
  -- Sum over all `(a, b) : ι₁ × ι₂`.
  have hsum_rhs : ∑ ab : ι₁ × ι₂, ∫ p in cell ab, Real.log (ρ p) ∂μ_UV =
      ∫ p, Real.log (ρ p) ∂μ_UV := by
    have hunion : (⋃ ab ∈ (Finset.univ : Finset (ι₁ × ι₂)), cell ab) = Set.univ := by
      ext ⟨x, y⟩; simp [cell]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ι₁ × ι₂)) : Set (ι₁ × ι₂)) cell := by
      intro ab₁ _ ab₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro p hp1 hp2
      exact hne (Prod.ext (hp1.1.symm.trans hp2.1) (hp1.2.symm.trans hp2.2))
    rw [← integral_biUnion_finset (Finset.univ : Finset (ι₁ × ι₂)) (fun ab _ => hcell_meas ab) hdisj
      (fun ab _ => hlog_int.integrableOn), hunion, setIntegral_univ]
  have hsum_lhs :
      ∑ ab : ι₁ × ι₂,
        (if (μ_UV (cell ab)).toReal = 0 then (0 : ℝ)
         else (μ_UV (cell ab)).toReal *
           Real.log ((μ_UV (cell ab)).toReal / ((μ_U (P ⁻¹' {ab.1})).toReal * (μ_V (Q ⁻¹' {ab.2})).toReal))) =
      shannonEntropy μ_UV (fun p => P p.1) + shannonEntropy μ_UV (fun p => Q p.2) -
        shannonEntropy μ_UV (fun p => (P p.1, Q p.2)) := by
    have hcell_eq : ∀ ab : ι₁ × ι₂, (fun p : α × β => (P p.1, Q p.2)) ⁻¹' {ab} = cell ab := fun ab => by
      ext ⟨x, y⟩; simp [cell, Prod.ext_iff]
    have hmarg_a : ∀ a : ι₁,
        ∑ b : ι₂, (μ_UV (cell (a, b))).toReal = (μ_U (P ⁻¹' {a})).toReal := fun a => by
      have hunion : Prod.fst ⁻¹' (P ⁻¹' {a}) = ⋃ b ∈ (Finset.univ : Finset ι₂), cell (a, b) := by
        ext ⟨x, y⟩; simp [cell]
      have hm : μ_U (P ⁻¹' {a}) = ∑ b : ι₂, μ_UV (cell (a, b)) := by
        rw [← hUV_fst, Measure.map_apply measurable_fst (hP (measurableSet_singleton a)), hunion,
          measure_biUnion_finset]
        · intro b₁ _ b₂ _ hb
          change Disjoint (cell (a, b₁)) (cell (a, b₂))
          rw [Set.disjoint_left]; intro p hp1 hp2; exact hb (hp1.2.symm.trans hp2.2)
        · intro b _; exact hcell_meas (a, b)
      rw [hm, ENNReal.toReal_sum (fun b _ => measure_ne_top μ_UV _)]
    have hmarg_b : ∀ b : ι₂,
        ∑ a : ι₁, (μ_UV (cell (a, b))).toReal = (μ_V (Q ⁻¹' {b})).toReal := fun b => by
      have hunion : Prod.snd ⁻¹' (Q ⁻¹' {b}) = ⋃ a ∈ (Finset.univ : Finset ι₁), cell (a, b) := by
        ext ⟨x, y⟩; simp [cell]
      have hm : μ_V (Q ⁻¹' {b}) = ∑ a : ι₁, μ_UV (cell (a, b)) := by
        rw [← hUV_snd, Measure.map_apply measurable_snd (hQ (measurableSet_singleton b)), hunion,
          measure_biUnion_finset]
        · intro a₁ _ a₂ _ ha
          change Disjoint (cell (a₁, b)) (cell (a₂, b))
          rw [Set.disjoint_left]; intro p hp1 hp2; exact ha (hp1.1.symm.trans hp2.1)
        · intro a _; exact hcell_meas (a, b)
      rw [hm, ENNReal.toReal_sum (fun a _ => measure_ne_top μ_UV _)]
    have hterm_split : ∀ ab : ι₁ × ι₂,
        (if (μ_UV (cell ab)).toReal = 0 then (0 : ℝ)
         else (μ_UV (cell ab)).toReal *
           Real.log ((μ_UV (cell ab)).toReal / ((μ_U (P ⁻¹' {ab.1})).toReal * (μ_V (Q ⁻¹' {ab.2})).toReal))) =
        -Real.negMulLog (μ_UV (cell ab)).toReal -
          (μ_UV (cell ab)).toReal * Real.log (μ_U (P ⁻¹' {ab.1})).toReal -
          (μ_UV (cell ab)).toReal * Real.log (μ_V (Q ⁻¹' {ab.2})).toReal := by
      intro ab
      by_cases h0 : (μ_UV (cell ab)).toReal = 0
      · simp [h0, Real.negMulLog]
      · simp only [h0, ↓reduceIte]
        have hpab_pos : 0 < (μ_UV (cell ab)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hpa_pos : 0 < (μ_U (P ⁻¹' {ab.1})).toReal := by
          rw [← hmarg_a ab.1]
          exact lt_of_lt_of_le hpab_pos
            (Finset.single_le_sum (f := fun b => (μ_UV (cell (ab.1, b))).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ab.2))
        have hpb_pos : 0 < (μ_V (Q ⁻¹' {ab.2})).toReal := by
          rw [← hmarg_b ab.2]
          exact lt_of_lt_of_le hpab_pos
            (Finset.single_le_sum (f := fun a => (μ_UV (cell (a, ab.2))).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ab.1))
        rw [Real.log_div hpab_pos.ne' (mul_pos hpa_pos hpb_pos).ne',
          Real.log_mul hpa_pos.ne' hpb_pos.ne']
        simp only [Real.negMulLog]; ring
    simp_rw [hterm_split, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hA : (∑ ab : ι₁ × ι₂, (μ_UV (cell ab)).toReal * Real.log (μ_U (P ⁻¹' {ab.1})).toReal) =
        -shannonEntropy μ_UV (fun p => P p.1) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, hmarg_a]
      unfold shannonEntropy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpre : (fun p : α × β => P p.1) ⁻¹' {a} = Prod.fst ⁻¹' (P ⁻¹' {a}) := rfl
      rw [hpre, ← Measure.map_apply measurable_fst (hP (measurableSet_singleton a)), hUV_fst]
      simp [Real.negMulLog]
    have hB : (∑ ab : ι₁ × ι₂, (μ_UV (cell ab)).toReal * Real.log (μ_V (Q ⁻¹' {ab.2})).toReal) =
        -shannonEntropy μ_UV (fun p => Q p.2) := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_mul, hmarg_b]
      unfold shannonEntropy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpre : (fun p : α × β => Q p.2) ⁻¹' {b} = Prod.snd ⁻¹' (Q ⁻¹' {b}) := rfl
      rw [hpre, ← Measure.map_apply measurable_snd (hQ (measurableSet_singleton b)), hUV_snd]
      simp [Real.negMulLog]
    have hAB : (∑ ab : ι₁ × ι₂, Real.negMulLog (μ_UV (cell ab)).toReal) =
        shannonEntropy μ_UV (fun p => (P p.1, Q p.2)) := by
      unfold shannonEntropy; refine Finset.sum_congr rfl fun ab _ => by rw [hcell_eq ab]
    rw [hA, hB, hAB]; ring
  calc shannonEntropy μ_UV (fun p => P p.1) + shannonEntropy μ_UV (fun p => Q p.2) -
        shannonEntropy μ_UV (fun p => (P p.1, Q p.2))
      = ∑ ab : ι₁ × ι₂,
          (if (μ_UV (cell ab)).toReal = 0 then (0 : ℝ)
           else (μ_UV (cell ab)).toReal *
             Real.log ((μ_UV (cell ab)).toReal / ((μ_U (P ⁻¹' {ab.1})).toReal * (μ_V (Q ⁻¹' {ab.2})).toReal))) :=
        hsum_lhs.symm
    _ ≤ ∑ ab : ι₁ × ι₂, ∫ p in cell ab, Real.log (ρ p) ∂μ_UV :=
        Finset.sum_le_sum fun ab _ => hcell_le ab
    _ = ∫ p, Real.log (ρ p) ∂μ_UV := hsum_rhs

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

set_option maxHeartbeats 800000 in
/-- Key finite-block Gaussian mutual information bound:
for any `L ≥ 1`, `ε > 0`, `u ∈ Heisenberg3`, and measurable `q : ℝ → Fin n`,
there exist innovation variances `d : Fin L → ℝ` satisfying `ε ≤ d k ≤ 1 + ε` and
`d k ≤ ∫ ‖1 - ∑_{l < k} a_l e(-(l+1)θ)‖^2 d(ν + ε volume)` for every `a : Fin k → ℝ`,
such that on `μP = μ_φ × (N(0,1))^L`, `H(P_L) ≤ (1/2) ∑_{k < L} log (d k / ε) + L * H(q(Y_u) | q(Y_u + √ε W))`. -/
theorem gaussian_Z_block_entropy_bound
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (u : Heisenberg3) {n : ℕ} (q : ℝ → Fin n) (hq : Measurable q)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ d : Fin L → ℝ,
      (∀ k : Fin L, ε ≤ d k) ∧
      (∀ k : Fin L, d k ≤ 1 + ε) ∧
      (∀ (k : Fin L) (a : Fin k.1 → ℝ),
        d k ≤
          (∫ θ : AddCircle (1 : ℝ),
            ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν) +
          ε * (∫ θ : AddCircle (1 : ℝ),
            ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume)) ∧
      shannonEntropy μ_φ
          (joinOver GS.toMPSystem ((Finset.range L).image (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)))
            (fun y => q (y u))) ≤
        (1 / 2 : ℝ) * (∑ k : Fin L, Real.log (d k / ε)) +
          (L : ℝ) * discCondEntropy (μ_φ.prod (gaussianReal 0 1))
            (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
  have := GS.isProb
  let μ_W : Measure (Fin L → ℝ) := Measure.pi (fun _ : Fin L => gaussianReal 0 1)
  let μP : Measure ((Heisenberg3 → ℝ) × (Fin L → ℝ)) := μ_φ.prod μ_W
  have : IsProbabilityMeasure μ_W := inferInstance
  have : IsProbabilityMeasure μP := inferInstance
  let U : (Heisenberg3 → ℝ) × (Fin L → ℝ) → (Fin L → ℝ) :=
    fun ω c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)
  let V : (Heisenberg3 → ℝ) × (Fin L → ℝ) → (Fin L → ℝ) :=
    fun ω c => U ω c + Real.sqrt ε * ω.2 c
  have hU_meas : Measurable U :=
    measurable_pi_iff.mpr fun c => (measurable_pi_apply _).comp measurable_fst
  have hV_meas : Measurable V :=
    measurable_pi_iff.mpr fun c =>
      ((measurable_pi_apply c).comp hU_meas).add
        (measurable_const.mul ((measurable_pi_apply c).comp measurable_snd))
  -- Moments of `W` and `U`
  have hW_mem2 : ∀ c : Fin L, MemLp (fun w : Fin L → ℝ => w c) 2 μ_W := fun c => by
    have hmp : MeasurePreserving (fun w : Fin L → ℝ => w c) μ_W (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) c
    have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    exact hid.comp_measurePreserving hmp
  have hW_mean : ∀ c : Fin L, ∫ w, w c ∂μ_W = 0 := fun c => by
    have hmp := measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) c
    change ∫ w, id (w c) ∂μ_W = 0
    rw [← integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
    simp [integral_id_gaussianReal]
  have hW_cov : ∀ i j : Fin L, ∫ w, w i * w j ∂μ_W = if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      have hmp := measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) i
      have hsq : ∫ w, w i * w i ∂μ_W = ∫ x : ℝ, x * x ∂(gaussianReal 0 1) :=
        mp_integral_comp hmp (continuous_id.mul continuous_id).aestronglyMeasurable
      rw [hsq]
      have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      rw [variance_eq_sub IsGaussian.memLp_two_id] at hvar
      simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
      simpa [sq] using hvar
    · have hfn : (fun w : Fin L → ℝ => w i * w j) =
          fun w => ∏ k : Fin L, (if k = i then w k else if k = j then w k else 1) := by
        funext w
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_er]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then w k else if k = j then w k else 1) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hk1 : k ≠ j := Finset.ne_of_mem_erase hk
            have hk2 : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [hk1, hk2]
        rw [hrest, mul_one]; simp [Ne.symm hij]
      rw [hfn, integral_fintype_prod_eq_prod (f := fun k x => if k = i then x else if k = j then x else 1)]
      have hi0 : ∫ x : ℝ, (if i = i then x else if i = j then x else 1) ∂(gaussianReal 0 1) = 0 := by
        simp [integral_id_gaussianReal]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0]
      simp [hij]
  have hU_mem2 : ∀ c : Fin L, MemLp (fun ω => U ω c) 2 μP := fun c =>
    (memLp_two_coord GS _).comp_measurePreserving measurePreserving_fst
  have hW_mem2' : ∀ c : Fin L, MemLp (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => ω.2 c) 2 μP := fun c =>
    (hW_mem2 c).comp_measurePreserving measurePreserving_snd
  have hV_mem2 : ∀ c : Fin L, MemLp (fun ω => V ω c) 2 μP := fun c =>
    (hU_mem2 c).add ((hW_mem2' c).const_mul (Real.sqrt ε))
  have hV_cov : ∀ i j : Fin L,
      ∫ ω, V ω i * V ω j ∂μP =
        (torusFourierCoeff ν ((i.1 : ℤ) - (j.1 : ℤ))).re + if i = j then ε else 0 := fun i j => by
    have hexp : ∀ ω, V ω i * V ω j =
        U ω i * U ω j + Real.sqrt ε * (U ω i * ω.2 j) +
        Real.sqrt ε * (U ω j * ω.2 i) + ε * (ω.2 i * ω.2 j) := fun ω => by
      dsimp only [V]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      linear_combination (ω.2 i * ω.2 j) * hsq
    simp_rw [hexp]
    have h1 : Integrable (fun ω => U ω i * U ω j) μP := (hU_mem2 i).integrable_mul (hU_mem2 j)
    have h2 : Integrable (fun ω => Real.sqrt ε * (U ω i * ω.2 j)) μP :=
      ((hU_mem2 i).integrable_mul (hW_mem2' j)).const_mul _
    have h3 : Integrable (fun ω => Real.sqrt ε * (U ω j * ω.2 i)) μP :=
      ((hU_mem2 j).integrable_mul (hW_mem2' i)).const_mul _
    have h4 : Integrable (fun ω => ε * (ω.2 i * ω.2 j)) μP :=
      ((hW_mem2' i).integrable_mul (hW_mem2' j)).const_mul _
    have h12 : Integrable (fun ω => U ω i * U ω j + Real.sqrt ε * (U ω i * ω.2 j)) μP := h1.add h2
    have h123 : Integrable (fun ω => U ω i * U ω j + Real.sqrt ε * (U ω i * ω.2 j) +
        Real.sqrt ε * (U ω j * ω.2 i)) μP := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hUU : ∫ ω, U ω i * U ω j ∂μP = (torusFourierCoeff ν ((i.1 : ℤ) - (j.1 : ℤ))).re := by
      have hmp := measurePreserving_fst (μ := μ_φ) (ν := μ_W)
      have h := mp_integral_comp hmp
        (g := fun y : Heisenberg3 → ℝ =>
          y (Heisenberg3.Z ^ (-(i.1 : ℤ)) * u) * y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u))
        ((memLp_two_coord GS (Heisenberg3.Z ^ (-(i.1 : ℤ)) * u)).integrable_mul
          (memLp_two_coord GS (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u))).aestronglyMeasurable
      change ∫ ω, U ω i * U ω j ∂μP = _
      rw [h, GS.cov, heisenberg3_Z_zpow_inv_mul, heisRieszCov_Z_zpow]
      congr 2; ring
    have hUW1 : ∫ ω, U ω i * ω.2 j ∂μP = 0 := by
      dsimp only [μP, U]
      rw [integral_prod_mul (f := fun y : Heisenberg3 → ℝ => y (Heisenberg3.Z ^ (-(i.1 : ℤ)) * u))
        (g := fun w : Fin L → ℝ => w j), hW_mean j, mul_zero]
    have hUW2 : ∫ ω, U ω j * ω.2 i ∂μP = 0 := by
      dsimp only [μP, U]
      rw [integral_prod_mul (f := fun y : Heisenberg3 → ℝ => y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u))
        (g := fun w : Fin L → ℝ => w i), hW_mean i, mul_zero]
    have hWW : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ), ω.2 i * ω.2 j ∂μP = if i = j then 1 else 0 := by
      have hmp := measurePreserving_snd (μ := μ_φ) (ν := μ_W)
      have h := mp_integral_comp hmp (g := fun w : Fin L → ℝ => w i * w j)
        ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
      rw [h, hW_cov i j]
    rw [hUU, hUW1, hUW2, hWW]
    split_ifs <;> ring
  -- Step 1: Gram–Schmidt projection coefficients `b k : Fin k.1 → ℝ` via positive-definite matrix `M_k`.
  have hex_b : ∀ k : Fin L, ∃ bk : Fin k.1 → ℝ, ∀ j : Fin k.1,
      ∫ ω, (V ω k - ∑ i : Fin k.1, bk i * V ω ⟨i.1, lt_trans i.2 k.2⟩) *
        V ω ⟨j.1, lt_trans j.2 k.2⟩ ∂μP = 0 := by
    intro k
    let M : Matrix (Fin k.1) (Fin k.1) ℝ := fun j i =>
      ∫ ω, V ω ⟨j.1, lt_trans j.2 k.2⟩ * V ω ⟨i.1, lt_trans i.2 k.2⟩ ∂μP
    let r : Fin k.1 → ℝ := fun j => ∫ ω, V ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩ ∂μP
    have hinj : Function.Injective (Matrix.mulVecLin M) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hdot : dotProduct x (M.mulVec x) = 0 := by
        change dotProduct x (Matrix.mulVecLin M x) = 0
        rw [hx, dotProduct_zero]
      have hquad : dotProduct x (M.mulVec x) =
          ∫ ω, (∑ i : Fin k.1, x i * V ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 ∂μP := by
        have hsq : ∀ ω, (∑ i : Fin k.1, x i * V ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 =
            ∑ i : Fin k.1, ∑ j : Fin k.1,
              (x i * x j) * (V ω ⟨i.1, lt_trans i.2 k.2⟩ * V ω ⟨j.1, lt_trans j.2 k.2⟩) := fun ω => by
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        have hterm_int : ∀ i j : Fin k.1, Integrable (fun ω =>
            (x i * x j) * (V ω ⟨i.1, lt_trans i.2 k.2⟩ * V ω ⟨j.1, lt_trans j.2 k.2⟩)) μP := fun i j =>
          ((hV_mem2 _).integrable_mul (hV_mem2 _)).const_mul _
        rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hterm_int i j]
        simp only [dotProduct, Matrix.mulVec, M, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => hterm_int i j]
        refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
      have hlb : ε * ∑ i : Fin k.1, (x i) ^ 2 ≤ dotProduct x (M.mulVec x) := by
        rw [hquad]
        have hU_sq : 0 ≤ ∫ ω, (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 ∂μP :=
          integral_nonneg fun _ => sq_nonneg _
        have hdecomp : ∫ ω, (∑ i : Fin k.1, x i * V ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 ∂μP =
            (∫ ω, (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 ∂μP) +
            ε * ∑ i : Fin k.1, (x i) ^ 2 := by
          have h1 : ∀ ω, (∑ i : Fin k.1, x i * V ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 =
              (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 +
              2 * Real.sqrt ε * ((∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) *
                (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩)) +
              ε * (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 := fun ω => by
            have hlin : ∑ i : Fin k.1, x i * V ω ⟨i.1, lt_trans i.2 k.2⟩ =
                (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) +
                Real.sqrt ε * (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) := by
              simp only [V, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hlin]
            have hsq := Real.mul_self_sqrt hε.le
            set A := ∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩
            set B := ∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩
            linear_combination B ^ 2 * hsq
          simp_rw [h1]
          have hA2 : MemLp (fun ω => ∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) 2 μP :=
            memLp_finset_sum_two Finset.univ fun i _ => (hU_mem2 _).const_mul _
          have hB2 : MemLp (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
              ∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) 2 μP :=
            memLp_finset_sum_two Finset.univ fun i _ => (hW_mem2' _).const_mul _
          have hI_A : Integrable (fun ω => (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2) μP :=
            hA2.integrable_sq
          have hI_AB : Integrable (fun ω => 2 * Real.sqrt ε *
              ((∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) *
               (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩))) μP :=
            (hA2.integrable_mul hB2).const_mul _
          have hI_B : Integrable (fun ω => ε * (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) ^ 2) μP :=
            hB2.integrable_sq.const_mul _
          have hI_AAB : Integrable (fun ω => (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 +
              2 * Real.sqrt ε * ((∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) *
               (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩))) μP := hI_A.add hI_AB
          rw [integral_add hI_AAB hI_B, integral_add hI_A hI_AB, integral_const_mul, integral_const_mul]
          have hcross : ∫ ω, (∑ i : Fin k.1, x i * U ω ⟨i.1, lt_trans i.2 k.2⟩) *
              (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) ∂μP = 0 := by
            dsimp only [μP, U]
            rw [integral_prod_mul (f := fun y : Heisenberg3 → ℝ => ∑ i : Fin k.1, x i * y (Heisenberg3.Z ^ (-(i.1 : ℤ)) * u))
              (g := fun w : Fin L → ℝ => ∑ i : Fin k.1, x i * w ⟨i.1, lt_trans i.2 k.2⟩)]
            have hW0 : ∫ w, ∑ i : Fin k.1, x i * w ⟨i.1, lt_trans i.2 k.2⟩ ∂μ_W = 0 := by
              rw [integral_finsetSum Finset.univ fun i _ => ((hW_mem2 _).integrable one_le_two).const_mul _]
              refine Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hW_mean, mul_zero]
            rw [hW0, mul_zero]
          have hWsq : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
              (∑ i : Fin k.1, x i * ω.2 ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 ∂μP =
              ∑ i : Fin k.1, (x i) ^ 2 := by
            have hmp := measurePreserving_snd (μ := μ_φ) (ν := μ_W)
            rw [mp_integral_comp hmp (g := fun w : Fin L → ℝ =>
              (∑ i : Fin k.1, x i * w ⟨i.1, lt_trans i.2 k.2⟩) ^ 2)
              (by fun_prop : Continuous (fun w : Fin L → ℝ =>
                (∑ i : Fin k.1, x i * w ⟨i.1, lt_trans i.2 k.2⟩) ^ 2)).aestronglyMeasurable]
            have hsqW : ∀ w : Fin L → ℝ, (∑ i : Fin k.1, x i * w ⟨i.1, lt_trans i.2 k.2⟩) ^ 2 =
                ∑ i : Fin k.1, ∑ j : Fin k.1,
                  (x i * x j) * (w ⟨i.1, lt_trans i.2 k.2⟩ * w ⟨j.1, lt_trans j.2 k.2⟩) := fun w => by
              simp only [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hsqW]
            have hWterm : ∀ i j : Fin k.1, Integrable (fun w : Fin L → ℝ =>
                (x i * x j) * (w ⟨i.1, lt_trans i.2 k.2⟩ * w ⟨j.1, lt_trans j.2 k.2⟩)) μ_W := fun i j =>
              ((hW_mem2 _).integrable_mul (hW_mem2 _)).const_mul _
            rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hWterm i j]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum Finset.univ fun j _ => hWterm i j]
            rw [Finset.sum_eq_single i]
            · rw [integral_const_mul, hW_cov]; simp [sq]
            · intro j _ hji
              rw [integral_const_mul, hW_cov]
              have hne : (⟨i.1, lt_trans i.2 k.2⟩ : Fin L) ≠ ⟨j.1, lt_trans j.2 k.2⟩ := by
                intro h
                have hv : i.1 = j.1 := congrArg (@Fin.val L) h
                exact hji (Fin.ext hv.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hcross, hWsq]; ring
        linarith
      have hsum0 : ∑ i : Fin k.1, (x i) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i : Fin k.1, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [hdot, hlb, hε]
      ext i
      have hi0 : (x i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi0
    obtain ⟨bk, hbk⟩ := LinearMap.injective_iff_surjective.mp hinj r
    refine ⟨bk, fun j => ?_⟩
    have hsub : ∀ ω, (V ω k - ∑ i : Fin k.1, bk i * V ω ⟨i.1, lt_trans i.2 k.2⟩) *
        V ω ⟨j.1, lt_trans j.2 k.2⟩ =
        V ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩ -
        ∑ i : Fin k.1, bk i * (V ω ⟨j.1, lt_trans j.2 k.2⟩ * V ω ⟨i.1, lt_trans i.2 k.2⟩) := fun ω => by
      rw [sub_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsub]
    have hI_l : Integrable (fun ω => V ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩) μP :=
      (hV_mem2 k).integrable_mul (hV_mem2 _)
    have hI_r : ∀ i : Fin k.1, Integrable (fun ω =>
        bk i * (V ω ⟨j.1, lt_trans j.2 k.2⟩ * V ω ⟨i.1, lt_trans i.2 k.2⟩)) μP := fun i =>
      ((hV_mem2 _).integrable_mul (hV_mem2 _)).const_mul _
    rw [integral_sub hI_l (integrable_finsetSum Finset.univ fun i _ => hI_r i),
      integral_finsetSum Finset.univ fun i _ => hI_r i]
    simp_rw [integral_const_mul]
    have hrow : (∑ i : Fin k.1, bk i * ∫ ω, V ω ⟨j.1, lt_trans j.2 k.2⟩ * V ω ⟨i.1, lt_trans i.2 k.2⟩ ∂μP) =
        (M.mulVec bk) j := by
      simp only [Matrix.mulVec, dotProduct, M]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hbk_j : (M.mulVec bk) j = r j := congrFun hbk j
    rw [hrow, hbk_j]; exact sub_self _
  choose b hb_orth using hex_b
  -- Define unitriangular map `T`, innovations `R = T ∘ V`, and variances `d k = E[R_k^2]`.
  let T : (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ) :=
    { toFun := fun v k => v k - ∑ j : Fin k.1, b k j * v ⟨j.1, lt_trans j.2 k.2⟩
      map_add' := fun x y => by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r x => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : ∑ j : Fin k.1, b k j * (r * x ⟨j.1, lt_trans j.2 k.2⟩) =
            r * ∑ j : Fin k.1, b k j * x ⟨j.1, lt_trans j.2 k.2⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring }
  let R : (Heisenberg3 → ℝ) × (Fin L → ℝ) → (Fin L → ℝ) := fun ω => T (V ω)
  let d : Fin L → ℝ := fun k => ∫ ω, (R ω k) ^ 2 ∂μP
  have hR_mem2 : ∀ k : Fin L, MemLp (fun ω => R ω k) 2 μP := fun k =>
    (hV_mem2 k).sub (memLp_finset_sum_two Finset.univ fun j _ => (hV_mem2 _).const_mul _)
  -- Innovation orthogonality `E[R_i R_j] = 0` for `i ≠ j`.
  have hR_orth : ∀ i j : Fin L, i ≠ j → ∫ ω, R ω i * R ω j ∂μP = 0 := by
    have hlt_case : ∀ i j : Fin L, j.1 < i.1 → ∫ ω, R ω i * R ω j ∂μP = 0 := by
      intro i j hji
      have hsub : ∀ ω, R ω i * R ω j =
          R ω i * V ω j - ∑ l : Fin j.1, b j l * (R ω i * V ω ⟨l.1, lt_trans l.2 j.2⟩) := fun ω => by
        dsimp only [R, T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hsub]
      have hI_l : Integrable (fun ω => R ω i * V ω j) μP := (hR_mem2 i).integrable_mul (hV_mem2 j)
      have hI_r : ∀ l : Fin j.1, Integrable (fun ω => b j l * (R ω i * V ω ⟨l.1, lt_trans l.2 j.2⟩)) μP := fun l =>
        ((hR_mem2 i).integrable_mul (hV_mem2 _)).const_mul _
      rw [integral_sub hI_l (integrable_finsetSum Finset.univ fun l _ => hI_r l),
        integral_finsetSum Finset.univ fun l _ => hI_r l]
      simp_rw [integral_const_mul]
      have h1 : ∫ ω, R ω i * V ω j ∂μP = 0 := hb_orth i ⟨j.1, hji⟩
      have h2 : ∑ l : Fin j.1, b j l * ∫ ω, R ω i * V ω ⟨l.1, lt_trans l.2 j.2⟩ ∂μP = 0 :=
        Finset.sum_eq_zero fun l _ => by
          dsimp only [R, T, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hb_orth i ⟨l.1, lt_trans l.2 hji⟩, mul_zero]
      rw [h1, h2, sub_zero]
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · rw [show (fun ω => R ω i * R ω j) = fun ω => R ω j * R ω i from funext fun ω => mul_comm _ _]
      exact hlt_case j i hlt
    · exact hlt_case i j hgt
  -- `L²` isometry for `V_k - ∑ c_j V_j` against `ν + ε volume`.
  have hV_iso : ∀ (k : Fin L) (c : Fin k.1 → ℝ),
      ∫ ω, (V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP =
      (∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ l : Fin k.1, (c ⟨k.1 - 1 - l.1, by omega⟩ : ℂ) *
          AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν) +
      ε * (∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ l : Fin k.1, (c ⟨k.1 - 1 - l.1, by omega⟩ : ℂ) *
          AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume) := by
    intro k c
    let a : Fin k.1 → ℝ := fun l => c ⟨k.1 - 1 - l.1, by omega⟩
    let w' : Fin (k.1 + 1) → ℝ := Fin.cons 1 (fun l => -a l)
    let s' : Fin (k.1 + 1) → ℤ := Fin.cons 0 (fun l => ((l.1 + 1 : ℕ) : ℤ))
    have hsplit : ∀ ω, (V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 =
        (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 +
        2 * Real.sqrt ε * ((U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) *
          (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩)) +
        ε * (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 := fun ω => by
      have hlin : V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩ =
          (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) +
          Real.sqrt ε * (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) := by
        simp only [V, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
        have : ∑ j : Fin k.1, c j * (Real.sqrt ε * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) =
            ∑ j : Fin k.1, Real.sqrt ε * (c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      rw [hlin]
      have hsq := Real.mul_self_sqrt hε.le
      set A := U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩
      set B := ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩
      linear_combination B ^ 2 * hsq
    simp_rw [hsplit]
    have hA2 : MemLp (fun ω => U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) 2 μP :=
      (hU_mem2 k).sub (memLp_finset_sum_two Finset.univ fun j _ => (hU_mem2 _).const_mul _)
    have hB2 : MemLp (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
        ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) 2 μP :=
      (hW_mem2' k).sub (memLp_finset_sum_two Finset.univ fun j _ => (hW_mem2' _).const_mul _)
    have hI_A : Integrable (fun ω => (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2) μP :=
      hA2.integrable_sq
    have hI_AB : Integrable (fun ω => 2 * Real.sqrt ε *
        ((U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) *
         (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩))) μP :=
      (hA2.integrable_mul hB2).const_mul _
    have hI_B : Integrable (fun ω => ε * (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) ^ 2) μP :=
      hB2.integrable_sq.const_mul _
    have hI_AAB : Integrable (fun ω => (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 +
        2 * Real.sqrt ε * ((U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) *
         (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩))) μP := hI_A.add hI_AB
    rw [integral_add hI_AAB hI_B, integral_add hI_A hI_AB, integral_const_mul, integral_const_mul]
    have hcross : ∫ ω, (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) *
        (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) ∂μP = 0 := by
      dsimp only [μP, U]
      rw [integral_prod_mul (f := fun y : Heisenberg3 → ℝ => y (Heisenberg3.Z ^ (-(k.1 : ℤ)) * u) -
          ∑ j : Fin k.1, c j * y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u))
        (g := fun w : Fin L → ℝ => w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩)]
      have hW0 : ∫ w, (w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩) ∂μ_W = 0 := by
        rw [integral_sub ((hW_mem2 k).integrable one_le_two)
            (integrable_finsetSum Finset.univ fun j _ => ((hW_mem2 _).integrable one_le_two).const_mul _),
          hW_mean k, integral_finsetSum Finset.univ fun j _ => ((hW_mem2 _).integrable one_le_two).const_mul _]
        simp [integral_const_mul, hW_mean]
      rw [hW0, mul_zero]
    -- `U` term via `heis_Z_orbit_L2_isometry` at `u' = Z^{-k} * u` with `σ = 1`
    have hU_term : ∫ ω, (U ω k - ∑ j : Fin k.1, c j * U ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP =
        ∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν := by
      let u' : Heisenberg3 := Heisenberg3.Z ^ (-(k.1 : ℤ)) * u
      have hmp := measurePreserving_fst (μ := μ_φ) (ν := μ_W)
      have hmeas_g : Measurable (fun y : Heisenberg3 → ℝ =>
          (y u' - ∑ j : Fin k.1, c j * y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u)) ^ 2) :=
        ((measurable_pi_apply u').sub
          (Finset.measurable_sum Finset.univ fun j _ =>
            measurable_const.mul (measurable_pi_apply (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u)))).pow_const 2
      rw [mp_integral_comp hmp (g := fun y : Heisenberg3 → ℝ =>
        (y u' - ∑ j : Fin k.1, c j * y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u)) ^ 2) hmeas_g.aestronglyMeasurable]
      have hiso := heis_Z_orbit_L2_isometry hsym hreal GS u' 1 (Or.inl rfl) w' s'
      have hlhs : (fun y : Heisenberg3 → ℝ =>
          (y u' - ∑ j : Fin k.1, c j * y (Heisenberg3.Z ^ (-(j.1 : ℤ)) * u)) ^ 2) =
          fun y => (∑ i : Fin (k.1 + 1), w' i * y (Heisenberg3.Z ^ (1 * s' i) * u')) ^ 2 := by
        funext y; congr 1
        rw [Fin.sum_univ_succ]
        simp only [w', s', Fin.cons_zero, Fin.cons_succ, mul_zero, zpow_zero, one_mul, neg_mul,
          Finset.sum_neg_distrib, sub_eq_add_neg]
        congr 2
        refine Finset.sum_bij (fun (j : Fin k.1) _ => (⟨k.1 - 1 - j.1, by omega⟩ : Fin k.1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ _ j₂ _ h
          have : k.1 - 1 - j₁.1 = k.1 - 1 - j₂.1 := congrArg (@Fin.val k.1) h
          exact Fin.ext (by omega)
        · intro l _; exact ⟨⟨k.1 - 1 - l.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro j _
          dsimp only [a, u']
          have hj_eq : (⟨k.1 - 1 - (k.1 - 1 - j.1), by omega⟩ : Fin k.1) = j := Fin.ext (by dsimp only; omega)
          rw [hj_eq, ← mul_assoc, ← zpow_add]
          have hidx : ((k.1 - 1 - j.1 + 1 : ℕ) : ℤ) + -(k.1 : ℤ) = -(j.1 : ℤ) := by
            have hj : j.1 < k.1 := j.2
            have hnat : k.1 - 1 - j.1 + 1 + j.1 = k.1 := by omega
            omega
          rw [hidx]
      have hrhs : (fun θ : AddCircle (1 : ℝ) =>
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2) =
          fun θ => ‖∑ i : Fin (k.1 + 1), (w' i : ℂ) * AddCircle.fourier (-s' i) θ‖ ^ 2 := by
        funext θ; congr 2
        rw [Fin.sum_univ_succ]
        simp only [w', s', Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, neg_zero,
          AddCircle.fourier_zero, mul_one, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
          sub_eq_add_neg, Nat.cast_add, Nat.cast_one]
      rw [hlhs, hiso, ← hrhs]
    -- `W` term equals `1 + ∑ a_l^2 = ∫ ‖1 - ∑ a_l e(-(l+1)θ)‖^2 dvolume`
    have hW_term : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
        (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP =
        ∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume := by
      have hW_val : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
          (ω.2 k - ∑ j : Fin k.1, c j * ω.2 ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP =
          1 + ∑ j : Fin k.1, (c j) ^ 2 := by
        have hmp := measurePreserving_snd (μ := μ_φ) (ν := μ_W)
        rw [mp_integral_comp hmp (g := fun w : Fin L → ℝ =>
          (w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩) ^ 2)
          (by fun_prop : Continuous (fun w : Fin L → ℝ =>
            (w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩) ^ 2)).aestronglyMeasurable]
        let cfull : Fin (k.1 + 1) → ℝ := Fin.cons 1 (fun j => -c j)
        let idx : Fin (k.1 + 1) → Fin L := Fin.cons k (fun j => ⟨j.1, lt_trans j.2 k.2⟩)
        have hidx_inj : Function.Injective idx := by
          intro i₁ i₂
          refine Fin.cases ?_ (fun j₁ => ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) i₂ <;> intro h
          · rfl
          · simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
            have : k.1 = j₂.1 := congrArg (@Fin.val L) h; exact absurd this (ne_of_gt j₂.2)
          · simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
            have : j₁.1 = k.1 := congrArg (@Fin.val L) h; exact absurd this (ne_of_lt j₁.2)
          · simp only [idx, Fin.cons_succ] at h
            exact congrArg Fin.succ (Fin.ext (congrArg (@Fin.val L) h))
        have hsq : ∀ w : Fin L → ℝ, (w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 =
            ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
              (cfull i * cfull j) * (w (idx i) * w (idx j)) := fun w => by
          have hlin : w k - ∑ j : Fin k.1, c j * w ⟨j.1, lt_trans j.2 k.2⟩ =
              ∑ i : Fin (k.1 + 1), cfull i * w (idx i) := by
            rw [Fin.sum_univ_succ]
            simp [cfull, idx, sub_eq_add_neg]
          rw [hlin, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        have hW_ij : ∀ i j : Fin (k.1 + 1), Integrable (fun w : Fin L → ℝ =>
            (cfull i * cfull j) * (w (idx i) * w (idx j))) μ_W := fun i j =>
          ((hW_mem2 (idx i)).integrable_mul (hW_mem2 (idx j))).const_mul _
        rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hW_ij i j]
        have hdiag : ∀ i : Fin (k.1 + 1),
            ∫ w, (∑ j : Fin (k.1 + 1), (cfull i * cfull j) * (w (idx i) * w (idx j))) ∂μ_W =
              (cfull i) ^ 2 := fun i => by
          rw [integral_finsetSum Finset.univ fun j _ => hW_ij i j, Finset.sum_eq_single i]
          · rw [integral_const_mul, hW_cov]; simp [sq]
          · intro j _ hji
            rw [integral_const_mul, hW_cov]
            have hne : idx i ≠ idx j := fun h => hji (hidx_inj h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [hdiag]
        rw [Fin.sum_univ_succ]
        simp [cfull]
      have hvol_val : ∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume =
          1 + ∑ l : Fin k.1, (a l) ^ 2 := by
        have hcmplx :
            ((∫ θ : AddCircle (1 : ℝ),
              ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume : ℝ) : ℂ) =
            1 + ∑ l : Fin k.1, ((a l : ℝ) ^ 2 : ℂ) := by
          rw [← integral_complex_ofReal]
          have hpt : ∀ θ : AddCircle (1 : ℝ),
              ((‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 : ℝ) : ℂ) =
              (1 : ℂ) -
              (∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) -
              (∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier ((l.1 + 1 : ℤ)) θ) +
              ∑ i : Fin k.1, ∑ j : Fin k.1,
                (a i : ℂ) * (a j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := fun θ => by
            rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, map_sum]
            have hbar : ∀ l : Fin k.1, starRingEnd ℂ ((a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) =
                (a l : ℂ) * AddCircle.fourier ((l.1 + 1 : ℤ)) θ := fun l => by
              rw [map_mul, Complex.conj_ofReal, ← fourier_neg_eq_star, neg_neg]
            simp_rw [hbar]
            have hprod : (∑ i : Fin k.1, (a i : ℂ) * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ) *
                (∑ j : Fin k.1, (a j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) =
                ∑ i : Fin k.1, ∑ j : Fin k.1,
                  (a i : ℂ) * (a j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hf : AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ =
                  AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
                rw [← AddCircle.fourier_add]; exact congrArg (fun m => AddCircle.fourier m θ) (by ring)
              calc (a i : ℂ) * AddCircle.fourier (-(i.1 + 1 : ℤ)) θ *
                    ((a j : ℂ) * AddCircle.fourier ((j.1 + 1 : ℤ)) θ)
                  = (a i : ℂ) * (a j : ℂ) *
                      (AddCircle.fourier (-(i.1 + 1 : ℤ)) θ * AddCircle.fourier ((j.1 + 1 : ℤ)) θ) := by ring
                _ = _ := by rw [hf]
            linear_combination hprod
          simp_rw [hpt]
          have hf_int : ∀ m : ℤ, Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier m θ) volume := fun m =>
            (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hI1 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) volume :=
            integrable_finsetSum Finset.univ fun l _ => (hf_int _).const_mul _
          have hI2 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier ((l.1 + 1 : ℤ)) θ) volume :=
            integrable_finsetSum Finset.univ fun l _ => (hf_int _).const_mul _
          have hI3 : Integrable (fun θ : AddCircle (1 : ℝ) => ∑ i : Fin k.1, ∑ j : Fin k.1,
              (a i : ℂ) * (a j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ) volume :=
            integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _
          have hI01 : Integrable (fun θ : AddCircle (1 : ℝ) =>
              (1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) volume :=
            (integrable_const (1 : ℂ)).sub hI1
          have hI012 : Integrable (fun θ : AddCircle (1 : ℝ) =>
              ((1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) -
              ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier ((l.1 + 1 : ℤ)) θ) volume :=
            hI01.sub hI2
          rw [integral_add hI012 hI3, integral_sub hI01 hI2, integral_sub (integrable_const (1 : ℂ)) hI1,
            integral_finsetSum Finset.univ fun l _ => (hf_int _).const_mul _,
            integral_finsetSum Finset.univ fun l _ => (hf_int _).const_mul _,
            integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
          simp_rw [integral_const_mul, integral_fourier_volume]
          have hzero1 : (∑ l : Fin k.1, (a l : ℂ) * (if (-(l.1 + 1 : ℤ)) = 0 then (1 : ℂ) else 0)) = 0 :=
            Finset.sum_eq_zero fun l _ => by
              have hne : (-(l.1 + 1 : ℤ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
          have hzero2 : (∑ l : Fin k.1, (a l : ℂ) * (if ((l.1 + 1 : ℤ)) = 0 then (1 : ℂ) else 0)) = 0 :=
            Finset.sum_eq_zero fun l _ => by
              have hne : ((l.1 + 1 : ℤ)) ≠ 0 := by positivity
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
          have hdiag : (∑ i : Fin k.1, ∫ θ : AddCircle (1 : ℝ), ∑ j : Fin k.1,
              (a i : ℂ) * (a j : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂volume) =
              ∑ i : Fin k.1, ((a i : ℝ) ^ 2 : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum Finset.univ fun j _ => (hf_int _).const_mul _]
            simp_rw [integral_const_mul, integral_fourier_volume]
            rw [Finset.sum_eq_single i]
            · simp [sq]
            · intro j _ hji
              have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by intro h; exact hji (Fin.ext (by omega))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hzero1, hzero2, hdiag, integral_const, probReal_univ, one_smul]
          ring
        have hre := congrArg Complex.re hcmplx
        rw [Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.re_sum] at hre
        rw [hre]; congr 1
        refine Finset.sum_congr rfl fun l _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hW_val, hvol_val]
      congr 1
      refine Finset.sum_bij (fun (j : Fin k.1) _ => (⟨k.1 - 1 - j.1, by omega⟩ : Fin k.1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ _ j₂ _ h
        have : k.1 - 1 - j₁.1 = k.1 - 1 - j₂.1 := congrArg (@Fin.val k.1) h
        exact Fin.ext (by omega)
      · intro l _; exact ⟨⟨k.1 - 1 - l.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro j _
        dsimp only [a]
        have hj_eq : (⟨k.1 - 1 - (k.1 - 1 - j.1), by omega⟩ : Fin k.1) = j := Fin.ext (by dsimp only; omega)
        rw [hj_eq]
    rw [hU_term, hcross, hW_term]; ring
  -- Properties of `d`: `ε ≤ d k`, `d k ≤ 1 + ε`, and optimality against any `a : Fin k.1 → ℝ`.
  have hd_ge : ∀ k : Fin L, ε ≤ d k := fun k => by
    dsimp only [d]
    change ε ≤ ∫ ω, (V ω k - ∑ j : Fin k.1, b k j * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP
    rw [hV_iso k (b k)]
    have h1 : 0 ≤ ∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ l : Fin k.1, (b k ⟨k.1 - 1 - l.1, by omega⟩ : ℂ) *
          AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 := integral_negFreq_poly_volume_ge_one k.1 (fun l => b k ⟨k.1 - 1 - l.1, by omega⟩)
    nlinarith
  have hd_opt : ∀ (k : Fin L) (c : Fin k.1 → ℝ),
      d k ≤ ∫ ω, (V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP := fun k c => by
    have hpyth : ∀ ω, (V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 =
        (R ω k) ^ 2 +
        2 * (∑ j : Fin k.1, (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩)) +
        (∑ j : Fin k.1, (b k j - c j) * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 := fun ω => by
      have hdiff : V ω k - ∑ j : Fin k.1, c j * V ω ⟨j.1, lt_trans j.2 k.2⟩ =
          R ω k + ∑ j : Fin k.1, (b k j - c j) * V ω ⟨j.1, lt_trans j.2 k.2⟩ := by
        dsimp only [R, T, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hdiff, add_sq, Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpyth]
    have hD2 : MemLp (fun ω => ∑ j : Fin k.1, (b k j - c j) * V ω ⟨j.1, lt_trans j.2 k.2⟩) 2 μP :=
      memLp_finset_sum_two Finset.univ fun j _ => (hV_mem2 _).const_mul _
    have hC1 : Integrable (fun ω => ∑ j : Fin k.1, (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩)) μP :=
      integrable_finsetSum Finset.univ fun j _ => ((hR_mem2 k).integrable_mul (hV_mem2 _)).const_mul _
    have hI_R : Integrable (fun ω => (R ω k) ^ 2) μP := (hR_mem2 k).integrable_sq
    have hI_2C : Integrable (fun ω => 2 * ∑ j : Fin k.1, (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩)) μP :=
      hC1.const_mul 2
    have hI_R2C : Integrable (fun ω => (R ω k) ^ 2 +
        2 * ∑ j : Fin k.1, (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩)) μP := hI_R.add hI_2C
    rw [integral_add hI_R2C hD2.integrable_sq, integral_add hI_R hI_2C, integral_const_mul]
    have hcross0 : ∫ ω, ∑ j : Fin k.1, (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩) ∂μP = 0 := by
      have hterm : ∀ j : Fin k.1, Integrable (fun ω => (b k j - c j) * (R ω k * V ω ⟨j.1, lt_trans j.2 k.2⟩)) μP :=
        fun j => ((hR_mem2 k).integrable_mul (hV_mem2 _)).const_mul _
      rw [integral_finsetSum Finset.univ fun j _ => hterm j]
      exact Finset.sum_eq_zero fun j _ => by
        rw [integral_const_mul]
        dsimp only [R, T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hb_orth k j, mul_zero]
    have hnn : 0 ≤ ∫ ω, (∑ j : Fin k.1, (b k j - c j) * V ω ⟨j.1, lt_trans j.2 k.2⟩) ^ 2 ∂μP :=
      integral_nonneg fun _ => sq_nonneg _
    rw [hcross0]; dsimp only [d]; linarith
  have hd_le_poly : ∀ (k : Fin L) (a : Fin k.1 → ℝ),
      d k ≤
        (∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂ν) +
        ε * (∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ‖ ^ 2 ∂volume) := by
    intro k a
    let c : Fin k.1 → ℝ := fun j => a ⟨k.1 - 1 - j.1, by omega⟩
    have h1 := hd_opt k c
    rw [hV_iso k c] at h1
    have hc_eq : ∀ l : Fin k.1, c ⟨k.1 - 1 - l.1, by omega⟩ = a l := fun l => by
      dsimp only [c]; congr 1; apply Fin.ext; have hl := l.2; dsimp only; omega
    simpa only [hc_eq] using h1
  have hd_le : ∀ k : Fin L, d k ≤ 1 + ε := fun k => by
    have h1 := hd_le_poly k (fun _ => 0)
    simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero, norm_one, one_pow,
      integral_const, probReal_univ, one_smul, mul_one] at h1
    exact h1
  have hd_pos : ∀ k : Fin L, 0 < d k := fun k => lt_of_lt_of_le hε (hd_ge k)
  -- Step 2: Law of `R` is `Measure.pi (fun k => gaussianReal 0 d_k)` via `Measure.ext_of_charFunDual`.
  let d_nn : Fin L → ℝ≥0 := fun k => ⟨d k, (hd_pos k).le⟩
  let ε_nn : ℝ≥0 := ⟨ε, hε.le⟩
  have hR_law : μP.map R = Measure.pi (fun k : Fin L => gaussianReal 0 (d_nn k)) := by
    have hR_meas : Measurable R := T.continuous_of_finiteDimensional.measurable.comp hV_meas
    have : IsProbabilityMeasure (μP.map R) :=
      ⟨by rw [Measure.map_apply hR_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext_of_charFunDual (funext fun Λ => ?_)
    let α : Fin L → ℝ := fun k => Λ (Pi.single k 1)
    have hΛ_eq : ∀ x : Fin L → ℝ, Λ x = ∑ k : Fin L, α k * x k := fun x => by
      have hx : x = ∑ k : Fin L, x k • Pi.single k (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [α, mul_comm]
    -- Compute RHS `charFunDual (Measure.pi (gaussianReal 0 d_nn)) Λ`
    have hrhs_cf : charFunDual (Measure.pi (fun k : Fin L => gaussianReal 0 (d_nn k))) Λ =
        Complex.exp (-((∑ k : Fin L, (α k) ^ 2 * d k : ℝ) : ℂ) / 2) := by
      rw [charFunDual_apply]
      have hfn : ∀ r : Fin L → ℝ, Complex.exp ((Λ r : ℂ) * Complex.I) =
          ∏ k : Fin L, Complex.exp (((α k : ℝ) * r k : ℂ) * Complex.I) := fun r => by
        rw [hΛ_eq r, ← Complex.exp_sum]
        congr 1; push_cast; rw [Finset.sum_mul]
      simp_rw [hfn]
      rw [integral_fintype_prod_eq_prod (f := fun k (t : ℝ) => Complex.exp (((α k : ℝ) * t : ℂ) * Complex.I))]
      have hfac : ∀ k : Fin L,
          ∫ t : ℝ, Complex.exp (((α k : ℝ) * t : ℂ) * Complex.I) ∂(gaussianReal 0 (d_nn k)) =
            Complex.exp (-((d k * (α k) ^ 2 : ℝ) : ℂ) / 2) := fun k => by
        have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := d_nn k) (α k)
        rw [charFun_apply_real] at hcf
        have hd_coe : (d_nn k : ℝ) = d k := rfl
        rw [hd_coe] at hcf
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hcf
        exact hcf.trans (congrArg Complex.exp (by push_cast; ring))
      simp_rw [hfac, ← Complex.exp_sum]
      congr 1; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    -- Compute LHS `charFunDual (μP.map R) Λ`
    have hlhs_cf : charFunDual (μP.map R) Λ =
        Complex.exp (-((∑ k : Fin L, (α k) ^ 2 * d k : ℝ) : ℂ) / 2) := by
      rw [charFunDual_apply, integral_map hR_meas.aemeasurable
        (by fun_prop : Continuous (fun v : Fin L → ℝ => Complex.exp ((Λ v : ℂ) * Complex.I))).aestronglyMeasurable]
      let ΛT : (Fin L → ℝ) →L[ℝ] ℝ := Λ.comp T.toContinuousLinearMap
      let β : Fin L → ℝ := fun c => ΛT (Pi.single c 1)
      have hΛT_eq : ∀ x : Fin L → ℝ, ΛT x = ∑ c : Fin L, β c * x c := fun x => by
        have hx : x = ∑ c : Fin L, x c • Pi.single c (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => by simp [β, mul_comm]
      have hsplit_exp : ∀ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
          Complex.exp ((Λ (R ω) : ℂ) * Complex.I) =
            Complex.exp ((ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) : ℂ) * Complex.I) *
            Complex.exp (((Real.sqrt ε * ΛT ω.2 : ℝ) : ℂ) * Complex.I) := fun ω => by
        have hlin : Λ (R ω) = ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) + Real.sqrt ε * ΛT ω.2 := by
          change ΛT (V ω) = _
          have hV_add : V ω = (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) + Real.sqrt ε • ω.2 := rfl
          rw [hV_add, map_add, map_smul, smul_eq_mul]
        rw [hlin, ← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [hsplit_exp]
      dsimp only [μP]
      rw [integral_prod_mul
        (f := fun y : Heisenberg3 → ℝ => Complex.exp ((ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) : ℂ) * Complex.I))
        (g := fun w : Fin L → ℝ => Complex.exp (((Real.sqrt ε * ΛT w : ℝ) : ℂ) * Complex.I))]
      -- First factor: Gaussian law of `y ↦ ΛT (U_1 y)` under `μ_φ`
      let I_L : Finset Heisenberg3 := (Finset.univ : Finset (Fin L)).image (fun c => Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)
      let f_U : (I_L → ℝ) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x => ∑ c : Fin L, β c * x ⟨Heisenberg3.Z ^ (-(c.1 : ℤ)) * u,
              Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
            map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring }
      have hU_gauss : IsGaussian (μ_φ.map I_L.restrict) := (GS.isGaussian.hasGaussianLaw I_L).isGaussian_map
      have hfac1 : ∫ y, Complex.exp ((ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) : ℂ) * Complex.I) ∂μ_φ =
          Complex.exp (-((∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ : ℝ) : ℂ) / 2) := by
        have hcomp : (fun y : Heisenberg3 → ℝ => ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) =
            f_U ∘ I_L.restrict := funext fun y => by
          rw [hΛT_eq]; rfl
        have hcf := hU_gauss.charFunDual_eq f_U
        rw [charFunDual_apply, integral_map I_L.measurable_restrict.aemeasurable
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp f_U.continuous).mul continuous_const)).aestronglyMeasurable] at hcf
        have hmean0 : ∫ x, f_U x ∂(μ_φ.map I_L.restrict) = 0 := by
          rw [integral_map I_L.measurable_restrict.aemeasurable f_U.continuous.aestronglyMeasurable]
          change ∫ y, ∑ c : Fin L, β c * y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u) ∂μ_φ = 0
          rw [integral_finsetSum Finset.univ fun c _ => ((memLp_two_coord GS _).integrable one_le_two).const_mul _]
          exact Finset.sum_eq_zero fun c _ => by rw [integral_const_mul, GS.centered, mul_zero]
        have hvar_eq : Var[⇑f_U; μ_φ.map I_L.restrict] =
            ∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ := by
          have hmem : MemLp (⇑f_U) 2 (μ_φ.map I_L.restrict) :=
            (memLp_map_measure_iff f_U.continuous.aestronglyMeasurable
              I_L.measurable_restrict.aemeasurable).mpr
              (by
                change MemLp (fun y : Heisenberg3 → ℝ =>
                  ∑ c : Fin L, β c * y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) 2 μ_φ
                exact memLp_finset_sum_two Finset.univ fun c _ => (memLp_two_coord GS _).const_mul _)
          rw [variance_eq_sub hmem, hmean0, zero_pow (by norm_num), sub_zero,
            integral_map I_L.measurable_restrict.aemeasurable (f_U.continuous.pow 2).aestronglyMeasurable]
          congr 1; funext y; exact congrArg (· ^ 2) (congrFun hcomp y).symm
        rw [integral_complex_ofReal, hmean0, hvar_eq] at hcf
        simp only [Complex.ofReal_zero, zero_mul, zero_sub] at hcf
        have hcomp_pt : (fun x : Heisenberg3 → ℝ => Complex.exp ((f_U (I_L.restrict x) : ℂ) * Complex.I)) =
            fun y => Complex.exp ((ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) : ℂ) * Complex.I) :=
          funext fun y => congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) (congrFun hcomp y).symm
        rw [hcomp_pt] at hcf
        exact hcf.trans (congrArg Complex.exp (neg_div _ _).symm)
      -- Second factor: independent standard Gaussians `μ_W`
      have hfac2 : ∫ w, Complex.exp (((Real.sqrt ε * ΛT w : ℝ) : ℂ) * Complex.I) ∂μ_W =
          Complex.exp (-((ε * ∑ c : Fin L, (β c) ^ 2 : ℝ) : ℂ) / 2) := by
        have hfn : ∀ w : Fin L → ℝ, Complex.exp (((Real.sqrt ε * ΛT w : ℝ) : ℂ) * Complex.I) =
            ∏ c : Fin L, Complex.exp (((Real.sqrt ε * β c * w c : ℝ) : ℂ) * Complex.I) := fun w => by
          rw [hΛT_eq w, Finset.mul_sum, ← Complex.exp_sum]
          congr 1; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hfn]
        rw [integral_fintype_prod_eq_prod (f := fun c (t : ℝ) =>
          Complex.exp (((Real.sqrt ε * β c * t : ℝ) : ℂ) * Complex.I))]
        have h1 : ∀ c : Fin L,
            ∫ t : ℝ, Complex.exp (((Real.sqrt ε * β c * t : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
              Complex.exp (-((ε * (β c) ^ 2 : ℝ) : ℂ) / 2) := fun c => by
          have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt ε * β c)
          rw [charFun_apply_real] at hcf
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one,
            one_mul] at hcf
          have hfn1 : (fun t : ℝ => Complex.exp (((Real.sqrt ε * β c * t : ℝ) : ℂ) * Complex.I)) =
              fun t : ℝ => Complex.exp (((Real.sqrt ε * β c : ℝ) : ℂ) * (t : ℂ) * Complex.I) := funext fun t => by
            congr 1; push_cast; ring
          have hsq : ((Real.sqrt ε : ℂ) ^ 2) = (ε : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt hε.le]
          rw [hfn1]
          exact hcf.trans (congrArg Complex.exp (by push_cast; rw [mul_pow, hsq]; ring))
        simp_rw [h1, ← Complex.exp_sum]
        congr 1; rw [Finset.mul_sum]; push_cast
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      -- Combine the two variances into `∫ (Λ (R ω))^2 ∂μP = ∑ (α k)^2 * d k`.
      rw [hfac1, hfac2, ← Complex.exp_add]
      have hvar_total : (∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ) +
          ε * ∑ c : Fin L, (β c) ^ 2 = ∑ k : Fin L, (α k) ^ 2 * d k := by
        have h1 : ∫ ω, (Λ (R ω)) ^ 2 ∂μP =
            (∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ) +
            ε * ∑ c : Fin L, (β c) ^ 2 := by
          have hsplit : ∀ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
              (Λ (R ω)) ^ 2 =
                (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 +
                2 * Real.sqrt ε * (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) * ΛT ω.2) +
                ε * (ΛT ω.2) ^ 2 := fun ω => by
            have hlin : Λ (R ω) = ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) + Real.sqrt ε * ΛT ω.2 := by
              change ΛT (V ω) = _
              have hV_add : V ω = (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) + Real.sqrt ε • ω.2 := rfl
              rw [hV_add, map_add, map_smul, smul_eq_mul]
            rw [hlin]
            have hsq := Real.mul_self_sqrt hε.le
            linear_combination (ΛT ω.2) ^ 2 * hsq
          simp_rw [hsplit]
          have hA2 : MemLp (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
              ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) 2 μP := by
            have : (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
                ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) =
                fun ω => ∑ c : Fin L, β c * U ω c := funext fun ω => hΛT_eq _
            rw [this]
            exact memLp_finset_sum_two Finset.univ fun c _ => (hU_mem2 c).const_mul _
          have hB2 : MemLp (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => ΛT ω.2) 2 μP := by
            have : (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => ΛT ω.2) =
                fun ω => ∑ c : Fin L, β c * ω.2 c := funext fun ω => hΛT_eq _
            rw [this]
            exact memLp_finset_sum_two Finset.univ fun c _ => (hW_mem2' c).const_mul _
          have hI_A : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
              (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2) μP := hA2.integrable_sq
          have hI_AB : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
              2 * Real.sqrt ε * (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) * ΛT ω.2)) μP :=
            (hA2.integrable_mul hB2).const_mul _
          have hI_B : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => ε * (ΛT ω.2) ^ 2) μP :=
            hB2.integrable_sq.const_mul _
          have hI_AAB : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
              (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 +
              2 * Real.sqrt ε * (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) * ΛT ω.2)) μP :=
            hI_A.add hI_AB
          rw [integral_add hI_AAB hI_B, integral_add hI_A hI_AB, integral_const_mul, integral_const_mul]
          have hI1 : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
              (ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μP =
              ∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ :=
            mp_integral_comp (measurePreserving_fst (μ := μ_φ) (ν := μ_W))
              (g := fun y : Heisenberg3 → ℝ => (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2)
              (by
                have hm : Measurable (fun y : Heisenberg3 → ℝ =>
                    (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2) :=
                  (ΛT.continuous.measurable.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply _)).pow_const 2
                exact hm.aestronglyMeasurable)
          have hI2 : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ),
              ΛT (fun c => ω.1 (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)) * ΛT ω.2 ∂μP = 0 := by
            dsimp only [μP]
            rw [integral_prod_mul
              (f := fun y : Heisenberg3 → ℝ => ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)))
              (g := fun w : Fin L → ℝ => ΛT w)]
            have hW0 : ∫ w, ΛT w ∂μ_W = 0 := by
              simp_rw [hΛT_eq]
              rw [integral_finsetSum Finset.univ fun c _ => ((hW_mem2 c).integrable one_le_two).const_mul _]
              exact Finset.sum_eq_zero fun c _ => by rw [integral_const_mul, hW_mean c, mul_zero]
            rw [hW0, mul_zero]
          have hI3 : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ), (ΛT ω.2) ^ 2 ∂μP = ∑ c : Fin L, (β c) ^ 2 := by
            rw [mp_integral_comp (measurePreserving_snd (μ := μ_φ) (ν := μ_W))
              (g := fun w => (ΛT w) ^ 2) (ΛT.continuous.pow 2).aestronglyMeasurable]
            have hsqW : ∀ w : Fin L → ℝ, (ΛT w) ^ 2 =
                ∑ i : Fin L, ∑ j : Fin L, (β i * β j) * (w i * w j) := fun w => by
              rw [hΛT_eq w, sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hsqW]
            have hW_ij : ∀ i j : Fin L, Integrable (fun w : Fin L → ℝ => (β i * β j) * (w i * w j)) μ_W :=
              fun i j => ((hW_mem2 i).integrable_mul (hW_mem2 j)).const_mul _
            rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hW_ij i j]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum Finset.univ fun j _ => hW_ij i j, Finset.sum_eq_single i]
            · rw [integral_const_mul, hW_cov]; simp [sq]
            · intro j _ hji; rw [integral_const_mul, hW_cov]; simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hI1, hI2, hI3]; ring
        have h2 : ∫ ω, (Λ (R ω)) ^ 2 ∂μP = ∑ k : Fin L, (α k) ^ 2 * d k := by
          have hsqR : ∀ ω, (Λ (R ω)) ^ 2 =
              ∑ i : Fin L, ∑ j : Fin L, (α i * α j) * (R ω i * R ω j) := fun ω => by
            rw [hΛ_eq (R ω), sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hsqR]
          have hR_ij : ∀ i j : Fin L, Integrable (fun ω => (α i * α j) * (R ω i * R ω j)) μP :=
            fun i j => ((hR_mem2 i).integrable_mul (hR_mem2 j)).const_mul _
          rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hR_ij i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum Finset.univ fun j _ => hR_ij i j, Finset.sum_eq_single i]
          · rw [integral_const_mul]; dsimp only [d]; simp_rw [sq]
          · intro j _ hji; rw [integral_const_mul, hR_orth i j (Ne.symm hji), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        linarith
      congr 1
      have hcast : ((∫ y, (ΛT (fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ^ 2 ∂μ_φ : ℝ) : ℂ) +
          ((ε * ∑ c : Fin L, (β c) ^ 2 : ℝ) : ℂ) = ((∑ k : Fin L, (α k) ^ 2 * d k : ℝ) : ℂ) := by
        exact_mod_cast hvar_total
      linear_combination -(1 / 2 : ℂ) * hcast
    rw [hlhs_cf, hrhs_cf]
  -- Step 3: Exact densities for `μ_V` and `μ_UV`!
  let μ_U : Measure (Fin L → ℝ) := μP.map U
  let μ_V : Measure (Fin L → ℝ) := μP.map V
  let μ_UV : Measure ((Fin L → ℝ) × (Fin L → ℝ)) := μP.map (fun ω => (U ω, V ω))
  have : IsProbabilityMeasure μ_U :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ_V :=
    ⟨by rw [Measure.map_apply hV_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ_UV :=
    ⟨by rw [Measure.map_apply (hU_meas.prodMk hV_meas) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let f_den : (Fin L → ℝ) → ℝ := fun v => ∏ k : Fin L, gaussianPDFReal 0 (d_nn k) (T v k)
  let f_num : (Fin L → ℝ) × (Fin L → ℝ) → ℝ :=
    fun p => ∏ k : Fin L, gaussianPDFReal (p.1 k) ε_nn (p.2 k)
  let ρ : (Fin L → ℝ) × (Fin L → ℝ) → ℝ := fun p => f_num p / f_den p.2
  have hf_den_pos : ∀ v, 0 < f_den v := fun v =>
    Finset.prod_pos fun k _ => gaussianPDFReal_pos (0 : ℝ) (d_nn k) (T v k) (NNReal.coe_ne_zero.mp (hd_pos k).ne')
  have hf_num_pos : ∀ p, 0 < f_num p := fun p =>
    Finset.prod_pos fun k _ => gaussianPDFReal_pos (p.1 k) ε_nn (p.2 k) (NNReal.coe_ne_zero.mp hε.ne')
  have hρ_pos : ∀ p, 0 < ρ p := fun p => div_pos (hf_num_pos p) (hf_den_pos p.2)
  have hf_den_meas : Measurable f_den :=
    Finset.measurable_prod Finset.univ fun k _ =>
      (measurable_gaussianPDFReal 0 (d_nn k)).comp
        ((measurable_pi_apply k).comp T.continuous_of_finiteDimensional.measurable)
  have hf_num_meas : Measurable f_num := by
    refine Finset.measurable_prod Finset.univ fun k _ => ?_
    simp only [gaussianPDFReal_def]
    fun_prop
  have hρ_meas : Measurable ρ := hf_num_meas.div (hf_den_meas.comp measurable_snd)
  -- `μ_V = volume.withDensity (ENNReal.ofReal ∘ f_den)`
  have hμV_eq : μ_V = (volume : Measure (Fin L → ℝ)).withDensity (fun v => ENNReal.ofReal (f_den v)) := by
    have hR_wd : μP.map R =
        (volume : Measure (Fin L → ℝ)).withDensity (fun r => ENNReal.ofReal (∏ k : Fin L, gaussianPDFReal 0 (d_nn k) (r k))) := by
      rw [hR_law]
      have h1 : (fun k : Fin L => gaussianReal 0 (d_nn k)) =
          fun k => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 (d_nn k) x)) :=
        funext fun k => by rw [gaussianReal_of_var_ne_zero 0 (show d_nn k ≠ 0 from NNReal.coe_ne_zero.mp (hd_pos k).ne')]; rfl
      rw [h1]
      exact pi_withDensity_eq_volume_withDensity
        (fun k => gaussianPDFReal 0 (d_nn k))
        (fun k => measurable_gaussianPDFReal 0 (d_nn k))
        (fun k x => gaussianPDFReal_nonneg 0 (d_nn k) x)
        (fun k => integrable_gaussianPDFReal 0 (d_nn k))
    have hT_mp : MeasurePreserving T volume volume := measurePreserving_unitriangular b
    have hT_bij := bijective_unitriangular b
    let eT : (Fin L → ℝ) ≃ᵐ (Fin L → ℝ) :=
      (ContinuousLinearEquiv.ofBijective T.toContinuousLinearMap
        (LinearMap.ker_eq_bot.mpr hT_bij.1) (LinearMap.range_eq_top.mpr hT_bij.2)).toHomeomorph.toMeasurableEquiv
    have hV_eq_map : μ_V = (μP.map R).map eT.symm := by
      dsimp only [μ_V]
      change μP.map V = (μP.map (T ∘ V)).map eT.symm
      rw [Measure.map_map eT.symm.measurable (T.continuous_of_finiteDimensional.measurable.comp hV_meas)]
      congr 1; funext ω; exact (eT.left_inv (V ω)).symm
    rw [hV_eq_map, hR_wd]
    ext s hs
    rw [Measure.map_apply eT.symm.measurable hs, withDensity_apply _ (eT.symm.measurable hs),
      withDensity_apply _ hs]
    rw [← lintegral_indicator (eT.symm.measurable hs), ← lintegral_indicator hs]
    have hmeas_r : Measurable (fun r : Fin L → ℝ =>
        ENNReal.ofReal (∏ k : Fin L, gaussianPDFReal 0 (d_nn k) (r k))) :=
      (Finset.measurable_prod Finset.univ fun k _ =>
        (measurable_gaussianPDFReal 0 (d_nn k)).comp (measurable_pi_apply k)).ennreal_ofReal
    have hmp_int := hT_mp.lintegral_comp (hmeas_r.indicator (eT.symm.measurable hs))
    rw [← hmp_int]
    congr 1; funext v
    by_cases hv : v ∈ s
    · have hTv : T v ∈ eT.symm ⁻¹' s := by change eT.symm (T v) ∈ s; rwa [show eT.symm (T v) = v from eT.left_inv v]
      simp [hv, hTv, f_den]
    · have hTv : T v ∉ eT.symm ⁻¹' s := fun h => hv (by simpa [show eT.symm (T v) = v from eT.left_inv v] using h)
      simp [hv, hTv]
  -- `μ_UV = (μ_U.prod volume).withDensity (ENNReal.ofReal ∘ f_num)`
  have hμUV_vol : μ_UV =
      (μ_U.prod (volume : Measure (Fin L → ℝ))).withDensity (fun p => ENNReal.ofReal (f_num p)) := by
    ext s hs
    rw [Measure.map_apply (hU_meas.prodMk hV_meas) hs, withDensity_apply _ hs,
      ← lintegral_indicator hs, lintegral_prod _ (hf_num_meas.ennreal_ofReal.indicator hs).aemeasurable]
    rw [Measure.prod_apply ((hU_meas.prodMk hV_meas) hs)]
    rw [lintegral_map (f := fun u₀ : Fin L → ℝ =>
        ∫⁻ v : Fin L → ℝ, Set.indicator s (fun p => ENNReal.ofReal (f_num p)) (u₀, v) ∂volume)
      (Measurable.lintegral_prod_right' (hf_num_meas.ennreal_ofReal.indicator hs))
      hU_meas]
    have hRHS_eq : ∫⁻ ω, (∫⁻ v, Set.indicator s (fun p => ENNReal.ofReal (f_num p)) (U ω, v) ∂volume) ∂μP =
        ∫⁻ y, (∫⁻ v, Set.indicator s (fun p => ENNReal.ofReal (f_num p))
          ((fun c : Fin L => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)), v) ∂volume) ∂μ_φ := by
      have hmp := measurePreserving_fst (μ := μ_φ) (ν := μ_W)
      have hm_outer : Measurable (fun y : Heisenberg3 → ℝ =>
          ∫⁻ v : Fin L → ℝ, Set.indicator s (fun p => ENNReal.ofReal (f_num p))
            ((fun c : Fin L => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)), v) ∂volume) :=
        (Measurable.lintegral_prod_right' (hf_num_meas.ennreal_ofReal.indicator hs)).comp
          (measurable_pi_iff.mpr fun c => measurable_pi_apply _)
      exact hmp.lintegral_comp hm_outer
    rw [hRHS_eq]
    refine lintegral_congr fun y => ?_
    let u₀ : Fin L → ℝ := fun c => y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)
    let shift_w : (Fin L → ℝ) → (Fin L → ℝ) := fun w c => u₀ c + Real.sqrt ε * w c
    have hshift_meas : Measurable shift_w :=
      measurable_pi_iff.mpr fun c => measurable_const.add (measurable_const.mul (measurable_pi_apply c))
    have hmap_w : μ_W.map shift_w =
        (volume : Measure (Fin L → ℝ)).withDensity (fun v => ENNReal.ofReal (f_num (u₀, v))) := by
      have hpi_map : μ_W.map shift_w = Measure.pi (fun c : Fin L => gaussianReal (u₀ c) ε_nn) := by
        have hcomp : shift_w = fun w c => (fun t => u₀ c + Real.sqrt ε * t) (w c) := rfl
        rw [hcomp, Measure.pi_map_pi (f := fun c t => u₀ c + Real.sqrt ε * t)
          (fun c => (by fun_prop : Measurable (fun t : ℝ => u₀ c + Real.sqrt ε * t)).aemeasurable)]
        congr 1; funext c
        have h1 : (fun t : ℝ => u₀ c + Real.sqrt ε * t) = (fun t => u₀ c + t) ∘ (fun t => Real.sqrt ε * t) := rfl
        have hm1 : Measurable (fun t : ℝ => u₀ c + t) := by fun_prop
        have hm2 : Measurable (fun t : ℝ => Real.sqrt ε * t) := by fun_prop
        rw [h1, ← Measure.map_map hm1 hm2, gaussianReal_map_const_mul, gaussianReal_map_const_add]
        congr 1
        · simp
        · apply NNReal.eq; change (Real.sqrt ε) ^ 2 * 1 = ε; rw [mul_one, Real.sq_sqrt hε.le]
      rw [hpi_map]
      have h1 : (fun c : Fin L => gaussianReal (u₀ c) ε_nn) =
          fun c => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (gaussianPDFReal (u₀ c) ε_nn x)) :=
        funext fun c => by rw [gaussianReal_of_var_ne_zero (u₀ c) (show ε_nn ≠ 0 from NNReal.coe_ne_zero.mp hε.ne')]; rfl
      rw [h1]
      exact pi_withDensity_eq_volume_withDensity
        (fun c => gaussianPDFReal (u₀ c) ε_nn)
        (fun c => measurable_gaussianPDFReal (u₀ c) ε_nn)
        (fun c x => gaussianPDFReal_nonneg (u₀ c) ε_nn x)
        (fun c => integrable_gaussianPDFReal (u₀ c) ε_nn)
    let s_u : Set (Fin L → ℝ) := Prod.mk u₀ ⁻¹' s
    have hsu_meas : MeasurableSet s_u := (measurable_const.prodMk measurable_id) hs
    have hpre_w : Prod.mk y ⁻¹' ((fun ω => (U ω, V ω)) ⁻¹' s) = shift_w ⁻¹' s_u := rfl
    rw [hpre_w, ← Measure.map_apply hshift_meas hsu_meas, hmap_w, withDensity_apply _ hsu_meas,
      ← lintegral_indicator hsu_meas]
    refine lintegral_congr fun v => ?_
    change Set.indicator s_u (fun v => ENNReal.ofReal (f_num (u₀, v))) v =
      Set.indicator s (fun p => ENNReal.ofReal (f_num p)) (u₀, v)
    by_cases hv : (u₀, v) ∈ s
    · have hv' : v ∈ s_u := hv
      rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
    · have hv' : v ∉ s_u := hv
      rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  -- Combine `hμV_eq` and `hμUV_vol` into `μ_UV = (μ_U.prod μ_V).withDensity (ENNReal.ofReal ∘ ρ)`!
  have hμUV_eq : μ_UV = (μ_U.prod μ_V).withDensity (fun p => ENNReal.ofReal (ρ p)) := by
    have hf_den2 : Measurable (fun p : (Fin L → ℝ) × (Fin L → ℝ) => ENNReal.ofReal (f_den p.2)) :=
      (hf_den_meas.comp measurable_snd).ennreal_ofReal
    have hprod_wd : μ_U.prod μ_V =
        (μ_U.prod (volume : Measure (Fin L → ℝ))).withDensity (fun p => ENNReal.ofReal (f_den p.2)) := by
      rw [hμV_eq]
      ext s hs
      rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
        lintegral_prod _ (hf_den2.indicator hs).aemeasurable]
      refine lintegral_congr fun u₀ => ?_
      have hsu : MeasurableSet (Prod.mk u₀ ⁻¹' s) := (measurable_const.prodMk measurable_id) hs
      rw [withDensity_apply _ hsu, ← lintegral_indicator hsu]
      refine lintegral_congr fun v => by by_cases hv : (u₀, v) ∈ s <;> simp [hv]
    rw [hprod_wd, ← withDensity_mul _ hf_den2 hρ_meas.ennreal_ofReal, hμUV_vol]
    congr 1; funext p
    simp only [Pi.mul_apply, ρ]
    rw [← ENNReal.ofReal_mul (hf_den_pos p.2).le, mul_div_cancel₀ _ (hf_den_pos p.2).ne']
  -- Step 4: Evaluate `∫ p, log (ρ p) ∂μ_UV = (1/2) ∑ log (d k / ε)`.
  have hlog_ρ_eq : ∀ p : (Fin L → ℝ) × (Fin L → ℝ),
      Real.log (ρ p) =
        ∑ k : Fin L,
          ((1 / 2 : ℝ) * Real.log (d k / ε) +
            (T p.2 k) ^ 2 / (2 * d k) - (p.2 k - p.1 k) ^ 2 / (2 * ε)) := by
    intro p
    have h1 : ∀ (m : ℝ) (v : ℝ≥0) (hv : (v : ℝ) ≠ 0) (x : ℝ),
        Real.log (gaussianPDFReal m v x) =
          -(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - (x - m) ^ 2 / (2 * v) := fun m v hv x => by
      have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv)
      rw [gaussianPDFReal_def, Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
      ring
    dsimp only [ρ, f_num, f_den]
    rw [Real.log_div (hf_num_pos p).ne' (hf_den_pos p.2).ne',
      Real.log_prod (fun k _ => (gaussianPDFReal_pos (p.1 k) ε_nn (p.2 k) (NNReal.coe_ne_zero.mp hε.ne')).ne'),
      Real.log_prod (fun k _ => (gaussianPDFReal_pos (0 : ℝ) (d_nn k) (T p.2 k) (NNReal.coe_ne_zero.mp (hd_pos k).ne')).ne'),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 (p.1 k) ε_nn hε.ne' (p.2 k), h1 0 (d_nn k) (hd_pos k).ne' (T p.2 k)]
    have hε_coe : (ε_nn : ℝ) = ε := rfl
    have hd_coe : (d_nn k : ℝ) = d k := rfl
    rw [hε_coe, hd_coe]
    have hdk_pos : 0 < d k := hd_pos k
    have hlog_div : Real.log (2 * Real.pi * d k) - Real.log (2 * Real.pi * ε) = Real.log (d k / ε) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [Real.pi_ne_zero, hε.ne']
    have hsub0 : T p.2 k - 0 = T p.2 k := sub_zero _
    rw [hsub0]
    linear_combination (1 / 2 : ℝ) * hlog_div
  have hlog_int : Integrable (fun p => Real.log (ρ p)) μ_UV := by
    rw [integrable_map_measure (hρ_meas.log).aestronglyMeasurable (hU_meas.prodMk hV_meas).aemeasurable]
    have hfn : (fun ω => Real.log (ρ (U ω, V ω))) = fun ω =>
        ∑ k : Fin L, ((1 / 2 : ℝ) * Real.log (d k / ε) +
          (R ω k) ^ 2 / (2 * d k) - (Real.sqrt ε * ω.2 k) ^ 2 / (2 * ε)) := funext fun ω => by
      rw [hlog_ρ_eq (U ω, V ω)]
      refine Finset.sum_congr rfl fun k _ => by
        have hv : V ω k - U ω k = Real.sqrt ε * ω.2 k := by dsimp [V]; ring
        rw [hv]
    change Integrable (fun ω => Real.log (ρ (U ω, V ω))) μP
    rw [hfn]
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    exact ((integrable_const _).add ((hR_mem2 k).integrable_sq.div_const _)).sub
      (((hW_mem2' k).const_mul (Real.sqrt ε)).integrable_sq.div_const _)
  have hint_log_val : ∫ p, Real.log (ρ p) ∂μ_UV = (1 / 2 : ℝ) * ∑ k : Fin L, Real.log (d k / ε) := by
    dsimp only [μ_UV]
    rw [integral_map (hU_meas.prodMk hV_meas).aemeasurable hρ_meas.log.aestronglyMeasurable]
    have hfn : (fun ω => Real.log (ρ (U ω, V ω))) = fun ω =>
        ∑ k : Fin L, ((1 / 2 : ℝ) * Real.log (d k / ε) +
          (R ω k) ^ 2 / (2 * d k) - (Real.sqrt ε * ω.2 k) ^ 2 / (2 * ε)) := funext fun ω => by
      rw [hlog_ρ_eq (U ω, V ω)]
      refine Finset.sum_congr rfl fun k _ => by
        have hv : V ω k - U ω k = Real.sqrt ε * ω.2 k := by dsimp [V]; ring
        rw [hv]
    have hterm_log : ∀ k : Fin L, Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) =>
        (1 / 2 : ℝ) * Real.log (d k / ε) + (R ω k) ^ 2 / (2 * d k) -
          (Real.sqrt ε * ω.2 k) ^ 2 / (2 * ε)) μP := fun k =>
      ((integrable_const _).add ((hR_mem2 k).integrable_sq.div_const _)).sub
        (((hW_mem2' k).const_mul (Real.sqrt ε)).integrable_sq.div_const _)
    rw [hfn, integral_finsetSum Finset.univ fun k _ => hterm_log k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA_k : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => (1 / 2 : ℝ) * Real.log (d k / ε)) μP :=
      integrable_const _
    have hB_k : Integrable (fun ω => (R ω k) ^ 2 / (2 * d k)) μP := (hR_mem2 k).integrable_sq.div_const _
    have hAB_k : Integrable (fun ω => (1 / 2 : ℝ) * Real.log (d k / ε) + (R ω k) ^ 2 / (2 * d k)) μP :=
      hA_k.add hB_k
    have hC_k : Integrable (fun ω : (Heisenberg3 → ℝ) × (Fin L → ℝ) => (Real.sqrt ε * ω.2 k) ^ 2 / (2 * ε)) μP :=
      ((hW_mem2' k).const_mul (Real.sqrt ε)).integrable_sq.div_const _
    rw [integral_sub hAB_k hC_k, integral_add hA_k hB_k,
      integral_const, probReal_univ, one_smul, integral_div, integral_div]
    have hR2 : ∫ ω, (R ω k) ^ 2 ∂μP = d k := rfl
    have hW2 : ∫ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ), (Real.sqrt ε * ω.2 k) ^ 2 ∂μP = ε := by
      have hsq : ∀ ω : (Heisenberg3 → ℝ) × (Fin L → ℝ), (Real.sqrt ε * ω.2 k) ^ 2 = ε * (ω.2 k * ω.2 k) :=
        fun ω => by rw [mul_pow, Real.sq_sqrt hε.le, sq]
      simp_rw [hsq, integral_const_mul]
      rw [mp_integral_comp (measurePreserving_snd (μ := μ_φ) (ν := μ_W))
        (g := fun w : Fin L → ℝ => w k * w k) ((continuous_apply k).mul (continuous_apply k)).aestronglyMeasurable,
        hW_cov k k]
      simp
    rw [hR2, hW2]
    have hdk_ne : d k ≠ 0 := (hd_pos k).ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp [hdk_ne, hε_ne]; ring
  -- Step 5: Apply Data Processing Inequality and subadditivity of `discCondEntropy`!
  let P_map : (Fin L → ℝ) → (Fin L → Fin n) := fun x c => q (x c)
  have hP_meas : Measurable P_map := measurable_pi_iff.mpr fun c => hq.comp (measurable_pi_apply c)
  have hUV_fst : μ_UV.map Prod.fst = μ_U := by
    dsimp only [μ_UV, μ_U]; rw [Measure.map_map measurable_fst (hU_meas.prodMk hV_meas)]; rfl
  have hUV_snd : μ_UV.map Prod.snd = μ_V := by
    dsimp only [μ_UV, μ_V]; rw [Measure.map_map measurable_snd (hU_meas.prodMk hV_meas)]; rfl
  have hMI := mutualInfo_le_integral_log_density μ_U μ_V ρ hρ_meas hρ_pos
    P_map P_map hP_meas hP_meas
    (by rwa [← hμUV_eq]) (by rwa [← hμUV_eq]) (by rwa [← hμUV_eq]) (by rwa [← hμUV_eq])
  dsimp only at hMI
  rw [← hμUV_eq, hint_log_val] at hMI
  -- Pull back entropies from `μ_UV` to `μP`
  have hH_P : shannonEntropy μ_UV (fun p => P_map p.1) = shannonEntropy μP (fun ω => P_map (U ω)) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [μ_UV]
    have hm : MeasurableSet ((fun p : (Fin L → ℝ) × (Fin L → ℝ) => P_map p.1) ⁻¹' {a}) :=
      (hP_meas.comp measurable_fst) (measurableSet_singleton a)
    rw [Measure.map_apply (hU_meas.prodMk hV_meas) hm]; rfl
  have hH_Q : shannonEntropy μ_UV (fun p => P_map p.2) = shannonEntropy μP (fun ω => P_map (V ω)) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [μ_UV]
    have hm : MeasurableSet ((fun p : (Fin L → ℝ) × (Fin L → ℝ) => P_map p.2) ⁻¹' {a}) :=
      (hP_meas.comp measurable_snd) (measurableSet_singleton a)
    rw [Measure.map_apply (hU_meas.prodMk hV_meas) hm]; rfl
  have hH_PQ : shannonEntropy μ_UV (fun p => (P_map p.1, P_map p.2)) =
      shannonEntropy μP (fun ω => (P_map (U ω), P_map (V ω))) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp only [μ_UV]
    have hm : MeasurableSet ((fun p : (Fin L → ℝ) × (Fin L → ℝ) => (P_map p.1, P_map p.2)) ⁻¹' {ab}) :=
      ((hP_meas.comp measurable_fst).prodMk (hP_meas.comp measurable_snd)) (measurableSet_singleton ab)
    rw [Measure.map_apply (hU_meas.prodMk hV_meas) hm]
    rfl
  rw [hH_P, hH_Q, hH_PQ] at hMI
  have hH_eq_sum : shannonEntropy μP (fun ω => P_map (U ω)) ≤
      (1 / 2 : ℝ) * (∑ k : Fin L, Real.log (d k / ε)) +
        discCondEntropy μP (fun ω => P_map (U ω)) (fun ω => P_map (V ω)) := by
    unfold discCondEntropy; linarith
  -- Bound `discCondEntropy μP (P_map ∘ U) (P_map ∘ V) ≤ L * discCondEntropy (μ_φ × N(0,1)) ...`
  have hcond_sub : ∀ (M : ℕ) (f₁ f₂ : (Heisenberg3 → ℝ) × (Fin L → ℝ) → (Fin M → Fin n)),
      Measurable f₁ → Measurable f₂ →
      discCondEntropy μP f₁ f₂ ≤ ∑ k : Fin M, discCondEntropy μP (fun ω => f₁ ω k) (fun ω => f₂ ω k) := by
    intro M
    induction M with
    | zero =>
      intro f₁ f₂ _ _
      unfold discCondEntropy shannonEntropy
      have h2 : ∀ b : Fin 0 → Fin n, (μP (f₂ ⁻¹' {b})).toReal = 1 := fun b => by
        have : f₂ ⁻¹' {b} = Set.univ := by ext ω; simp [Subsingleton.elim (f₂ ω) b]
        rw [this, measure_univ, ENNReal.toReal_one]
      have h12 : ∀ ab : (Fin 0 → Fin n) × (Fin 0 → Fin n),
          (μP ((fun ω => (f₁ ω, f₂ ω)) ⁻¹' {ab})).toReal = 1 := fun ab => by
        have : (fun ω => (f₁ ω, f₂ ω)) ⁻¹' {ab} = Set.univ := by
          ext ω; simp [Subsingleton.elim (f₁ ω, f₂ ω) ab]
        rw [this, measure_univ, ENNReal.toReal_one]
      simp [h12, h2, Real.negMulLog_one]
    | succ M ih =>
      intro f₁ f₂ hf₁ hf₂
      let ev : (Fin (M + 1) → Fin n) ≃ Fin n × (Fin M → Fin n) :=
        { toFun := fun g => (g 0, fun i => g i.succ)
          invFun := fun pr => Fin.cons pr.1 pr.2
          left_inv := fun g => by ext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨a, g⟩ => by ext <;> simp }
      have hm_f10 : Measurable (fun ω => f₁ ω 0) := (measurable_pi_apply 0).comp hf₁
      have hm_f1s : Measurable (fun ω (i : Fin M) => f₁ ω i.succ) :=
        measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp hf₁
      have hm_f20 : Measurable (fun ω => f₂ ω 0) := (measurable_pi_apply 0).comp hf₂
      have hm_f2s : Measurable (fun ω (i : Fin M) => f₂ ω i.succ) :=
        measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp hf₂
      have heq_cond : discCondEntropy μP f₁ f₂ =
          discCondEntropy μP (fun ω => (f₁ ω 0, fun i : Fin M => f₁ ω i.succ))
            (fun ω => (f₂ ω 0, fun i : Fin M => f₂ ω i.succ)) := by
        unfold discCondEntropy
        rw [shannonEntropy_eq_of_equiv μP (fun ω => (f₁ ω, f₂ ω))
              (fun ω => ((f₁ ω 0, fun i : Fin M => f₁ ω i.succ), (f₂ ω 0, fun i : Fin M => f₂ ω i.succ)))
              (fun ab => (hf₁.prodMk hf₂) (measurableSet_singleton ab))
              (fun ab => ((hm_f10.prodMk hm_f1s).prodMk (hm_f20.prodMk hm_f2s)) (measurableSet_singleton ab))
              (ev.prodCongr ev) (fun _ => rfl),
            shannonEntropy_eq_of_equiv μP f₂
              (fun ω => (f₂ ω 0, fun i : Fin M => f₂ ω i.succ))
              (fun b => hf₂ (measurableSet_singleton b))
              (fun b => (hm_f20.prodMk hm_f2s) (measurableSet_singleton b))
              ev (fun _ => rfl)]
      rw [heq_cond, Fin.sum_univ_succ]
      have hpair := discCondEntropy_pair_le μP
        (fun ω => f₁ ω 0) (fun ω (i : Fin M) => f₁ ω i.succ)
        (fun ω => f₂ ω 0) (fun ω (i : Fin M) => f₂ ω i.succ)
        (fun a => hm_f10 (measurableSet_singleton a))
        (fun a => hm_f1s (measurableSet_singleton a))
        (fun b => hm_f20 (measurableSet_singleton b))
        (fun b => hm_f2s (measurableSet_singleton b))
      have hih := ih (fun ω i => f₁ ω i.succ) (fun ω i => f₂ ω i.succ) hm_f1s hm_f2s
      linarith
  have hcond_each : ∀ c : Fin L,
      discCondEntropy μP (fun ω => q (U ω c)) (fun ω => q (V ω c)) =
        discCondEntropy (μ_φ.prod (gaussianReal 0 1))
          (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
    intro c
    let φc : (Heisenberg3 → ℝ) × (Fin L → ℝ) → (Heisenberg3 → ℝ) × ℝ :=
      fun ω => (GS.toMPSystem.act (Heisenberg3.Z ^ (c.1 : ℤ)) ω.1, ω.2 c)
    have hφc_mp : MeasurePreserving φc μP (μ_φ.prod (gaussianReal 0 1)) :=
      (GS.mp (Heisenberg3.Z ^ (c.1 : ℤ))).prod (measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) c)
    have hU_eq : ∀ ω, U ω c = (φc ω).1 u := fun ω => by
      dsimp only [U, φc, StationaryGaussianSystem.toMPSystem]
      rw [zpow_neg]
    have hV_eq : ∀ ω, V ω c = (φc ω).1 u + Real.sqrt ε * (φc ω).2 := fun ω => by
      dsimp only [V]; rw [hU_eq ω]
    unfold discCondEntropy shannonEntropy
    congr 1
    · refine Finset.sum_congr rfl fun ab _ => ?_
      have hm : MeasurableSet ((fun p : (Heisenberg3 → ℝ) × ℝ =>
          (q (p.1 u), q (p.1 u + Real.sqrt ε * p.2))) ⁻¹' {ab}) :=
        ((hq.comp ((measurable_pi_apply u).comp measurable_fst)).prodMk
          (hq.comp (((measurable_pi_apply u).comp measurable_fst).add
            (measurable_const.mul measurable_snd)))) (measurableSet_singleton ab)
      have hpre : (fun ω => (q (U ω c), q (V ω c))) ⁻¹' {ab} =
          φc ⁻¹' ((fun p : (Heisenberg3 → ℝ) × ℝ => (q (p.1 u), q (p.1 u + Real.sqrt ε * p.2))) ⁻¹' {ab}) := by
        ext ω; simp [hU_eq ω, hV_eq ω]
      rw [hpre, hφc_mp.measure_preimage hm.nullMeasurableSet]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hm : MeasurableSet ((fun p : (Heisenberg3 → ℝ) × ℝ =>
          q (p.1 u + Real.sqrt ε * p.2)) ⁻¹' {b}) :=
        (hq.comp (((measurable_pi_apply u).comp measurable_fst).add
          (measurable_const.mul measurable_snd))) (measurableSet_singleton b)
      have hpre : (fun ω => q (V ω c)) ⁻¹' {b} =
          φc ⁻¹' ((fun p : (Heisenberg3 → ℝ) × ℝ => q (p.1 u + Real.sqrt ε * p.2)) ⁻¹' {b}) := by
        ext ω; simp [hV_eq ω]
      rw [hpre, hφc_mp.measure_preimage hm.nullMeasurableSet]
  have hcond_total : discCondEntropy μP (fun ω => P_map (U ω)) (fun ω => P_map (V ω)) ≤
      (L : ℝ) * discCondEntropy (μ_φ.prod (gaussianReal 0 1))
        (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
    have h1 := hcond_sub L (fun ω => P_map (U ω)) (fun ω => P_map (V ω))
      (hP_meas.comp hU_meas) (hP_meas.comp hV_meas)
    simp_rw [P_map, hcond_each] at h1
    simpa using h1
  -- Identify `shannonEntropy μP (P_map ∘ U)` with `shannonEntropy μ_φ (joinOver GS.toMPSystem (Z-range L) (q ∘ eval u))`.
  have hZ_inj : Function.Injective (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)) := by
    intro c₁ c₂ h
    dsimp only at h
    rw [Solenoid.heisenberg3_Z_zpow, Solenoid.heisenberg3_Z_zpow] at h
    have hc : (c₁ : ℤ) = (c₂ : ℤ) := congrArg Heisenberg3.c h
    exact_mod_cast hc
  let F_L : Finset Heisenberg3 := (Finset.range L).image (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ))
  let eF : Fin L ≃ F_L :=
    { toFun := fun c => ⟨Heisenberg3.Z ^ (c.1 : ℤ), Finset.mem_image_of_mem _ (Finset.mem_range.mpr c.2)⟩
      invFun := fun g =>
        let c := Classical.choose (Finset.mem_image.mp g.2)
        ⟨c, Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp g.2)).1⟩
      left_inv := fun c => by
        apply Fin.ext
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun k : ℕ => Heisenberg3.Z ^ (k : ℤ)) (Finset.mem_range.mpr c.2)))).2
        exact hZ_inj hspec
      right_inv := fun g => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp g.2)).2 }
  let ePart : (Fin L → Fin n) ≃ (F_L → Fin n) := Equiv.piCongrLeft' (fun _ => Fin n) eF
  have hH_join : shannonEntropy μ_φ (joinOver GS.toMPSystem F_L (fun y => q (y u))) =
      shannonEntropy μP (fun ω => P_map (U ω)) := by
    have hP_fst : shannonEntropy μP (fun ω => P_map (U ω)) =
        shannonEntropy μ_φ (fun y => fun c : Fin L => q (y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) := by
      unfold shannonEntropy
      refine Finset.sum_congr rfl fun a _ => ?_
      have hm : MeasurableSet ((fun y : Heisenberg3 → ℝ => fun c : Fin L =>
          q (y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ⁻¹' {a}) :=
        (measurable_pi_iff.mpr fun c => hq.comp (measurable_pi_apply _)) (measurableSet_singleton a)
      have hpre : (fun ω => P_map (U ω)) ⁻¹' {a} =
          Prod.fst ⁻¹' ((fun y : Heisenberg3 → ℝ => fun c : Fin L =>
            q (y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u))) ⁻¹' {a}) := rfl
      rw [hpre, (measurePreserving_fst (μ := μ_φ) (ν := μ_W)).measure_preimage hm.nullMeasurableSet]
    rw [hP_fst]
    symm
    refine shannonEntropy_eq_of_equiv μ_φ
      (fun y (c : Fin L) => q (y (Heisenberg3.Z ^ (-(c.1 : ℤ)) * u)))
      (joinOver GS.toMPSystem F_L (fun y => q (y u)))
      (fun a => (measurable_pi_iff.mpr fun c => hq.comp (measurable_pi_apply _)) (measurableSet_singleton a))
      (fun b => (measurable_joinOver GS.toMPSystem F_L (hq.comp (measurable_pi_apply u))) (measurableSet_singleton b))
      ePart fun y => ?_
    funext g
    dsimp only [joinOver, StationaryGaussianSystem.toMPSystem, ePart]
    rw [Equiv.piCongrLeft'_apply]
    have hg_eq : eF (eF.symm g) = g := eF.apply_symm_apply g
    have hg_val : Heisenberg3.Z ^ ((eF.symm g).1 : ℤ) = g.1 := congrArg Subtype.val hg_eq
    rw [zpow_neg, hg_val]
  refine ⟨d, hd_ge, hd_le, hd_le_poly, ?_⟩
  rw [hH_join]
  linarith

/-! ## Section 4: Zero `Z`-entropy for any single-coordinate interval partition -/

/-- Every `OrdConnected` set in `ℝ` differs from its interior by at most 2 points (hence is finite). -/
private lemma ordConnected_diff_interior_finite {S : Set ℝ} (hS : S.OrdConnected) :
    (S \ interior S).Finite := by
  by_contra hinf
  have h1 : (S \ interior S).Infinite := hinf
  obtain ⟨x, hx⟩ := h1.nonempty
  obtain ⟨y, hy⟩ := (h1.sdiff (Set.finite_singleton x)).nonempty
  obtain ⟨z, hz⟩ := (h1.sdiff ((Set.finite_singleton x).union (Set.finite_singleton y))).nonempty
  have hyx : y ≠ x := fun h => hy.2 (by simp [h])
  have hzx : z ≠ x := fun h => hz.2 (Or.inl (by simp [h]))
  have hzy : z ≠ y := fun h => hz.2 (Or.inr (by simp [h]))
  have hmid : ∀ a m b : ℝ, a ∈ S → b ∈ S → a < m → m < b → m ∈ interior S := fun a m b ha hb ham hmb => by
    have hsub : Set.Ioo a b ⊆ S := Set.Ioo_subset_Icc_self.trans (hS.out ha hb)
    exact interior_maximal hsub isOpen_Ioo ⟨ham, hmb⟩
  rcases lt_or_gt_of_ne hyx with hlt1 | hgt1
  · rcases lt_or_gt_of_ne hzx with hlt2 | hgt2
    · rcases lt_or_gt_of_ne hzy with hlt3 | hgt3
      · exact hy.1.2 (hmid z y x hz.1.1 hx.1 hlt3 hlt1)
      · exact hz.1.2 (hmid y z x hy.1.1 hx.1 hgt3 hlt2)
    · exact hx.2 (hmid y x z hy.1.1 hz.1.1 hlt1 hgt2)
  · rcases lt_or_gt_of_ne hzx with hlt2 | hgt2
    · exact hx.2 (hmid z x y hz.1.1 hy.1.1 hlt2 hgt1)
    · rcases lt_or_gt_of_ne hzy with hlt3 | hgt3
      · exact hz.1.2 (hmid x z y hx.1 hy.1.1 hgt2 hlt3)
      · exact hy.1.2 (hmid x y z hx.1 hz.1.1 hgt1 hgt3)

/-- Any finite subset of `ℝ` has `gaussianReal 0 1` measure `0`. -/
private lemma gaussianReal_zero_one_finite_null {B : Set ℝ} (hB : B.Finite) :
    gaussianReal 0 1 B = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hB.measurableSet,
    setLIntegral_measure_zero _ _ (hB.measure_zero volume)]

/-- For an interval partition `q : ℝ → Fin n`, `H(q(Y_u) | q(Y_u + √ε W)) → 0` as `ε → 0⁺`. -/
private lemma exists_eps_discCondEntropy_lt
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (u : Heisenberg3) {n : ℕ} (q : ℝ → Fin n) (hq : Measurable q)
    (hord : ∀ i : Fin n, (q ⁻¹' {i}).OrdConnected)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
      discCondEntropy (μ_φ.prod (gaussianReal 0 1))
        (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) < η := by
  have := GS.isProb
  -- The marginal law of `y ↦ y u` under `μ_φ` is `gaussianReal 0 1`!
  have hu_law : μ_φ.map (fun y : Heisenberg3 → ℝ => y u) = gaussianReal 0 1 := by
    let I : Finset Heisenberg3 := {u}
    have hG : IsGaussian (μ_φ.map I.restrict) := (GS.isGaussian.hasGaussianLaw I).isGaussian_map
    let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨u, Finset.mem_singleton_self u⟩
    have hcomp : (fun y : Heisenberg3 → ℝ => y u) = L ∘ I.restrict := rfl
    rw [hcomp, ← Measure.map_map L.continuous.measurable I.measurable_restrict,
      hG.map_eq_gaussianReal L]
    have hmean : ∫ x, L x ∂(μ_φ.map I.restrict) = 0 := by
      rw [integral_map I.measurable_restrict.aemeasurable L.continuous.aestronglyMeasurable]
      exact GS.centered u
    have hvar : Var[⇑L; μ_φ.map I.restrict] = 1 := by
      have hmem : MemLp (⇑L) 2 (μ_φ.map I.restrict) :=
        (memLp_map_measure_iff L.continuous.aestronglyMeasurable
          I.measurable_restrict.aemeasurable).mpr (memLp_two_coord GS u)
      rw [variance_eq_sub hmem, hmean, zero_pow (by norm_num), sub_zero,
        integral_map I.measurable_restrict.aemeasurable (L.continuous.pow 2).aestronglyMeasurable]
      have hcov1 : ∫ y : Heisenberg3 → ℝ, (y u) ^ 2 ∂μ_φ = 1 := by
        simp_rw [sq]; rw [GS.cov u u, inv_mul_cancel]
        have h1 : (1 : Heisenberg3) = Heisenberg3.Z ^ (0 : ℤ) := by simp
        rw [h1, heisRieszCov_Z_zpow, torusFourierCoeff_eq_fourier, neg_zero]
        simp
      exact hcov1
    rw [hmean, hvar, Real.toNNReal_one]
  -- Pick `δ > 0` from `Solenoid.exists_delta_discCondEntropy_lt`.
  obtain ⟨δ, hδ_pos, hδ⟩ := Solenoid.exists_delta_discCondEntropy_lt n hη
  -- Let `B = ⋃ i, (q ⁻¹' {i} \ interior (q ⁻¹' {i}))` (finite, hence `gaussianReal 0 1`-null).
  let B : Set ℝ := ⋃ i : Fin n, (q ⁻¹' {i}) \ interior (q ⁻¹' {i})
  have hB_fin : B.Finite := Set.finite_iUnion fun i => ordConnected_diff_interior_finite (hord i)
  have hB_null : gaussianReal 0 1 B = 0 := gaussianReal_zero_one_finite_null hB_fin
  -- By DCT along `ε_m = 1 / (m + 1)`, `((gaussianReal 0 1 × gaussianReal 0 1) {p | q p.1 ≠ q (p.1 + √ε_m p.2)}).toReal → 0`.
  let μ2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have : IsProbabilityMeasure μ2 := inferInstance
  let eps : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ)⁻¹
  let ind : ℕ → ℝ × ℝ → ℝ := fun m p =>
    if q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2) then 1 else 0
  have hind_meas : ∀ m, Measurable (ind m) := fun m => by
    have hset : MeasurableSet {p : ℝ × ℝ | q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2)} :=
      (measurableSet_eq_fun (hq.comp measurable_fst)
        (hq.comp (measurable_fst.add (measurable_const.mul measurable_snd)))).compl
    exact Measurable.ite hset measurable_const measurable_const
  have hind_bound : ∀ m, ∀ᵐ p ∂μ2, ‖ind m p‖ ≤ (1 : ℝ) := fun m => ae_of_all _ fun p => by
    dsimp only [ind]; split_ifs <;> norm_num
  have hae_notB : ∀ᵐ p : ℝ × ℝ ∂μ2, p.1 ∉ B := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬ p.1 ∉ B} = B ×ˢ Set.univ := by ext ⟨x, w⟩; simp
    rw [hset, Measure.prod_prod, hB_null, zero_mul]
  have hind_tend : ∀ᵐ p : ℝ × ℝ ∂μ2, Tendsto (fun m => ind m p) atTop (𝓝 0) := by
    filter_upwards [hae_notB] with p hp
    let i : Fin n := q p.1
    have hmem_int : p.1 ∈ interior (q ⁻¹' {i}) := by
      by_contra hnot
      exact hp (Set.mem_iUnion.mpr ⟨i, ⟨rfl, hnot⟩⟩)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p.1 hmem_int
    have hsqrt_tend : Tendsto (fun m : ℕ => Real.sqrt (eps m) * |p.2|) atTop (𝓝 0) := by
      have h1 : Tendsto eps atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun m => Real.sqrt (eps m)) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
      simpa using h2.mul_const |p.2|
    have hev : ∀ᶠ m in atTop, ind m p = 0 := by
      filter_upwards [hsqrt_tend.eventually (gt_mem_nhds hr_pos)] with m hm
      have hdist : dist (p.1 + Real.sqrt (eps m) * p.2) p.1 < r := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hm
      have hq_eq : q (p.1 + Real.sqrt (eps m) * p.2) = i :=
        interior_subset (hr_sub (Metric.mem_ball.mpr hdist))
      simp [ind, hq_eq, i]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hlim0 : Tendsto (fun m => ∫ p, ind m p ∂μ2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (hind_meas m).aestronglyMeasurable) (integrable_const 1) hind_bound hind_tend
    simpa using h
  obtain ⟨m, hm⟩ := (hlim0.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨eps m, by dsimp [eps]; positivity, ?_⟩
  refine hδ (μ_φ.prod (gaussianReal 0 1))
    (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt (eps m) * p.2))
    (hq.comp ((measurable_pi_apply u).comp measurable_fst))
    (hq.comp (((measurable_pi_apply u).comp measurable_fst).add (measurable_const.mul measurable_snd))) ?_
  -- Identify the disagreement probability under `μ_φ × N(0,1)` with `∫ ind m ∂μ2`.
  let map_u : (Heisenberg3 → ℝ) × ℝ → ℝ × ℝ := Prod.map (fun y => y u) id
  have hmap_u : MeasurePreserving map_u (μ_φ.prod (gaussianReal 0 1)) μ2 :=
    ⟨((measurable_pi_apply u).comp measurable_fst).prodMk measurable_snd, by
      dsimp only [map_u, μ2]
      rw [← Measure.map_prod_map μ_φ (gaussianReal 0 1) (measurable_pi_apply u) measurable_id,
        hu_law, Measure.map_id]⟩
  have hset_m : MeasurableSet {p : ℝ × ℝ | q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2)} :=
    (measurableSet_eq_fun (hq.comp measurable_fst)
      (hq.comp (measurable_fst.add (measurable_const.mul measurable_snd)))).compl
  have hpre : {p : (Heisenberg3 → ℝ) × ℝ | q (p.1 u) ≠ q (p.1 u + Real.sqrt (eps m) * p.2)} =
      map_u ⁻¹' {p : ℝ × ℝ | q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2)} := rfl
  rw [hpre, hmap_u.measure_preimage hset_m.nullMeasurableSet]
  have hint_eq : ∫ p, ind m p ∂μ2 =
      (μ2 {p : ℝ × ℝ | q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2)}).toReal := by
    have heq_ind : ind m = Set.indicator {p : ℝ × ℝ | q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2)} (fun _ => (1 : ℝ)) := by
      ext p; by_cases hp : q p.1 ≠ q (p.1 + Real.sqrt (eps m) * p.2) <;> simp [ind, hp]
    rw [heq_ind, integral_indicator_const (1 : ℝ) hset_m, smul_eq_mul, mul_one]; rfl
  rwa [← hint_eq]

set_option maxHeartbeats 600000 in
/-- Zero `Z`-entropy for any single-coordinate interval partition `q ∘ eval u`! -/
theorem folnerPartitionEntropy_Z_coord_interval_eq_zero
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (u : Heisenberg3) {n : ℕ} (q : ℝ → Fin n) (hq : Measurable q)
    (hord : ∀ i : Fin n, (q ⁻¹' {i}).OrdConnected) :
    folnerPartitionEntropy GS.toMPSystem
      (fun L : ℕ => (Finset.range L).image (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)))
      (fun y => q (y u)) = 0 := by
  have := GS.isProb
  let Fseq : ℕ → Finset Heisenberg3 :=
    fun L => (Finset.range L).image (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ))
  have hZ_inj : Function.Injective (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)) := by
    intro c₁ c₂ h
    dsimp only at h
    rw [Solenoid.heisenberg3_Z_zpow, Solenoid.heisenberg3_Z_zpow] at h
    have hc : (c₁ : ℤ) = (c₂ : ℤ) := congrArg Heisenberg3.c h
    exact_mod_cast hc
  have hcard : ∀ L : ℕ, (Fseq L).card = L := fun L => by
    dsimp only [Fseq]
    rw [Finset.card_image_of_injective _ hZ_inj, Finset.card_range]
  have hseq_nn : ∀ L : ℕ, 0 ≤ ((Fseq L).card : ℝ)⁻¹ *
      shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) := fun L => by
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    unfold shannonEntropy
    refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
    have hle : μ_φ ((joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) ⁻¹' {a}) ≤ 1 := by
      calc _ ≤ μ_φ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle |>.trans_eq ENNReal.toReal_one
  -- Prove `limsup ≤ η` for every `η > 0`, and `0 ≤ limsup`.
  have hle_eta : ∀ η : ℝ, 0 < η → folnerPartitionEntropy GS.toMPSystem Fseq (fun y => q (y u)) ≤ η := by
    intro η hη
    obtain ⟨ε, hε_pos, hcond_lt⟩ := exists_eps_discCondEntropy_lt GS u q hq hord (η / 2) (by positivity)
    -- Pick `δ > 0` such that `(1/2) * log((ε + δ) / ε) < η / 4`.
    let δ : ℝ := ε * (Real.exp (η / 2) - 1)
    have hδ_pos : 0 < δ := mul_pos hε_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
    have hlog_δ : (1 / 2 : ℝ) * Real.log ((ε + δ) / ε) = η / 4 := by
      have hdiv : (ε + δ) / ε = Real.exp (η / 2) := by
        dsimp [δ]; field_simp [hε_pos.ne']; ring
      rw [hdiv, Real.log_exp]; ring
    obtain ⟨K, b₀, hb₀⟩ := exists_negFreq_poly_L2_lt ν hsing hsym hreal ε hε_pos.le δ hδ_pos
    -- For every `L ≥ 1`, bound `((Fseq L).card)⁻¹ * H(joinOver Fseq L) ≤ (K / (2 L)) * log((1 + ε) / ε) + η / 4 + η / 2`.
    have hev_le : ∀ᶠ L : ℕ in atTop,
        ((Fseq L).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) ≤ η := by
      let C₀ : ℝ := (K : ℝ) * Real.log ((1 + ε) / ε)
      have hC₀_nn : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg K)
        (Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith)))
      obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 * C₀ / η)
      filter_upwards [eventually_ge_atTop (max 1 L₀)] with L hL
      have hL1 : 1 ≤ L := le_trans (le_max_left 1 L₀) hL
      have hLL₀ : L₀ ≤ L := le_trans (le_max_right 1 L₀) hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      obtain ⟨d, hd_ge, hd_le, hd_poly, hbound⟩ := gaussian_Z_block_entropy_bound hsym hreal GS u q hq ε hε_pos L
      have hterm_le : ∀ k : Fin L,
          Real.log (d k / ε) ≤ if k.1 < K then Real.log ((1 + ε) / ε) else Real.log ((ε + δ) / ε) := by
        intro k
        split_ifs with hk
        · exact Real.log_le_log (div_pos (lt_of_lt_of_le hε_pos (hd_ge k)) hε_pos)
            (div_le_div_of_nonneg_right (hd_le k) hε_pos.le)
        · have hkK : K ≤ k.1 := not_lt.mp hk
          let a : Fin k.1 → ℝ := fun l => if h : l.1 < K then b₀ ⟨l.1, h⟩ else 0
          have ha_sum : ∀ θ : AddCircle (1 : ℝ),
              (∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) =
              ∑ l : Fin K, (b₀ l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ := fun θ => by
            have hsub : (∑ l : Fin k.1, (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ) =
                ∑ l ∈ Finset.univ.filter (fun l : Fin k.1 => l.1 < K),
                  (a l : ℂ) * AddCircle.fourier (-(l.1 + 1 : ℤ)) θ := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                simp [a, hl]
            rw [hsub]
            symm
            refine Finset.sum_bij (fun (l : Fin K) _ => (⟨l.1, lt_of_lt_of_le l.2 hkK⟩ : Fin k.1))
              ?_ ?_ ?_ ?_
            · intro l _; simp [l.2]
            · intro l₁ _ l₂ _ h; exact Fin.ext (congrArg (@Fin.val k.1) h)
            · intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact ⟨⟨l.1, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro l _; simp [a, l.2]
          have hdk_lt : d k ≤ ε + δ := by
            have h1 := hd_poly k a
            simp_rw [ha_sum] at h1
            exact h1.trans hb₀.le
          exact Real.log_le_log (div_pos (lt_of_lt_of_le hε_pos (hd_ge k)) hε_pos)
            (div_le_div_of_nonneg_right hdk_lt hε_pos.le)
      have hsum_log : ∑ k : Fin L, Real.log (d k / ε) ≤
          C₀ + (L : ℝ) * Real.log ((ε + δ) / ε) := by
        have h1 : ∑ k : Fin L, Real.log (d k / ε) ≤
            ∑ k : Fin L, (if k.1 < K then Real.log ((1 + ε) / ε) else Real.log ((ε + δ) / ε)) :=
          Finset.sum_le_sum fun k _ => hterm_le k
        have hlog1_nn : 0 ≤ Real.log ((1 + ε) / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith))
        have hlog2_nn : 0 ≤ Real.log ((ε + δ) / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith))
        have h2 : ∑ k : Fin L, (if k.1 < K then Real.log ((1 + ε) / ε) else Real.log ((ε + δ) / ε)) ≤
            ∑ k : Fin L, ((if k.1 < K then Real.log ((1 + ε) / ε) else 0) + Real.log ((ε + δ) / ε)) :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> linarith
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h3 : (∑ k : Fin L, if k.1 < K then Real.log ((1 + ε) / ε) else 0) ≤ C₀ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (Finset.univ.filter (fun k : Fin L => k.1 < K)).card ≤ K := by
            have hsub : (Finset.univ.filter (fun k : Fin L => k.1 < K)).image Fin.val ⊆ Finset.range K := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            calc (Finset.univ.filter (fun k : Fin L => k.1 < K)).card
                = ((Finset.univ.filter (fun k : Fin L => k.1 < K)).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range K).card := Finset.card_le_card hsub
              _ = K := Finset.card_range K
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog1_nn
        linarith
      rw [hcard L]
      have hdiv : ((L : ℝ))⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) ≤
          C₀ / (2 * (L : ℝ)) + (1 / 2 : ℝ) * Real.log ((ε + δ) / ε) +
          discCondEntropy (μ_φ.prod (gaussianReal 0 1))
            (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
        have h1 : shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) ≤
            (1 / 2 : ℝ) * (C₀ + (L : ℝ) * Real.log ((ε + δ) / ε)) +
            (L : ℝ) * discCondEntropy (μ_φ.prod (gaussianReal 0 1))
              (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
        have hsimp : ((L : ℝ))⁻¹ * ((1 / 2 : ℝ) * (C₀ + (L : ℝ) * Real.log ((ε + δ) / ε)) +
            (L : ℝ) * discCondEntropy (μ_φ.prod (gaussianReal 0 1))
              (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2))) =
            C₀ / (2 * (L : ℝ)) + (1 / 2 : ℝ) * Real.log ((ε + δ) / ε) +
            discCondEntropy (μ_φ.prod (gaussianReal 0 1))
              (fun p => q (p.1 u)) (fun p => q (p.1 u + Real.sqrt ε * p.2)) := by
          field_simp [hL_pos.ne']
        linarith
      have hC_small : C₀ / (2 * (L : ℝ)) < η / 4 := by
        have hL_gt : 2 * C₀ / η < (L : ℝ) := lt_of_lt_of_le hL₀ (Nat.cast_le.mpr hLL₀)
        have h2C : 2 * C₀ < (L : ℝ) * η := (div_lt_iff₀ hη).mp hL_gt
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hdiv, hC_small, hlog_δ, hcond_lt]
    unfold folnerPartitionEntropy
    exact le_of_eq_of_le
      (limsup_congr (Eventually.of_forall fun L =>
        congrArg (((Fseq L).card : ℝ)⁻¹ * ·) (Solenoid.shannonEntropy_fintype_congr _ _ _ _)))
      (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hseq_nn) hev_le)
  have hge0 : 0 ≤ folnerPartitionEntropy GS.toMPSystem Fseq (fun y => q (y u)) := by
    unfold folnerPartitionEntropy
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have : IsEmpty (Heisenberg3 → ℝ) := ⟨fun y => Fin.elim0 (q (y u))⟩
      have h1 : μ_φ Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr this, measure_empty]
      have h2 : (0 : ℝ≥0∞) = 1 := h1.symm.trans measure_univ
      exact zero_ne_one h2
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hbd : IsBoundedUnder (· ≤ ·) atTop
        (fun L : ℕ => ((Fseq L).card : ℝ)⁻¹ *
          shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u)))) := by
      refine ⟨Real.log n, eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
      change ((Fseq L).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u))) ≤ Real.log n
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hlog := Solenoid.shannonEntropy_le_log_card μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u)))
        (fun a => (measurable_joinOver GS.toMPSystem (Fseq L) (hq.comp (measurable_pi_apply u))) (measurableSet_singleton a))
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcard L, Nat.cast_pow, Real.log_pow] at hlog
      rw [hcard L]
      calc ((L : ℝ))⁻¹ * _ ≤ ((L : ℝ))⁻¹ * ((L : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hL_pos.le)
        _ = Real.log n := inv_mul_cancel_left₀ hL_pos.ne' _
    have hle_lim : 0 ≤ limsup (fun L : ℕ => ((Fseq L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq L) (fun y => q (y u)))) atTop :=
      le_limsup_of_le hbd (fun b hb => by obtain ⟨L, hL⟩ := hb.exists; exact (hseq_nn L).trans hL)
    exact le_of_le_of_eq hle_lim
      (limsup_congr (Eventually.of_forall fun L =>
        congrArg (((Fseq L).card : ℝ)⁻¹ * ·) (Solenoid.shannonEntropy_fintype_congr _ _ _ _)))
  refine le_antisymm ?_ hge0
  by_contra hgt
  push Not at hgt
  have hhalf := hle_eta (folnerPartitionEntropy GS.toMPSystem Fseq (fun y => q (y u)) / 2) (by linarith)
  linarith

end NilpotentGowers.Proofs.GaussianSepSzego
