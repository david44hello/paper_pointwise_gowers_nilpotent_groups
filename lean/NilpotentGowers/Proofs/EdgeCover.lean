-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Witnesses
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace NilpotentGowers.Proofs.EdgeCover

/-! ## Gaussian linear-form moments, characteristic functions, and centered exponentials -/

theorem hasGaussianLaw_coord {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (u : G) :
    HasGaussianLaw (fun y : G → ℝ => y u) μ :=
  GS.isGaussian.hasGaussianLaw_eval u

theorem memLp_two_coord {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (u : G) :
    MemLp (fun y : G → ℝ => y u) 2 μ :=
  (hasGaussianLaw_coord GS u).memLp_two

theorem integrable_coord {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (u : G) :
    Integrable (fun y : G → ℝ => y u) μ :=
  (hasGaussianLaw_coord GS u).integrable

theorem integrable_mul_coord {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (u v : G) :
    Integrable (fun y : G → ℝ => y u * y v) μ :=
  (memLp_two_coord GS u).integrable_mul (memLp_two_coord GS v)

/-- Any finite real linear combination of coordinates of a stationary Gaussian system has a
centered real Gaussian law. -/
theorem hasGaussianLaw_linearComb {G ι : Type*} [Group G] [Fintype ι]
    {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (c : ι → ℝ) (u : ι → G) :
    HasGaussianLaw (fun y : G → ℝ => ∑ i : ι, c i * y (u i)) μ := by
  classical
  let J : Finset G := Finset.univ.image u
  let L : (J → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
      ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩
  have hmap : HasGaussianLaw (fun y : G → ℝ => L (J.restrict (fun w => y w))) μ :=
    (GS.isGaussian.hasGaussianLaw J).map_fun L
  convert hmap using 1
  ext y
  simp [L, Finset.restrict_def, smul_eq_mul]

theorem integral_linearComb_eq_zero {G ι : Type*} [Group G] [Fintype ι]
    {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (c : ι → ℝ) (u : ι → G) :
    ∫ y, (∑ i : ι, c i * y (u i)) ∂μ = 0 := by
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, GS.centered (u i), mul_zero]
  · intro i _
    exact (integrable_coord GS (u i)).const_mul (c i)

theorem integral_exp_I_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z μ) (hmean : ∫ ω, Z ω ∂μ = 0) :
    ∫ ω, Complex.exp (Complex.I * (Z ω : ℂ)) ∂μ =
      (Real.exp (-(∫ ω, (Z ω) ^ 2 ∂μ) / 2) : ℂ) := by
  have hchar := hZ.charFun_map_eq (1 : ℝ)
  have hinner : (fun ω => ⟪(1 : ℝ), Z ω⟫) = Z := by
    ext ω
    simp
  rw [hinner, hmean, variance_of_integral_eq_zero hZ.aemeasurable hmean] at hchar
  have hmap : charFun (μ.map Z) (1 : ℝ) = ∫ ω, Complex.exp (Complex.I * (Z ω : ℂ)) ∂μ := by
    rw [charFun_apply_real]
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I))
        (μ.map Z) := by
      fun_prop
    rw [integral_map hZ.aemeasurable hmeas]
    congr 1
    ext ω
    congr 1
    push_cast
    ring
  rw [← hmap, hchar]
  have harg : ((0 : ℝ) : ℂ) * Complex.I - ((∫ ω, Z ω ^ 2 ∂μ : ℝ) : ℂ) / 2 =
      ((-(∫ ω, Z ω ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.ofReal_exp]

theorem measurable_centeredGaussianExp {G : Type*} [Group G] (μ : Measure (G → ℝ))
    (F : Finset G) (t : F → ℝ) :
    Measurable (centeredGaussianExp μ F t) := by
  unfold centeredGaussianExp
  have hW : Measurable (fun z : G → ℝ => ∑ u : F, t u * z u.1) := by
    refine Finset.measurable_sum Finset.univ fun u _ => ?_
    exact measurable_const.mul (measurable_pi_apply u.1)
  exact measurable_const.mul ((Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hW))).sub measurable_const)

theorem norm_centeredGaussianExp_le_one {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] (F : Finset G) (t : F → ℝ) (y : G → ℝ) :
    ‖centeredGaussianExp μ F t y‖ ≤ 1 := by
  unfold centeredGaussianExp
  have h1 : ∀ z : G → ℝ,
      ‖Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ))‖ = 1 := by
    intro z
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖∫ z, Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ)) ∂μ‖ ≤ 1 := by
    calc ‖∫ z, Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ)) ∂μ‖
        ≤ ∫ z, ‖Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ _ : G → ℝ, (1 : ℝ) ∂μ := by simp_rw [h1]
      _ = 1 := by simp
  calc ‖(2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((∑ u : F, t u * y u.1 : ℝ) : ℂ)) -
          ∫ z, Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ)) ∂μ)‖
      = (2 : ℝ)⁻¹ * ‖Complex.exp (Complex.I * ((∑ u : F, t u * y u.1 : ℝ) : ℂ)) -
          ∫ z, Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ)) ∂μ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
    _ ≤ (2 : ℝ)⁻¹ * (‖Complex.exp (Complex.I * ((∑ u : F, t u * y u.1 : ℝ) : ℂ))‖ +
          ‖∫ z, Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ)) ∂μ‖) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by
        rw [h1 y]
        gcongr
    _ = 1 := by norm_num

theorem integral_centeredGaussianExp_eq_zero {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] (F : Finset G) (t : F → ℝ) :
    ∫ y, centeredGaussianExp μ F t y ∂μ = 0 := by
  unfold centeredGaussianExp
  let E : (G → ℝ) → ℂ := fun z => Complex.exp (Complex.I * ((∑ u : F, t u * z u.1 : ℝ) : ℂ))
  have hEm : Measurable E := by
    have hW : Measurable (fun z : G → ℝ => ∑ u : F, t u * z u.1) :=
      Finset.measurable_sum Finset.univ fun u _ => measurable_const.mul (measurable_pi_apply u.1)
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hW))
  have hEi : Integrable E μ := by
    refine Integrable.of_bound hEm.aestronglyMeasurable 1 (ae_of_all μ fun z => ?_)
    dsimp [E]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  change ∫ y, (2 : ℂ)⁻¹ * (E y - ∫ z, E z ∂μ) ∂μ = 0
  rw [integral_const_mul, integral_sub hEi (integrable_const _), integral_const]
  simp

/-- Exact covariance expansion for shifted Gaussian linear forms. -/
theorem shifted_linearForm_cov_eq {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) (F : Finset G) (t : F → ℝ) (g₁ g₂ : G) :
    ∫ y, (∑ u : F, t u * y (g₁⁻¹ * u.1)) * (∑ v : F, t v * y (g₂⁻¹ * v.1)) ∂μ =
      ∑ u : F, ∑ v : F, t u * t v * φ (u.1⁻¹ * (g₁ * g₂⁻¹) * v.1) := by
  have hexp : ∀ y : G → ℝ,
      (∑ u : F, t u * y (g₁⁻¹ * u.1)) * (∑ v : F, t v * y (g₂⁻¹ * v.1)) =
        ∑ u : F, ∑ v : F, (t u * t v) * (y (g₁⁻¹ * u.1) * y (g₂⁻¹ * v.1)) := by
    intro y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_const_mul, GS.cov]
      have hgrp : (g₁⁻¹ * u.1)⁻¹ * (g₂⁻¹ * v.1) = u.1⁻¹ * (g₁ * g₂⁻¹) * v.1 := by
        group
      rw [hgrp]
    · intro v _
      exact (integrable_mul_coord GS _ _).const_mul _
  · intro u _
    refine integrable_finsetSum _ fun v _ => ?_
    exact (integrable_mul_coord GS _ _).const_mul _

/-! ## Combinatorial and analytic helpers for Lemma 15 -/

private abbrev OrderedEdge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (OrderedEdge n) :=
  Finset.univ.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S

private def vertsOf {n : ℕ} (E : Finset (OrderedEdge n)) : Finset (Fin n) :=
  E.biUnion fun e => {e.1.1, e.1.2}

private lemma sub_edgesIn_iff {n : ℕ} {E : Finset (OrderedEdge n)} {S : Finset (Fin n)} :
    E ⊆ edgesIn S ↔ vertsOf E ⊆ S := by
  simp only [edgesIn, vertsOf, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h v ⟨e, heE, hv⟩
    rcases hv with rfl | rfl
    · exact (h heE).1
    · exact (h heE).2
  · intro h e heE
    exact ⟨h ⟨e, heE, Or.inl rfl⟩, h ⟨e, heE, Or.inr rfl⟩⟩

private lemma alternating_supersets_sum {n : ℕ} (V0 : Finset (Fin n)) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => V0 ⊆ S),
      (-1 : ℝ) ^ (n - S.card) =
      if V0 = Finset.univ then 1 else 0 := by
  let U : Finset (Fin n) := Finset.univ \ V0
  have hbij :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => V0 ⊆ S),
        (-1 : ℝ) ^ (n - S.card) =
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) := by
    refine Finset.sum_bij (fun S _ => S \ V0) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl V0)
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨V0 ∪ T, ?_, ?_⟩
      · simp
      · have hdisj : Disjoint V0 T :=
          Disjoint.mono_right hT disjoint_sdiff_self_right
        exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hcardU : U.card = n - V0.card := by
        dsimp [U]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ V0),
          Finset.card_univ, Fintype.card_fin]
      have hcardT : (S \ V0).card = S.card - V0.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
      have hScard : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hVcard : V0.card ≤ S.card := Finset.card_le_card hS
      have hsub : n - S.card = U.card - (S \ V0).card := by omega
      rw [hsub]
  rw [hbij]
  have hprod :
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) = (0 : ℝ) ^ U.card := by
    have h1 : ((1 : ℝ) + (-1 : ℝ)) ^ U.card =
        ∑ T ∈ U.powerset, (∏ _ ∈ T, (1 : ℝ)) * (∏ _ ∈ U \ T, (-1 : ℝ)) := by
      rw [← Finset.prod_const, Finset.prod_add]
    have h0 : (1 : ℝ) + (-1 : ℝ) = 0 := by ring
    rw [h0] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    have hcd : (U \ T).card = U.card - T.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT]
    simp [hcd]
  rw [hprod]
  by_cases hV : V0 = Finset.univ
  · have hU0 : U.card = 0 := by simp [U, hV]
    simp [hV, hU0]
  · have hUne : U.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hV (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    have hUpos : U.card ≠ 0 := Finset.card_ne_zero.mpr hUne
    simp [hV, zero_pow hUpos]

private lemma edgeCover_card_ge {m : ℕ} {E : Finset (OrderedEdge (2 * m))}
    (hcov : vertsOf E = Finset.univ) :
    m ≤ E.card := by
  have h1 : 2 * m = (vertsOf E).card := by
    rw [hcov, Finset.card_univ, Fintype.card_fin]
  have h2 : (vertsOf E).card ≤ ∑ e ∈ E, ({e.1.1, e.1.2} : Finset (Fin (2 * m))).card :=
    Finset.card_biUnion_le
  have h3 : ∑ e ∈ E, ({e.1.1, e.1.2} : Finset (Fin (2 * m))).card ≤ ∑ _ ∈ E, 2 := by
    refine Finset.sum_le_sum fun e _ => ?_
    exact (Finset.card_insert_le e.1.1 {e.1.2}).trans (by simp)
  have h4 : ∑ _ ∈ E, 2 = 2 * E.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma card_orderedEdge_le_sq (n : ℕ) :
    Fintype.card (OrderedEdge n) ≤ n ^ 2 := by
  calc Fintype.card (OrderedEdge n)
      ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
    _ = n * n := by simp
    _ = n ^ 2 := (sq n).symm

private lemma abs_exp_sub_one_le (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  by_cases hx : 0 ≤ x
  · have hexp : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg (sub_nonneg.mpr hexp), abs_of_nonneg hx]
    have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have h2 : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · have hx' : x < 0 := lt_of_not_ge hx
    have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx'.le
    rw [abs_of_nonpos (sub_nonpos.mpr hexp), abs_of_neg hx']
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : -(Real.exp x - 1) ≤ -x := by linarith
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    calc -(Real.exp x - 1) ≤ -x := h2
      _ = 1 * (-x) := (one_mul _).symm
      _ ≤ Real.exp (-x) * (-x) := mul_le_mul_of_nonneg_right h3 (by linarith)

private lemma exp_delta_pow_le {m k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hkm : m ≤ k)
    (hk : k ≤ (2 * m) ^ 2) :
    (Real.exp δ * δ) ^ k ≤ (Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hr : r ≤ (2 * m) ^ 2 := by omega
  have hexp1 : (Real.exp δ) ^ (m + r) ≤ (Real.exp δ) ^ ((2 * m) ^ 2) :=
    pow_le_pow_right₀ (Real.one_le_exp hδ0) hk
  have hδr : δ ^ r ≤ (Real.exp δ) ^ ((2 * m) ^ 2) := by
    by_cases hδ1 : δ ≤ 1
    · calc δ ^ r ≤ 1 := pow_le_one₀ hδ0 hδ1
        _ ≤ (Real.exp δ) ^ ((2 * m) ^ 2) := one_le_pow₀ (Real.one_le_exp hδ0)
    · have hδ1' : 1 < δ := lt_of_not_ge hδ1
      have hle : δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      calc δ ^ r ≤ (Real.exp δ) ^ r := pow_le_pow_left₀ hδ0 hle r
        _ ≤ (Real.exp δ) ^ ((2 * m) ^ 2) := pow_le_pow_right₀ (Real.one_le_exp hδ0) hr
  calc (Real.exp δ * δ) ^ (m + r)
      = ((Real.exp δ) ^ (m + r) * δ ^ r) * δ ^ m := by
        rw [mul_pow, pow_add]
        ring
    _ ≤ ((Real.exp δ) ^ ((2 * m) ^ 2) * (Real.exp δ) ^ ((2 * m) ^ 2)) * δ ^ m := by
        gcongr
    _ = (Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := by
        rw [← mul_pow, ← Real.exp_add, ← two_mul]

private lemma sum_sq_linear_split {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ v ∈ S, f v) ^ 2 =
      (∑ v ∈ S, (f v) ^ 2) + 2 * ∑ e ∈ edgesIn S, f e.1.1 * f e.1.2 := by
  rw [sq, Finset.sum_mul]
  have hsplit : ∀ u ∈ S,
      f u * (∑ v ∈ S, f v) =
        (f u) ^ 2 + (∑ v ∈ S.filter (fun v => u < v), f u * f v) +
          (∑ v ∈ S.filter (fun v => v < u), f u * f v) := by
    intro u hu
    rw [Finset.mul_sum]
    have h1 : ∑ v ∈ S, f u * f v =
        (f u * f u) + ∑ v ∈ S.erase u, f u * f v :=
      (Finset.add_sum_erase S (fun v => f u * f v) hu).symm
    rw [h1, sq]
    have h2 : S.erase u = (S.filter fun v => u < v) ∪ (S.filter fun v => v < u) := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hvS⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hvS, hlt⟩
        · exact Or.inl ⟨hvS, hgt⟩
      · rintro (⟨hvS, hlt⟩ | ⟨hvS, hlt⟩)
        · exact ⟨ne_of_gt hlt, hvS⟩
        · exact ⟨ne_of_lt hlt, hvS⟩
    have hdisj : Disjoint (S.filter fun v => u < v) (S.filter fun v => v < u) := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact lt_asymm h1 h2
    rw [h2, Finset.sum_union hdisj, add_assoc]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsymm :
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v => v < u), f u * f v) =
        ∑ u ∈ S, ∑ v ∈ S.filter (fun v => u < v), f u * f v := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Sigma.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      cases eq_of_heq h2
      rfl
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨⟨v, u⟩, ⟨hp.2.1, hp.1, hp.2.2⟩, rfl⟩
    · rintro ⟨u, v⟩ _
      exact mul_comm (f u) (f v)
  have hedges :
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v => u < v), f u * f v) =
        ∑ e ∈ edgesIn S, f e.1.1 * f e.1.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp => ⟨(p.1, p.2), by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        exact hp.2.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, edgesIn, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · intro e he
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e.1.1, e.1.2⟩, by simp [he.1, he.2, e.2], by ext <;> rfl⟩
    · rintro ⟨u, v⟩ _
      rfl
  rw [hsymm, hedges]
  ring

/-! ## Proof of Lemma 15 (`lem_edgecover`) -/

/-- Lemma 15: Exact Gaussian edge-cover bound (eq. (37)): for a stationary real Gaussian action
of `G`, finite `F ⊂ G`, `t : F → ℝ`, index set `V` of even cardinality `2m` (`m ≥ 1`), sign map
`σ : V → Bool`, shifts `g : V → G`, and maximum off-diagonal covariance `δ`, the `2m`-fold
correlation of `ẽ_t` is bounded by `(2 e^{2δ})^{|V|^2} δ^{|V|/2}`. -/
theorem lem_edgecover {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ)
    (F : Finset G) (t : F → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (σ : Fin (2 * m) → Bool) (g : Fin (2 * m) → G)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ v v' : Fin (2 * m), v ≠ v' →
      |∫ y, (∑ u : F, t u * y ((g v)⁻¹ * u.1)) * (∑ u : F, t u * y ((g v')⁻¹ * u.1)) ∂μ| ≤ δ) :
    ‖∫ y, (∏ v : Fin (2 * m),
      conjPow (if σ v then 1 else 0)
        (centeredGaussianExp μ F t (GS.toMPSystem.act (g v) y))) ∂μ‖ ≤
      (2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := by
  have _ := hm
  have : IsProbabilityMeasure μ := GS.isProb
  let W : (G → ℝ) → ℝ := fun z => ∑ u : F, t u * z u.1
  let Wv : Fin (2 * m) → (G → ℝ) → ℝ := fun v y => ∑ u : F, t u * y ((g v)⁻¹ * u.1)
  let s : Fin (2 * m) → ℝ := fun v => if σ v then -1 else 1
  have hs_sq : ∀ v : Fin (2 * m), (s v) ^ 2 = 1 := by
    intro v; dsimp [s]; cases σ v <;> norm_num
  have hs_abs : ∀ v : Fin (2 * m), |s v| = 1 := by
    intro v; dsimp [s]; cases σ v <;> norm_num
  have hW_gauss : HasGaussianLaw W μ :=
    hasGaussianLaw_linearComb GS t (fun u : F => u.1)
  have hW_mean : ∫ z, W z ∂μ = 0 :=
    integral_linearComb_eq_zero GS t (fun u : F => u.1)
  let σW2 : ℝ := ∫ z, (W z) ^ 2 ∂μ
  let cW : ℝ := Real.exp (-σW2 / 2)
  have hcW_nonneg : 0 ≤ cW := (Real.exp_pos _).le
  have hcW_le_one : cW ≤ 1 := by
    have hσW2_nonneg : 0 ≤ σW2 := integral_nonneg fun z => sq_nonneg (W z)
    dsimp [cW]
    rw [Real.exp_le_one_iff]
    linarith
  have hcW_eq : ∫ z, Complex.exp (Complex.I * (W z : ℂ)) ∂μ = (cW : ℂ) :=
    integral_exp_I_of_hasGaussianLaw hW_gauss hW_mean
  have hWv_sq : ∀ v : Fin (2 * m), ∫ y, (Wv v y) ^ 2 ∂μ = σW2 := by
    intro v
    have h1 : ∫ y, (Wv v y) ^ 2 ∂μ = ∫ y, Wv v y * Wv v y ∂μ := by
      simp_rw [sq]
    have h2 : σW2 = ∫ z, (∑ u : F, t u * z ((1 : G)⁻¹ * u.1)) *
        (∑ u : F, t u * z ((1 : G)⁻¹ * u.1)) ∂μ := by
      dsimp [σW2, W]
      simp_rw [sq, inv_one, one_mul]
    rw [h1, h2, shifted_linearForm_cov_eq GS F t (g v) (g v),
      shifted_linearForm_cov_eq GS F t 1 1]
    simp
  have hWv_memLp : ∀ v : Fin (2 * m), MemLp (Wv v) 2 μ := fun v =>
    (hasGaussianLaw_linearComb GS t (fun u : F => (g v)⁻¹ * u.1)).memLp_two
  have hWv_mul_int : ∀ u v : Fin (2 * m), Integrable (fun y => Wv u y * Wv v y) μ := fun u v =>
    (hWv_memLp u).integrable_mul (hWv_memLp v)
  have hfactor : ∀ (v : Fin (2 * m)) (y : G → ℝ),
      conjPow (if σ v then 1 else 0) (centeredGaussianExp μ F t (GS.toMPSystem.act (g v) y)) =
        (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((s v * Wv v y : ℝ) : ℂ)) - (cW : ℂ)) := by
    intro v y
    change conjPow (if σ v then 1 else 0)
      ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (Wv v y : ℂ)) -
        ∫ z, Complex.exp (Complex.I * (W z : ℂ)) ∂μ)) = _
    rw [hcW_eq]
    dsimp [conjPow, s]
    cases hσ : σ v
    · simp
    · simp only [↓reduceIte, Nat.not_even_one, map_mul, map_inv₀, map_ofNat, map_sub,
        Complex.conj_ofReal, ← Complex.exp_conj]
      congr 1
      congr 1
      congr 1
      simp only [Complex.conj_I]
      push_cast
      ring
  simp_rw [hfactor]
  have hprod_expand : ∀ y : G → ℝ,
      (∏ v : Fin (2 * m),
        ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((s v * Wv v y : ℝ) : ℂ)) - (cW : ℂ)))) =
        ((2 : ℂ)⁻¹) ^ (2 * m) *
          ∑ S ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
            ((-1 : ℂ) ^ (2 * m - S.card) * (cW : ℂ) ^ (2 * m - S.card)) *
              Complex.exp (Complex.I * ((∑ v ∈ S, s v * Wv v y : ℝ) : ℂ)) := by
    intro y
    rw [Finset.prod_mul_distrib]
    have hpow2 : (∏ _ : Fin (2 * m), (2 : ℂ)⁻¹) = ((2 : ℂ)⁻¹) ^ (2 * m) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow2]
    congr 1
    have hsub_eq : ∀ v : Fin (2 * m),
        Complex.exp (Complex.I * ((s v * Wv v y : ℝ) : ℂ)) - (cW : ℂ) =
          Complex.exp (Complex.I * ((s v * Wv v y : ℝ) : ℂ)) + (-(cW : ℂ)) :=
      fun _ => sub_eq_add_neg _ _
    simp_rw [hsub_eq]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : (∏ v ∈ S, Complex.exp (Complex.I * ((s v * Wv v y : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((∑ v ∈ S, s v * Wv v y : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    have hcard_sdiff : ((Finset.univ : Finset (Fin (2 * m))) \ S).card = 2 * m - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    have h2 : (∏ _ ∈ (Finset.univ : Finset (Fin (2 * m))) \ S, (-(cW : ℂ))) =
        (-1 : ℂ) ^ (2 * m - S.card) * (cW : ℂ) ^ (2 * m - S.card) := by
      rw [Finset.prod_const, hcard_sdiff]
      have hneg : (-(cW : ℂ)) = (-1 : ℂ) * (cW : ℂ) := by ring
      rw [hneg, mul_pow]
    rw [h1, h2, mul_comm]
  simp_rw [hprod_expand]
  rw [integral_const_mul, integral_finsetSum]
  swap
  · intro S _
    have hZS_meas : Measurable (fun y : G → ℝ =>
        Complex.exp (Complex.I * ((∑ v ∈ S, s v * Wv v y : ℝ) : ℂ))) := by
      have hlin : Measurable (fun y : G → ℝ => ∑ v ∈ S, s v * Wv v y) := by
        refine Finset.measurable_sum S fun v _ => measurable_const.mul ?_
        exact Finset.measurable_sum Finset.univ fun u _ =>
          measurable_const.mul (measurable_pi_apply _)
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hlin))
    refine (Integrable.of_bound hZS_meas.aestronglyMeasurable 1 (ae_of_all μ fun y => ?_)).const_mul _
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let covEdge : OrderedEdge (2 * m) → ℝ :=
    fun e => s e.1.1 * s e.1.2 * ∫ y, Wv e.1.1 y * Wv e.1.2 y ∂μ
  let aEdge : OrderedEdge (2 * m) → ℝ :=
    fun e => Real.exp (-covEdge e) - 1
  have hcharS : ∀ S : Finset (Fin (2 * m)),
      ∫ y, Complex.exp (Complex.I * ((∑ v ∈ S, s v * Wv v y : ℝ) : ℂ)) ∂μ =
        ((cW ^ S.card * ∏ e ∈ edgesIn S, (1 + aEdge e) : ℝ) : ℂ) := by
    intro S
    let idx := { v : Fin (2 * m) // v ∈ S } × F
    let coeff : idx → ℝ := fun p => s p.1.1 * t p.2
    let pt : idx → G := fun p => (g p.1.1)⁻¹ * p.2.1
    have hZS_eq : (fun y : G → ℝ => ∑ v ∈ S, s v * Wv v y) =
        (fun y : G → ℝ => ∑ p : idx, coeff p * y (pt p)) := by
      ext y
      dsimp [idx, coeff, pt, Wv]
      rw [Fintype.sum_prod_type]
      rw [← S.sum_attach]
      change ∑ v ∈ S.attach, s v.1 * ∑ u : F, t u * y ((g v.1)⁻¹ * u.1) =
        ∑ v ∈ (Finset.univ : Finset { v : Fin (2 * m) // v ∈ S }),
          ∑ u : F, (s v.1 * t u) * y ((g v.1)⁻¹ * u.1)
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    have hZS_gauss : HasGaussianLaw (fun y : G → ℝ => ∑ v ∈ S, s v * Wv v y) μ := by
      rw [hZS_eq]
      exact hasGaussianLaw_linearComb GS coeff pt
    have hZS_mean : ∫ y, (∑ v ∈ S, s v * Wv v y) ∂μ = 0 := by
      rw [hZS_eq]
      exact integral_linearComb_eq_zero GS coeff pt
    rw [integral_exp_I_of_hasGaussianLaw hZS_gauss hZS_mean]
    congr 1
    have hsq_int :
        ∫ y, (∑ v ∈ S, s v * Wv v y) ^ 2 ∂μ =
          (S.card : ℝ) * σW2 + 2 * ∑ e ∈ edgesIn S, covEdge e := by
      have hpt : ∀ y : G → ℝ,
          (∑ v ∈ S, s v * Wv v y) ^ 2 =
            (∑ v ∈ S, (s v) ^ 2 * (Wv v y) ^ 2) +
              2 * ∑ e ∈ edgesIn S, (s e.1.1 * s e.1.2) * (Wv e.1.1 y * Wv e.1.2 y) := by
        intro y
        rw [sum_sq_linear_split S (fun v => s v * Wv v y)]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => by ring
        · congr 1
          refine Finset.sum_congr rfl fun e _ => by ring
      simp_rw [hpt, hs_sq, one_mul]
      have hint1 : Integrable (fun y => ∑ v ∈ S, (Wv v y) ^ 2) μ := by
        refine integrable_finsetSum S fun v _ => ?_
        simpa [sq] using hWv_mul_int v v
      have hint2 : Integrable (fun y =>
          2 * ∑ e ∈ edgesIn S, (s e.1.1 * s e.1.2) * (Wv e.1.1 y * Wv e.1.2 y)) μ := by
        refine (integrable_finsetSum (edgesIn S) fun e _ => ?_).const_mul 2
        exact (hWv_mul_int e.1.1 e.1.2).const_mul _
      rw [integral_add hint1 hint2, integral_finsetSum S (fun v _ => by simpa [sq] using hWv_mul_int v v)]
      simp_rw [hWv_sq]
      rw [Finset.sum_const, nsmul_eq_mul, integral_const_mul,
        integral_finsetSum (edgesIn S) (fun e _ => (hWv_mul_int e.1.1 e.1.2).const_mul _)]
      congr 2
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_const_mul]
    rw [hsq_int]
    have hexp_split :
        -(((S.card : ℝ) * σW2 + 2 * ∑ e ∈ edgesIn S, covEdge e)) / 2 =
          (S.card : ℝ) * (-σW2 / 2) + ∑ e ∈ edgesIn S, (-covEdge e) := by
      rw [Finset.sum_neg_distrib]
      ring
    rw [hexp_split, Real.exp_add]
    congr 1
    · rw [← Real.exp_natCast_mul]
    · rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp [aEdge]
      ring
  have hsum_real :
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
        ∫ y, ((-1 : ℂ) ^ (2 * m - S.card) * (cW : ℂ) ^ (2 * m - S.card)) *
          Complex.exp (Complex.I * ((∑ v ∈ S, s v * Wv v y : ℝ) : ℂ)) ∂μ) =
      ((cW ^ (2 * m) *
        ∑ S : Finset (Fin (2 * m)), (-1 : ℝ) ^ (2 * m - S.card) *
          ∏ e ∈ edgesIn S, (1 + aEdge e) : ℝ) : ℂ) := by
    have hpowuniv : (Finset.univ : Finset (Fin (2 * m))).powerset =
        (Finset.univ : Finset (Finset (Fin (2 * m)))) := by
      ext S; simp
    rw [hpowuniv, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul, hcharS S]
    have hScard : S.card ≤ 2 * m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hcW_comb : cW ^ (2 * m - S.card) * cW ^ S.card = cW ^ (2 * m) := by
      rw [← pow_add, Nat.sub_add_cancel hScard]
    push_cast
    rw [← Complex.ofReal_pow cW (2 * m - S.card), ← Complex.ofReal_pow cW S.card,
      ← Complex.ofReal_pow cW (2 * m)]
    have hrew :
        ((-1 : ℂ) ^ (2 * m - S.card) * ((cW ^ (2 * m - S.card) : ℝ) : ℂ)) *
          (((cW ^ S.card : ℝ) : ℂ) * ∏ x ∈ edgesIn S, (1 + (aEdge x : ℂ))) =
        ((-1 : ℂ) ^ (2 * m - S.card) * (((cW ^ (2 * m - S.card) * cW ^ S.card : ℝ)) : ℂ)) *
          ∏ x ∈ edgesIn S, (1 + (aEdge x : ℂ)) := by
      push_cast
      ring
    rw [hrew, hcW_comb]
    ring
  rw [hsum_real]
  have hedge_cover_id :
      (∑ S : Finset (Fin (2 * m)),
        (-1 : ℝ) ^ (2 * m - S.card) * ∏ e ∈ edgesIn S, (1 + aEdge e)) =
        ∑ E ∈ (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).filter
          (fun E => vertsOf E = Finset.univ),
          ∏ e ∈ E, aEdge e := by
    have hexpE : ∀ S : Finset (Fin (2 * m)),
        ∏ e ∈ edgesIn S, (1 + aEdge e) =
          ∑ E ∈ (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).filter
            (fun E => vertsOf E ⊆ S),
            ∏ e ∈ E, aEdge e := by
      intro S
      have hcomm : ∀ e : OrderedEdge (2 * m), (1 : ℝ) + aEdge e = aEdge e + 1 :=
        fun e => add_comm 1 (aEdge e)
      simp_rw [hcomm]
      rw [Finset.prod_add]
      have hpow_eq : (edgesIn S).powerset =
          (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).filter
            (fun E => vertsOf E ⊆ S) := by
        ext E
        simp [Finset.mem_powerset, sub_edgesIn_iff]
      rw [hpow_eq]
      refine Finset.sum_congr rfl fun E _ => ?_
      simp
    simp_rw [hexpE, Finset.mul_sum]
    have hswap :
        (∑ S : Finset (Fin (2 * m)),
          ∑ E ∈ (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).filter
            (fun E => vertsOf E ⊆ S),
            (-1 : ℝ) ^ (2 * m - S.card) * ∏ e ∈ E, aEdge e) =
        ∑ E : Finset (OrderedEdge (2 * m)),
          (∏ e ∈ E, aEdge e) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * m)))).filter (fun S => vertsOf E ⊆ S),
              (-1 : ℝ) ^ (2 * m - S.card) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · ring
      · ring
    rw [hswap]
    simp_rw [alternating_supersets_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun E _ => ?_
    split_ifs <;> ring
  rw [hedge_cover_id]
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hpre_le_one : ((2 : ℝ)⁻¹) ^ (2 * m) * cW ^ (2 * m) ≤ 1 := by
    have h1 : ((2 : ℝ)⁻¹) ^ (2 * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : cW ^ (2 * m) ≤ 1 := pow_le_one₀ hcW_nonneg hcW_le_one
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (2 * m), pow_nonneg hcW_nonneg (2 * m)]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hcW_nonneg _)]
  have haEdge_le : ∀ e : OrderedEdge (2 * m), |aEdge e| ≤ Real.exp δ * δ := by
    intro e
    have hcov_le : |covEdge e| ≤ δ := by
      dsimp [covEdge]
      rw [abs_mul, abs_mul, hs_abs, hs_abs, one_mul, one_mul]
      exact hδ e.1.1 e.1.2 (ne_of_lt e.2)
    calc |aEdge e| = |Real.exp (-covEdge e) - 1| := rfl
      _ ≤ Real.exp |-covEdge e| * |-covEdge e| := abs_exp_sub_one_le (-covEdge e)
      _ = Real.exp |covEdge e| * |covEdge e| := by rw [abs_neg]
      _ ≤ Real.exp δ * δ := by
        refine mul_le_mul (Real.exp_le_exp.mpr hcov_le) hcov_le (abs_nonneg _) (Real.exp_pos _).le
  let edgeCovers :=
    (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).filter
      (fun E => vertsOf E = Finset.univ)
  have hsum_bound :
      |∑ E ∈ edgeCovers, ∏ e ∈ E, aEdge e| ≤
        (2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := by
    calc |∑ E ∈ edgeCovers, ∏ e ∈ E, aEdge e|
        ≤ ∑ E ∈ edgeCovers, |∏ e ∈ E, aEdge e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ E ∈ edgeCovers, ∏ e ∈ E, |aEdge e| := by
          refine Finset.sum_congr rfl fun E _ => Finset.abs_prod _ _
      _ ≤ ∑ E ∈ edgeCovers, ((Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m) := by
          refine Finset.sum_le_sum fun E hE => ?_
          have hcov : vertsOf E = Finset.univ := (Finset.mem_filter.mp hE).2
          have hmE : m ≤ E.card := edgeCover_card_ge hcov
          have hEsq : E.card ≤ (2 * m) ^ 2 :=
            (Finset.card_le_univ E).trans (card_orderedEdge_le_sq (2 * m))
          calc ∏ e ∈ E, |aEdge e|
              ≤ ∏ _ ∈ E, (Real.exp δ * δ) := by
                gcongr with e _
                exact haEdge_le e
            _ = (Real.exp δ * δ) ^ E.card := by simp
            _ ≤ (Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m :=
                exp_delta_pow_le hδ0 hmE hEsq
      _ = (edgeCovers.card : ℝ) * ((Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ ((2 * m) ^ 2)) * ((Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m) := by
          have hcard : edgeCovers.card ≤ 2 ^ ((2 * m) ^ 2) := by
            calc edgeCovers.card
                ≤ (Finset.univ : Finset (Finset (OrderedEdge (2 * m)))).card :=
                  Finset.card_le_univ _
              _ = 2 ^ (Fintype.card (OrderedEdge (2 * m))) := by simp
              _ ≤ 2 ^ ((2 * m) ^ 2) :=
                  Nat.pow_le_pow_right (by norm_num) (card_orderedEdge_le_sq (2 * m))
          have hcardR : (edgeCovers.card : ℝ) ≤ (2 : ℝ) ^ ((2 * m) ^ 2) := by
            exact_mod_cast hcard
          refine mul_le_mul_of_nonneg_right hcardR ?_
          exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg hδ0 _)
      _ = (2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := by
          rw [← mul_assoc, ← mul_pow]
  calc ((2 : ℝ)⁻¹ ^ (2 * m)) * (cW ^ (2 * m) * |∑ E ∈ edgeCovers, ∏ e ∈ E, aEdge e|)
      = (((2 : ℝ)⁻¹) ^ (2 * m) * cW ^ (2 * m)) * |∑ E ∈ edgeCovers, ∏ e ∈ E, aEdge e| :=
        (mul_assoc _ _ _).symm
    _ ≤ 1 * ((2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m) :=
        mul_le_mul hpre_le_one hsum_bound (abs_nonneg _) zero_le_one
    _ = (2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m := one_mul _

end NilpotentGowers.Proofs.EdgeCover
