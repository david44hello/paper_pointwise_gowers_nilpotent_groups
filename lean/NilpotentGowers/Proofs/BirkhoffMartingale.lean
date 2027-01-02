-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace NilpotentGowers.Proofs.BirkhoffMartingale

/-! ## Section 1: Non-ergodic bounded Birkhoff ergodic theorem and L¹ transfer -/

section Birkhoff

private def birkhoffAvgEReal {X : Type*} (T : X → X) (g : X → ℝ) (N : ℕ) (x : X) : EReal :=
  ((birkhoffAverage ℝ T g N x : ℝ) : EReal)

private def birkhoffUpper {X : Type*} (T : X → X) (g : X → ℝ) (x : X) : ℝ :=
  (limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop).toReal

private lemma birkhoffAverage_abs_le {X : Type*} (T : X → X) {g : X → ℝ} {B : ℝ}
    (hg : ∀ x, |g x| ≤ B) {N : ℕ} (hN : 1 ≤ N) (x : X) :
    |birkhoffAverage ℝ T g N x| ≤ B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  calc
    (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, g (T^[k] x)|
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |g (T^[k] x)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, B := by
        gcongr with k _; exact hg _
    _ = B := by
        simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']

private lemma birkhoffUpper_measurable {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) :
    Measurable (birkhoffUpper T g) := by
  unfold birkhoffUpper birkhoffAvgEReal
  refine (Measurable.limsup fun N => ?_).ereal_toReal
  have hm : Measurable (fun x => birkhoffAverage ℝ T g N x) := by
    unfold birkhoffAverage birkhoffSum
    simp only [smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hg.comp (hT.iterate k))
  exact hm.coe_real_ereal

private lemma birkhoffUpper_ereal_eq {X : Type*} (T : X → X) {g : X → ℝ} {B : ℝ}
    (hg : ∀ x, |g x| ≤ B) (x : X) :
    (birkhoffUpper T g x : EReal) =
      limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop ∧
    |birkhoffUpper T g x| ≤ B := by
  set L := limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop
  have hle : L ≤ (B : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact EReal.coe_le_coe_iff.mpr ((abs_le.mp (birkhoffAverage_abs_le T hg hN x)).2)
  have hge : ((-B : ℝ) : EReal) ≤ L := by
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine ((eventually_ge_atTop 1).frequently).mono fun N hN => ?_
    exact EReal.coe_le_coe_iff.mpr ((abs_le.mp (birkhoffAverage_abs_le T hg hN x)).1)
  have hbot : L ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  have htop : L ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hcoe : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal htop hbot
  refine ⟨hcoe, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact EReal.coe_le_coe_iff.mp (hge.trans_eq hcoe.symm)
  · exact EReal.coe_le_coe_iff.mp (hcoe.le.trans hle)

private lemma tendsto_inv_nat_mul_const (c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * c) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const c

private lemma birkhoffUpper_invariant {X : Type*} (T : X → X) {g : X → ℝ} {B : ℝ}
    (hg : ∀ x, |g x| ≤ B) (x : X) :
    birkhoffUpper T g (T x) = birkhoffUpper T g x := by
  have hdiff : Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N (T x) - birkhoffAverage ℝ T g N x)
      atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, ‖birkhoffAverage ℝ T g N (T x) - birkhoffAverage ℝ T g N x‖ ≤
        (N : ℝ)⁻¹ * (2 * B) := by
      intro N
      rw [Real.norm_eq_abs, birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ),
        smul_eq_mul, abs_mul]
      have hinv : |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ := abs_of_nonneg (by positivity)
      rw [hinv]
      gcongr
      calc
        |g (T^[N] x) - g x| ≤ |g (T^[N] x)| + |g x| := abs_sub _ _
        _ ≤ B + B := add_le_add (hg _) (hg _)
        _ = 2 * B := by ring
    exact squeeze_zero_norm h1 (tendsto_inv_nat_mul_const (2 * B))
  have hle_dir : ∀ {u v : ℕ → ℝ},
      (∀ N ≥ 1, |u N| ≤ B) → (∀ N ≥ 1, |v N| ≤ B) →
      Tendsto (fun N => u N - v N) atTop (𝓝 0) →
      (limsup (fun N => ((u N : ℝ) : EReal)) atTop).toReal ≤
        (limsup (fun N => ((v N : ℝ) : EReal)) atTop).toReal := by
    intro u v hu hv huv
    set Lv := limsup (fun N => ((v N : ℝ) : EReal)) atTop
    set Lu := limsup (fun N => ((u N : ℝ) : EReal)) atTop
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hLv_le : Lv ≤ (B : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hv N hN)).2
    have hLv_ge : ((-B : ℝ) : EReal) ≤ Lv := by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine ((eventually_ge_atTop 1).frequently).mono fun N hN => ?_
      exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hv N hN)).1
    have hLv_coe : ((Lv.toReal : ℝ) : EReal) = Lv :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hLv_le)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hLv_ge)
    have hLu_le : Lu ≤ ((Lv.toReal + ε : ℝ) : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      have hlt_v : Lv < ((Lv.toReal + ε / 2 : ℝ) : EReal) := by
        calc
          Lv = ((Lv.toReal : ℝ) : EReal) := hLv_coe.symm
          _ < ((Lv.toReal + ε / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      have h_ev_v : ∀ᶠ N in atTop, ((v N : ℝ) : EReal) ≤ ((Lv.toReal + ε / 2 : ℝ) : EReal) :=
        (eventually_lt_of_limsup_lt hlt_v (by isBoundedDefault)).mono fun _ h => h.le
      have hEv2 : ∀ᶠ N in atTop, u N ≤ v N + ε / 2 := by
        filter_upwards [(Metric.tendsto_nhds.mp huv) (ε / 2) (half_pos hε)] with N hN
        have : |u N - v N| < ε / 2 := by simpa [Real.dist_eq] using hN
        linarith [(abs_lt.mp this).2]
      filter_upwards [h_ev_v, hEv2] with N h1 h2
      have h1' : v N ≤ Lv.toReal + ε / 2 := EReal.coe_le_coe_iff.mp h1
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hLu_ge : ((-B : ℝ) : EReal) ≤ Lu := by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine ((eventually_ge_atTop 1).frequently).mono fun N hN => ?_
      exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hu N hN)).1
    have hLu_coe : ((Lu.toReal : ℝ) : EReal) = Lu :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hLu_le)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hLu_ge)
    exact EReal.coe_le_coe_iff.mp (hLu_coe.le.trans hLu_le)
  unfold birkhoffUpper birkhoffAvgEReal
  apply le_antisymm
  · exact hle_dir (fun N hN => birkhoffAverage_abs_le T hg hN (T x))
      (fun N hN => birkhoffAverage_abs_le T hg hN x) hdiff
  · have hdiff' : Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N x - birkhoffAverage ℝ T g N (T x))
        atTop (𝓝 0) := by simpa using hdiff.neg
    exact hle_dir (fun N hN => birkhoffAverage_abs_le T hg hN x)
      (fun N hN => birkhoffAverage_abs_le T hg hN (T x)) hdiff'

private lemma integral_birkhoffUpper_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg_meas : Measurable g) {B : ℝ} (hg : ∀ x, |g x| ≤ B) :
    ∫ x, birkhoffUpper T g x ∂μ ≤ ∫ x, g x ∂μ := by
  have hU_meas : Measurable (birkhoffUpper T g) := birkhoffUpper_measurable hT.measurable hg_meas
  have hU_int : Integrable (birkhoffUpper T g) μ :=
    Integrable.of_bound hU_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (birkhoffUpper_ereal_eq T hg x).2)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg x)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set h : X → ℝ := fun x => (g x - birkhoffUpper T g x) + ε
  have hh_int : Integrable h μ := (hg_int.sub hU_int).add (integrable_const ε)
  have hU_iter : ∀ (k : ℕ) (x : X), birkhoffUpper T g (T^[k] x) = birkhoffUpper T g x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', birkhoffUpper_invariant T hg, ih]
  have huniv : {x : X | 0 < birkhoffSumSup T h x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlt : ((birkhoffUpper T g x - ε : ℝ) : EReal) <
        limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop := by
      rw [← (birkhoffUpper_ereal_eq T hg x).1]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    rcases (hfreq.and_eventually (eventually_ge_atTop 1)).exists with ⟨N, hN_lt, hN1⟩
    have hN_lt' : birkhoffUpper T g x - ε < birkhoffAverage ℝ T g N x :=
      EReal.coe_lt_coe_iff.mp hN_lt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
    have hsum_eq : birkhoffSum T h N x =
        (N : ℝ) * (birkhoffAverage ℝ T g N x - birkhoffUpper T g x + ε) := by
      have hs : birkhoffSum T h N x =
          birkhoffSum T g N x + (N : ℝ) * (-birkhoffUpper T g x + ε) := by
        unfold birkhoffSum h
        calc
          ∑ k ∈ Finset.range N, ((g (T^[k] x) - birkhoffUpper T g (T^[k] x)) + ε)
            = ∑ k ∈ Finset.range N, (g (T^[k] x) + (-birkhoffUpper T g x + ε)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hU_iter k x]; ring
          _ = (∑ k ∈ Finset.range N, g (T^[k] x)) +
                ∑ _k ∈ Finset.range N, (-birkhoffUpper T g x + ε) := Finset.sum_add_distrib
          _ = birkhoffSum T g N x + (N : ℝ) * (-birkhoffUpper T g x + ε) := by
                simp [birkhoffSum, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hs, birkhoffAverage, smul_eq_mul]
      have hmulN : (N : ℝ) * ((N : ℝ)⁻¹ * birkhoffSum T g N x) = birkhoffSum T g N x :=
        mul_inv_cancel_left₀ hNpos.ne' _
      linarith
    have hpos : (0 : ℝ) < birkhoffSum T h N x := by
      rw [hsum_eq]
      exact mul_pos hNpos (by linarith)
    let fsup : ℕ → EReal := fun n => ((birkhoffSum T h n x : ℝ) : EReal)
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hpos) (le_iSup fsup N)
  have hmax := setIntegral_birkhoffSumSup_nonneg μ hT hh_int
  rw [huniv, Measure.restrict_univ] at hmax
  have hint_eq : ∫ x, h x ∂μ = ∫ x, g x ∂μ - ∫ x, birkhoffUpper T g x ∂μ + ε := by
    calc
      ∫ x, h x ∂μ = (∫ x, (g x - birkhoffUpper T g x) ∂μ) + ∫ _x, ε ∂μ :=
        integral_add (hg_int.sub hU_int) (integrable_const ε)
      _ = ∫ x, g x ∂μ - ∫ x, birkhoffUpper T g x ∂μ + ε := by
        rw [integral_sub hg_int hU_int, integral_const]; simp
  linarith

/-- Non-ergodic bounded Birkhoff ergodic theorem for real-valued functions bounded in absolute value. -/
theorem birkhoff_ae_abs_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg_meas : Measurable g) {B : ℝ} (_hB : 0 ≤ B) (hg : ∀ x, |g x| ≤ B) :
    ∃ g_star : X → ℝ,
      Measurable g_star ∧
      (∀ x, |g_star x| ≤ B) ∧
      (∀ x, g_star (T x) = g_star x) ∧
      ∫ x, g_star x ∂μ = ∫ x, g x ∂μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N x) atTop (𝓝 (g_star x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x))
        atTop (𝓝 (g_star x))) := by
  have hg_neg : ∀ x, |(-g) x| ≤ B := fun x => by simp [hg x]
  have hU_meas : Measurable (birkhoffUpper T g) := birkhoffUpper_measurable hT.measurable hg_meas
  have hUneg_meas : Measurable (birkhoffUpper T (-g)) :=
    birkhoffUpper_measurable hT.measurable hg_meas.neg
  have hU_int : Integrable (birkhoffUpper T g) μ :=
    Integrable.of_bound hU_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (birkhoffUpper_ereal_eq T hg x).2)
  have hUneg_int : Integrable (birkhoffUpper T (-g)) μ :=
    Integrable.of_bound hUneg_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (birkhoffUpper_ereal_eq T hg_neg x).2)
  have hle1 : ∫ x, birkhoffUpper T g x ∂μ ≤ ∫ x, g x ∂μ :=
    integral_birkhoffUpper_le hT hg_meas hg
  have hle2 : ∫ x, birkhoffUpper T (-g) x ∂μ ≤ -∫ x, g x ∂μ := by
    calc
      ∫ x, birkhoffUpper T (-g) x ∂μ ≤ ∫ x, (-g) x ∂μ :=
        integral_birkhoffUpper_le hT hg_meas.neg hg_neg
      _ = -∫ x, g x ∂μ := integral_neg g
  have hsum_nonneg : ∀ x, 0 ≤ birkhoffUpper T g x + birkhoffUpper T (-g) x := by
    intro x
    have h_pos_eps : ∀ δ : ℝ, 0 < δ → -(2 * δ) ≤ birkhoffUpper T g x + birkhoffUpper T (-g) x := by
      intro δ hδ
      have h1 : limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop <
          ((birkhoffUpper T g x + δ : ℝ) : EReal) := by
        rw [← (birkhoffUpper_ereal_eq T hg x).1]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have h2 : limsup (fun N : ℕ => birkhoffAvgEReal T (-g) N x) atTop <
          ((birkhoffUpper T (-g) x + δ : ℝ) : EReal) := by
        rw [← (birkhoffUpper_ereal_eq T hg_neg x).1]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      rcases ((eventually_lt_of_limsup_lt h1 (by isBoundedDefault)).and
        (eventually_lt_of_limsup_lt h2 (by isBoundedDefault))).exists with ⟨N, hN1, hN2⟩
      have hN1' : birkhoffAverage ℝ T g N x < birkhoffUpper T g x + δ :=
        EReal.coe_lt_coe_iff.mp hN1
      have hN2' : -birkhoffAverage ℝ T g N x < birkhoffUpper T (-g) x + δ := by
        have := EReal.coe_lt_coe_iff.mp hN2
        rwa [birkhoffAverage_neg_apply] at this
      linarith
    by_contra hlt
    push Not at hlt
    have h := h_pos_eps (-(birkhoffUpper T g x + birkhoffUpper T (-g) x) / 4) (by linarith)
    linarith
  have hsum_int_le : ∫ x, (birkhoffUpper T g x + birkhoffUpper T (-g) x) ∂μ ≤ 0 := by
    rw [integral_add hU_int hUneg_int]
    linarith
  have hsum_int_eq : ∫ x, (birkhoffUpper T g x + birkhoffUpper T (-g) x) ∂μ = 0 :=
    le_antisymm hsum_int_le (integral_nonneg hsum_nonneg)
  have hae_zero : (fun x => birkhoffUpper T g x + birkhoffUpper T (-g) x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hsum_nonneg (hU_int.add hUneg_int)).mp hsum_int_eq
  have hint_eq : ∫ x, birkhoffUpper T g x ∂μ = ∫ x, g x ∂μ := by
    have : ∫ x, birkhoffUpper T g x ∂μ + ∫ x, birkhoffUpper T (-g) x ∂μ = 0 := by
      rwa [← integral_add hU_int hUneg_int]
    linarith
  have hae_tendsto : ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N x) atTop (𝓝 (birkhoffUpper T g x)) := by
    filter_upwards [hae_zero] with x hx
    have h_eq : birkhoffUpper T (-g) x = -birkhoffUpper T g x := by
      change birkhoffUpper T g x + birkhoffUpper T (-g) x = 0 at hx
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_upper_lt : limsup (fun N : ℕ => birkhoffAvgEReal T g N x) atTop <
        ((birkhoffUpper T g x + ε : ℝ) : EReal) := by
      rw [← (birkhoffUpper_ereal_eq T hg x).1]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have h_neg_lt : limsup (fun N : ℕ => birkhoffAvgEReal T (-g) N x) atTop <
        ((birkhoffUpper T (-g) x + ε : ℝ) : EReal) := by
      rw [← (birkhoffUpper_ereal_eq T hg_neg x).1]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt h_upper_lt (by isBoundedDefault),
      eventually_lt_of_limsup_lt h_neg_lt (by isBoundedDefault)] with N h1 h2
    have h1' : birkhoffAverage ℝ T g N x < birkhoffUpper T g x + ε := EReal.coe_lt_coe_iff.mp h1
    have h2' : -birkhoffAverage ℝ T g N x < -birkhoffUpper T g x + ε := by
      have := EReal.coe_lt_coe_iff.mp h2
      rwa [birkhoffAverage_neg_apply, h_eq] at this
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hae_tendsto_Icc : ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x))
        atTop (𝓝 (birkhoffUpper T g x)) := by
    filter_upwards [hae_tendsto] with x hx
    have hshift : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x) =
        birkhoffAverage ℝ T g N x + (N : ℝ)⁻¹ * (g (T^[N] x) - g x) := by
      intro N
      have hIcc : ∑ n ∈ Finset.Icc 1 N, g (T^[n] x) = birkhoffSum T g N (T x) := by
        have hbij : ∑ n ∈ Finset.Icc 1 N, g (T^[n] x) =
            ∑ k ∈ Finset.range N, g (T^[k + 1] x) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            simp only [Finset.mem_range]; omega
          · intro a ha b hb hab
            simp only [Finset.mem_Icc] at ha hb; omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            congr 2; omega
        rw [hbij]
        unfold birkhoffSum
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Function.iterate_succ_apply]
      rw [hIcc]
      have hsub := birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ) T g N x
      simp only [birkhoffAverage, smul_eq_mul] at hsub ⊢
      linarith
    simp_rw [hshift]
    have herr : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (g (T^[N] x) - g x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (tendsto_inv_nat_mul_const (2 * B))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      calc
        |g (T^[N] x) - g x| ≤ |g (T^[N] x)| + |g x| := abs_sub _ _
        _ ≤ B + B := add_le_add (hg _) (hg _)
        _ = 2 * B := by ring
    simpa using hx.add herr
  exact ⟨birkhoffUpper T g, hU_meas, fun x => (birkhoffUpper_ereal_eq T hg x).2,
    birkhoffUpper_invariant T hg, hint_eq, hae_tendsto, hae_tendsto_Icc⟩

/-- **Non-ergodic bounded Birkhoff ergodic theorem** (`birkhoff_ae_bounded`):
For any probability space `(X, μ)`, measure-preserving `T : X → X`, and measurable bounded
`f : X → ℝ` (`0 ≤ f x ≤ C`), there exists a measurable `f_star : X → ℝ` (`0 ≤ f_star x ≤ C`)
with `∫ f_star ∂μ = ∫ f ∂μ` and a.e. Cesàro convergence on `[1, N]`. -/
theorem birkhoff_ae_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ C) :
    ∃ f_star : X → ℝ,
      Measurable f_star ∧
      (∀ x, 0 ≤ f_star x ∧ f_star x ≤ C) ∧
      ∫ x, f_star x ∂μ = ∫ x, f x ∂μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x))
        atTop (𝓝 (f_star x)) := by
  have hC : 0 ≤ C := by
    obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero μ
    exact (hf_nonneg x₀).trans (hf_le x₀)
  have habs : ∀ x, |f x| ≤ C := fun x => abs_le.mpr ⟨by linarith [hf_nonneg x], hf_le x⟩
  rcases birkhoff_ae_abs_bounded hT hf_meas hC habs with
    ⟨gs, hgs_m, hgs_abs, _, hgs_int, _, hgs_Icc⟩
  refine ⟨fun x => max 0 (gs x), measurable_const.max hgs_m, fun x => ⟨le_max_left _ _, ?_⟩, ?_, ?_⟩
  · exact max_le hC (abs_le.mp (hgs_abs x)).2
  · have hae_nonneg : ∀ᵐ x ∂μ, 0 ≤ gs x := by
      filter_upwards [hgs_Icc] with x hx
      refine ge_of_tendsto' hx fun N => ?_
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf_nonneg _)
    have hcongr : (fun x => max 0 (gs x)) =ᵐ[μ] gs := by
      filter_upwards [hae_nonneg] with x hx
      exact max_eq_right hx
    rw [integral_congr_ae hcongr, hgs_int]
  · filter_upwards [hgs_Icc] with x hx
    have h0 : 0 ≤ gs x :=
      ge_of_tendsto' hx fun N =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf_nonneg _)
    simpa [max_eq_right h0] using hx

/-- **Birkhoff `L¹` transfer lemma** (summable `L¹` error sequence):
If `∑_j ∫ ‖f - f_j‖ ∂μ < ∞` for measurable bounded `f, f_j : X → ℂ`, then for `μ`-a.e. `x`
there exists a nonnegative sequence `c : ℕ → ℝ` with `c j → 0` and
`(1/N) ∑_{n=1}^N ‖f(T^n x) - f_j(T^n x)‖ → c j` for all `j`, and in particular
`lim_{j → ∞} limsup_{N → ∞} (1/N) ∑_{n=1}^N ‖f(T^n x) - f_j(T^n x)‖ = 0`. -/
theorem birkhoff_L1_transfer_summable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    {f_seq : ℕ → X → ℂ} (hf_seq_meas : ∀ j, Measurable (f_seq j))
    (hf_seq_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖f_seq j x‖ ≤ C)
    (hsum : Summable (fun j : ℕ => ∫ x, ‖f x - f_seq j x‖ ∂μ)) :
    ∀ᵐ x ∂μ, ∃ c : ℕ → ℝ,
      (∀ j, 0 ≤ c j) ∧
      Tendsto c atTop (𝓝 0) ∧
      (∀ j : ℕ, Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f (T^[n] x) - f_seq j (T^[n] x)‖)
        atTop (𝓝 (c j))) ∧
      Tendsto
        (fun j : ℕ =>
          limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ‖f (T^[n] x) - f_seq j (T^[n] x)‖) atTop)
        atTop (𝓝 0) := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  have hg_ex : ∀ j : ℕ, ∃ g_star : X → ℝ,
      Measurable g_star ∧
      (∀ x, 0 ≤ g_star x) ∧
      Integrable g_star μ ∧
      ∫ x, g_star x ∂μ = ∫ x, ‖f x - f_seq j x‖ ∂μ ∧
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f (T^[n] x) - f_seq j (T^[n] x)‖)
        atTop (𝓝 (g_star x)) := by
    intro j
    rcases hf_seq_bdd j with ⟨Cj, hCj⟩
    set B : ℝ := max 0 Cf + max 0 Cj
    have hle : ∀ x, ‖f x - f_seq j x‖ ≤ B := fun x =>
      (norm_sub_le _ _).trans
        (add_le_add ((hCf x).trans (le_max_right _ _)) ((hCj x).trans (le_max_right _ _)))
    have hm : Measurable (fun x => ‖f x - f_seq j x‖) := (hf_meas.sub (hf_seq_meas j)).norm
    rcases birkhoff_ae_bounded hT hm (fun _ => norm_nonneg _) hle with
      ⟨gs, hgs_m, hgs_b, hgs_int, hgs_ae⟩
    have hgs_integrable : Integrable gs μ :=
      Integrable.of_bound hgs_m.aestronglyMeasurable B
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgs_b x).1]
          exact (hgs_b x).2)
    exact ⟨gs, hgs_m, fun x => (hgs_b x).1, hgs_integrable, hgs_int, hgs_ae⟩
  choose g_star hg_meas hg_nonneg hg_integrable hg_int hg_ae using hg_ex
  have htsum_meas : Measurable (fun x => ∑' j : ℕ, ENNReal.ofReal (g_star j x)) := by
    have hsup : (fun x => ∑' j : ℕ, ENNReal.ofReal (g_star j x)) =
        fun x => ⨆ s : Finset ℕ, ∑ j ∈ s, ENNReal.ofReal (g_star j x) := by
      ext x; exact tsum_eq_iSup_sum
    rw [hsup]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun j _ => (hg_meas j).ennreal_ofReal
  have hlint : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (g_star j x)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => (hg_meas j).ennreal_ofReal.aemeasurable]
    have hterm : ∀ j : ℕ, ∫⁻ x, ENNReal.ofReal (g_star j x) ∂μ =
        ENNReal.ofReal (∫ x, ‖f x - f_seq j x‖ ∂μ) := by
      intro j
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_integrable j)
        (Eventually.of_forall (hg_nonneg j)), hg_int j]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => integral_nonneg fun _ => norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, (∑' j : ℕ, ENNReal.ofReal (g_star j x)) < ⊤ :=
    ae_lt_top htsum_meas hlint.ne
  filter_upwards [hae_fin, ae_all_iff.mpr hg_ae] with x hx_fin hx_conv
  have hsummable_x : Summable (fun j : ℕ => g_star j x) :=
    (ENNReal.summable_toReal hx_fin.ne).congr fun j =>
      ENNReal.toReal_ofReal (hg_nonneg j x)
  have htendsto_zero : Tendsto (fun j : ℕ => g_star j x) atTop (𝓝 0) :=
    hsummable_x.tendsto_atTop_zero
  refine ⟨fun j => g_star j x, fun j => hg_nonneg j x, htendsto_zero, hx_conv, ?_⟩
  have hlimsup_eq : ∀ j : ℕ,
      limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ‖f (T^[n] x) - f_seq j (T^[n] x)‖) atTop = g_star j x :=
    fun j => (hx_conv j).limsup_eq
  simpa [hlimsup_eq] using htendsto_zero

/-- **Birkhoff `L¹` transfer lemma** (dyadic rate `‖f - f_j‖_{L¹} ≤ 2^{-j}`). -/
theorem birkhoff_L1_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    {f_seq : ℕ → X → ℂ} (hf_seq_meas : ∀ j, Measurable (f_seq j))
    (hf_seq_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖f_seq j x‖ ≤ C)
    (hrate : ∀ j : ℕ, ∫ x, ‖f x - f_seq j x‖ ∂μ ≤ ((2 : ℝ)⁻¹) ^ j) :
    ∀ᵐ x ∂μ, ∃ c : ℕ → ℝ,
      (∀ j, 0 ≤ c j) ∧
      Tendsto c atTop (𝓝 0) ∧
      (∀ j : ℕ, Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f (T^[n] x) - f_seq j (T^[n] x)‖)
        atTop (𝓝 (c j))) ∧
      Tendsto
        (fun j : ℕ =>
          limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ‖f (T^[n] x) - f_seq j (T^[n] x)‖) atTop)
        atTop (𝓝 0) := by
  refine birkhoff_L1_transfer_summable hT hf_meas hf_bdd hf_seq_meas hf_seq_bdd ?_
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) hrate ?_
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Helper connecting `ℤ`-indexed interval sums `∑_{n ∈ [1, N]} F(S.act (g ^ n) x)` with
`ℕ`-indexed iterate sums `∑_{n ∈ [1, N]} F((S.act g)^[n] x)`. -/
theorem sum_Icc_int_act_zpow {G X M : Type*} [Group G] [MeasurableSpace X] [AddCommMonoid M]
    {μ : Measure X} (S : MPSystem G X μ) (g : G) (F : X → M) (N : ℕ) (x : X) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (S.act (g ^ n) x) =
      ∑ n ∈ Finset.Icc 1 N, F ((S.act g)^[n] x) := by
  have hiter : ∀ (n : ℕ) (y : X), S.act (g ^ (n : ℤ)) y = (S.act g)^[n] y := by
    intro n
    induction n with
    | zero => intro y; simp [S.act_one]
    | succ n ih =>
      intro y
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_add, zpow_one, S.act_mul, ih,
        Function.iterate_succ_apply']
  refine Finset.sum_bij (fun (n : ℤ) _ => n.toNat) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_eq : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← hiter n.toNat x, hn_eq]

end Birkhoff

/-! ## Section 2: Measurability helpers on explicit sub-σ-algebras -/

section SubSigmaMeasurable

private lemma measurable_of_stronglyMeasurable_sub {X Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (m : MeasurableSpace X) {f : X → Y} (hf : StronglyMeasurable[m] f) :
    Measurable[m] f := by
  let _ : MeasurableSpace X := m
  exact hf.measurable

private lemma stronglyMeasurable_of_measurable_sub {X Y : Type*} [MetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (m : MeasurableSpace X) {f : X → Y} (hf : Measurable[m] f) :
    StronglyMeasurable[m] f := by
  let _ : MeasurableSpace X := m
  exact hf.stronglyMeasurable

private lemma measurable_comp_sub {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (m : MeasurableSpace X) {g : Y → Z} {f : X → Y}
    (hg : Measurable g) (hf : Measurable[m] f) :
    Measurable[m] (fun x => g (f x)) := by
  let _ : MeasurableSpace X := m
  exact hg.comp hf

private lemma measurable_limsup_toReal_of {X : Type*} (m : MeasurableSpace X)
    (u : ℕ → X → ℝ) (hu : ∀ k, Measurable[m] (u k)) :
    Measurable[m] (fun x => (limsup (fun k : ℕ => ((u k x : ℝ) : EReal)) atTop).toReal) := by
  let _ : MeasurableSpace X := m
  exact (Measurable.limsup fun k => (hu k).coe_real_ereal).ereal_toReal

private lemma exists_simpleFunc_tendsto_real {X : Type*} (m₁ : MeasurableSpace X)
    {f : X → ℝ} (hf : Measurable[m₁] f) :
    ∃ φ : ℕ → @SimpleFunc X m₁ ℝ, ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := by
  let _ : MeasurableSpace X := m₁
  refine ⟨SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ 0), fun x => ?_⟩
  exact SimpleFunc.tendsto_approxOn hf (Set.mem_univ 0) (by simp)

private lemma measurable_sum_indicators_of {X : Type*} (m₂ : MeasurableSpace X)
    {ι : Type*} (s : Finset ι) (t : ι → Set X) (c : ι → ℝ)
    (ht : ∀ i, MeasurableSet[m₂] (t i)) :
    Measurable[m₂] (fun x => ∑ i ∈ s, (t i).indicator (fun _ => c i) x) := by
  let _ : MeasurableSpace X := m₂
  exact Finset.measurable_sum s fun i _ => measurable_const.indicator (ht i)

private lemma stronglyMeasurable_complex_mk_of {X : Type*} (m₂ : MeasurableSpace X)
    {gre gim : X → ℝ} (hre : Measurable[m₂] gre) (him : Measurable[m₂] gim) :
    StronglyMeasurable[m₂] (fun x => (gre x : ℂ) + (gim x : ℂ) * Complex.I) := by
  let _ : MeasurableSpace X := m₂
  exact ((Complex.continuous_ofReal.measurable.comp hre).add
    ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)).stronglyMeasurable

end SubSigmaMeasurable

/-! ## Section 3: Upward and downward L¹ martingale convergence -/

section MartingaleConvergence

/-- Upward `a.e.` conditional expectation convergence for a `ℕ`-indexed monotone family of
sub-σ-algebras (Lévy upward `a.e.` theorem). -/
theorem tendsto_condExp_ae_upward_nat {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X)
    (hle : ∀ n, F n ≤ mX) (hmono : Monotone F) (g : X → ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => μ[g | F n] x) atTop (𝓝 (μ[g | ⨆ k : ℕ, F k] x)) := by
  let fil : Filtration ℕ mX := ⟨F, hmono, hle⟩
  exact MeasureTheory.tendsto_ae_condExp (ℱ := fil) g

/-- Upward `L¹` conditional expectation convergence for a `ℕ`-indexed monotone family of
sub-σ-algebras and a real-valued integrable function. -/
theorem tendsto_condExp_L1_upward_nat_real {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X)
    (hle : ∀ n, F n ≤ mX) (hmono : Monotone F)
    {g : X → ℝ} (hg_int : Integrable g μ) (hg_meas : Measurable[⨆ n : ℕ, F n] g) :
    Tendsto (fun n : ℕ => ∫ x, |μ[g | F n] x - g x| ∂μ) atTop (𝓝 0) := by
  let fil : Filtration ℕ mX := ⟨F, hmono, hle⟩
  have heLp : Tendsto (fun n : ℕ => eLpNorm (μ[g | fil n] - g) 1 μ) atTop (𝓝 0) :=
    hg_int.tendsto_eLpNorm_condExp
      (stronglyMeasurable_of_measurable_sub (⨆ n : ℕ, F n) hg_meas)
  have htoReal : Tendsto (ENNReal.toReal ∘ fun n : ℕ => eLpNorm (μ[g | fil n] - g) 1 μ)
      atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp
  refine htoReal.congr fun n => ?_
  have hint_n : Integrable (μ[g | F n] - g) μ :=
    (integrable_condExp (μ := μ) (m := F n) (f := g)).sub hg_int
  have hnorm : (∫ x, |μ[g | F n] x - g x| ∂μ) = ∫ x, ‖(μ[g | F n] - g) x‖ ∂μ := by
    simp [Real.norm_eq_abs]
  change (eLpNorm (μ[g | F n] - g) 1 μ).toReal = ∫ x, |μ[g | F n] x - g x| ∂μ
  rw [hnorm, integral_norm_eq_lintegral_eNorm hint_n.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable]

private lemma condExp_complex_re_im {X : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf_int : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun x =>
      ((μ[fun y => (f y).re | m] x : ℂ) + (μ[fun y => (f y).im | m] x : ℂ) * Complex.I) := by
  let Lre : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let Lim : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hre_int : Integrable (fun y => (f y).re) μ := Complex.reCLM.integrable_comp hf_int
  have him_int : Integrable (fun y => (f y).im) μ := Complex.imCLM.integrable_comp hf_int
  have hf_decomp : f = (fun y => Lre (f y).re) + (fun y => Lim (f y).im) := by
    ext y
    simp [Lre, Lim, mul_comm Complex.I, Complex.re_add_im]
  have h1 : μ[f | m] =ᵐ[μ]
      μ[fun y => Lre (f y).re | m] + μ[fun y => Lim (f y).im | m] := by
    conv_lhs => rw [hf_decomp]
    exact condExp_add (Lre.integrable_comp hre_int) (Lim.integrable_comp him_int) m
  have h2 : (fun x => Lre (μ[fun y => (f y).re | m] x)) =ᵐ[μ]
      μ[fun y => Lre (f y).re | m] := Lre.comp_condExp_comm hre_int
  have h3 : (fun x => Lim (μ[fun y => (f y).im | m] x)) =ᵐ[μ]
      μ[fun y => Lim (f y).im | m] := Lim.comp_condExp_comm him_int
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Pi.add_apply] at hx1
  rw [hx1, ← hx2, ← hx3]
  simp [Lre, Lim, mul_comm Complex.I]

/-- Upward `L¹` conditional expectation convergence for a `ℕ`-indexed monotone family of
sub-σ-algebras and a complex-valued integrable `F_∞`-measurable function. -/
theorem tendsto_condExp_L1_upward_nat {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X)
    (hle : ∀ n, F n ≤ mX) (hmono : Monotone F)
    {f : X → ℂ} (hf_int : Integrable f μ) (hf_meas : Measurable[⨆ n : ℕ, F n] f) :
    Tendsto (fun n : ℕ => ∫ x, ‖μ[f | F n] x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hre_int : Integrable (fun y => (f y).re) μ := Complex.reCLM.integrable_comp hf_int
  have him_int : Integrable (fun y => (f y).im) μ := Complex.imCLM.integrable_comp hf_int
  have hre_m : Measurable[⨆ n : ℕ, F n] (fun y => (f y).re) :=
    measurable_comp_sub (⨆ n : ℕ, F n) Complex.continuous_re.measurable hf_meas
  have him_m : Measurable[⨆ n : ℕ, F n] (fun y => (f y).im) :=
    measurable_comp_sub (⨆ n : ℕ, F n) Complex.continuous_im.measurable hf_meas
  have hre_t := tendsto_condExp_L1_upward_nat_real F hle hmono hre_int hre_m
  have him_t := tendsto_condExp_L1_upward_nat_real F hle hmono him_int him_m
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hre_t.add him_t)
  have hdecomp := condExp_complex_re_im (m := F n) (μ := μ) hf_int
  have hbound : ∀ᵐ x ∂μ, ‖μ[f | F n] x - f x‖ ≤
      |μ[fun y => (f y).re | F n] x - (f x).re| +
      |μ[fun y => (f y).im | F n] x - (f x).im| := by
    filter_upwards [hdecomp] with x hx
    rw [hx]
    set a : ℝ := μ[fun y => (f y).re | F n] x - (f x).re
    set b : ℝ := μ[fun y => (f y).im | F n] x - (f x).im
    have hsub : ((μ[fun y => (f y).re | F n] x : ℂ) +
        (μ[fun y => (f y).im | F n] x : ℂ) * Complex.I) - f x =
        (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [a, b]
      nth_rw 1 [← Complex.re_add_im (f x)]
      push_cast; ring
    rw [hsub]
    calc
      ‖(a : ℂ) + (b : ℂ) * Complex.I‖
        ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |a| + |b| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hint_re : Integrable (fun x => |μ[fun y => (f y).re | F n] x - (f x).re|) μ :=
    ((integrable_condExp (μ := μ) (m := F n) (f := fun y => (f y).re)).sub hre_int).abs
  have hint_im : Integrable (fun x => |μ[fun y => (f y).im | F n] x - (f x).im|) μ :=
    ((integrable_condExp (μ := μ) (m := F n) (f := fun y => (f y).im)).sub him_int).abs
  calc
    ∫ x, ‖μ[f | F n] x - f x‖ ∂μ
      ≤ ∫ x, (|μ[fun y => (f y).re | F n] x - (f x).re| +
          |μ[fun y => (f y).im | F n] x - (f x).im|) ∂μ :=
        integral_mono_ae ((integrable_condExp (μ := μ) (m := F n) (f := f)).sub hf_int).norm
          (hint_re.add hint_im) hbound
    _ = (∫ x, |μ[fun y => (f y).re | F n] x - (f x).re| ∂μ) +
          ∫ x, |μ[fun y => (f y).im | F n] x - (f x).im| ∂μ :=
        integral_add hint_re hint_im

/-- **Upward `L¹` martingale convergence** (`tendsto_condExp_L1_upward`) for a `ℤ`-indexed
monotone filtration `(F m)_{m ∈ ℤ}` and bounded `F_∞`-measurable `f : X → ℂ`. -/
theorem tendsto_condExp_L1_upward {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F : ℤ → MeasurableSpace X)
    (hle : ∀ m : ℤ, F m ≤ mX) (hmono : Monotone F)
    {f : X → ℂ} (hf_meas : Measurable[⨆ m : ℤ, F m] f)
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, ‖μ[f | F (M : ℤ)] x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hiSup_eq : (⨆ m : ℤ, F m) = (⨆ M : ℕ, F (M : ℤ)) := by
    apply le_antisymm
    · refine iSup_le fun m => ?_
      refine le_iSup_of_le (Int.toNat (max m 0)) ?_
      apply hmono
      omega
    · exact iSup_le fun M => le_iSup F (M : ℤ)
  have hf_ambient : Measurable f := hf_meas.mono (iSup_le hle) le_rfl
  rcases hf_bdd with ⟨C, hC⟩
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_ambient.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [hiSup_eq] at hf_meas
  exact tendsto_condExp_L1_upward_nat (fun M : ℕ => F (M : ℤ))
    (fun M => hle (M : ℤ)) (fun a b hab => hmono (Int.ofNat_le.mpr hab)) hf_int hf_meas

private lemma L1_le_L2_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (u : Lp ℝ 2 μ) :
    ∫ x, |u x| ∂μ ≤ ‖u‖ := by
  have hu_int : Integrable u μ := (Lp.memLp u).integrable one_le_two
  have hu2_int : Integrable (fun x => (u x) ^ 2) μ := by
    simpa [pow_two] using (L2.integrable_inner (𝕜 := ℝ) u u)
  have hu2_eq : ∫ x, (u x) ^ 2 ∂μ = ‖u‖ ^ 2 := by
    simpa [pow_two] using (L2.inner_def (𝕜 := ℝ) u u).symm
  have h_eps : ∀ ε : ℝ, 0 < ε → ∫ x, |u x| ∂μ ≤ ε / 2 + ‖u‖ ^ 2 / (2 * ε) := by
    intro ε hε
    have hpt : ∀ x, |u x| ≤ ε / 2 + (u x) ^ 2 / (2 * ε) := fun x => by
      have hsq : 0 ≤ (|u x| - ε) ^ 2 := sq_nonneg _
      have habs2 : |u x| ^ 2 = (u x) ^ 2 := sq_abs _
      have hmul : 2 * ε * |u x| ≤ ε ^ 2 + (u x) ^ 2 := by linarith
      have h2eps : 0 < 2 * ε := by positivity
      rw [← le_div_iff₀' h2eps] at hmul
      calc
        |u x| ≤ (ε ^ 2 + (u x) ^ 2) / (2 * ε) := hmul
        _ = ε / 2 + (u x) ^ 2 / (2 * ε) := by field_simp
    have hint_rhs : Integrable (fun x => ε / 2 + (u x) ^ 2 / (2 * ε)) μ :=
      (integrable_const (ε / 2)).add (hu2_int.div_const (2 * ε))
    calc
      ∫ x, |u x| ∂μ ≤ ∫ x, (ε / 2 + (u x) ^ 2 / (2 * ε)) ∂μ :=
        integral_mono hu_int.abs hint_rhs hpt
      _ = (∫ _x, (ε / 2) ∂μ) + ∫ x, (u x) ^ 2 / (2 * ε) ∂μ :=
        integral_add (integrable_const _) (hu2_int.div_const _)
      _ = ε / 2 + ‖u‖ ^ 2 / (2 * ε) := by
        rw [integral_const, integral_div, hu2_eq]
        simp
  by_cases hpos : 0 < ‖u‖
  · have h := h_eps ‖u‖ hpos
    have hne : ‖u‖ ≠ 0 := hpos.ne'
    have heq : ‖u‖ / 2 + ‖u‖ ^ 2 / (2 * ‖u‖) = ‖u‖ := by field_simp; ring
    linarith
  · have hzero : ‖u‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg u)
    rw [hzero]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h := h_eps (2 * δ) (by positivity)
    rw [hzero] at h
    have h2 : 2 * δ / 2 + (0 : ℝ) ^ 2 / (2 * (2 * δ)) = δ := by field_simp; ring
    linarith

/-- Downward `L¹` conditional expectation convergence for a `ℕ`-indexed antitone family of
sub-σ-algebras and a bounded measurable real-valued function (`L²` orthogonal projection proof). -/
theorem tendsto_condExp_L1_downward_nat_real {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace X)
    (hle : ∀ M, G M ≤ mX) (hanti : Antitone G)
    {g : X → ℝ} (hg_meas : Measurable g) {C : ℝ} (_hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, |μ[g | G M] x - μ[g | ⨅ k : ℕ, G k] x| ∂μ) atTop (𝓝 0) := by
  have hG_inf_le : (⨅ k : ℕ, G k) ≤ mX := iInf_le_of_le 0 (hle 0)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hg_lp2 : MemLp g 2 μ :=
    MemLp.of_bound hg_meas.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg_bdd x)
  let p : ℕ → Lp ℝ 2 μ := fun M => (hg_lp2.condExp (m := G M) one_le_two).toLp (μ[g | G M])
  have hp_ae : ∀ M : ℕ, (p M : X → ℝ) =ᵐ[μ] μ[g | G M] :=
    fun M => (hg_lp2.condExp (m := G M) one_le_two).coeFn_toLp
  have horth : ∀ {M M' : ℕ}, M ≤ M' → ⟪p M - p M', p M'⟫_ℝ = 0 := by
    intro M M' hMM'
    have hinner : ⟪p M - p M', p M'⟫_ℝ =
        ∫ x, (μ[g | G M] x - μ[g | G M'] x) * μ[g | G M'] x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (p M) (p M'), hp_ae M, hp_ae M'] with x hsub hxM hxM'
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsub, Pi.sub_apply, hxM, hxM', mul_comm]
    rw [hinner]
    have hprod_int : Integrable (fun x => (μ[g | G M] x - μ[g | G M'] x) * μ[g | G M'] x) μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) (p M - p M') (p M')).congr ?_
      filter_upwards [Lp.coeFn_sub (p M) (p M'), hp_ae M, hp_ae M'] with x hsub hxM hxM'
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsub, Pi.sub_apply, hxM, hxM', mul_comm]
    have hpull : μ[(μ[g | G M] - μ[g | G M']) * μ[g | G M'] | G M'] =ᵐ[μ]
        μ[μ[g | G M] - μ[g | G M'] | G M'] * μ[g | G M'] :=
      condExp_mul_of_stronglyMeasurable_right
        (stronglyMeasurable_condExp (m := G M') (μ := μ) (f := g))
        hprod_int
        ((integrable_condExp (μ := μ) (m := G M) (f := g)).sub
          (integrable_condExp (μ := μ) (m := G M') (f := g)))
    have htower : μ[μ[g | G M] - μ[g | G M'] | G M'] =ᵐ[μ] 0 := by
      have h1 := condExp_sub (integrable_condExp (μ := μ) (m := G M) (f := g))
        (integrable_condExp (μ := μ) (m := G M') (f := g)) (G M')
      have h2 : μ[μ[g | G M] | G M'] =ᵐ[μ] μ[g | G M'] :=
        condExp_condExp_of_le (hanti hMM') (hle M)
      have h3 : μ[μ[g | G M'] | G M'] =ᵐ[μ] μ[g | G M'] :=
        Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (hle M')
            (stronglyMeasurable_condExp (m := G M') (μ := μ) (f := g))
            (integrable_condExp (μ := μ) (m := G M') (f := g)))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      simp [hx1, hx2, hx3]
    have hcond_zero : μ[(μ[g | G M] - μ[g | G M']) * μ[g | G M'] | G M'] =ᵐ[μ] 0 := by
      filter_upwards [hpull, htower] with x hx1 hx2
      simp [hx1, hx2]
    calc
      ∫ x, (μ[g | G M] x - μ[g | G M'] x) * μ[g | G M'] x ∂μ
        = ∫ x, μ[(μ[g | G M] - μ[g | G M']) * μ[g | G M'] | G M'] x ∂μ :=
          (integral_condExp (hle M')).symm
      _ = ∫ _x, (0 : ℝ) ∂μ := integral_congr_ae hcond_zero
      _ = 0 := integral_zero _ _
  have hpyth : ∀ {M M' : ℕ}, M ≤ M' →
      ‖p M - p M'‖ ^ 2 = ‖p M‖ ^ 2 - ‖p M'‖ ^ 2 := by
    intro M M' hMM'
    have hdecomp : p M = (p M - p M') + p M' := (sub_add_cancel _ _).symm
    have hsq := norm_add_sq_real (p M - p M') (p M')
    rw [← hdecomp, horth hMM'] at hsq
    nlinarith [hsq]
  let a : ℕ → ℝ := fun M => ‖p M‖ ^ 2
  have ha_anti : Antitone a := by
    intro M M' hMM'
    have h := hpyth hMM'
    have hnn : 0 ≤ ‖p M - p M'‖ ^ 2 := sq_nonneg _
    dsimp [a]; linarith
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨M, rfl⟩; exact sq_nonneg _⟩
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciInf ha_anti ha_bdd).cauchySeq
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
    intro ε hε
    rcases ha_cauchy (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq_lt : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · have h1 := hpyth hmn
        have h2 : |a m - a n| < ε ^ 2 := by simpa [Real.dist_eq] using hN m hm n hn
        have h3 : 0 ≤ a m - a n := sub_nonneg.mpr (ha_anti hmn)
        rw [abs_of_nonneg h3] at h2
        linarith
      · rw [norm_sub_rev]
        have h1 := hpyth hnm
        have h2 : |a n - a m| < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn m hm
        have h3 : 0 ≤ a n - a m := sub_nonneg.mpr (ha_anti hnm)
        rw [abs_of_nonneg h3] at h2
        linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  rcases cauchySeq_tendsto_of_complete hp_cauchy with ⟨p_inf, hp_tendsto⟩
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hp_tendsto).exists_seq_tendsto_ae
  have hφ_ae' : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => μ[g | G (φ k)] x) atTop (𝓝 (p_inf x)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k => hp_ae (φ k)] with x hx hxk
    exact hx.congr hxk
  let q : X → ℝ := fun x =>
    (limsup (fun k : ℕ => ((μ[g | G (φ k)] x : ℝ) : EReal)) atTop).toReal
  have hq_meas_each : ∀ N : ℕ, Measurable[G N] q := by
    intro N
    have hq_shift : q = fun x =>
        (limsup (fun k : ℕ => ((μ[g | G (φ (k + N))] x : ℝ) : EReal)) atTop).toReal := by
      ext x
      dsimp [q]
      congr 1
      rw [← Filter.limsup_nat_add _ N]
    rw [hq_shift]
    refine measurable_limsup_toReal_of (G N) (fun k x => μ[g | G (φ (k + N))] x) fun k => ?_
    have hN_le : N ≤ φ (k + N) := le_trans (Nat.le_add_left N k) (hφ_mono.id_le _)
    have hm_k : Measurable[G (φ (k + N))] (μ[g | G (φ (k + N))]) :=
      measurable_of_stronglyMeasurable_sub (G (φ (k + N)))
        (stronglyMeasurable_condExp (m := G (φ (k + N))) (μ := μ) (f := g))
    exact hm_k.mono (hanti hN_le) le_rfl
  have hq_meas_inf : Measurable[⨅ k : ℕ, G k] q := by
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    intro N
    exact hq_meas_each N hs
  have hq_sm_inf : StronglyMeasurable[⨅ k : ℕ, G k] q :=
    stronglyMeasurable_of_measurable_sub (⨅ k : ℕ, G k) hq_meas_inf
  have hq_ae_pinf : q =ᵐ[μ] (p_inf : X → ℝ) := by
    filter_upwards [hφ_ae'] with x hx
    dsimp [q]
    have h_ereal : Tendsto (fun k : ℕ => ((μ[g | G (φ k)] x : ℝ) : EReal)) atTop
        (𝓝 (p_inf x : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hx
    rw [h_ereal.limsup_eq, EReal.toReal_coe]
  have hq_int : Integrable q μ :=
    ((Lp.memLp p_inf).integrable one_le_two).congr hq_ae_pinf.symm
  have hq_setInt : ∀ (s : Set X), MeasurableSet[⨅ k : ℕ, G k] s → (μ s < ∞) →
      ∫ x in s, q x ∂μ = ∫ x in s, g x ∂μ := by
    intro s hs _
    have hs_M : ∀ M : ℕ, MeasurableSet[G M] s := fun M => (iInf_le G M) s hs
    have hseq_eq : ∀ M : ℕ, ∫ x in s, p M x ∂μ = ∫ x in s, g x ∂μ := by
      intro M
      rw [setIntegral_congr_ae (hle M s (hs_M M)) ((hp_ae M).mono fun _ hx _ => hx)]
      exact setIntegral_condExp (hle M) hg_int (hs_M M)
    have hseq_tendsto : Tendsto (fun M : ℕ => ∫ x in s, p M x ∂μ) atTop
        (𝓝 (∫ x in s, q x ∂μ)) := by
      have hq_s : ∫ x in s, q x ∂μ = ∫ x in s, p_inf x ∂μ :=
        setIntegral_congr_ae (hG_inf_le s hs) (hq_ae_pinf.mono fun _ hx _ => hx)
      rw [hq_s, Metric.tendsto_nhds]
      intro ε hε
      rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hp_tendsto) ε hε) with ⟨N, hN⟩
      refine eventually_atTop.mpr ⟨N, fun M hM => ?_⟩
      rw [Real.dist_eq]
      have hpM_int : Integrable (p M) μ := (Lp.memLp (p M)).integrable one_le_two
      have hpinf_int : Integrable p_inf μ := (Lp.memLp p_inf).integrable one_le_two
      calc
        |(∫ x in s, p M x ∂μ) - ∫ x in s, p_inf x ∂μ|
          = |∫ x in s, (p M x - p_inf x) ∂μ| := by
              rw [← integral_sub hpM_int.integrableOn hpinf_int.integrableOn]
        _ ≤ ∫ x in s, |p M x - p_inf x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |p M x - p_inf x| ∂μ :=
              setIntegral_le_integral (hpM_int.sub hpinf_int).abs
                (Eventually.of_forall fun _ => abs_nonneg _)
        _ = ∫ x, |(p M - p_inf) x| ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (p M) p_inf] with x hx
              rw [hx, Pi.sub_apply]
        _ ≤ ‖p M - p_inf‖ := L1_le_L2_norm (p M - p_inf)
        _ < ε := by simpa [dist_eq_norm] using hN M hM
    have hconst : Tendsto (fun _M : ℕ => ∫ x in s, g x ∂μ) atTop (𝓝 (∫ x in s, q x ∂μ)) :=
      hseq_tendsto.congr hseq_eq
    exact (tendsto_nhds_unique tendsto_const_nhds hconst).symm
  have hq_cond : q =ᵐ[μ] μ[g | ⨅ k : ℕ, G k] :=
    ae_eq_condExp_of_forall_setIntegral_eq hG_inf_le hg_int
      (fun _ _ _ => hq_int.integrableOn) hq_setInt ⟨q, hq_sm_inf, Filter.EventuallyEq.rfl⟩
  have hpinf_cond : (p_inf : X → ℝ) =ᵐ[μ] μ[g | ⨅ k : ℕ, G k] := hq_ae_pinf.symm.trans hq_cond
  refine squeeze_zero (fun M => integral_nonneg fun _ => abs_nonneg _)
    (fun M => (?_ : ∫ x, |μ[g | G M] x - μ[g | ⨅ k : ℕ, G k] x| ∂μ ≤ ‖p M - p_inf‖))
    (by simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hp_tendsto)
  have heq_M : (fun x => |μ[g | G M] x - μ[g | ⨅ k : ℕ, G k] x|) =ᵐ[μ]
      fun x => |(p M - p_inf) x| := by
    filter_upwards [hp_ae M, hpinf_cond, Lp.coeFn_sub (p M) p_inf] with x hx1 hx2 hx3
    rw [hx3, Pi.sub_apply, hx1, hx2]
  rw [integral_congr_ae heq_M]
  exact L1_le_L2_norm (p M - p_inf)

/-- Downward `L¹` conditional expectation convergence for a `ℕ`-indexed antitone family of
sub-σ-algebras and a bounded measurable complex-valued function. -/
theorem tendsto_condExp_L1_downward_nat {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace X)
    (hle : ∀ M, G M ≤ mX) (hanti : Antitone G)
    {f : X → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, ‖μ[f | G M] x - μ[f | ⨅ k : ℕ, G k] x‖ ∂μ) atTop (𝓝 0) := by
  rcases hf_bdd with ⟨C0, hC0⟩
  set C := max 0 C0
  have hC : 0 ≤ C := le_max_left _ _
  have hfC : ∀ x, ‖f x‖ ≤ C := fun x => (hC0 x).trans (le_max_right _ _)
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Eventually.of_forall hfC)
  have hre_t := tendsto_condExp_L1_downward_nat_real (μ := μ) G hle hanti
    (Complex.continuous_re.measurable.comp hf_meas) hC
    (fun x => (Complex.abs_re_le_norm (f x)).trans (hfC x))
  have him_t := tendsto_condExp_L1_downward_nat_real (μ := μ) G hle hanti
    (Complex.continuous_im.measurable.comp hf_meas) hC
    (fun x => (Complex.abs_im_le_norm (f x)).trans (hfC x))
  refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_)
    (by simpa using hre_t.add him_t)
  have hd1 := condExp_complex_re_im (m := G M) (μ := μ) hf_int
  have hd2 := condExp_complex_re_im (m := ⨅ k : ℕ, G k) (μ := μ) hf_int
  have hbound : ∀ᵐ x ∂μ, ‖μ[f | G M] x - μ[f | ⨅ k : ℕ, G k] x‖ ≤
      |μ[fun y => (f y).re | G M] x - μ[fun y => (f y).re | ⨅ k : ℕ, G k] x| +
      |μ[fun y => (f y).im | G M] x - μ[fun y => (f y).im | ⨅ k : ℕ, G k] x| := by
    filter_upwards [hd1, hd2] with x hx1 hx2
    rw [hx1, hx2]
    set a : ℝ := μ[fun y => (f y).re | G M] x - μ[fun y => (f y).re | ⨅ k : ℕ, G k] x
    set b : ℝ := μ[fun y => (f y).im | G M] x - μ[fun y => (f y).im | ⨅ k : ℕ, G k] x
    have hsub :
        ((μ[fun y => (f y).re | G M] x : ℂ) +
          (μ[fun y => (f y).im | G M] x : ℂ) * Complex.I) -
        ((μ[fun y => (f y).re | ⨅ k : ℕ, G k] x : ℂ) +
          (μ[fun y => (f y).im | ⨅ k : ℕ, G k] x : ℂ) * Complex.I) =
        (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [a, b]; push_cast; ring
    rw [hsub]
    calc
      ‖(a : ℂ) + (b : ℂ) * Complex.I‖
        ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |a| + |b| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hint_re : Integrable (fun x =>
      |μ[fun y => (f y).re | G M] x - μ[fun y => (f y).re | ⨅ k : ℕ, G k] x|) μ :=
    ((integrable_condExp (μ := μ) (m := G M) (f := fun y => (f y).re)).sub
      (integrable_condExp (μ := μ) (m := ⨅ k : ℕ, G k) (f := fun y => (f y).re))).abs
  have hint_im : Integrable (fun x =>
      |μ[fun y => (f y).im | G M] x - μ[fun y => (f y).im | ⨅ k : ℕ, G k] x|) μ :=
    ((integrable_condExp (μ := μ) (m := G M) (f := fun y => (f y).im)).sub
      (integrable_condExp (μ := μ) (m := ⨅ k : ℕ, G k) (f := fun y => (f y).im))).abs
  calc
    ∫ x, ‖μ[f | G M] x - μ[f | ⨅ k : ℕ, G k] x‖ ∂μ
      ≤ ∫ x, (|μ[fun y => (f y).re | G M] x - μ[fun y => (f y).re | ⨅ k : ℕ, G k] x| +
          |μ[fun y => (f y).im | G M] x - μ[fun y => (f y).im | ⨅ k : ℕ, G k] x|) ∂μ :=
        integral_mono_ae
          ((integrable_condExp (μ := μ) (m := G M) (f := f)).sub
            (integrable_condExp (μ := μ) (m := ⨅ k : ℕ, G k) (f := f))).norm
          (hint_re.add hint_im) hbound
    _ = (∫ x, |μ[fun y => (f y).re | G M] x - μ[fun y => (f y).re | ⨅ k : ℕ, G k] x| ∂μ) +
          ∫ x, |μ[fun y => (f y).im | G M] x - μ[fun y => (f y).im | ⨅ k : ℕ, G k] x| ∂μ :=
        integral_add hint_re hint_im

/-- **Downward `L¹` martingale convergence** (`tendsto_condExp_L1_downward`) for a `ℤ`-indexed
monotone filtration `(F m)_{m ∈ ℤ}` and bounded measurable `f : X → ℂ`. -/
theorem tendsto_condExp_L1_downward {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F : ℤ → MeasurableSpace X)
    (hle : ∀ m : ℤ, F m ≤ mX) (hmono : Monotone F)
    {f : X → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, ‖μ[f | F (-(M : ℤ))] x - μ[f | ⨅ m : ℤ, F m] x‖ ∂μ)
      atTop (𝓝 0) := by
  have hiInf_eq : (⨅ m : ℤ, F m) = (⨅ M : ℕ, F (-(M : ℤ))) := by
    apply le_antisymm
    · exact le_iInf fun M => iInf_le F (-(M : ℤ))
    · refine le_iInf fun m => ?_
      refine iInf_le_of_le (Int.toNat (-m)) ?_
      apply hmono
      omega
  rw [hiInf_eq]
  exact tendsto_condExp_L1_downward_nat (fun M : ℕ => F (-(M : ℤ)))
    (fun M => hle (-(M : ℤ)))
    (fun a b hab => hmono (neg_le_neg (Int.ofNat_le.mpr hab)))
    hf_meas hf_bdd

end MartingaleConvergence

/-! ## Section 4: Sub-σ-algebra a.e. inclusion, covariant filtrations, and pull-out helpers -/

section SubSigmaHelpers

theorem sigmaAlgebraLeAE_of_le {X : Type*} {m₁ m₂ : MeasurableSpace X}
    {mX : MeasurableSpace X} {μ : @Measure X mX}
    (h : m₁ ≤ m₂) : SigmaAlgebraLeAE μ m₁ m₂ :=
  fun s hs => ⟨s, h s hs, by simp⟩

theorem sigmaAlgebraLeAE_trans {X : Type*} {m₁ m₂ m₃ : MeasurableSpace X}
    {mX : MeasurableSpace X} {μ : @Measure X mX}
    (h₁₂ : SigmaAlgebraLeAE μ m₁ m₂) (h₂₃ : SigmaAlgebraLeAE μ m₂ m₃) :
    SigmaAlgebraLeAE μ m₁ m₃ := by
  intro s hs
  rcases h₁₂ s hs with ⟨t, ht, hst⟩
  rcases h₂₃ t ht with ⟨u, hu, htu⟩
  refine ⟨u, hu, nonpos_iff_eq_zero.mp ?_⟩
  calc
    μ (symmDiff s u) ≤ μ (symmDiff s t ∪ symmDiff t u) :=
      measure_mono (symmDiff_triangle s t u)
    _ ≤ μ (symmDiff s t) + μ (symmDiff t u) := measure_union_le _ _
    _ = 0 := by rw [hst, htu, add_zero]

lemma ae_eq_set_of_symmDiff_zero {X : Type*} {mX : MeasurableSpace X} {μ : @Measure X mX}
    {s t : Set X} (h : μ (symmDiff s t) = 0) : s =ᵐ[μ] t := by
  rw [eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simp only [Set.mem_ofPred_eq] at hx
  rw [Set.mem_symmDiff]
  tauto

/-- Transfer `Measurable[m₁]` to `AEStronglyMeasurable[m₂]` for real-valued functions when
`SigmaAlgebraLeAE μ m₁ m₂`. -/
theorem aestronglyMeasurable_real_of_sigmaAlgebraLeAE {X : Type*}
    {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    (h₁₂ : SigmaAlgebraLeAE μ m₁ m₂) {f : X → ℝ} (hf : Measurable[m₁] f) :
    AEStronglyMeasurable[m₂] f μ := by
  have hsimple : ∀ (φ : @SimpleFunc X m₁ ℝ),
      ∃ g : X → ℝ, Measurable[m₂] g ∧ (φ : X → ℝ) =ᵐ[μ] g := by
    intro φ
    classical
    let R : Finset ℝ := @SimpleFunc.range X ℝ m₁ φ
    have hmem_R : ∀ x : X, φ x ∈ R := fun x => @SimpleFunc.mem_range_self X ℝ m₁ φ x
    have hfiber : ∀ r : ℝ, MeasurableSet[m₁] (φ ⁻¹' {r}) :=
      fun r => @SimpleFunc.measurableSet_fiber X ℝ m₁ φ r
    have hset : ∀ r : R, ∃ t : Set X, MeasurableSet[m₂] t ∧ (φ ⁻¹' {r.1}) =ᵐ[μ] t := by
      intro r
      rcases h₁₂ (φ ⁻¹' {r.1}) (hfiber r.1) with ⟨t, ht, hst⟩
      exact ⟨t, ht, ae_eq_set_of_symmDiff_zero hst⟩
    choose t ht_meas ht_ae using hset
    refine ⟨fun x => ∑ r : R, (t r).indicator (fun _ => r.1) x,
      measurable_sum_indicators_of m₂ Finset.univ t (fun r => r.1) ht_meas, ?_⟩
    have hall : ∀ᵐ x ∂μ, ∀ r : R, (x ∈ φ ⁻¹' {r.1} ↔ x ∈ t r) :=
      ae_all_iff.mpr fun r => eventuallyEqSet_iff.mp (ht_ae r)
    filter_upwards [hall] with x hx
    have hsum_orig : φ x =
        ∑ r : R, (φ ⁻¹' {r.1}).indicator (fun _ => r.1) x := by
      rw [Finset.sum_eq_single ⟨φ x, hmem_R x⟩]
      · rw [Set.indicator_of_mem (by simp)]
      · rintro ⟨r, hr⟩ _ hne
        have hxr : x ∉ φ ⁻¹' {r} := fun h => hne (Subtype.ext h.symm)
        exact Set.indicator_of_notMem hxr (fun _ : X => r)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_orig]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hxr : x ∈ φ ⁻¹' {r.1}
    · have hxt : x ∈ t r := (hx r).mp hxr
      rw [Set.indicator_of_mem hxr, Set.indicator_of_mem hxt]
    · have hxt : x ∉ t r := fun h => hxr ((hx r).mpr h)
      rw [Set.indicator_of_notMem hxr, Set.indicator_of_notMem hxt]
  rcases exists_simpleFunc_tendsto_real m₁ hf with ⟨approx, happrox_conv⟩
  choose g hg_meas hg_ae using fun n => hsimple (approx n)
  let g_lim : X → ℝ := fun x => (limsup (fun n : ℕ => ((g n x : ℝ) : EReal)) atTop).toReal
  have hglim_meas : Measurable[m₂] g_lim := measurable_limsup_toReal_of m₂ g hg_meas
  have hglim_sm : StronglyMeasurable[m₂] g_lim :=
    stronglyMeasurable_of_measurable_sub m₂ hglim_meas
  refine ⟨g_lim, hglim_sm, ?_⟩
  filter_upwards [ae_all_iff.mpr hg_ae] with x hx
  have hgx : Tendsto (fun n : ℕ => g n x) atTop (𝓝 (f x)) :=
    (happrox_conv x).congr hx
  have h_ereal : Tendsto (fun n : ℕ => ((g n x : ℝ) : EReal)) atTop (𝓝 (f x : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hgx
  dsimp [g_lim]
  rw [h_ereal.limsup_eq, EReal.toReal_coe]

/-- Transfer `Measurable[m₁]` to `AEStronglyMeasurable[m₂]` for complex-valued functions when
`SigmaAlgebraLeAE μ m₁ m₂`. -/
theorem aestronglyMeasurable_complex_of_sigmaAlgebraLeAE {X : Type*}
    {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    (h₁₂ : SigmaAlgebraLeAE μ m₁ m₂) {f : X → ℂ} (hf : Measurable[m₁] f) :
    AEStronglyMeasurable[m₂] f μ := by
  have hre := aestronglyMeasurable_real_of_sigmaAlgebraLeAE h₁₂
    (measurable_comp_sub m₁ Complex.continuous_re.measurable hf)
  have him := aestronglyMeasurable_real_of_sigmaAlgebraLeAE h₁₂
    (measurable_comp_sub m₁ Complex.continuous_im.measurable hf)
  rcases hre with ⟨gre, hgre_sm, hgre_ae⟩
  rcases him with ⟨gim, hgim_sm, hgim_ae⟩
  have hgre_m : Measurable[m₂] gre := measurable_of_stronglyMeasurable_sub m₂ hgre_sm
  have hgim_m : Measurable[m₂] gim := measurable_of_stronglyMeasurable_sub m₂ hgim_sm
  refine ⟨fun x => (gre x : ℂ) + (gim x : ℂ) * Complex.I,
    stronglyMeasurable_complex_mk_of m₂ hgre_m hgim_m, ?_⟩
  filter_upwards [hgre_ae, hgim_ae] with x hx1 hx2
  change (f x).re = gre x at hx1
  change (f x).im = gim x at hx2
  rw [← hx1, ← hx2, Complex.re_add_im]

/-- Tower property `μ[μ[f | m₂] | m₁] =ᵐ[μ] μ[f | m₁]` under `SigmaAlgebraLeAE μ m₁ m₂`. -/
theorem condExp_condExp_of_sigmaAlgebraLeAE {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mX) (hm₂ : m₂ ≤ mX) (h₁₂ : SigmaAlgebraLeAE μ m₁ m₂)
    {f : X → E} (hf : Integrable f μ) :
    μ[μ[f | m₂] | m₁] =ᵐ[μ] μ[f | m₁] := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₁
    (integrable_condExp (μ := μ) (m := m₂) (f := f))
    (fun _ _ _ => (integrable_condExp (μ := μ) (m := m₁) (f := f)).integrableOn)
    (fun s hs _ => ?_)
    ⟨μ[f | m₁], stronglyMeasurable_condExp (m := m₁) (μ := μ) (f := f),
      Filter.EventuallyEq.rfl⟩
  rcases h₁₂ s hs with ⟨t, ht, hst⟩
  have hst_ae : s =ᵐ[μ] t := ae_eq_set_of_symmDiff_zero hst
  rw [setIntegral_condExp hm₁ hf hs, setIntegral_congr_set hst_ae,
    ← setIntegral_condExp hm₂ hf ht, setIntegral_congr_set hst_ae.symm]

/-- Conditional expectations w.r.t. `SigmaAlgebraEqAE`-equivalent sub-σ-algebras agree `a.e.` -/
theorem condExp_congr_sigmaAlgebraEqAE_complex {X : Type*} {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mX) (hm₂ : m₂ ≤ mX) (heq : SigmaAlgebraEqAE μ m₁ m₂)
    {f : X → ℂ} (hf : Integrable f μ) :
    μ[f | m₁] =ᵐ[μ] μ[f | m₂] := by
  have hm₁_meas : Measurable[m₁] (μ[f | m₁]) :=
    measurable_of_stronglyMeasurable_sub m₁
      (stronglyMeasurable_condExp (m := m₁) (μ := μ) (f := f))
  have hae_m₂ : AEStronglyMeasurable[m₂] (μ[f | m₁]) μ :=
    aestronglyMeasurable_complex_of_sigmaAlgebraLeAE heq.1 hm₁_meas
  have h1 : μ[μ[f | m₁] | m₂] =ᵐ[μ] μ[f | m₁] :=
    condExp_of_aestronglyMeasurable' hm₂ hae_m₂
      (integrable_condExp (μ := μ) (m := m₁) (f := f))
  have h2 : μ[μ[f | m₁] | m₂] =ᵐ[μ] μ[f | m₂] :=
    condExp_condExp_of_sigmaAlgebraLeAE hm₂ hm₁ heq.2 hf
  exact h1.symm.trans h2

/-- Conditional expectation commutes with a measure-preserving map `T`:
`μ[d ∘ T | m.comap T] =ᵐ[μ] (μ[d | m]) ∘ T`. -/
theorem condExp_comp_measurePreserving {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ mX) {d : X → E} (hd : Integrable d μ) :
    μ[d ∘ T | m.comap T] =ᵐ[μ] (μ[d | m]) ∘ T := by
  have hcomap_le : m.comap T ≤ mX := fun s hs => by
    rcases hs with ⟨t, ht, rfl⟩
    exact hT.measurable (hm t ht)
  have hcomp_int : Integrable (d ∘ T) μ := hT.integrable_comp_of_integrable hd
  have hcond_int : Integrable (μ[d | m]) μ := integrable_condExp (μ := μ) (m := m) (f := d)
  have hcond_comp_int : Integrable ((μ[d | m]) ∘ T) μ :=
    hT.integrable_comp_of_integrable hcond_int
  have hcond_sm : StronglyMeasurable[m] (μ[d | m]) :=
    stronglyMeasurable_condExp (m := m) (μ := μ) (f := d)
  have hT_comap : @Measurable X X (m.comap T) m T := fun _ hs => ⟨_, hs, rfl⟩
  have hcond_comp_sm : StronglyMeasurable[m.comap T] ((μ[d | m]) ∘ T) :=
    hcond_sm.comp_measurable hT_comap
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hcomap_le hcomp_int
    (fun _ _ _ => hcond_comp_int.integrableOn) (fun s hs _ => ?_)
    ⟨(μ[d | m]) ∘ T, hcond_comp_sm, Filter.EventuallyEq.rfl⟩
  rcases hs with ⟨t, ht, rfl⟩
  have ht_mX : MeasurableSet[mX] t := hm t ht
  have hpre : ∀ {u : X → E}, Integrable u μ →
      ∫ x in T ⁻¹' t, (u ∘ T) x ∂μ = ∫ y in t, u y ∂μ := by
    intro _u _hu
    rw [← integral_indicator (hT.measurable ht_mX), ← integral_indicator ht_mX]
    have hind : (T ⁻¹' t).indicator (_u ∘ T) = (t.indicator _u) ∘ T := by
      ext x; by_cases hx : T x ∈ t <;> simp [hx]
    rw [hind]
    have hmap := integral_map hT.aemeasurable
      (hT.map_eq.symm ▸ (_hu.indicator ht_mX).aestronglyMeasurable)
    rw [hT.map_eq] at hmap
    exact hmap.symm
  rw [hpre hcond_int, setIntegral_condExp hm hd ht, hpre hd]

/-- Pull-out property for complex multiplication under conditional expectation:
if `u` is `AEStronglyMeasurable[m]`, `u * v` and `v` are integrable, then
`μ[u * v | m] =ᵐ[μ] u * μ[v | m]`. -/
theorem condExp_mul_of_aestronglyMeasurable_left_complex {X : Type*} {m : MeasurableSpace X}
    [MeasurableSpace X] {μ : Measure X} {u v : X → ℂ}
    (hu : AEStronglyMeasurable[m] u μ) (huv : Integrable (fun x => u x * v x) μ)
    (hv : Integrable v μ) :
    μ[fun x => u x * v x | m] =ᵐ[μ] fun x => u x * μ[v | m] x :=
  condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu huv hv

/-- `CovariantFiltration` shift measurability: if `d` is `Measurable[fil.F m₀]`, `g : H`,
and `m₀ + evalInt φ g ≤ m₁`, then `x ↦ d (S.act g.1 x)` is `AEStronglyMeasurable[fil.F m₁]`. -/
theorem CovariantFiltration.aestronglyMeasurable_act_complex
    {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) (g : H) {m₀ m₁ : ℤ}
    (hm : m₀ + evalInt φ g ≤ m₁) {d : X → ℂ} (hd : Measurable[fil.F m₀] d) :
    AEStronglyMeasurable[fil.F m₁] (fun x => d (S.act g.1 x)) μ := by
  have hcomap : Measurable[(fil.F m₀).comap (S.act g.1)] (fun x => d (S.act g.1 x)) :=
    fun s hs => ⟨d ⁻¹' s, hd hs, rfl⟩
  have hle : SigmaAlgebraLeAE μ ((fil.F m₀).comap (S.act g.1)) (fil.F m₁) :=
    sigmaAlgebraLeAE_trans (fil.covariant g m₀).1 (sigmaAlgebraLeAE_of_le (fil.mono hm))
  exact aestronglyMeasurable_complex_of_sigmaAlgebraLeAE hle hcomap

/-- `CovariantFiltration` martingale difference shift: if `μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0`, then
`μ[(fun x => d (S.act g.1 x)) | fil.F (m₀ + evalInt φ g - 1)] =ᵐ[μ] 0`. -/
theorem CovariantFiltration.condExp_act_eq_zero
    {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) (g : H) (m₀ : ℤ)
    {d : X → ℂ} (hd_int : Integrable d μ) (hd0 : μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) :
    μ[fun x => d (S.act g.1 x) | fil.F (m₀ + evalInt φ g - 1)] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := S.isProb
  have hidx : m₀ + evalInt φ g - 1 = (m₀ - 1) + evalInt φ g := by ring
  rw [hidx]
  have hcomap_le : (fil.F (m₀ - 1)).comap (S.act g.1) ≤ ‹MeasurableSpace X› := fun s hs => by
    rcases hs with ⟨t, ht, rfl⟩
    exact (S.mp g.1).measurable (fil.le_ambient (m₀ - 1) t ht)
  have h1 : μ[fun x => d (S.act g.1 x) | fil.F ((m₀ - 1) + evalInt φ g)] =ᵐ[μ]
      μ[fun x => d (S.act g.1 x) | (fil.F (m₀ - 1)).comap (S.act g.1)] :=
    (condExp_congr_sigmaAlgebraEqAE_complex hcomap_le (fil.le_ambient _)
      (fil.covariant g (m₀ - 1)) ((S.mp g.1).integrable_comp_of_integrable hd_int)).symm
  have h2 : μ[fun x => d (S.act g.1 x) | (fil.F (m₀ - 1)).comap (S.act g.1)] =ᵐ[μ]
      (μ[d | fil.F (m₀ - 1)]) ∘ S.act g.1 :=
    condExp_comp_measurePreserving (S.mp g.1) (fil.le_ambient (m₀ - 1)) hd_int
  have h3 : (μ[d | fil.F (m₀ - 1)]) ∘ S.act g.1 =ᵐ[μ] 0 :=
    (S.mp g.1).quasiMeasurePreserving.ae_eq_comp hd0
  exact h1.trans (h2.trans h3)

/-- Conditional expectation with respect to an `a.e.`-trivial sub-σ-algebra is constant `∫ f ∂μ`. -/
theorem condExp_of_isTrivialSigmaAlgebraAE {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (htriv : IsTrivialSigmaAlgebraAE μ m) {f : X → E} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun _ => ∫ y, f y ∂μ := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => (integrable_const _).integrableOn) (fun s hs _ => ?_)
    ⟨fun _ => ∫ y, f y ∂μ, stronglyMeasurable_const, Filter.EventuallyEq.rfl⟩
  rcases htriv s hs with hs0 | hsc0
  · rw [Measure.restrict_eq_zero.mpr hs0, integral_zero_measure, integral_zero_measure]
  · have huniv : s =ᵐ[μ] Set.univ := by
      rw [eventuallyEqSet_iff, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hsc0
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true] at hx
      exact hx
    rw [setIntegral_congr_set huniv, setIntegral_congr_set huniv, Measure.restrict_univ]
    simp

end SubSigmaHelpers

end NilpotentGowers.Proofs.BirkhoffMartingale
