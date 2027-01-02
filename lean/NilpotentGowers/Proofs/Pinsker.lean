-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Proofs.BirkhoffMartingale
public import NilpotentGowers.Proofs.HalfSpace
@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open NilpotentGowers.Proofs.BirkhoffMartingale
open NilpotentGowers.Proofs.HalfSpace
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.Pinsker

universe u v

/-! ## Section 1: Conditional Shannon entropy toolkit -/

section CondEntropyToolkit

/-- Indicator of fiber `p ⁻¹' {a}` as a real-valued function. -/
private def fiberInd {X ι : Type*} (p : X → ι) (a : ι) : X → ℝ :=
  Set.indicator (p ⁻¹' {a}) (fun _ => (1 : ℝ))

private lemma fiberInd_nonneg {X ι : Type*} (p : X → ι) (a : ι) (x : X) :
    0 ≤ fiberInd p a x := by
  unfold fiberInd Set.indicator
  split_ifs <;> norm_num

private lemma fiberInd_le_one {X ι : Type*} (p : X → ι) (a : ι) (x : X) :
    fiberInd p a x ≤ 1 := by
  unfold fiberInd Set.indicator
  split_ifs <;> norm_num

private lemma fiberInd_eq_zero_or_one {X ι : Type*} (p : X → ι) (a : ι) (x : X) :
    fiberInd p a x = 0 ∨ fiberInd p a x = 1 := by
  unfold fiberInd Set.indicator
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma sum_fiberInd_eq_one {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : X → ι) (x : X) :
    ∑ a : ι, fiberInd p a x = 1 := by
  classical
  unfold fiberInd Set.indicator
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p x))]
  have her : ∑ a ∈ Finset.univ.erase (p x), (if x ∈ p ⁻¹' {a} then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : p x ≠ a := (Finset.ne_of_mem_erase ha).symm
    simp [hne]
  rw [her, zero_add]
  simp

private lemma measurable_fiberInd {X ι : Type*} (m : MeasurableSpace X)
    {p : X → ι} (hp : ∀ a : ι, m.MeasurableSet' (p ⁻¹' {a})) (a : ι) :
    Measurable[m] (fiberInd p a) := by
  let _ : MeasurableSpace X := m
  exact measurable_const.indicator (hp a)

private lemma stronglyMeasurable_fiberInd {X ι : Type*} (m : MeasurableSpace X)
    {p : X → ι} (hp : ∀ a : ι, m.MeasurableSet' (p ⁻¹' {a})) (a : ι) :
    StronglyMeasurable[m] (fiberInd p a) := by
  let _ : MeasurableSpace X := m
  exact stronglyMeasurable_const.indicator (hp a)

private lemma integrable_fiberInd {X ι : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) (a : ι) :
    Integrable (fiberInd p a) μ :=
  Integrable.of_bound (measurable_fiberInd mX hp a).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fiberInd_nonneg p a x)]
      exact fiberInd_le_one p a x)

private lemma condExp_fiberInd_bounds {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) (a : ι) :
    (∀ᵐ x ∂μ, 0 ≤ μ[fiberInd p a | m] x) ∧ (∀ᵐ x ∂μ, μ[fiberInd p a | m] x ≤ 1) := by
  refine ⟨condExp_nonneg (Eventually.of_forall (fiberInd_nonneg p a)), ?_⟩
  have hle : μ[fiberInd p a | m] ≤ᵐ[μ] μ[(fun _ : X => (1 : ℝ)) | m] :=
    condExp_mono (integrable_fiberInd hp a) (integrable_const 1)
      (Eventually.of_forall (fiberInd_le_one p a))
  rw [condExp_const hm (1 : ℝ)] at hle
  exact hle

private lemma negMulLog_bounds_of_unit {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ Real.negMulLog t ∧ Real.negMulLog t ≤ 1 :=
  ⟨Real.negMulLog_nonneg h0 h1, (Real.negMulLog_le_one_sub_self h0).trans (by linarith)⟩

private lemma integrable_negMulLog_condExp_fiberInd {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) (a : ι) :
    Integrable (fun x => Real.negMulLog (μ[fiberInd p a | m] x)) μ := by
  rcases condExp_fiberInd_bounds μ hm hp a with ⟨h0, h1⟩
  have hsm : StronglyMeasurable (fun x => Real.negMulLog (μ[fiberInd p a | m] x)) :=
    Real.continuous_negMulLog.comp_stronglyMeasurable
      ((stronglyMeasurable_condExp (m := m) (μ := μ) (f := fiberInd p a)).mono hm)
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
  filter_upwards [h0, h1] with x hx0 hx1
  rcases negMulLog_bounds_of_unit hx0 hx1 with ⟨hn0, hn1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hn0]
  exact hn1

private lemma integrable_sum_finset {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma condExp_sum_finset {X α : Type*} {m : MeasurableSpace X}
    [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun x => ∑ i ∈ s, f i x | m] =ᵐ[μ] fun x => ∑ i ∈ s, μ[f i | m] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)) m
    filter_upwards [hadd, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)] with x hx1 hx2
    have hfun : (fun y => f a y + ∑ i ∈ s, f i y) = f a + (fun y => ∑ i ∈ s, f i y) := rfl
    rw [hfun]
    simp only [Pi.add_apply] at hx1
    rw [hx1, hx2]

/-- Subadditivity of `Real.negMulLog` on finite nonnegative sums:
`negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, negMulLog (f i)` whenever `f i ≥ 0`. -/
private lemma negMulLog_finset_sum_le {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  let S := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · change Real.negMulLog S ≤ _
    rw [← hS0, Real.negMulLog_zero]
    have hall0 : ∀ i ∈ s, f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    refine Finset.sum_nonneg fun i hi => ?_
    rw [hall0 i hi, Real.negMulLog_zero]
  · have hterm : ∀ i ∈ s, -(f i) * Real.log S ≤ Real.negMulLog (f i) := by
      intro i hi
      rcases eq_or_lt_of_le (hf i hi) with hfi0 | hfi_pos
      · rw [← hfi0, Real.negMulLog_zero]; simp
      · have hle_S : f i ≤ S := Finset.single_le_sum hf hi
        have hlog : Real.log (f i) ≤ Real.log S := Real.log_le_log hfi_pos hle_S
        unfold Real.negMulLog
        nlinarith
    calc
      Real.negMulLog S = -(∑ i ∈ s, f i) * Real.log S := rfl
      _ = ∑ i ∈ s, (-(f i) * Real.log S) := by rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      _ ≤ ∑ i ∈ s, Real.negMulLog (f i) := Finset.sum_le_sum hterm

private lemma condEntropy_eq_sum_integral {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ p m =
      ∑ a : ι, ∫ x, Real.negMulLog (μ[fiberInd p a | m] x) ∂μ := by
  unfold condEntropy fiberInd
  exact integral_sum_finset Finset.univ
    (fun a _ => integrable_negMulLog_condExp_fiberInd hm hp a)

private lemma condEntropy_nonneg {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    0 ≤ condEntropy μ p m := by
  rw [condEntropy_eq_sum_integral hm hp]
  refine Finset.sum_nonneg fun a _ => integral_nonneg_of_ae ?_
  rcases condExp_fiberInd_bounds μ hm hp a with ⟨h0, h1⟩
  filter_upwards [h0, h1] with x hx0 hx1
  exact Real.negMulLog_nonneg hx0 hx1

private lemma condEntropy_bot_eq_shannonEntropy {X ι : Type*}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ p (⊥ : MeasurableSpace X) = shannonEntropy μ p := by
  have hm : (⊥ : MeasurableSpace X) ≤ mX := bot_le
  rw [condEntropy_eq_sum_integral hm hp]
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcond_bot : μ[fiberInd p a | (⊥ : MeasurableSpace X)] =ᵐ[μ]
      fun _ : X => (μ (p ⁻¹' {a})).toReal := by
    have hsm : StronglyMeasurable[⊥] (fun _ : X => (μ (p ⁻¹' {a})).toReal) := by
      let _ : MeasurableSpace X := ⊥
      exact stronglyMeasurable_const
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_fiberInd hp a)
      (fun _ _ _ => integrable_const _) ?_ hsm.aestronglyMeasurable
    intro s hs _
    rw [MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, one_smul]
      unfold fiberInd
      rw [integral_indicator_const _ (hp a), Measure.real, smul_eq_mul, mul_one]
  have hae : (fun x => Real.negMulLog (μ[fiberInd p a | (⊥ : MeasurableSpace X)] x)) =ᵐ[μ]
      fun _ : X => Real.negMulLog ((μ (p ⁻¹' {a})).toReal) := by
    filter_upwards [hcond_bot] with x hx
    rw [hx]
  rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Anti-monotonicity of conditional Shannon entropy in `m` (modulo `μ`-null sets). -/
private lemma condEntropy_anti_of_sigmaAlgebraLeAE {X ι : Type*} {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ mX) (hm₂ : m₂ ≤ mX) (hle : SigmaAlgebraLeAE μ m₁ m₂)
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ p m₂ ≤ condEntropy μ p m₁ := by
  rw [condEntropy_eq_sum_integral hm₂ hp, condEntropy_eq_sum_integral hm₁ hp]
  refine Finset.sum_le_sum fun a _ => ?_
  let g : X → ℝ := μ[fiberInd p a | m₂]
  rcases condExp_fiberInd_bounds μ hm₂ hp a with ⟨hg0, _⟩
  have hg_int : Integrable g μ := integrable_condExp
  have hng_int : Integrable (Real.negMulLog ∘ g) μ :=
    integrable_negMulLog_condExp_fiberInd hm₂ hp a
  have hjensen : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ] Real.negMulLog ∘ μ[g | m₁] :=
    Real.concaveOn_negMulLog.condExp_map_le hm₁
      Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
      hg0 isClosed_Ici hg_int hng_int
  have htower : μ[g | m₁] =ᵐ[μ] μ[fiberInd p a | m₁] :=
    condExp_condExp_of_sigmaAlgebraLeAE hm₁ hm₂ hle (integrable_fiberInd hp a)
  have hpt : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ]
      fun x => Real.negMulLog (μ[fiberInd p a | m₁] x) := by
    filter_upwards [hjensen, htower] with x hx1 hx2
    dsimp [Function.comp] at hx1
    rw [← hx2]
    exact hx1
  calc
    ∫ x, Real.negMulLog (g x) ∂μ
      = ∫ x, μ[Real.negMulLog ∘ g | m₁] x ∂μ := (integral_condExp hm₁).symm
    _ ≤ ∫ x, Real.negMulLog (μ[fiberInd p a | m₁] x) ∂μ :=
        integral_mono_ae integrable_condExp (integrable_negMulLog_condExp_fiberInd hm₁ hp a) hpt

private lemma condEntropy_anti {X ι : Type*} {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm₂ : m₂ ≤ mX) (hle : m₁ ≤ m₂)
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ p m₂ ≤ condEntropy μ p m₁ :=
  condEntropy_anti_of_sigmaAlgebraLeAE (hle.trans hm₂) hm₂ (sigmaAlgebraLeAE_of_le hle) hp

private lemma condEntropy_le_shannonEntropy {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ p m ≤ shannonEntropy μ p := by
  rw [← condEntropy_bot_eq_shannonEntropy hp]
  exact condEntropy_anti hm bot_le hp

private lemma shannonEntropy_nonneg {X ι : Type*} [mX : MeasurableSpace X] [Fintype ι]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    0 ≤ shannonEntropy μ p := by
  rw [← condEntropy_bot_eq_shannonEntropy hp]
  exact condEntropy_nonneg bot_le hp

/-- Upper bound `H(p) ≤ log |ι|` by concave Jensen on `Real.negMulLog`. -/
private lemma shannonEntropy_le_log_card {X ι : Type*} [mX : MeasurableSpace X] [Fintype ι]
    [Nonempty ι] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    shannonEntropy μ p ≤ Real.log (Fintype.card ι : ℝ) := by
  classical
  let k := Fintype.card ι
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hsum_prob : ∑ a : ι, (μ (p ⁻¹' {a})).toReal = 1 := by
    have h1 : ∀ x : X, (1 : ℝ) = ∑ a : ι, fiberInd p a x :=
      fun x => (sum_fiberInd_eq_one p x).symm
    have hint := integral_sum_finset Finset.univ (fun a _ => integrable_fiberInd (μ := μ) hp a)
    have h2 : ∫ x, (∑ a : ι, fiberInd p a x) ∂μ = 1 := by
      simp_rw [← h1]
      simp [Measure.real]
    rw [hint] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold fiberInd
    rw [integral_indicator_const _ (hp a), Measure.real, smul_eq_mul, mul_one]
  have hw0 : ∀ a ∈ (Finset.univ : Finset ι), 0 ≤ (k : ℝ)⁻¹ := fun _ _ => by positivity
  have hw1 : ∑ _a ∈ (Finset.univ : Finset ι), (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk_pos.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1
    (p := fun a => (μ (p ⁻¹' {a})).toReal)
    (fun a _ => ENNReal.toReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one] at hj
  have hrhs : Real.negMulLog ((k : ℝ)⁻¹) = (k : ℝ)⁻¹ * Real.log (k : ℝ) := by
    unfold Real.negMulLog
    rw [Real.log_inv]
    ring
  rw [hrhs] at hj
  unfold shannonEntropy
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hk_pos)).mp hj

/-- Coarsening a partition `q` by `π : ι₂ → ι₁` can only decrease `condEntropy`. -/
private lemma condEntropy_comp_le {X ι₁ ι₂ : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι₁] [Fintype ι₂]
    {μ : Measure X} [IsProbabilityMeasure μ] (hm : m ≤ mX)
    (π : ι₂ → ι₁) {q : X → ι₂} (hq : ∀ b : ι₂, MeasurableSet (q ⁻¹' {b})) :
    condEntropy μ (π ∘ q) m ≤ condEntropy μ q m := by
  classical
  have hπq : ∀ a : ι₁, MeasurableSet ((π ∘ q) ⁻¹' {a}) := by
    intro a
    have hset : (π ∘ q) ⁻¹' {a} = ⋃ b ∈ Finset.univ.filter (fun b => π b = a), q ⁻¹' {b} := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun b _ => hq b
  have hfib_sum : ∀ a : ι₁,
      fiberInd (π ∘ q) a = fun x =>
        ∑ b ∈ Finset.univ.filter (fun b => π b = a), fiberInd q b x := by
    intro a; ext x
    unfold fiberInd Set.indicator
    by_cases ha : π (q x) = a
    · have hmem : q x ∈ Finset.univ.filter (fun b => π b = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [← Finset.sum_erase_add _ _ hmem]
      have her : ∑ b ∈ (Finset.univ.filter (fun b => π b = a)).erase (q x),
          (if x ∈ q ⁻¹' {b} then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : b ≠ q x := Finset.ne_of_mem_erase hb
        simp [hne.symm]
      rw [her, zero_add]
      simp [ha]
    · simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, ha, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      have hπb : π b = a := (Finset.mem_filter.mp hb).2
      have hne : q x ≠ b := fun h => ha (h ▸ hπb)
      simp [hne]
  have hcond_sum : ∀ a : ι₁,
      μ[fiberInd (π ∘ q) a | m] =ᵐ[μ]
        fun x => ∑ b ∈ Finset.univ.filter (fun b => π b = a), μ[fiberInd q b | m] x := by
    intro a
    rw [hfib_sum a]
    exact condExp_sum_finset _ (fun b _ => integrable_fiberInd hq b)
  have hnn_all : ∀ᵐ x ∂μ, ∀ b : ι₂, 0 ≤ μ[fiberInd q b | m] x :=
    ae_all_iff.mpr fun b => (condExp_fiberInd_bounds μ hm hq b).1
  have hsum_all : ∀ᵐ x ∂μ, ∀ a : ι₁,
      μ[fiberInd (π ∘ q) a | m] x =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a), μ[fiberInd q b | m] x :=
    ae_all_iff.mpr hcond_sum
  change (∫ x, ∑ a : ι₁, Real.negMulLog (μ[fiberInd (π ∘ q) a | m] x) ∂μ) ≤
    ∫ x, ∑ b : ι₂, Real.negMulLog (μ[fiberInd q b | m] x) ∂μ
  refine integral_mono_ae
    (integrable_sum_finset _ fun a _ => integrable_negMulLog_condExp_fiberInd hm hπq a)
    (integrable_sum_finset _ fun b _ => integrable_negMulLog_condExp_fiberInd hm hq b) ?_
  filter_upwards [hnn_all, hsum_all] with x hnn hsum
  calc
    ∑ a : ι₁, Real.negMulLog (μ[fiberInd (π ∘ q) a | m] x)
      ≤ ∑ a : ι₁, ∑ b ∈ Finset.univ.filter (fun b => π b = a),
          Real.negMulLog (μ[fiberInd q b | m] x) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hsum a]
        exact negMulLog_finset_sum_le _ (fun b _ => hnn b)
    _ = ∑ b : ι₂, Real.negMulLog (μ[fiberInd q b | m] x) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma shannonEntropy_comp_le {X ι₁ ι₂ : Type*}
    [mX : MeasurableSpace X] [Fintype ι₁] [Fintype ι₂]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : ι₂ → ι₁) {q : X → ι₂} (hq : ∀ b : ι₂, MeasurableSet (q ⁻¹' {b})) :
    shannonEntropy μ (π ∘ q) ≤ shannonEntropy μ q := by
  have hπq : ∀ a : ι₁, MeasurableSet ((π ∘ q) ⁻¹' {a}) := by
    classical
    intro a
    have hset : (π ∘ q) ⁻¹' {a} = ⋃ b ∈ Finset.univ.filter (fun b => π b = a), q ⁻¹' {b} := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun b _ => hq b
  rw [← condEntropy_bot_eq_shannonEntropy hπq, ← condEntropy_bot_eq_shannonEntropy hq]
  exact condEntropy_comp_le bot_le π hq

private lemma condEntropy_equiv {X ι₁ ι₂ : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι₁] [Fintype ι₂]
    {μ : Measure X} [IsProbabilityMeasure μ] (hm : m ≤ mX)
    (e : ι₁ ≃ ι₂) {q : X → ι₁} (hq : ∀ a : ι₁, MeasurableSet (q ⁻¹' {a})) :
    condEntropy μ (e ∘ q) m = condEntropy μ q m := by
  have heq : ∀ b : ι₂, MeasurableSet ((e ∘ q) ⁻¹' {b}) := by
    intro b
    have : (e ∘ q) ⁻¹' {b} = q ⁻¹' {e.symm b} := by
      ext x; simp [Equiv.eq_symm_apply]
    rw [this]; exact hq _
  refine le_antisymm (condEntropy_comp_le hm e hq) ?_
  have hback : q = e.symm ∘ (e ∘ q) := by ext x; simp
  conv_lhs => rw [hback]
  exact condEntropy_comp_le hm e.symm heq

private def actMeasurableEquiv {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (g : G) : X ≃ᵐ X where
  toFun := S.act g
  invFun := S.act g⁻¹
  left_inv x := by rw [← S.act_mul, inv_mul_cancel, S.act_one]
  right_inv x := by rw [← S.act_mul, mul_inv_cancel, S.act_one]
  measurable_toFun := (S.mp g).measurable
  measurable_invFun := (S.mp g⁻¹).measurable

/-- Measure-preserving group-action invariance of conditional Shannon entropy. -/
private lemma condEntropy_comp_act {G X ι : Type*} {m : MeasurableSpace X}
    [Group G] [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X}
    (S : MPSystem G X μ) (hm : m ≤ mX) (g : G)
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    condEntropy μ (fun x => p (S.act g x)) (MeasurableSpace.comap (S.act g) m) =
      condEntropy μ p m := by
  have : IsProbabilityMeasure μ := S.isProb
  have hmT : MeasurableSpace.comap (S.act g) m ≤ mX :=
    fun s ⟨t, ht, hst⟩ => hst ▸ (S.mp g).measurable (hm t ht)
  have hpT : ∀ a : ι, MeasurableSet ((fun x => p (S.act g x)) ⁻¹' {a}) :=
    fun a => (S.mp g).measurable (hp a)
  rw [condEntropy_eq_sum_integral hmT hpT, condEntropy_eq_sum_integral hm hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfib : fiberInd (fun x => p (S.act g x)) a = (fiberInd p a) ∘ (S.act g) := rfl
  have hce : μ[fiberInd (fun x => p (S.act g x)) a | MeasurableSpace.comap (S.act g) m] =ᵐ[μ]
      fun x => μ[fiberInd p a | m] (S.act g x) := by
    rw [hfib]
    exact condExp_comp_measurePreserving (S.mp g) hm (integrable_fiberInd hp a)
  have hae : (fun x =>
      Real.negMulLog
        (μ[fiberInd (fun y => p (S.act g y)) a | MeasurableSpace.comap (S.act g) m] x)) =ᵐ[μ]
      fun x => Real.negMulLog (μ[fiberInd p a | m] (S.act g x)) := by
    filter_upwards [hce] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  have hmp_eq : MeasurePreserving (actMeasurableEquiv S g) μ μ := S.mp g
  exact hmp_eq.integral_comp' (fun y => Real.negMulLog (μ[fiberInd p a | m] y))

/-- Characterization of sets measurable in `m ⊔ comap p₁ ⊤` when `p₁ : X → ι₁` is finite. -/
private lemma mem_sup_comap_finite {X ι₁ : Type*} [Fintype ι₁]
    (m : MeasurableSpace X) (p₁ : X → ι₁) {E : Set X}
    (hE : (m ⊔ MeasurableSpace.comap p₁ ⊤).MeasurableSet' E) :
    ∃ S : ι₁ → Set X, (∀ a, m.MeasurableSet' (S a)) ∧ E = ⋃ a : ι₁, S a ∩ (p₁ ⁻¹' {a}) := by
  classical
  let m_explicit : MeasurableSpace X :=
    { MeasurableSet' := fun A =>
        ∃ S : ι₁ → Set X, (∀ a, m.MeasurableSet' (S a)) ∧ A = ⋃ a : ι₁, S a ∩ (p₁ ⁻¹' {a})
      measurableSet_empty := ⟨fun _ => ∅, fun _ => m.measurableSet_empty, by ext x; simp⟩
      measurableSet_compl := by
        rintro A ⟨S, hSm, rfl⟩
        refine ⟨fun a => (S a)ᶜ, fun a => m.measurableSet_compl _ (hSm a), ?_⟩
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · intro hnot
          refine ⟨p₁ x, ?_, rfl⟩
          intro hxp
          exact hnot ⟨p₁ x, hxp, rfl⟩
        · rintro ⟨a, hnotS, hpa⟩ ⟨b, hbS, hpb⟩
          have hab : a = b := hpa.symm.trans hpb
          subst hab
          exact hnotS hbS
      measurableSet_iUnion := by
        intro f hf
        choose S hSm hf_eq using hf
        refine ⟨fun a => ⋃ n : ℕ, S n a,
          fun a => m.measurableSet_iUnion _ (fun n => hSm n a), ?_⟩
        ext x
        simp only [hf_eq, Set.mem_iUnion, Set.mem_inter_iff]
        tauto }
  have hle : m ⊔ MeasurableSpace.comap p₁ ⊤ ≤ m_explicit := by
    refine sup_le ?_ ?_
    · intro T hT
      refine ⟨fun _ => T, fun _ => hT, ?_⟩
      ext x; simp
    · rintro _ ⟨B, -, rfl⟩
      refine ⟨fun a => if a ∈ B then Set.univ else ∅,
        fun a => by dsimp only; split_ifs; exacts [@MeasurableSet.univ X m, m.measurableSet_empty], ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hx; exact ⟨p₁ x, by simp [hx], rfl⟩
      · rintro ⟨a, ha, rfl⟩; split_ifs at ha with hB <;> simp_all
  exact hle E hE

private lemma clamp01_measurable :
    Measurable (fun z : ℝ × ℝ => if z.2 ≤ 0 then (0 : ℝ) else min 1 (max 0 z.1 / z.2)) := by
  refine Measurable.ite
    (isClosed_le continuous_snd continuous_const).measurableSet
    measurable_const ?_
  exact measurable_const.min
    (((measurable_const.max measurable_fst).div measurable_snd))

private lemma stronglyMeasurable_sub_mul {X : Type*} (m : MeasurableSpace X)
    {u v : X → ℝ} (hu : StronglyMeasurable[m] u) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun x => u x * v x) := by
  let _ : MeasurableSpace X := m
  exact hu.mul hv

private lemma stronglyMeasurable_sub_sum {X ι : Type*} (m : MeasurableSpace X)
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun x => ∑ i ∈ s, f i x) := by
  let _ : MeasurableSpace X := m
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stronglyMeasurable_const : StronglyMeasurable (fun _ : X => (0 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma stronglyMeasurable_sub_clamp01 {X : Type*} (m : MeasurableSpace X)
    {w u : X → ℝ} (hw : StronglyMeasurable[m] w) (hu : StronglyMeasurable[m] u) :
    StronglyMeasurable[m] (fun x => if u x ≤ 0 then (0 : ℝ) else min 1 (max 0 (w x) / u x)) := by
  let _ : MeasurableSpace X := m
  exact (clamp01_measurable.comp (hw.measurable.prodMk hu.measurable)).stronglyMeasurable

/-- **Chain rule for conditional Shannon entropy**:
`H(p₁ ∨ p₂ | m) = H(p₁ | m) + H(p₂ | m ∨ p₁)`. -/
private theorem condEntropy_prod {X ι₁ ι₂ : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι₁] [Fintype ι₂]
    {μ : Measure X} [IsProbabilityMeasure μ] (hm : m ≤ mX)
    {p₁ : X → ι₁} {p₂ : X → ι₂}
    (hp₁ : ∀ a : ι₁, MeasurableSet (p₁ ⁻¹' {a}))
    (hp₂ : ∀ b : ι₂, MeasurableSet (p₂ ⁻¹' {b})) :
    condEntropy μ (fun x => (p₁ x, p₂ x)) m =
      condEntropy μ p₁ m + condEntropy μ p₂ (m ⊔ MeasurableSpace.comap p₁ ⊤) := by
  classical
  have hm_p₁ : MeasurableSpace.comap p₁ ⊤ ≤ mX := by
    rintro _ ⟨B, -, rfl⟩
    have hset : p₁ ⁻¹' B = ⋃ a ∈ Finset.univ.filter (fun a => a ∈ B), p₁ ⁻¹' {a} := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun a _ => hp₁ a
  have hm' : m ⊔ MeasurableSpace.comap p₁ ⊤ ≤ mX := sup_le hm hm_p₁
  have hp12 : ∀ ab : ι₁ × ι₂, MeasurableSet ((fun x => (p₁ x, p₂ x)) ⁻¹' {ab}) := by
    rintro ⟨a, b⟩
    have hset : (fun x => (p₁ x, p₂ x)) ⁻¹' {(a, b)} = (p₁ ⁻¹' {a}) ∩ (p₂ ⁻¹' {b}) := by
      ext x; simp
    rw [hset]
    exact (hp₁ a).inter (hp₂ b)
  let u : ι₁ → X → ℝ := fun a => μ[fiberInd p₁ a | m]
  let w : ι₁ → ι₂ → X → ℝ := fun a b => μ[fiberInd (fun x => (p₁ x, p₂ x)) (a, b) | m]
  let q : ι₁ → ι₂ → X → ℝ :=
    fun a b x => if u a x ≤ 0 then (0 : ℝ) else min 1 (max 0 (w a b x) / u a x)
  have hq_sm : ∀ a b, StronglyMeasurable[m] (q a b) := fun a b =>
    stronglyMeasurable_sub_clamp01 m stronglyMeasurable_condExp stronglyMeasurable_condExp
  have hq_bounds : ∀ a b x, 0 ≤ q a b x ∧ q a b x ≤ 1 := by
    intro a b x
    dsimp [q]
    split_ifs with hu0
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at hu0
      refine ⟨le_min zero_le_one (div_nonneg (le_max_left 0 _) hu0.le), min_le_left 1 _⟩
  have hfib_prod : ∀ (a : ι₁) (b : ι₂) (x : X),
      fiberInd (fun y => (p₁ y, p₂ y)) (a, b) x = fiberInd p₁ a x * fiberInd p₂ b x := by
    intro a b x
    unfold fiberInd Set.indicator
    by_cases ha : p₁ x = a <;> by_cases hb : p₂ x = b <;> simp [ha, hb]
  have hw_ae : ∀ a : ι₁, ∀ᵐ x ∂μ,
      0 ≤ u a x ∧ (∀ b : ι₂, 0 ≤ w a b x ∧ w a b x ≤ u a x) ∧
      (∑ b : ι₂, w a b x) = u a x := by
    intro a
    have hu0 := (condExp_fiberInd_bounds μ hm hp₁ a).1
    have hw0 : ∀ᵐ x ∂μ, ∀ b : ι₂, 0 ≤ w a b x :=
      ae_all_iff.mpr fun b => (condExp_fiberInd_bounds μ hm hp12 (a, b)).1
    have hw_le : ∀ᵐ x ∂μ, ∀ b : ι₂, w a b x ≤ u a x :=
      ae_all_iff.mpr fun b =>
        condExp_mono (integrable_fiberInd hp12 (a, b)) (integrable_fiberInd hp₁ a)
          (Eventually.of_forall fun x => by
            rw [hfib_prod a b x]
            exact mul_le_of_le_one_right (fiberInd_nonneg p₁ a x) (fiberInd_le_one p₂ b x))
    have hw_sum : (fun x => ∑ b : ι₂, w a b x) =ᵐ[μ] u a := by
      have h1 := (condExp_sum_finset (m := m) (s := (Finset.univ : Finset ι₂))
        (fun b _ => integrable_fiberInd (μ := μ) hp12 (a, b))).symm
      have h2 : (fun x => ∑ b : ι₂, fiberInd (fun y => (p₁ y, p₂ y)) (a, b) x) = fiberInd p₁ a := by
        ext x
        simp_rw [hfib_prod a _ x, ← Finset.mul_sum, sum_fiberInd_eq_one p₂ x, mul_one]
      rw [h2] at h1
      exact h1
    filter_upwards [hu0, hw0, hw_le, hw_sum] with x h1 h2 h3 h4
    exact ⟨h1, fun b => ⟨h2 b, h3 b⟩, h4⟩
  have huq_eq : ∀ (a : ι₁) (b : ι₂), (fun x => u a x * q a b x) =ᵐ[μ] w a b := by
    intro a b
    filter_upwards [hw_ae a] with x ⟨hu0, hwb, _⟩
    rcases hwb b with ⟨hw0, hwle⟩
    dsimp [q]
    rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
    · have hu_le : u a x ≤ 0 := by linarith
      have hw_zero : w a b x = 0 := by linarith
      simp [hu_le, hw_zero]
    · have hnot : ¬ u a x ≤ 0 := not_le.mpr hu_pos
      simp only [hnot, ↓reduceIte]
      rw [max_eq_right hw0]
      have hdiv_le1 : w a b x / u a x ≤ 1 := (div_le_one hu_pos).mpr hwle
      rw [min_eq_right hdiv_le1, mul_div_cancel₀ _ hu_pos.ne']
  have hpull_m : ∀ (a : ι₁) {φ_m : X → ℝ},
      StronglyMeasurable[m] φ_m → (∀ x, ‖φ_m x‖ ≤ 1) →
      ∀ (S : Set X), m.MeasurableSet' S →
      ∫ x in S, fiberInd p₁ a x * φ_m x ∂μ = ∫ x in S, u a x * φ_m x ∂μ := by
    intro a φ_m hφ_sm hφ_b S hSm
    have hφ_amb : StronglyMeasurable φ_m := hφ_sm.mono hm
    have hprod_int : Integrable (fun x => φ_m x * fiberInd p₁ a x) μ :=
      Integrable.of_bound
        (hφ_amb.aestronglyMeasurable.mul (measurable_fiberInd mX hp₁ a).aestronglyMeasurable) 1
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs (fiberInd p₁ a x), abs_of_nonneg (fiberInd_nonneg p₁ a x)]
          exact mul_le_of_le_one_right (norm_nonneg _) (fiberInd_le_one p₁ a x) |>.trans (hφ_b x))
    have hce_mul : μ[fun x => φ_m x * fiberInd p₁ a x | m] =ᵐ[μ]
        fun x => φ_m x * u a x :=
      condExp_mul_of_aestronglyMeasurable_left hφ_sm.aestronglyMeasurable
        hprod_int (integrable_fiberInd hp₁ a)
    have hset_ce := setIntegral_condExp hm hprod_int hSm
    calc
      ∫ x in S, fiberInd p₁ a x * φ_m x ∂μ
        = ∫ x in S, φ_m x * fiberInd p₁ a x ∂μ := by
          refine setIntegral_congr_fun (hm S hSm) fun x _ => mul_comm _ _
      _ = ∫ x in S, μ[fun y => φ_m y * fiberInd p₁ a y | m] x ∂μ := hset_ce.symm
      _ = ∫ x in S, φ_m x * u a x ∂μ := setIntegral_congr_ae (hm S hSm) (hce_mul.mono fun _ h _ => h)
      _ = ∫ x in S, u a x * φ_m x ∂μ :=
          setIntegral_congr_fun (hm S hSm) fun x _ => mul_comm _ _
  have hcond_m' : ∀ b : ι₂,
      μ[fiberInd p₂ b | m ⊔ MeasurableSpace.comap p₁ ⊤] =ᵐ[μ]
        fun x => ∑ a : ι₁, fiberInd p₁ a x * q a b x := by
    intro b
    let g_b : X → ℝ := fun x => ∑ a : ι₁, fiberInd p₁ a x * q a b x
    have hg_sm : StronglyMeasurable[m ⊔ MeasurableSpace.comap p₁ ⊤] g_b := by
      refine stronglyMeasurable_sub_sum _ Finset.univ fun a _ =>
        stronglyMeasurable_sub_mul _ ?_ ((hq_sm a b).mono le_sup_left)
      have hp1_c : ∀ c : ι₁, (MeasurableSpace.comap p₁ ⊤).MeasurableSet' (p₁ ⁻¹' {c}) :=
        fun c => ⟨{c}, trivial, rfl⟩
      exact (stronglyMeasurable_fiberInd _ hp1_c a).mono le_sup_right
    have hg_int : Integrable g_b μ :=
      Integrable.of_bound (hg_sm.mono hm').aestronglyMeasurable (Fintype.card ι₁ : ℝ)
        (Eventually.of_forall fun x => by
          change ‖∑ a : ι₁, fiberInd p₁ a x * q a b x‖ ≤ (Fintype.card ι₁ : ℝ)
          refine (norm_sum_le Finset.univ (fun a => fiberInd p₁ a x * q a b x)).trans ?_
          calc
            ∑ a : ι₁, ‖fiberInd p₁ a x * q a b x‖
              ≤ ∑ _a : ι₁, (1 : ℝ) := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [Real.norm_eq_abs, abs_of_nonneg
                  (mul_nonneg (fiberInd_nonneg p₁ a x) (hq_bounds a b x).1)]
                exact mul_le_of_le_one_right (fiberInd_nonneg p₁ a x) (hq_bounds a b x).2
                  |>.trans (fiberInd_le_one p₁ a x)
            _ = (Fintype.card ι₁ : ℝ) := by simp)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm' (integrable_fiberInd hp₂ b)
      (fun _ _ _ => hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable
    intro E hEm' _
    rcases mem_sup_comap_finite m p₁ hEm' with ⟨S, hSm, rfl⟩
    have hdisj : Pairwise (fun a₁ a₂ : ι₁ =>
        Disjoint (S a₁ ∩ (p₁ ⁻¹' {a₁})) (S a₂ ∩ (p₁ ⁻¹' {a₂}))) := by
      intro a₁ a₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    have hmeas_piece : ∀ a : ι₁, MeasurableSet (S a ∩ (p₁ ⁻¹' {a})) :=
      fun a => (hm (S a) (hSm a)).inter (hp₁ a)
    rw [integral_iUnion_fintype hmeas_piece hdisj (fun _ => hg_int.integrableOn),
      integral_iUnion_fintype hmeas_piece hdisj (fun _ => (integrable_fiberInd hp₂ b).integrableOn)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpiece_lhs : ∫ x in S a ∩ (p₁ ⁻¹' {a}), g_b x ∂μ =
        ∫ x in S a, fiberInd p₁ a x * q a b x ∂μ := by
      have h1 : ∫ x in S a ∩ (p₁ ⁻¹' {a}), g_b x ∂μ =
          ∫ x in S a ∩ (p₁ ⁻¹' {a}), q a b x ∂μ := by
        refine setIntegral_congr_fun (hmeas_piece a) fun x hx => ?_
        dsimp [g_b]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        have her : ∑ c ∈ Finset.univ.erase a, fiberInd p₁ c x * q c b x = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne : c ≠ a := Finset.ne_of_mem_erase hc
          have hpa : p₁ x = a := hx.2
          have h0 : fiberInd p₁ c x = 0 := by
            unfold fiberInd Set.indicator; simp [hpa, hne.symm]
          rw [h0, zero_mul]
        have h1_a : fiberInd p₁ a x = 1 := by
          have hpa : p₁ x = a := hx.2
          unfold fiberInd Set.indicator; simp [hpa]
        rw [her, zero_add, h1_a, one_mul]
      have heq_ind : Set.indicator (p₁ ⁻¹' {a}) (q a b) = fun x => fiberInd p₁ a x * q a b x := by
        ext x; unfold fiberInd Set.indicator; split_ifs <;> simp
      rw [h1, ← setIntegral_indicator (hp₁ a), heq_ind]
    have hpiece_rhs : ∫ x in S a ∩ (p₁ ⁻¹' {a}), fiberInd p₂ b x ∂μ =
        ∫ x in S a, fiberInd (fun y => (p₁ y, p₂ y)) (a, b) x ∂μ := by
      have heq_ind : Set.indicator (p₁ ⁻¹' {a}) (fiberInd p₂ b) =
          fiberInd (fun y => (p₁ y, p₂ y)) (a, b) := by
        ext x
        rw [hfib_prod a b x]
        unfold fiberInd Set.indicator; split_ifs <;> simp
      rw [← setIntegral_indicator (hp₁ a), heq_ind]
    rw [hpiece_lhs, hpiece_rhs]
    have hqb_norm : ∀ x, ‖q a b x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq_bounds a b x).1]
      exact (hq_bounds a b x).2
    rw [hpull_m a (hq_sm a b) hqb_norm (S a) (hSm a)]
    calc
      ∫ x in S a, u a x * q a b x ∂μ
        = ∫ x in S a, w a b x ∂μ :=
          setIntegral_congr_ae (hm (S a) (hSm a)) ((huq_eq a b).mono fun _ h _ => h)
      _ = ∫ x in S a, fiberInd (fun y => (p₁ y, p₂ y)) (a, b) x ∂μ :=
          setIntegral_condExp hm (integrable_fiberInd hp12 (a, b)) (hSm a)
  have hterm_p₂ : ∀ b : ι₂,
      ∫ x, Real.negMulLog (μ[fiberInd p₂ b | m ⊔ MeasurableSpace.comap p₁ ⊤] x) ∂μ =
        ∑ a : ι₁, ∫ x, u a x * Real.negMulLog (q a b x) ∂μ := by
    intro b
    have hae : (fun x => Real.negMulLog (μ[fiberInd p₂ b | m ⊔ MeasurableSpace.comap p₁ ⊤] x)) =ᵐ[μ]
        fun x => ∑ a : ι₁, fiberInd p₁ a x * Real.negMulLog (q a b x) := by
      filter_upwards [hcond_m' b] with x hx
      rw [hx]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p₁ x)),
        ← Finset.sum_erase_add Finset.univ
          (fun a => fiberInd p₁ a x * Real.negMulLog (q a b x)) (Finset.mem_univ (p₁ x))]
      have her1 : ∑ a ∈ Finset.univ.erase (p₁ x), fiberInd p₁ a x * q a b x = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne := (Finset.ne_of_mem_erase ha).symm
        unfold fiberInd Set.indicator; simp [hne]
      have her2 : ∑ a ∈ Finset.univ.erase (p₁ x),
          fiberInd p₁ a x * Real.negMulLog (q a b x) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne := (Finset.ne_of_mem_erase ha).symm
        unfold fiberInd Set.indicator; simp [hne]
      have hself : fiberInd p₁ (p₁ x) x = 1 := by
        unfold fiberInd Set.indicator; simp
      rw [her1, her2, zero_add, zero_add, hself, one_mul, one_mul]
    rw [integral_congr_ae hae]
    have hint_each : ∀ a : ι₁,
        Integrable (fun x => fiberInd p₁ a x * Real.negMulLog (q a b x)) μ := by
      intro a
      have hsm_nml : StronglyMeasurable (fun x => Real.negMulLog (q a b x)) :=
        Real.continuous_negMulLog.comp_stronglyMeasurable ((hq_sm a b).mono hm)
      refine Integrable.of_bound
        ((measurable_fiberInd mX hp₁ a).aestronglyMeasurable.mul hsm_nml.aestronglyMeasurable) 1
        (Eventually.of_forall fun x => ?_)
      rcases negMulLog_bounds_of_unit (hq_bounds a b x).1 (hq_bounds a b x).2 with ⟨hn0, hn1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fiberInd_nonneg p₁ a x) hn0)]
      exact mul_le_of_le_one_right (fiberInd_nonneg p₁ a x) hn1 |>.trans (fiberInd_le_one p₁ a x)
    rw [integral_sum_finset Finset.univ fun a _ => hint_each a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm_nml_m : StronglyMeasurable[m] (fun x => Real.negMulLog (q a b x)) := by
      let _ : MeasurableSpace X := m
      exact Real.continuous_negMulLog.comp_stronglyMeasurable (hq_sm a b)
    have hb_nml : ∀ x, ‖Real.negMulLog (q a b x)‖ ≤ 1 := fun x => by
      rcases negMulLog_bounds_of_unit (hq_bounds a b x).1 (hq_bounds a b x).2 with ⟨hn0, hn1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hn0]; exact hn1
    have hset_univ := hpull_m a hsm_nml_m hb_nml Set.univ (@MeasurableSet.univ X m)
    simpa only [Measure.restrict_univ] using hset_univ
  rw [condEntropy_eq_sum_integral hm hp12, condEntropy_eq_sum_integral hm hp₁,
    condEntropy_eq_sum_integral hm' hp₂]
  simp_rw [hterm_p₂]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι₂)), ← Finset.sum_add_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hint_uq : ∀ b : ι₂, Integrable (fun x => u a x * Real.negMulLog (q a b x)) μ := by
    intro b
    have hsm_nml : StronglyMeasurable (fun x => Real.negMulLog (q a b x)) :=
      Real.continuous_negMulLog.comp_stronglyMeasurable ((hq_sm a b).mono hm)
    rcases condExp_fiberInd_bounds μ hm hp₁ a with ⟨hu0, hu1⟩
    refine Integrable.of_bound
      (((stronglyMeasurable_condExp (m := m) (μ := μ) (f := fiberInd p₁ a)).mono hm).aestronglyMeasurable.mul
        hsm_nml.aestronglyMeasurable) 1 ?_
    filter_upwards [hu0, hu1] with x hxu0 hxu1
    rcases negMulLog_bounds_of_unit (hq_bounds a b x).1 (hq_bounds a b x).2 with ⟨hn0, hn1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hxu0 hn0)]
    exact (mul_le_of_le_one_right hxu0 hn1).trans hxu1
  rw [← integral_sum_finset Finset.univ
      (fun b _ => integrable_negMulLog_condExp_fiberInd hm hp12 (a, b)),
    ← integral_sum_finset Finset.univ (fun b _ => hint_uq b),
    ← integral_add (integrable_negMulLog_condExp_fiberInd hm hp₁ a)
      (integrable_sum_finset Finset.univ fun b _ => hint_uq b)]
  refine integral_congr_ae ?_
  filter_upwards [hw_ae a, ae_all_iff.mpr fun b => huq_eq a b] with x ⟨hu0, hwb, hw_sum⟩ huq
  have hmul_id : ∀ b : ι₂,
      Real.negMulLog (w a b x) =
        q a b x * Real.negMulLog (u a x) + u a x * Real.negMulLog (q a b x) := by
    intro b
    rw [← huq b, Real.negMulLog_mul]
  change ∑ b : ι₂, Real.negMulLog (w a b x) =
    Real.negMulLog (u a x) + ∑ b : ι₂, u a x * Real.negMulLog (q a b x)
  simp_rw [hmul_id]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
  · rw [← hu_zero, Real.negMulLog_zero, mul_zero]
  · have hq_sum_one : ∑ b : ι₂, q a b x = 1 := by
      have hq_eq : ∀ b : ι₂, q a b x = w a b x / u a x := by
        intro b
        rcases hwb b with ⟨hw0, hwle⟩
        dsimp [q]
        have hnot : ¬ u a x ≤ 0 := not_le.mpr hu_pos
        simp only [hnot, ↓reduceIte]
        rw [max_eq_right hw0, min_eq_right ((div_le_one hu_pos).mpr hwle)]
      simp_rw [hq_eq, ← Finset.sum_div, hw_sum]
      exact div_self hu_pos.ne'
    rw [hq_sum_one, one_mul]

/-- Upward martingale continuity of conditional Shannon entropy along `(ℱ L)_{L ∈ ℕ}`. -/
private lemma tendsto_condEntropy_iSup_nat {X ι : Type*} (ℱ : ℕ → MeasurableSpace X)
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hℱ_le : ∀ n, ℱ n ≤ mX) (hℱ_mono : Monotone ℱ)
    {p : X → ι} (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    Tendsto (fun n : ℕ => condEntropy μ p (ℱ n)) atTop
      (𝓝 (condEntropy μ p (⨆ n : ℕ, ℱ n))) := by
  have hsup_le : (⨆ n : ℕ, ℱ n) ≤ mX := iSup_le hℱ_le
  simp_rw [condEntropy_eq_sum_integral (hℱ_le _) hp, condEntropy_eq_sum_integral hsup_le hp]
  have hterm : ∀ a : ι,
      Tendsto (fun n : ℕ => ∫ x, Real.negMulLog (μ[fiberInd p a | ℱ n] x) ∂μ) atTop
        (𝓝 (∫ x, Real.negMulLog (μ[fiberInd p a | ⨆ k : ℕ, ℱ k] x) ∂μ)) := by
    intro a
    have hae_ce := tendsto_condExp_ae_upward_nat (μ := μ) ℱ hℱ_le hℱ_mono (fiberInd p a)
    have hbd_n : ∀ n : ℕ, ∀ᵐ x ∂μ,
        ‖Real.negMulLog (μ[fiberInd p a | ℱ n] x)‖ ≤ 1 := by
      intro n
      rcases condExp_fiberInd_bounds μ (hℱ_le n) hp a with ⟨h0, h1⟩
      filter_upwards [h0, h1] with x hx0 hx1
      rcases negMulLog_bounds_of_unit hx0 hx1 with ⟨hn0, hn1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hn0]; exact hn1
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (integrable_negMulLog_condExp_fiberInd (hℱ_le n) hp a).aestronglyMeasurable)
      (integrable_const 1) hbd_n ?_
    filter_upwards [hae_ce] with x hx
    exact (Real.continuous_negMulLog.tendsto _).comp hx
  classical
  have hsum : Tendsto
      (fun n : ℕ => ∑ a : ι,
        (∫ x, Real.negMulLog (μ[fiberInd p a | ℱ n] x) ∂μ -
          ∫ x, Real.negMulLog (μ[fiberInd p a | ⨆ k : ℕ, ℱ k] x) ∂μ))
      atTop (𝓝 0) := by
    suffices ∀ s : Finset ι,
        Tendsto (fun n : ℕ => ∑ a ∈ s,
          (∫ x, Real.negMulLog (μ[fiberInd p a | ℱ n] x) ∂μ -
            ∫ x, Real.negMulLog (μ[fiberInd p a | ⨆ k : ℕ, ℱ k] x) ∂μ))
          atTop (𝓝 0) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      let la : ℝ := ∫ x, Real.negMulLog (μ[fiberInd p a | ⨆ k : ℕ, ℱ k] x) ∂μ
      have hta : Tendsto
          (fun n : ℕ => ∫ x, Real.negMulLog (μ[fiberInd p a | ℱ n] x) ∂μ)
          atTop (𝓝 la) := hterm a
      have ha0 : Tendsto
          (fun n : ℕ => ∫ x, Real.negMulLog (μ[fiberInd p a | ℱ n] x) ∂μ - la)
          atTop (𝓝 0) := by
        simpa only [sub_self] using hta.sub (tendsto_const_nhds (x := la))
      simpa using ha0.add ih
  have hadd := hsum.add_const
    (∑ a : ι, ∫ x, Real.negMulLog (μ[fiberInd p a | ⨆ k : ℕ, ℱ k] x) ∂μ)
  simp only [Finset.sum_sub_distrib, sub_add_cancel, zero_add] at hadd
  exact hadd

/-- `H(q | m) = 0` whenever every fiber of `q` is already `m`-measurable. -/
private lemma condEntropy_eq_zero_of_measurable {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) {q : X → ι} (hq_m : ∀ a : ι, m.MeasurableSet' (q ⁻¹' {a})) :
    condEntropy μ q m = 0 := by
  have hq : ∀ a : ι, MeasurableSet (q ⁻¹' {a}) := fun a => hm _ (hq_m a)
  rw [condEntropy_eq_sum_integral hm hq]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hce : μ[fiberInd q a | m] = fiberInd q a :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_fiberInd m hq_m a)
      (integrable_fiberInd hq a)
  rw [hce]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  rcases fiberInd_eq_zero_or_one q a x with h0 | h1
  · rw [h0, Real.negMulLog_zero]
  · rw [h1, Real.negMulLog_one]

private lemma measurableSet_comp_act_fiber {G X ι : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (g : G) {p : X → ι}
    (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    ∀ a : ι, MeasurableSet ((fun x => p (S.act g x)) ⁻¹' {a}) :=
  fun a => (S.mp g).measurable (hp a)

end CondEntropyToolkit

/-! ## Section 2: Bézout basis change on `ℤ^d` & lexicographic box chain rule -/

section BezoutAndLexChain

private def splitFinSuccEquiv (n : ℕ) : (ℤ × (Fin n → ℤ)) ≃+ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv v := Fin.cons_self_tail v
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

/-- Every nonzero additive homomorphism `L : (Fin d → ℤ) →+ ℤ` admits a `ℤ`-basis change
`α : (Fin d → ℤ) ≃+ (Fin d → ℤ)` and `g₀ > 0` such that `L (α w) = g₀ * w ⟨0, hd⟩`. -/
private lemma exists_basis_intLinearForm : ∀ {d : ℕ} (hd : 1 ≤ d)
    (L : (Fin d → ℤ) →+ ℤ), (∃ v : Fin d → ℤ, L v ≠ 0) →
    ∃ (α : (Fin d → ℤ) ≃+ (Fin d → ℤ)) (g₀ : ℤ),
      0 < g₀ ∧ ∀ w : Fin d → ℤ, L (α w) = g₀ * w ⟨0, hd⟩
  | 0, hd, _, _ => by omega
  | 1, _, L, ⟨v, hv⟩ => by
    let c : ℤ := L (Pi.single 0 1)
    have hform : ∀ w : Fin 1 → ℤ, L w = c * w 0 := by
      intro w
      have hw : w = (w 0) • Pi.single (0 : Fin 1) (1 : ℤ) := by
        ext i; rw [Subsingleton.elim i 0]; simp
      conv_lhs => rw [hw]
      rw [map_zsmul, zsmul_eq_mul]
      dsimp [c]
      ring
    have hc_ne : c ≠ 0 := fun hc0 => hv (by rw [hform v, hc0, zero_mul])
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · refine ⟨AddEquiv.neg (Fin 1 → ℤ), -c, by omega, fun w => ?_⟩
      change L (-w) = (-c) * w 0
      rw [map_neg, hform w]
      ring
    · exact ⟨AddEquiv.refl _, c, hc_pos, hform⟩
  | m + 2, _, L, ⟨v, hv⟩ => by
    have hm1 : 1 ≤ m + 1 := by omega
    let sp := splitFinSuccEquiv (m + 1)
    let L₀ : ℤ := L (sp (1, 0))
    let L' : (Fin (m + 1) → ℤ) →+ ℤ :=
      { toFun := fun y => L (sp (0, y))
        map_zero' := by
          have h0 : sp (0, 0) = 0 := by
            have : ((0 : ℤ), (0 : Fin (m + 1) → ℤ)) = 0 := rfl
            rw [this, map_zero]
          rw [h0, map_zero]
        map_add' := fun y₁ y₂ => by
          have : sp (0, y₁ + y₂) = sp (0, y₁) + sp (0, y₂) := by
            rw [← map_add]; simp
          rw [this, map_add] }
    have hL_split : ∀ (x₀ : ℤ) (y : Fin (m + 1) → ℤ),
        L (sp (x₀, y)) = L₀ * x₀ + L' y := by
      intro x₀ y
      have hpair : (x₀, y) = x₀ • ((1 : ℤ), (0 : Fin (m + 1) → ℤ)) + (0, y) := by
        ext
        · simp
        · simp
      rw [hpair, map_add, map_add, map_zsmul, map_zsmul, zsmul_eq_mul]
      change x₀ * L₀ + L' y = L₀ * x₀ + L' y
      ring
    by_cases hL'_nz : ∃ y : Fin (m + 1) → ℤ, L' y ≠ 0
    · rcases exists_basis_intLinearForm hm1 L' hL'_nz with ⟨α', g', hg'_pos, hα'⟩
      let sp' := splitFinSuccEquiv m
      let g₀ : ℤ := (Int.gcd L₀ g' : ℤ)
      have hg₀_pos : 0 < g₀ := by
        have hne : Int.gcd L₀ g' ≠ 0 := by
          intro h0
          have := Int.gcd_eq_zero_iff.mp h0
          omega
        dsimp [g₀]; omega
      rcases Int.gcd_dvd_left L₀ g' with ⟨a, ha⟩
      rcases Int.gcd_dvd_right L₀ g' with ⟨b, hb⟩
      have ha_g₀ : L₀ = g₀ * a := ha
      have hb_g₀ : g' = g₀ * b := hb
      let u := Int.gcdA L₀ g'
      let v_b := Int.gcdB L₀ g'
      have hbez : a * u + b * v_b = 1 := by
        have h1 : g₀ = L₀ * u + g' * v_b := Int.gcd_eq_gcd_ab L₀ g'
        have h1a : L₀ * u = (g₀ * a) * u := congrArg (· * u) ha_g₀
        have h1b : g' * v_b = (g₀ * b) * v_b := congrArg (· * v_b) hb_g₀
        have h2 : g₀ * 1 = g₀ * (a * u + b * v_b) := by
          calc
            g₀ * 1 = g₀ := mul_one g₀
            _ = L₀ * u + g' * v_b := h1
            _ = (g₀ * a) * u + (g₀ * b) * v_b := by rw [h1a, h1b]
            _ = g₀ * (a * u + b * v_b) := by ring
        exact mul_left_cancel₀ hg₀_pos.ne' h2.symm
      let α_mid : (ℤ × (ℤ × (Fin m → ℤ))) ≃+ (ℤ × (ℤ × (Fin m → ℤ))) :=
        { toFun := fun ⟨z₀, z₁, zr⟩ => (u * z₀ - b * z₁, (v_b * z₀ + a * z₁, zr))
          invFun := fun ⟨x₀, y₀, zr⟩ => (a * x₀ + b * y₀, (-v_b * x₀ + u * y₀, zr))
          left_inv := fun ⟨z₀, z₁, zr⟩ => by
            apply Prod.ext
            · calc
                a * (u * z₀ - b * z₁) + b * (v_b * z₀ + a * z₁)
                  = (a * u + b * v_b) * z₀ := by ring
                _ = z₀ := by rw [hbez, one_mul]
            · apply Prod.ext
              · calc
                  -v_b * (u * z₀ - b * z₁) + u * (v_b * z₀ + a * z₁)
                    = (a * u + b * v_b) * z₁ := by ring
                  _ = z₁ := by rw [hbez, one_mul]
              · rfl
          right_inv := fun ⟨x₀, y₀, zr⟩ => by
            apply Prod.ext
            · calc
                u * (a * x₀ + b * y₀) - b * (-v_b * x₀ + u * y₀)
                  = (a * u + b * v_b) * x₀ := by ring
                _ = x₀ := by rw [hbez, one_mul]
            · apply Prod.ext
              · calc
                  v_b * (a * x₀ + b * y₀) + a * (-v_b * x₀ + u * y₀)
                    = (a * u + b * v_b) * y₀ := by ring
                  _ = y₀ := by rw [hbez, one_mul]
              · rfl
          map_add' := fun ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩ => by
            apply Prod.ext
            · dsimp; ring
            · apply Prod.ext
              · dsimp; ring
              · rfl }
      let e_step1 : (Fin (m + 2) → ℤ) ≃+ (ℤ × (ℤ × (Fin m → ℤ))) :=
        sp.symm.trans ((AddEquiv.refl ℤ).prodCongr sp'.symm)
      let e_step2 : (ℤ × (ℤ × (Fin m → ℤ))) ≃+ (Fin (m + 2) → ℤ) :=
        ((AddEquiv.refl ℤ).prodCongr (sp'.trans α')).trans sp
      let α : (Fin (m + 2) → ℤ) ≃+ (Fin (m + 2) → ℤ) :=
        (e_step1.trans α_mid).trans e_step2
      refine ⟨α, g₀, hg₀_pos, fun w => ?_⟩
      let z₀ : ℤ := w 0
      let z₁ : ℤ := (Fin.tail w) 0
      let z_rest : Fin m → ℤ := Fin.tail (Fin.tail w)
      have hα_apply : α w =
          sp (u * z₀ - b * z₁, α' (sp' (v_b * z₀ + a * z₁, z_rest))) := rfl
      rw [hα_apply, hL_split, hα']
      have hsp'0 : (sp' (v_b * z₀ + a * z₁, z_rest)) ⟨0, hm1⟩ = v_b * z₀ + a * z₁ := rfl
      rw [hsp'0]
      have hw0 : w ⟨0, by omega⟩ = z₀ := rfl
      rw [hw0]
      have h1a : L₀ * (u * z₀ - b * z₁) = (g₀ * a) * (u * z₀ - b * z₁) :=
        congrArg (· * (u * z₀ - b * z₁)) ha_g₀
      have h1b : g' * (v_b * z₀ + a * z₁) = (g₀ * b) * (v_b * z₀ + a * z₁) :=
        congrArg (· * (v_b * z₀ + a * z₁)) hb_g₀
      calc
        L₀ * (u * z₀ - b * z₁) + g' * (v_b * z₀ + a * z₁)
          = (g₀ * a) * (u * z₀ - b * z₁) + (g₀ * b) * (v_b * z₀ + a * z₁) := by rw [h1a, h1b]
        _ = g₀ * ((a * u + b * v_b) * z₀) := by ring
        _ = g₀ * z₀ := by rw [hbez, one_mul]
    · push Not at hL'_nz
      have hL₀_ne : L₀ ≠ 0 := by
        intro h0
        apply hv
        have hv_eq : v = sp (v 0, Fin.tail v) := (sp.apply_symm_apply v).symm
        rw [hv_eq, hL_split, h0, hL'_nz (Fin.tail v)]
        simp
      rcases lt_or_gt_of_ne hL₀_ne with hneg | hpos
      · let flip0 : (ℤ × (Fin (m + 1) → ℤ)) ≃+ (ℤ × (Fin (m + 1) → ℤ)) :=
          (AddEquiv.neg ℤ).prodCongr (AddEquiv.refl _)
        let α := (sp.symm.trans flip0).trans sp
        refine ⟨α, -L₀, by omega, fun w => ?_⟩
        have hαw : α w = sp (-(w 0), Fin.tail w) := rfl
        rw [hαw, hL_split, hL'_nz (Fin.tail w), add_zero]
        have hw0 : w ⟨0, by omega⟩ = w 0 := rfl
        rw [hw0]; ring
      · refine ⟨AddEquiv.refl _, L₀, hpos, fun w => ?_⟩
        change L w = L₀ * w ⟨0, by omega⟩
        have hw_eq : w = sp (w 0, Fin.tail w) := (sp.apply_symm_apply w).symm
        conv_lhs => rw [hw_eq]
        rw [hL_split, hL'_nz (Fin.tail w), add_zero]
        rfl

/-- Join partition `x ↦ (v ∈ E ↦ q (S.act (U v) x))` over `E : Finset (Fin d → ℤ)`. -/
private def boxJoin {G X κ : Type*} {d : ℕ} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (E : Finset (Fin d → ℤ))
    (q : X → κ) (x : X) : E → κ :=
  fun v => q (S.act (U v.1) x)

/-- Sub-σ-algebra `⋁_{v ∈ E} T_{U v}^{-1} q` generated by `boxJoin S U E q`. -/
private def boxSigma {G X κ : Type*} {d : ℕ} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (E : Finset (Fin d → ℤ))
    (q : X → κ) : MeasurableSpace X :=
  ⨆ v ∈ E, MeasurableSpace.comap (fun x => q (S.act (U v) x)) ⊤

private lemma boxSigma_le_ambient {G X κ : Type*} {d : ℕ} [Group G] [mX : MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (E : Finset (Fin d → ℤ))
    {q : X → κ} [Fintype κ] (hq : ∀ a : κ, MeasurableSet (q ⁻¹' {a})) :
    boxSigma S U E q ≤ mX := by
  classical
  refine iSup₂_le fun v _ => ?_
  rintro _ ⟨B, -, rfl⟩
  have hset : (fun x => q (S.act (U v) x)) ⁻¹' B =
      ⋃ a ∈ Finset.univ.filter (fun a => a ∈ B), (S.act (U v)) ⁻¹' (q ⁻¹' {a}) := by
    ext x; simp
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun a _ => (S.mp (U v)).measurable (hq a)

private lemma measurableSet_boxJoin_fiber {G X κ : Type*} {d : ℕ} [Group G]
    [mX : MeasurableSpace X] {μ : Measure X} [Fintype κ]
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (E : Finset (Fin d → ℤ))
    {q : X → κ} (hq : ∀ a : κ, MeasurableSet (q ⁻¹' {a}))
    (c : E → κ) :
    MeasurableSet ((boxJoin S U E q) ⁻¹' {c}) := by
  have hset : (boxJoin S U E q) ⁻¹' {c} =
      ⋂ v : E, (S.act (U v.1)) ⁻¹' (q ⁻¹' {c v}) := by
    ext x
    simp [boxJoin, funext_iff]
  rw [hset]
  exact MeasurableSet.iInter fun v => (S.mp (U v.1)).measurable (hq (c v))

private lemma comap_boxJoin_eq_boxSigma {G X κ : Type*} {d : ℕ} [Group G]
    [mX : MeasurableSpace X] {μ : Measure X} [Fintype κ]
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (E : Finset (Fin d → ℤ))
    (q : X → κ) :
    MeasurableSpace.comap (boxJoin S U E q) ⊤ = boxSigma S U E q := by
  classical
  apply le_antisymm
  · rintro _ ⟨B, -, rfl⟩
    have hB : (boxJoin S U E q) ⁻¹' B =
        ⋃ c ∈ Finset.univ.filter (fun c : E → κ => c ∈ B),
          ⋂ v : E, (fun x => q (S.act (U v.1) x)) ⁻¹' {c v} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_iInter, Set.mem_singleton_iff]
      constructor
      · intro hx; exact ⟨boxJoin S U E q x, hx, fun _ => rfl⟩
      · rintro ⟨c, hcB, hcv⟩
        have heq : boxJoin S U E q x = c := funext hcv
        rwa [heq]
    rw [hB]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun c _ => ?_
    refine MeasurableSet.iInter fun v => ?_
    have hle_v : MeasurableSpace.comap (fun x => q (S.act (U v.1) x)) ⊤ ≤ boxSigma S U E q :=
      le_iSup₂ (f := fun (w : Fin d → ℤ) (_ : w ∈ E) =>
        MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) v.1 v.2
    exact hle_v _ ⟨{c v}, trivial, rfl⟩
  · refine iSup₂_le fun v hv => ?_
    rintro _ ⟨B, -, rfl⟩
    exact ⟨(fun c : E → κ => c ⟨v, hv⟩) ⁻¹' B, trivial, rfl⟩

/-- **Lexicographic chain rule** on any finite subset `E : Finset (Fin d → ℤ)`. -/
private lemma condEntropy_boxJoin_lex {G X κ : Type*} {d : ℕ} {m : MeasurableSpace X}
    [Group G] [mX : MeasurableSpace X] [Fintype κ] {μ : Measure X}
    (S : MPSystem G X μ) (hm : m ≤ mX)
    (U : (Fin d → ℤ) → G) {q : X → κ} (hq : ∀ a : κ, MeasurableSet (q ⁻¹' {a}))
    (E : Finset (Fin d → ℤ)) :
    condEntropy μ (boxJoin S U E q) m =
      ∑ v ∈ E,
        condEntropy μ (fun x => q (S.act (U v) x))
          (m ⊔ ⨆ (w ∈ E) (_ : toLex w < toLex v),
            MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) := by
  have : IsProbabilityMeasure μ := S.isProb
  classical
  revert E
  suffices ∀ n : ℕ, ∀ E : Finset (Fin d → ℤ), E.card = n →
      condEntropy μ (boxJoin S U E q) m =
        ∑ v ∈ E,
          condEntropy μ (fun x => q (S.act (U v) x))
            (m ⊔ ⨆ (w ∈ E) (_ : toLex w < toLex v),
              MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) by
    intro E; exact this E.card E rfl
  intro n
  induction n with
  | zero =>
    intro E hcard
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE
    simp only [Finset.sum_empty]
    have huniq : Unique ((∅ : Finset (Fin d → ℤ)) → κ) :=
      { default := fun v => False.elim (Finset.notMem_empty v.1 v.2)
        uniq := fun f => funext fun v => False.elim (Finset.notMem_empty v.1 v.2) }
    rw [condEntropy_eq_sum_integral hm (measurableSet_boxJoin_fiber S U ∅ hq),
      Finset.univ_unique, Finset.sum_singleton]
    have hfib1 : fiberInd (boxJoin S U ∅ q) default = fun _ => (1 : ℝ) := by
      ext x
      have : boxJoin S U ∅ q x = default := Subsingleton.elim _ _
      unfold fiberInd Set.indicator; simp [this]
    rw [hfib1, condExp_const hm (1 : ℝ)]
    simp
  | succ n ih =>
    intro E hcard
    have hne_E : E.Nonempty := Finset.card_pos.mp (by omega)
    let vmax_lex : Lex (Fin d → ℤ) := (E.image toLex).max' (hne_E.image toLex)
    let vmax : Fin d → ℤ := ofLex vmax_lex
    have hvmax_mem : vmax ∈ E := by
      have hmem := Finset.max'_mem (E.image toLex) (hne_E.image toLex)
      rcases Finset.mem_image.mp hmem with ⟨u, huE, hu_eq⟩
      have : u = vmax := by
        dsimp [vmax, vmax_lex]
        rw [← hu_eq]; rfl
      rwa [← this]
    have hvmax_ge : ∀ w ∈ E, toLex w ≤ toLex vmax := fun w hw =>
      Finset.le_max' (E.image toLex) (toLex w) (Finset.mem_image_of_mem toLex hw)
    let E' := E.erase vmax
    have hcard' : E'.card = n := by
      dsimp [E']
      rw [Finset.card_erase_of_mem hvmax_mem, hcard]
      omega
    have hmem_E' : ∀ w, w ∈ E' ↔ w ∈ E ∧ toLex w < toLex vmax := by
      intro w
      dsimp [E']
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hwE⟩
        refine ⟨hwE, lt_of_le_of_ne (hvmax_ge w hwE) fun heq => hne ?_⟩
        exact toLex.injective heq
      · rintro ⟨hwE, hlt⟩
        exact ⟨fun h => hlt.ne (by rw [h]), hwE⟩
    let splitEquiv : (E → κ) ≃ ((E' → κ) × κ) :=
      { toFun := fun c => (fun w => c ⟨w.1, Finset.mem_of_mem_erase w.2⟩, c ⟨vmax, hvmax_mem⟩)
        invFun := fun p v =>
          if h : v.1 = vmax then p.2
          else p.1 ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩
        left_inv := fun c => by
          ext ⟨v, hv⟩
          by_cases h : v = vmax
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨c', a⟩ => by
          apply Prod.ext
          · ext ⟨w, hw⟩
            have hne : w ≠ vmax := Finset.ne_of_mem_erase hw
            simp [hne]
          · simp }
    have hsplit_fun : splitEquiv ∘ boxJoin S U E q =
        fun x => (boxJoin S U E' q x, q (S.act (U vmax) x)) := by
      ext x
      · rfl
      · rfl
    have hqvmax : ∀ a : κ, MeasurableSet ((fun x => q (S.act (U vmax) x)) ⁻¹' {a}) :=
      fun a => (S.mp (U vmax)).measurable (hq a)
    rw [← condEntropy_equiv hm splitEquiv (measurableSet_boxJoin_fiber S U E hq),
      hsplit_fun,
      condEntropy_prod hm (measurableSet_boxJoin_fiber S U E' hq) hqvmax,
      ih E' hcard', comap_boxJoin_eq_boxSigma]
    have hsigma_max : boxSigma S U E' q =
        ⨆ (w ∈ E) (_ : toLex w < toLex vmax),
          MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤ := by
      unfold boxSigma
      apply le_antisymm
      · refine iSup₂_le fun w hw => ?_
        rcases (hmem_E' w).mp hw with ⟨hwE, hlt⟩
        exact le_iSup₂_of_le w hwE (le_iSup_of_le hlt le_rfl)
      · refine iSup₂_le fun w hwE => iSup_le fun hlt => ?_
        exact le_iSup₂_of_le w ((hmem_E' w).mpr ⟨hwE, hlt⟩) le_rfl
    have hsum_E' : (∑ v ∈ E',
        condEntropy μ (fun x => q (S.act (U v) x))
          (m ⊔ ⨆ (w ∈ E') (_ : toLex w < toLex v),
            MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤)) =
        ∑ v ∈ E',
          condEntropy μ (fun x => q (S.act (U v) x))
            (m ⊔ ⨆ (w ∈ E) (_ : toLex w < toLex v),
              MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases (hmem_E' v).mp hv with ⟨_, hv_lt⟩
      have hsup_eq :
          (⨆ (w ∈ E') (_ : toLex w < toLex v),
            MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) =
          ⨆ (w ∈ E) (_ : toLex w < toLex v),
            MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤ := by
        apply le_antisymm
        · refine iSup₂_le fun w hw => iSup_le fun hlt => ?_
          exact le_iSup₂_of_le w ((hmem_E' w).mp hw).1 (le_iSup_of_le hlt le_rfl)
        · refine iSup₂_le fun w hwE => iSup_le fun hlt => ?_
          exact le_iSup₂_of_le w ((hmem_E' w).mpr ⟨hwE, hlt.trans hv_lt⟩)
            (le_iSup_of_le hlt le_rfl)
      rw [hsup_eq]
    rw [hsum_E', hsigma_max, Finset.sum_erase_add _ _ hvmax_mem]

private lemma condEntropy_boxJoin_subadd {G X κ : Type*} {d : ℕ} {m : MeasurableSpace X}
    [Group G] [mX : MeasurableSpace X] [Fintype κ] {μ : Measure X}
    (S : MPSystem G X μ) (hm : m ≤ mX)
    (U : (Fin d → ℤ) → G) {q : X → κ} (hq : ∀ a : κ, MeasurableSet (q ⁻¹' {a}))
    (E : Finset (Fin d → ℤ)) :
    condEntropy μ (boxJoin S U E q) m ≤
      ∑ v ∈ E, condEntropy μ (fun x => q (S.act (U v) x)) m := by
  have : IsProbabilityMeasure μ := S.isProb
  rw [condEntropy_boxJoin_lex S hm U hq E]
  refine Finset.sum_le_sum fun v _ => ?_
  have hm_sup : (m ⊔ ⨆ (w ∈ E) (_ : toLex w < toLex v),
      MeasurableSpace.comap (fun x => q (S.act (U w) x)) ⊤) ≤ mX := by
    refine sup_le hm (iSup₂_le fun w hw => iSup_le fun _ => ?_)
    exact le_trans (le_iSup₂ (f := fun (u : Fin d → ℤ) (_ : u ∈ E) =>
      MeasurableSpace.comap (fun x => q (S.act (U u) x)) ⊤) w hw)
      (boxSigma_le_ambient S U E hq)
  exact condEntropy_anti hm_sup le_sup_left (fun a => (S.mp (U v)).measurable (hq a))

private lemma comap_iSup_le_of_forall {X Y : Type*} (g : X → Y)
    {ι : Sort*} (m : ι → MeasurableSpace Y) (K : MeasurableSpace X)
    (h : ∀ i, (m i).comap g ≤ K) :
    (⨆ i, m i).comap g ≤ K := by
  let M_pull : MeasurableSpace Y :=
    { MeasurableSet' := fun s => K.MeasurableSet' (g ⁻¹' s)
      measurableSet_empty := K.measurableSet_empty
      measurableSet_compl := fun s hs => K.measurableSet_compl _ hs
      measurableSet_iUnion := fun f hf => by
        rw [Set.preimage_iUnion]
        exact K.measurableSet_iUnion (fun i => g ⁻¹' f i) hf }
  have hsup : (⨆ i, m i) ≤ M_pull :=
    iSup_le fun i s hs => h i (g ⁻¹' s) ⟨s, hs, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hsup s hs

private def lexPastSigma {G X κ : Type*} {d : ℕ} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (q : X → κ) : MeasurableSpace X :=
  ⨆ (u : Fin d → ℤ) (_ : toLex u < toLex (0 : Fin d → ℤ)),
    MeasurableSpace.comap (fun x => q (S.act (U u) x)) ⊤

private def lexPastSigmaTrunc {G X κ : Type*} {d : ℕ} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (q : X → κ) (L : ℕ) : MeasurableSpace X :=
  ⨆ (u : Fin d → ℤ) (_ : toLex u < toLex (0 : Fin d → ℤ))
    (_ : ∀ i : Fin d, (u i).natAbs ≤ L),
    MeasurableSpace.comap (fun x => q (S.act (U u) x)) ⊤

private def ballSigmaTrunc {G X κ : Type*} {d : ℕ} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (U : (Fin d → ℤ) → G) (q : X → κ) (R : ℕ) : MeasurableSpace X :=
  ⨆ (u : Fin d → ℤ) (_ : ∀ i : Fin d, (u i).natAbs ≤ R),
    MeasurableSpace.comap (fun x => q (S.act (U u) x)) ⊤

private lemma lex_lt_of_first_coord_lt {d : ℕ} (hd : 1 ≤ d) {u v : Fin d → ℤ}
    (h0 : u ⟨0, hd⟩ < v ⟨0, hd⟩) : toLex u < toLex v := by
  change Pi.Lex (· < ·) (· < ·) u v
  refine ⟨⟨0, hd⟩, fun j hj => ?_, h0⟩
  exact False.elim (Nat.not_lt_zero j.1 hj)

private lemma lex_lt_sub_zero_iff {d : ℕ} (w v : Fin d → ℤ) :
    toLex w < toLex v ↔ toLex (w - v) < toLex (0 : Fin d → ℤ) := by
  change Pi.Lex (· < ·) (· < ·) w v ↔ Pi.Lex (· < ·) (· < ·) (w - v) 0
  simp only [Pi.Lex, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, sub_lt_zero]

end BezoutAndLexChain

/-! ## Section 3: Unconditional proof of Lemma 14 (`lem_crs`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 14** (`lem_crs`, unconditional — zero external parameters):
For a finitely generated abelian group `H ≃* ℤ^d × F` (`d ≥ 1`, `F` finite abelian) acting
measure-preservingly and any nonzero `φ : H → ℤ`, every finite measurable partition `p`
satisfies `𝒯_φ(p) ⊆ Π_H(X)` modulo `μ`-null sets. -/
theorem lem_crs {G X ι F : Type*} [Group G] [mX : MeasurableSpace X]
    [Fintype ι] [mι : MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) {d : ℕ} (hd : 1 ≤ d)
    (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (φ : IntHom H) (hφ : ∃ g : H, evalInt φ g ≠ 0)
    (p : X → ι) (hp : Measurable p) :
    SigmaAlgebraLeAE μ (partitionHalfSpaceTail S H φ p) (abelianPinsker S H e) := by
  have : IsProbabilityMeasure μ := S.isProb
  classical
  have hp_fib : ∀ a : ι, MeasurableSet (p ⁻¹' {a}) :=
    fun a => hp (MeasurableSet.of_discrete (s := {a}))
  have hhalf_le_amb : ∀ m : ℤ, partitionHalfSpace S H φ p m ≤ mX := by
    intro m
    refine iSup₂_le fun g _ => ?_
    rintro _ ⟨B, -, rfl⟩
    have hset : (fun x => p (S.act g.1 x)) ⁻¹' B =
        ⋃ a ∈ Finset.univ.filter (fun a => a ∈ B), (S.act g.1) ⁻¹' (p ⁻¹' {a}) := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun a _ => (S.mp g.1).measurable (hp_fib a)
  have htail_le_amb : partitionHalfSpaceTail S H φ p ≤ mX :=
    le_trans (iInf_le _ 0) (hhalf_le_amb 0)
  have htail_inv : ∀ (h : H) {A : Set X},
      (partitionHalfSpaceTail S H φ p).MeasurableSet' A →
      (partitionHalfSpaceTail S H φ p).MeasurableSet' ((S.act h.1) ⁻¹' A) := by
    intro h A hA
    have hpull : ∀ k : ℤ,
        (partitionHalfSpace S H φ p (k - evalInt φ h)).comap (S.act h.1) ≤
          partitionHalfSpace S H φ p k := by
      intro k
      refine comap_iSup_le_of_forall (S.act h.1) _ _ fun g => ?_
      refine comap_iSup_le_of_forall (S.act h.1) _ _ fun hgk => ?_
      have hgh : evalInt φ (g * h) ≤ k := by
        rw [evalInt_mul]; omega
      have hcomp : (MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤).comap (S.act h.1) =
          MeasurableSpace.comap (fun x => p (S.act (g * h).1 x)) ⊤ := by
        rw [MeasurableSpace.comap_comp]
        congr 1; ext x
        simp [Function.comp, S.act_mul]
      rw [hcomp]
      exact le_iSup₂_of_le (g * h) hgh le_rfl
    have hmem_k : ∀ k : ℤ,
        (partitionHalfSpace S H φ p k).MeasurableSet' ((S.act h.1) ⁻¹' A) := by
      intro k
      have hk_prev : (partitionHalfSpace S H φ p (k - evalInt φ h)).MeasurableSet' A :=
        (iInf_le (fun m => partitionHalfSpace S H φ p m) (k - evalInt φ h)) A hA
      exact hpull k _ ⟨A, hk_prev, rfl⟩
    exact (MeasurableSpace.measurableSet_iInf.mpr hmem_k)
  let actH : (Fin d → ℤ) → F → H := fun v f => e.symm (Multiplicative.ofAdd v, f)
  have hactH_mul : ∀ v₁ v₂ f₁ f₂,
      actH (v₁ + v₂) (f₁ * f₂) = actH v₁ f₁ * actH v₂ f₂ := by
    intro v₁ v₂ f₁ f₂
    dsimp [actH]
    rw [← Prod.mk_mul_mk, map_mul]
  have hactH_zero_one : actH 0 1 = 1 := by
    dsimp [actH]; simp
  have hactH_comm : ∀ g₁ g₂ : H, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  have hφ_torsion : ∀ f : F, evalInt φ (actH 0 f) = 0 := by
    intro f
    have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
    have hpow : (actH 0 f) ^ (Fintype.card F) = 1 := by
      have h1 : e ((actH 0 f) ^ (Fintype.card F)) = e 1 := by
        rw [map_pow, map_one]
        dsimp [actH]
        rw [e.apply_symm_apply, Prod.pow_mk, one_pow, pow_card_eq_one]
        rfl
      exact e.injective h1
    have hz : evalInt φ ((actH 0 f) ^ ((Fintype.card F : ℕ) : ℤ)) = 0 := by
      rw [zpow_natCast, hpow, evalInt_one]
    rw [evalInt_zpow] at hz
    have hne : ((Fintype.card F : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    exact (mul_eq_zero.mp hz).resolve_left hne
  have hφ_factor : ∀ (v : Fin d → ℤ) (f : F),
      evalInt φ (actH v f) = evalInt φ (actH v 1) := by
    intro v f
    have hsplit : actH v f = actH v 1 * actH 0 f := by
      rw [← hactH_mul, add_zero, one_mul]
    rw [hsplit, evalInt_mul, hφ_torsion f, add_zero]
  let φZ : (Fin d → ℤ) →+ ℤ :=
    { toFun := fun v => evalInt φ (actH v 1)
      map_zero' := by rw [hactH_zero_one, evalInt_one]
      map_add' := fun v₁ v₂ => by
        have : actH (v₁ + v₂) 1 = actH v₁ 1 * actH v₂ 1 := by
          rw [← hactH_mul, mul_one]
        rw [this, evalInt_mul] }
  have hφZ_nz : ∃ v : Fin d → ℤ, φZ v ≠ 0 := by
    rcases hφ with ⟨g, hg⟩
    refine ⟨Multiplicative.toAdd (e g).1, ?_⟩
    have hg_eq : g = actH (Multiplicative.toAdd (e g).1) (e g).2 := by
      dsimp [actH]; simp
    change evalInt φ (actH (Multiplicative.toAdd (e g).1) 1) ≠ 0
    rwa [← hφ_factor, ← hg_eq]
  rcases exists_basis_intLinearForm hd φZ hφZ_nz with ⟨α, g₀, hg₀_pos, hα_eval⟩
  let T_α : (Fin d → ℤ) → G := fun w => (actH (α w) 1).1
  have hT_α_add : ∀ w₁ w₂ : Fin d → ℤ, T_α (w₁ + w₂) = T_α w₁ * T_α w₂ := by
    intro w₁ w₂
    dsimp [T_α]
    rw [map_add, ← Subgroup.coe_mul, ← hactH_mul, mul_one]
  let P_F : X → (F → ι) := fun x f => p (S.act (actH 0 f).1 x)
  have hPF_fib : ∀ a : F → ι, MeasurableSet (P_F ⁻¹' {a}) := by
    intro a
    have hset : P_F ⁻¹' {a} = ⋂ f : F, (S.act (actH 0 f).1) ⁻¹' (p ⁻¹' {a f}) := by
      ext x; simp [P_F, funext_iff]
    rw [hset]
    exact MeasurableSet.iInter fun f => (S.mp _).measurable (hp_fib (a f))
  let BoxZ : ℕ → Finset (Fin d → ℤ) := fun M =>
    (Fintype.piFinset (fun _ : Fin d => Finset.range M)).map
      ⟨fun u i => (u i : ℤ), by
        intro u₁ u₂ h
        ext i; exact Int.ofNat.inj (congrFun h i)⟩
  have hBoxZ_card : ∀ M : ℕ, (BoxZ M).card = M ^ d := by
    intro M
    simp [BoxZ, Fintype.card_piFinset]
  have hmem_BoxZ : ∀ {M : ℕ} {w : Fin d → ℤ},
      w ∈ BoxZ M ↔ ∀ i : Fin d, 0 ≤ w i ∧ w i < (M : ℤ) := by
    intro M w
    simp only [BoxZ, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      change 0 ≤ (u i : ℤ) ∧ (u i : ℤ) < (M : ℤ)
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast hu i⟩
    · intro hw
      refine ⟨fun i => (w i).toNat, fun i => ?_, ?_⟩
      · rcases hw i with ⟨hw1, hw2⟩
        have hcast : (((w i).toNat : ℕ) : ℤ) < (M : ℤ) := by
          rwa [Int.toNat_of_nonneg hw1]
        exact_mod_cast hcast
      · ext i
        exact Int.toNat_of_nonneg (hw i).1
  have hPF_comap_le : ∀ u : Fin d → ℤ,
      MeasurableSpace.comap (fun x => P_F (S.act (T_α u) x)) ⊤ ≤ mX := by
    intro u
    rintro _ ⟨B, -, rfl⟩
    have hset : (fun x => P_F (S.act (T_α u) x)) ⁻¹' B =
        ⋃ a ∈ Finset.univ.filter (fun a => a ∈ B), (S.act (T_α u)) ⁻¹' (P_F ⁻¹' {a}) := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun a _ => (S.mp (T_α u)).measurable (hPF_fib a)
  have hG_lt0_le : lexPastSigma S T_α P_F ≤ mX := iSup₂_le fun u _ => hPF_comap_le u
  have hℱ_L_le : ∀ L, lexPastSigmaTrunc S T_α P_F L ≤ mX := fun L =>
    iSup₂_le fun u _ => iSup_le fun _ => hPF_comap_le u
  have hℱ_L_mono : Monotone (lexPastSigmaTrunc S T_α P_F) := by
    intro L₁ L₂ h12
    refine iSup₂_le fun u hu => iSup_le fun hb => ?_
    exact le_iSup₂_of_le u hu (le_iSup_of_le (fun i => (hb i).trans h12) le_rfl)
  have hℱ_L_sup : (⨆ L : ℕ, lexPastSigmaTrunc S T_α P_F L) = lexPastSigma S T_α P_F := by
    apply le_antisymm
    · refine iSup_le fun L => iSup₂_le fun u hu => iSup_le fun _ => ?_
      exact le_iSup₂_of_le u hu le_rfl
    · refine iSup₂_le fun u hu => ?_
      let L₀ : ℕ := Finset.univ.sup (fun i : Fin d => (u i).natAbs)
      have hb : ∀ i : Fin d, (u i).natAbs ≤ L₀ :=
        fun i => Finset.le_sup (f := fun j : Fin d => (u j).natAbs) (Finset.mem_univ i)
      exact le_iSup_of_le L₀ (le_iSup₂_of_le u hu (le_iSup_of_le hb le_rfl))
  have hL_lim : Tendsto (fun L : ℕ => condEntropy μ P_F (lexPastSigmaTrunc S T_α P_F L)) atTop
      (𝓝 (condEntropy μ P_F (lexPastSigma S T_α P_F))) := by
    rw [← hℱ_L_sup]
    exact tendsto_condEntropy_iSup_nat (lexPastSigmaTrunc S T_α P_F) hℱ_L_le hℱ_L_mono hPF_fib
  have hℬ_R_le : ∀ R, ballSigmaTrunc S T_α P_F R ≤ mX := fun R =>
    iSup₂_le fun u _ => hPF_comap_le u
  have hℬ_R_mono : Monotone (ballSigmaTrunc S T_α P_F) := by
    intro R₁ R₂ h12
    refine iSup₂_le fun u hb => ?_
    exact le_iSup₂_of_le u (fun i => (hb i).trans h12) le_rfl
  have hhalf_le_ℬ_sup : ∀ m : ℤ,
      partitionHalfSpace S H φ p m ≤ ⨆ R : ℕ, ballSigmaTrunc S T_α P_F R := by
    intro m
    refine iSup₂_le fun g _ => ?_
    let w : Fin d → ℤ := α.symm (Multiplicative.toAdd (e g).1)
    let f₀ : F := (e g).2
    have hg_eq : g = actH 0 f₀ * actH (α w) 1 := by
      rw [← hactH_mul, zero_add, mul_one]
      dsimp [actH, w, f₀]
      simp
    have hcomp_g : (fun x => p (S.act g.1 x)) =
        (fun a : F → ι => a f₀) ∘ (fun x => P_F (S.act (T_α w) x)) := by
      ext x
      dsimp [P_F, T_α]
      rw [hg_eq, Subgroup.coe_mul, S.act_mul]
    have hcomap_le : MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤ ≤
        MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤ := by
      rw [hcomp_g, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
    let R₀ : ℕ := Finset.univ.sup (fun i : Fin d => (w i).natAbs)
    have hb : ∀ i : Fin d, (w i).natAbs ≤ R₀ :=
      fun i => Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)
    exact hcomap_le.trans (le_iSup_of_le R₀ (le_iSup₂_of_le w hb le_rfl))
  have hH_neg1_shift : ∀ (M : ℕ) (v : Fin d → ℤ), v ∈ BoxZ M →
      (partitionHalfSpace S H φ p (-1)) ⊔
        (⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
          MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤) ≤
      (lexPastSigma S T_α P_F).comap (S.act (T_α v)) := by
    intro M v hvM
    have hv0_nn : 0 ≤ v ⟨0, hd⟩ := (hmem_BoxZ.mp hvM ⟨0, hd⟩).1
    have hshift_PF : ∀ w : Fin d → ℤ, toLex w < toLex v →
        MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤ ≤
          (lexPastSigma S T_α P_F).comap (S.act (T_α v)) := by
      intro w hwv
      let u := w - v
      have hu_lt0 : toLex u < toLex (0 : Fin d → ℤ) := (lex_lt_sub_zero_iff w v).mp hwv
      have hcomp_u : (MeasurableSpace.comap (fun x => P_F (S.act (T_α u) x)) ⊤).comap
          (S.act (T_α v)) =
          MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤ := by
        rw [MeasurableSpace.comap_comp]
        congr 1; ext x
        have huw : u + v = w := sub_add_cancel w v
        simp only [Function.comp_apply, ← S.act_mul, ← hT_α_add, huw]
      rw [← hcomp_u]
      exact MeasurableSpace.comap_mono (le_iSup₂_of_le u hu_lt0 le_rfl)
    refine sup_le ?_ ?_
    · refine iSup₂_le fun g hg_neg => ?_
      let w : Fin d → ℤ := α.symm (Multiplicative.toAdd (e g).1)
      let f₀ : F := (e g).2
      have hg_eval : evalInt φ g = g₀ * w ⟨0, hd⟩ := by
        have hg_eq : g = actH (α w) f₀ := by dsimp [actH, w, f₀]; simp
        rw [hg_eq, hφ_factor]
        exact hα_eval w
      have hw0_neg : w ⟨0, hd⟩ < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ g₀ * w ⟨0, hd⟩ := mul_nonneg hg₀_pos.le hge
        omega
      have hwv_lt : toLex w < toLex v :=
        lex_lt_of_first_coord_lt hd (lt_of_lt_of_le hw0_neg hv0_nn)
      have hg_eq : g = actH 0 f₀ * actH (α w) 1 := by
        rw [← hactH_mul, zero_add, mul_one]; dsimp [actH, w, f₀]; simp
      have hcomp_g : (fun x => p (S.act g.1 x)) =
          (fun a : F → ι => a f₀) ∘ (fun x => P_F (S.act (T_α w) x)) := by
        ext x; dsimp [P_F, T_α]; rw [hg_eq, Subgroup.coe_mul, S.act_mul]
      have hcomap_le : MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤ ≤
          MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤ := by
        rw [hcomp_g, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      exact hcomap_le.trans (hshift_PF w hwv_lt)
    · exact iSup₂_le fun w _ => iSup_le fun hwv => hshift_PF w hwv
  intro A hA_tail
  have hA_amb : MeasurableSet A := htail_le_amb A hA_tail
  refine ⟨A, ?_, by simp⟩
  have hmem_sSup : MeasurableSpace.generateFrom {A} ≤ abelianPinsker S H e := by
    refine le_sSup ⟨A, hA_amb, rfl, ?_⟩
    let Q : X → Bool := fun x => decide (x ∈ A)
    let Q_F : X → (F → Bool) := fun x f => Q (S.act (actH 0 f).1 x)
    have hQF_tail : ∀ b : F → Bool,
        (partitionHalfSpaceTail S H φ p).MeasurableSet' (Q_F ⁻¹' {b}) := by
      intro b
      have hset : Q_F ⁻¹' {b} =
          ⋂ f : F, (S.act (actH 0 f).1) ⁻¹' (if b f then A else Aᶜ) := by
        ext x
        simp only [Q_F, Q, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_iInter]
        refine forall_congr' fun f => ?_
        cases b f <;> simp
      rw [hset]
      refine @MeasurableSet.iInter X F (partitionHalfSpaceTail S H φ p) _ _ fun f => ?_
      split_ifs
      · exact htail_inv (actH 0 f) hA_tail
      · exact (partitionHalfSpaceTail S H φ p).measurableSet_compl _
          (htail_inv (actH 0 f) hA_tail)
    have hQF_fib : ∀ b : F → Bool, MeasurableSet (Q_F ⁻¹' {b}) :=
      fun b => htail_le_amb _ (hQF_tail b)
    have hR_lim : Tendsto (fun R : ℕ => condEntropy μ Q_F (ballSigmaTrunc S T_α P_F R))
        atTop (𝓝 0) := by
      have h1 := tendsto_condEntropy_iSup_nat (μ := μ)
        (ballSigmaTrunc S T_α P_F) hℬ_R_le hℬ_R_mono hQF_fib
      have hzero : condEntropy μ Q_F (⨆ R : ℕ, ballSigmaTrunc S T_α P_F R) = 0 := by
        refine condEntropy_eq_zero_of_measurable (iSup_le hℬ_R_le) fun b => ?_
        exact ((iInf_le _ 0).trans (hhalf_le_ℬ_sup 0)) _ (hQF_tail b)
      rwa [hzero] at h1
    have hJQ_zero : Tendsto
        (fun M : ℕ => ((M : ℝ) ^ d)⁻¹ * shannonEntropy μ (boxJoin S T_α (BoxZ M) Q_F))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hR_lim) (ε / 4) (by positivity))
        with ⟨R, hR⟩
      have hR_lt : condEntropy μ Q_F (ballSigmaTrunc S T_α P_F R) < ε / 4 := by
        have h := hR R (le_refl R)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (condEntropy_nonneg (hℬ_R_le R) hQF_fib)] at h
        exact h
      rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hL_lim) (ε / 4) (by positivity))
        with ⟨L, hL⟩
      have hL_lt : condEntropy μ P_F (lexPastSigmaTrunc S T_α P_F L) <
          condEntropy μ P_F (lexPastSigma S T_α P_F) + ε / 4 := by
        have h := hL L (le_refl L)
        rw [Real.dist_eq] at h
        linarith [(abs_lt.mp h).2]
      let K_max : ℕ := max R L + 1
      let C_bound : ℝ := shannonEntropy μ Q_F + shannonEntropy μ P_F + 1
      have hC_pos : 0 < C_bound := by
        have h1 := shannonEntropy_nonneg (μ := μ) hQF_fib
        have h2 := shannonEntropy_nonneg (μ := μ) hPF_fib
        dsimp [C_bound]; linarith
      have hbdry_lim : Tendsto
          (fun M : ℕ => C_bound * (1 - (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d))
          atTop (𝓝 0) := by
        have hdiv0 : Tendsto (fun M : ℕ => (2 * (K_max : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * (K_max : ℝ))
        have hpow1 : Tendsto (fun M : ℕ => (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d)
            atTop (𝓝 ((1 - 0) ^ d)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0).pow d
        have hsub0 : Tendsto (fun M : ℕ => 1 - (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d)
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow1
        simpa using hsub0.const_mul C_bound
      have hbdry_ev : ∀ᶠ M : ℕ in atTop,
          C_bound * (1 - (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d) < ε / 4 := by
        filter_upwards [(Metric.tendsto_nhds.mp hbdry_lim) (ε / 4) (by positivity)] with M hM
        rw [Real.dist_eq, sub_zero] at hM
        linarith [(abs_lt.mp hM).2]
      filter_upwards [eventually_ge_atTop (2 * K_max + 1), hbdry_ev] with M hM_ge hM_bdry
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d := pow_pos hM_pos d
      let J_P := boxJoin S T_α (BoxZ M) P_F
      let J_Q := boxJoin S T_α (BoxZ M) Q_F
      have hJP_fib := measurableSet_boxJoin_fiber S T_α (BoxZ M) hPF_fib
      have hJQ_fib := measurableSet_boxJoin_fiber S T_α (BoxZ M) hQF_fib
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (shannonEntropy_nonneg hJQ_fib))]
      have hswap_id : shannonEntropy μ J_Q =
          shannonEntropy μ J_P - condEntropy μ J_P (MeasurableSpace.comap J_Q ⊤) +
          condEntropy μ J_Q (MeasurableSpace.comap J_P ⊤) := by
        have h1 : condEntropy μ (fun x => (J_P x, J_Q x)) ⊥ =
            shannonEntropy μ J_P + condEntropy μ J_Q (MeasurableSpace.comap J_P ⊤) := by
          rw [condEntropy_prod (bot_le : (⊥ : MeasurableSpace X) ≤ mX) hJP_fib hJQ_fib,
            condEntropy_bot_eq_shannonEntropy hJP_fib, bot_sup_eq]
        have h2 : condEntropy μ (fun x => (J_Q x, J_P x)) ⊥ =
            shannonEntropy μ J_Q + condEntropy μ J_P (MeasurableSpace.comap J_Q ⊤) := by
          rw [condEntropy_prod (bot_le : (⊥ : MeasurableSpace X) ≤ mX) hJQ_fib hJP_fib,
            condEntropy_bot_eq_shannonEntropy hJQ_fib, bot_sup_eq]
        have h12 : condEntropy μ (fun x => (J_P x, J_Q x)) ⊥ =
            condEntropy μ (fun x => (J_Q x, J_P x)) ⊥ := by
          have hpair_fib : ∀ pq, MeasurableSet ((fun x => (J_P x, J_Q x)) ⁻¹' {pq}) := by
            rintro ⟨a, b⟩
            have : (fun x => (J_P x, J_Q x)) ⁻¹' {(a, b)} = (J_P ⁻¹' {a}) ∩ (J_Q ⁻¹' {b}) := by
              ext x; simp
            rw [this]; exact (hJP_fib a).inter (hJQ_fib b)
          have heq_swap :
              (Equiv.prodComm _ _ ∘ fun x => (J_P x, J_Q x)) = fun x => (J_Q x, J_P x) := by
            funext x; rfl
          rw [← heq_swap]
          exact (condEntropy_equiv (bot_le : (⊥ : MeasurableSpace X) ≤ mX)
            (Equiv.prodComm _ _) hpair_fib).symm
        linarith
      let IntBox : Finset (Fin d → ℤ) :=
        (Fintype.piFinset (fun _ : Fin d => Finset.Ico K_max (M - K_max))).map
          ⟨fun u i => (u i : ℤ), by
            intro u₁ u₂ h; ext i; exact Int.ofNat.inj (congrFun h i)⟩
      have hInt_sub : IntBox ⊆ BoxZ M := by
        intro v hv
        simp only [IntBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico] at hv
        rcases hv with ⟨u, hu, rfl⟩
        rw [hmem_BoxZ]
        intro i
        change 0 ≤ (u i : ℤ) ∧ (u i : ℤ) < (M : ℤ)
        have := hu i
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast (by omega : u i < M)⟩
      have hInt_ball : ∀ v ∈ IntBox, ∀ u : Fin d → ℤ,
          (∀ i : Fin d, (u i).natAbs ≤ K_max) → u + v ∈ BoxZ M := by
        intro v hv u hu
        simp only [IntBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico] at hv
        rcases hv with ⟨v₀, hv₀, rfl⟩
        rw [hmem_BoxZ]
        intro i
        change 0 ≤ u i + (v₀ i : ℤ) ∧ u i + (v₀ i : ℤ) < (M : ℤ)
        rcases hv₀ i with ⟨hv1, hv2⟩
        have h2 := hu i
        omega
      have hBdry_frac : (((BoxZ M \ IntBox).card : ℝ) / ((M : ℝ) ^ d)) =
          1 - (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d := by
        have hc_int : IntBox.card = (M - 2 * K_max) ^ d := by
          simp only [IntBox, Finset.card_map, Fintype.card_piFinset, Nat.card_Ico,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
        have hle_c : IntBox.card ≤ (BoxZ M).card := Finset.card_le_card hInt_sub
        rw [Finset.card_sdiff_of_subset hInt_sub, Nat.cast_sub hle_c, hBoxZ_card, hc_int]
        have h2K : 2 * K_max ≤ M := by omega
        push_cast [Nat.cast_sub h2K]
        rw [sub_div, div_self hMd_pos.ne', ← div_pow]
        congr 2
        field_simp [hM_pos.ne']
      have hJQ_given_JP :
          condEntropy μ J_Q (MeasurableSpace.comap J_P ⊤) ≤
            (M : ℝ) ^ d * (ε / 4) +
              ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ Q_F := by
        have hm_JP : MeasurableSpace.comap J_P ⊤ ≤ mX := by
          rw [comap_boxJoin_eq_boxSigma]
          exact boxSigma_le_ambient S T_α (BoxZ M) hPF_fib
        refine (condEntropy_boxJoin_subadd S hm_JP T_α hQF_fib (BoxZ M)).trans ?_
        rw [← Finset.sum_sdiff hInt_sub]
        have hbdry_sum :
            (∑ v ∈ BoxZ M \ IntBox,
              condEntropy μ (fun x => Q_F (S.act (T_α v) x)) (MeasurableSpace.comap J_P ⊤)) ≤
            ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ Q_F := by
          calc
            _ ≤ ∑ v ∈ BoxZ M \ IntBox, shannonEntropy μ (fun x => Q_F (S.act (T_α v) x)) :=
                Finset.sum_le_sum fun v _ =>
                  condEntropy_le_shannonEntropy hm_JP
                    (measurableSet_comp_act_fiber S (T_α v) hQF_fib)
            _ = ∑ _v ∈ BoxZ M \ IntBox, shannonEntropy μ Q_F := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← condEntropy_bot_eq_shannonEntropy
                  (measurableSet_comp_act_fiber S (T_α v) hQF_fib),
                  ← condEntropy_bot_eq_shannonEntropy hQF_fib]
                have hbot_comap : MeasurableSpace.comap (S.act (T_α v)) ⊥ = ⊥ := by
                  ext s
                  simp only [MeasurableSpace.measurableSet_comap,
                    MeasurableSpace.measurableSet_bot_iff]
                  constructor
                  · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp
                  · rintro (rfl | rfl)
                    · exact ⟨∅, Or.inl rfl, rfl⟩
                    · exact ⟨Set.univ, Or.inr rfl, rfl⟩
                conv_lhs => rw [← hbot_comap]
                exact condEntropy_comp_act S bot_le (T_α v) hQF_fib
            _ = ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ Q_F := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hint_sum :
            (∑ v ∈ IntBox,
              condEntropy μ (fun x => Q_F (S.act (T_α v) x)) (MeasurableSpace.comap J_P ⊤)) ≤
            (M : ℝ) ^ d * (ε / 4) := by
          calc
            _ ≤ ∑ _v ∈ IntBox, condEntropy μ Q_F (ballSigmaTrunc S T_α P_F R) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rw [← condEntropy_comp_act S (hℬ_R_le R) (T_α v) hQF_fib]
                refine condEntropy_anti hm_JP ?_
                  (measurableSet_comp_act_fiber S (T_α v) hQF_fib)
                rw [comap_boxJoin_eq_boxSigma]
                refine comap_iSup_le_of_forall (S.act (T_α v)) _ _ fun u => ?_
                refine comap_iSup_le_of_forall (S.act (T_α v)) _ _ fun huR => ?_
                have huK : ∀ i : Fin d, (u i).natAbs ≤ K_max :=
                  fun i => (huR i).trans (by dsimp [K_max]; omega)
                have huv_mem : u + v ∈ BoxZ M := hInt_ball v hv u huK
                have hcomp :
                    (MeasurableSpace.comap (fun x => P_F (S.act (T_α u) x)) ⊤).comap
                      (S.act (T_α v)) =
                    MeasurableSpace.comap (fun x => P_F (S.act (T_α (u + v)) x)) ⊤ := by
                  rw [MeasurableSpace.comap_comp]
                  congr 1; ext x
                  simp only [Function.comp_apply, ← S.act_mul, ← hT_α_add]
                rw [hcomp]
                exact le_iSup₂_of_le (u + v) huv_mem le_rfl
            _ = (IntBox.card : ℝ) * condEntropy μ Q_F (ballSigmaTrunc S T_α P_F R) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((BoxZ M).card : ℝ) * (ε / 4) := by
                refine mul_le_mul (by exact_mod_cast Finset.card_le_card hInt_sub) hR_lt.le
                  (condEntropy_nonneg (hℬ_R_le R) hQF_fib) (by positivity)
            _ = (M : ℝ) ^ d * (ε / 4) := by rw [hBoxZ_card]; push_cast; rfl
        linarith
      have hJP_given_JQ :
          (M : ℝ) ^ d * condEntropy μ P_F (lexPastSigma S T_α P_F) ≤
            condEntropy μ J_P (MeasurableSpace.comap J_Q ⊤) := by
        have hJQ_le_Hneg1 : MeasurableSpace.comap J_Q ⊤ ≤
            partitionHalfSpace S H φ p (-1) := by
          rw [comap_boxJoin_eq_boxSigma]
          refine (iSup₂_le fun w _ => ?_).trans (iInf_le _ (-1))
          rintro _ ⟨B, -, rfl⟩
          have hset : (fun x => Q_F (S.act (T_α w) x)) ⁻¹' B =
              ⋃ b ∈ Finset.univ.filter (fun b => b ∈ B),
                (S.act (actH (α w) 1).1) ⁻¹' (Q_F ⁻¹' {b}) := by
            ext x; simp [T_α]
          rw [hset]
          exact @Finset.measurableSet_biUnion X (F → Bool) (partitionHalfSpaceTail S H φ p) _ _
            fun b _ => htail_inv (actH (α w) 1) (hQF_tail b)
        refine le_trans ?_
          (condEntropy_anti (hhalf_le_amb (-1)) hJQ_le_Hneg1 hJP_fib)
        rw [condEntropy_boxJoin_lex S (hhalf_le_amb (-1)) T_α hPF_fib (BoxZ M)]
        calc
          (M : ℝ) ^ d * condEntropy μ P_F (lexPastSigma S T_α P_F)
            = ∑ _v ∈ BoxZ M, condEntropy μ P_F (lexPastSigma S T_α P_F) := by
                simp [Finset.sum_const, hBoxZ_card, nsmul_eq_mul]
          _ ≤ ∑ v ∈ BoxZ M,
                condEntropy μ (fun x => P_F (S.act (T_α v) x))
                  ((partitionHalfSpace S H φ p (-1)) ⊔
                    ⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
                      MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rw [← condEntropy_comp_act S hG_lt0_le (T_α v) hPF_fib]
                have hcomap_amb : (lexPastSigma S T_α P_F).comap (S.act (T_α v)) ≤ mX :=
                  fun _ ⟨t, ht, hst⟩ => hst ▸ (S.mp (T_α v)).measurable (hG_lt0_le t ht)
                exact condEntropy_anti hcomap_amb (hH_neg1_shift M v hv)
                  (measurableSet_comp_act_fiber S (T_α v) hPF_fib)
      have hJP_ub :
          shannonEntropy μ J_P ≤
            (M : ℝ) ^ d * (condEntropy μ P_F (lexPastSigma S T_α P_F) + ε / 4) +
              ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ P_F := by
        rw [← condEntropy_bot_eq_shannonEntropy hJP_fib,
          condEntropy_boxJoin_lex S (bot_le : (⊥ : MeasurableSpace X) ≤ mX) T_α hPF_fib (BoxZ M),
          ← Finset.sum_sdiff hInt_sub]
        simp_rw [bot_sup_eq]
        have hbdry_sum :
            (∑ v ∈ BoxZ M \ IntBox,
              condEntropy μ (fun x => P_F (S.act (T_α v) x))
                (⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
                  MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤)) ≤
            ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ P_F := by
          calc
            _ ≤ ∑ v ∈ BoxZ M \ IntBox, shannonEntropy μ (fun x => P_F (S.act (T_α v) x)) := by
                refine Finset.sum_le_sum fun v _ => ?_
                have hm_sub : (⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
                    MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤) ≤ mX :=
                  iSup₂_le fun w _ => iSup_le fun _ => hPF_comap_le w
                exact condEntropy_le_shannonEntropy hm_sub
                  (measurableSet_comp_act_fiber S (T_α v) hPF_fib)
            _ = ∑ _v ∈ BoxZ M \ IntBox, shannonEntropy μ P_F := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← condEntropy_bot_eq_shannonEntropy
                  (measurableSet_comp_act_fiber S (T_α v) hPF_fib),
                  ← condEntropy_bot_eq_shannonEntropy hPF_fib]
                have hbot_comap : MeasurableSpace.comap (S.act (T_α v)) ⊥ = ⊥ := by
                  ext s
                  simp only [MeasurableSpace.measurableSet_comap,
                    MeasurableSpace.measurableSet_bot_iff]
                  constructor
                  · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp
                  · rintro (rfl | rfl)
                    · exact ⟨∅, Or.inl rfl, rfl⟩
                    · exact ⟨Set.univ, Or.inr rfl, rfl⟩
                conv_lhs => rw [← hbot_comap]
                exact condEntropy_comp_act S bot_le (T_α v) hPF_fib
            _ = ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ P_F := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hint_sum :
            (∑ v ∈ IntBox,
              condEntropy μ (fun x => P_F (S.act (T_α v) x))
                (⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
                  MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤)) ≤
            (M : ℝ) ^ d * (condEntropy μ P_F (lexPastSigma S T_α P_F) + ε / 4) := by
          calc
            _ ≤ ∑ _v ∈ IntBox, condEntropy μ P_F (lexPastSigmaTrunc S T_α P_F L) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rw [← condEntropy_comp_act S (hℱ_L_le L) (T_α v) hPF_fib]
                have hm_sub : (⨆ (w ∈ BoxZ M) (_ : toLex w < toLex v),
                    MeasurableSpace.comap (fun x => P_F (S.act (T_α w) x)) ⊤) ≤ mX :=
                  iSup₂_le fun w _ => iSup_le fun _ => hPF_comap_le w
                refine condEntropy_anti hm_sub ?_
                  (measurableSet_comp_act_fiber S (T_α v) hPF_fib)
                refine comap_iSup_le_of_forall (S.act (T_α v)) _ _ fun u => ?_
                refine comap_iSup_le_of_forall (S.act (T_α v)) _ _ fun hu_lt0 => ?_
                refine comap_iSup_le_of_forall (S.act (T_α v)) _ _ fun huL => ?_
                have huK : ∀ i : Fin d, (u i).natAbs ≤ K_max :=
                  fun i => (huL i).trans (by dsimp [K_max]; omega)
                have huv_mem : u + v ∈ BoxZ M := hInt_ball v hv u huK
                have huv_lt : toLex (u + v) < toLex v := by
                  rw [lex_lt_sub_zero_iff, add_sub_cancel_right]
                  exact hu_lt0
                have hcomp :
                    (MeasurableSpace.comap (fun x => P_F (S.act (T_α u) x)) ⊤).comap
                      (S.act (T_α v)) =
                    MeasurableSpace.comap (fun x => P_F (S.act (T_α (u + v)) x)) ⊤ := by
                  rw [MeasurableSpace.comap_comp]
                  congr 1; ext x
                  simp only [Function.comp_apply, ← S.act_mul, ← hT_α_add]
                rw [hcomp]
                exact le_iSup₂_of_le (u + v) huv_mem (le_iSup_of_le huv_lt le_rfl)
            _ = (IntBox.card : ℝ) * condEntropy μ P_F (lexPastSigmaTrunc S T_α P_F L) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((BoxZ M).card : ℝ) * (condEntropy μ P_F (lexPastSigma S T_α P_F) + ε / 4) := by
                exact mul_le_mul (by exact_mod_cast Finset.card_le_card hInt_sub) hL_lt.le
                  (condEntropy_nonneg (hℱ_L_le L) hPF_fib) (Nat.cast_nonneg _)
            _ = (M : ℝ) ^ d * (condEntropy μ P_F (lexPastSigma S T_α P_F) + ε / 4) := by
                rw [hBoxZ_card]; push_cast; rfl
        linarith
      have htotal_JQ :
          shannonEntropy μ J_Q ≤
            (M : ℝ) ^ d * (ε / 2) + ((BoxZ M \ IntBox).card : ℝ) * C_bound := by
        have hbdry_nn : (0 : ℝ) ≤ ((BoxZ M \ IntBox).card : ℝ) := Nat.cast_nonneg _
        have hsum_ent :
            ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ P_F +
              ((BoxZ M \ IntBox).card : ℝ) * shannonEntropy μ Q_F ≤
            ((BoxZ M \ IntBox).card : ℝ) * C_bound := by
          dsimp [C_bound]; nlinarith
        linarith [hswap_id, hJP_ub, hJP_given_JQ, hJQ_given_JP, hsum_ent]
      calc
        ((M : ℝ) ^ d)⁻¹ * shannonEntropy μ J_Q
          ≤ ((M : ℝ) ^ d)⁻¹ *
              ((M : ℝ) ^ d * (ε / 2) + ((BoxZ M \ IntBox).card : ℝ) * C_bound) := by
            gcongr
        _ = ε / 2 + C_bound * (((BoxZ M \ IntBox).card : ℝ) / ((M : ℝ) ^ d)) := by
            field_simp [hMd_pos.ne']
        _ = ε / 2 + C_bound * (1 - (1 - (2 * (K_max : ℝ)) / (M : ℝ)) ^ d) := by
            rw [hBdry_frac]
        _ < ε / 2 + ε / 4 := by linarith
        _ < ε := by linarith
    let K_α : ℕ := 1 + ∑ j : Fin d, ∑ i : Fin d, ((α.symm (Pi.single j 1)) i).natAbs
    let scale : ℕ := 2 * K_α + 1
    let Fseq : ℕ → Finset G := fun N =>
      (fgAbelianBox e N).map ⟨Subtype.val, Subtype.val_injective⟩
    have hFseq_zero : Tendsto
        (fun N : ℕ => ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S (Fseq N) Q))
        atTop (𝓝 0) := by
      have hsubseq := hJQ_zero.comp
        ((tendsto_id.const_mul_atTop' (by dsimp [scale]; omega : 0 < scale)))
      have hupper_lim : Tendsto
          (fun N : ℕ => (((scale : ℝ) ^ d) / (Fintype.card F : ℝ)) *
            ((((scale * N : ℕ) : ℝ) ^ d)⁻¹ *
              shannonEntropy μ (boxJoin S T_α (BoxZ (scale * N)) Q_F)))
          atTop (𝓝 0) := by
        simpa using hsubseq.const_mul (((scale : ℝ) ^ d) / (Fintype.card F : ℝ))
      refine squeeze_zero'
        (Eventually.of_forall fun N => mul_nonneg (by positivity)
          (shannonEntropy_nonneg fun c => by
            have hset : (joinOver S (Fseq N) Q) ⁻¹' {c} =
                ⋂ g : Fseq N, (S.act g.1) ⁻¹' (if c g then A else Aᶜ) := by
              ext x
              simp only [joinOver, Q, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
                Set.mem_iInter]
              refine forall_congr' fun g => ?_
              cases c g <;> simp
            rw [hset]
            exact MeasurableSet.iInter fun g =>
              (S.mp g.1).measurable (by split_ifs; exacts [hA_amb, hA_amb.compl])))
        ?_ hupper_lim
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hcard_Fseq : ((Fseq N).card : ℝ) = (N : ℝ) ^ d * (Fintype.card F : ℝ) := by
        dsimp [Fseq, fgAbelianBox]
        simp [Fintype.card_piFinset]
      let sN : Fin d → ℤ := fun _ => ((K_α * N : ℕ) : ℤ)
      let g_shift : H := actH (α sN) 1
      have hv_in_box : ∀ v : Fin d → ℕ, (∀ j, v j < N) →
          α.symm (fun j => (v j : ℤ)) + sN ∈ BoxZ (scale * N) := by
        intro v hv
        have hvec_decomp : (fun j : Fin d => (v j : ℤ)) =
            ∑ j : Fin d, (v j : ℤ) • Pi.single j (1 : ℤ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        have hsymm_decomp : α.symm (fun j : Fin d => (v j : ℤ)) =
            ∑ j : Fin d, (v j : ℤ) • α.symm (Pi.single j 1) := by
          conv_lhs => rw [hvec_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _
        rw [hmem_BoxZ]
        intro i
        have habs_le : |(α.symm (fun j => (v j : ℤ))) i| ≤ ((K_α * N : ℕ) : ℤ) := by
          rw [hsymm_decomp]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc
            |∑ j : Fin d, (v j : ℤ) * (α.symm (Pi.single j 1)) i|
              ≤ ∑ j : Fin d, |(v j : ℤ) * (α.symm (Pi.single j 1)) i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin d, (v j : ℤ) * (((α.symm (Pi.single j 1)) i).natAbs : ℤ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
            _ ≤ ∑ j : Fin d, (N : ℤ) * (((α.symm (Pi.single j 1)) i).natAbs : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hvj : (v j : ℤ) ≤ (N : ℤ) := by exact_mod_cast (hv j).le
                exact mul_le_mul_of_nonneg_right hvj (Int.natCast_nonneg _)
            _ ≤ ((K_α * N : ℕ) : ℤ) := by
                rw [← Finset.mul_sum]
                have hle_nat : ∑ j : Fin d, ((α.symm (Pi.single j 1)) i).natAbs ≤ K_α := by
                  dsimp [K_α]
                  refine le_add_of_le_right (Finset.sum_le_sum fun j _ => ?_)
                  exact Finset.single_le_sum
                    (f := fun r : Fin d => ((α.symm (Pi.single j 1)) r).natAbs)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                have hmul_nat :
                    N * (∑ j : Fin d, ((α.symm (Pi.single j 1)) i).natAbs) ≤ K_α * N := by
                  rw [mul_comm]
                  exact Nat.mul_le_mul_right N hle_nat
                exact_mod_cast hmul_nat
        rcases abs_le.mp habs_le with ⟨hlo, hhi⟩
        have hpos_N : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
        have hKN : ((K_α * N : ℕ) : ℤ) = (K_α : ℤ) * (N : ℤ) := Nat.cast_mul K_α N
        have hscaleN : ((scale * N : ℕ) : ℤ) = (2 * (K_α : ℤ) + 1) * (N : ℤ) :=
          (Nat.cast_mul (2 * K_α + 1) N).trans
            (congrArg (· * (N : ℤ))
              ((Nat.cast_add (2 * K_α) 1).trans
                (congrArg₂ (· + ·) (Nat.cast_mul 2 K_α) Nat.cast_one)))
        change 0 ≤ (α.symm (fun j => (v j : ℤ))) i + ((K_α * N : ℕ) : ℤ) ∧
          (α.symm (fun j => (v j : ℤ))) i + ((K_α * N : ℕ) : ℤ) < ((scale * N : ℕ) : ℤ)
        rw [hKN] at hlo hhi ⊢
        rw [hscaleN]
        exact ⟨by nlinarith, by nlinarith⟩
      have hent_le :
          shannonEntropy μ (joinOver S (Fseq N) Q) ≤
            shannonEntropy μ (boxJoin S T_α (BoxZ (scale * N)) Q_F) := by
        have hjoin_fib : ∀ c : Fseq N → Bool, MeasurableSet ((joinOver S (Fseq N) Q) ⁻¹' {c}) := by
          intro c
          have hset : (joinOver S (Fseq N) Q) ⁻¹' {c} =
              ⋂ g : Fseq N, (S.act g.1) ⁻¹' (if c g then A else Aᶜ) := by
            ext x
            simp only [joinOver, Q, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
              Set.mem_iInter]
            refine forall_congr' fun g => ?_
            cases c g <;> simp
          rw [hset]
          exact MeasurableSet.iInter fun g =>
            (S.mp g.1).measurable (by split_ifs; exacts [hA_amb, hA_amb.compl])
        have hshift_ent :
            shannonEntropy μ (joinOver S (Fseq N) Q) =
              shannonEntropy μ (fun x => joinOver S (Fseq N) Q (S.act g_shift.1 x)) := by
          rw [← condEntropy_bot_eq_shannonEntropy hjoin_fib,
            ← condEntropy_bot_eq_shannonEntropy
              (measurableSet_comp_act_fiber S g_shift.1 hjoin_fib)]
          have hbot_comap : MeasurableSpace.comap (S.act g_shift.1) ⊥ = ⊥ := by
            ext s
            simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
            constructor
            · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp
            · rintro (rfl | rfl)
              · exact ⟨∅, Or.inl rfl, rfl⟩
              · exact ⟨Set.univ, Or.inr rfl, rfl⟩
          conv_rhs => rw [← hbot_comap]
          exact (condEntropy_comp_act S bot_le g_shift.1 hjoin_fib).symm
        rw [hshift_ent]
        have hmem_Fseq : ∀ g : Fseq N,
            ∃ (v : Fin d → ℕ) (f₀ : F), (∀ j, v j < N) ∧
              g.1 = (actH (fun j => (v j : ℤ)) f₀).1 := by
          intro g
          rcases Finset.mem_map.mp g.2 with ⟨h_el, hh_el, hg_val⟩
          rcases Finset.mem_map.mp hh_el with ⟨⟨v, f₀⟩, hvf, hh_val⟩
          rcases Finset.mem_product.mp hvf with ⟨hv, _⟩
          rw [Fintype.mem_piFinset] at hv
          refine ⟨v, f₀, fun j => Finset.mem_range.mp (hv j), ?_⟩
          rw [← hg_val, ← hh_val]
          rfl
        choose v_of f_of hv_lt hg_actH using hmem_Fseq
        let π : (BoxZ (scale * N) → (F → Bool)) → (Fseq N → Bool) :=
          fun c g => c ⟨α.symm (fun j => (v_of g j : ℤ)) + sN, hv_in_box (v_of g) (hv_lt g)⟩ (f_of g)
        have hfactor_π :
            (fun x => joinOver S (Fseq N) Q (S.act g_shift.1 x)) =
              π ∘ boxJoin S T_α (BoxZ (scale * N)) Q_F := by
          ext x g
          dsimp [joinOver, π, boxJoin, Q_F, T_α, g_shift]
          rw [hg_actH g, ← S.act_mul, ← Subgroup.coe_mul]
          have hgrp : actH (fun j => (v_of g j : ℤ)) (f_of g) * actH (α sN) 1 =
              actH 0 (f_of g) * actH (α (α.symm (fun j => (v_of g j : ℤ)) + sN)) 1 := by
            rw [← hactH_mul, ← hactH_mul, map_add, α.apply_symm_apply, zero_add, mul_one]
          rw [hgrp, Subgroup.coe_mul, S.act_mul]
        rw [hfactor_π]
        exact shannonEntropy_comp_le π
          (measurableSet_boxJoin_fiber S T_α (BoxZ (scale * N)) hQF_fib)
      rw [hcard_Fseq]
      have hscale_pos : (0 : ℝ) < (scale : ℝ) := by dsimp [scale]; positivity
      calc
        ((N : ℝ) ^ d * (Fintype.card F : ℝ))⁻¹ * shannonEntropy μ (joinOver S (Fseq N) Q)
          ≤ ((N : ℝ) ^ d * (Fintype.card F : ℝ))⁻¹ *
              shannonEntropy μ (boxJoin S T_α (BoxZ (scale * N)) Q_F) := by
            gcongr
        _ = (((scale : ℝ) ^ d) / (Fintype.card F : ℝ)) *
              ((((scale * N : ℕ) : ℝ) ^ d)⁻¹ *
                shannonEntropy μ (boxJoin S T_α (BoxZ (scale * N)) Q_F)) := by
            push_cast
            rw [mul_pow]
            field_simp [hN_pos.ne', hF_pos.ne', hscale_pos.ne']
    unfold folnerPartitionEntropy
    exact hFseq_zero.limsup_eq
  exact hmem_sSup A (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A))

/-! ## Section 4: Transverse `IntHom` construction & Corollary 6(a), 6(b) -/

section Corollary6

/-- Explicit external signature of `thm_halfspace_b_caseI` (matching `Statements.lean`). -/
abbrev ThmHalfSpaceBCaseIType : Prop :=
  ∀ {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ) (U V : G), U ≠ 1 → U ≠ V →
      ∀ (φ : IntHom (subgroupH_UV c U V)), IsTransverseCaseI c U V φ →
        ∀ (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
          (f₁ f₂ : X → ℂ), Measurable[fil.F_infty] f₁ → Measurable f₂ →
          (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
          (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) →
          (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N => gowersNorm q N
              (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
          (HostKraNilsequenceCriterion →
            ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
              Tendsto (fun N => weightedErgAvg N ψ
                (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
          (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
            ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
              (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))

/-- Explicit external signature of `thm_halfspace_b_caseII` (matching `Statements.lean`). -/
abbrev ThmHalfSpaceBCaseIIType : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep 2 G → ∀ (S : MPSystem G X μ) {k : ℕ}, 2 ≤ k →
      ∀ (T : Fin k → G), Function.Injective T → ∀ (l : Fin k), T l ≠ 1 →
        ∀ (H : Subgroup G),
          (H = Subgroup.centralizer ({T l} : Set G) ∨
            ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
              H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G)))) →
          ∀ (φ : IntHom H), IsTransverseCaseII T l H φ →
            ∀ (fil : CovariantFiltration S H φ)
              (f : Fin k → X → ℂ), Measurable[fil.F_infty] (f l) → (∀ m, Measurable (f m)) →
              (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
              (μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) →
              (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
                Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
              (HostKraNilsequenceCriterion →
                ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
                  Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
              (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
                ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0))

/-- Base-`B` geometric sum identity `∑_{r < m} (B - 1) * B^r = B^m - 1`. -/
private lemma geom_base_sum (B : ℤ) :
    ∀ m : ℕ, ∑ r ∈ Finset.range m, (B - 1) * B ^ r = B ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, geom_base_sum B m, pow_succ]
    ring

/-- Simultaneous hyperplane avoidance on `H ≃* ℤ^d × F`: for any finite list of infinite-order
elements of `H`, there exists `φ : IntHom H` nonzero on every element in the list. -/
private lemma exists_intHom_avoiding_list {G F : Type*} [Group G] [CommGroup F] [Fintype F]
    {H : Subgroup G} {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    {n : ℕ} (hn : 1 ≤ n) (g : Fin n → H)
    (hinf : ∀ r : Fin n, ¬ IsOfFinOrder (g r : G)) :
    1 ≤ d ∧ ∃ φ : IntHom H, ∀ r : Fin n, evalInt φ (g r) ≠ 0 := by
  let vec : H → (Fin d → ℤ) := fun x => Multiplicative.toAdd (e x).1
  have hvec_nz : ∀ r : Fin n, vec (g r) ≠ 0 := by
    intro r h0
    apply hinf r
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨Fintype.card F, Fintype.card_pos, ?_⟩
    have he1 : (e (g r)).1 = 1 := Multiplicative.toAdd.injective h0
    have hpow_H : (g r) ^ (Fintype.card F) = 1 := by
      refine e.injective ?_
      rw [map_pow, map_one, ← Prod.eta (e (g r)), he1, Prod.pow_mk, one_pow, pow_card_eq_one]
      rfl
    exact congrArg Subtype.val hpow_H
  have hd : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    exact hvec_nz ⟨0, hn⟩ (Subsingleton.elim _ _)
  let B : ℤ := 2 + ∑ r : Fin n, ∑ i : Fin d, |vec (g r) i|
  have hB_ge2 : 2 ≤ B := by
    have : (0 : ℤ) ≤ ∑ r : Fin n, ∑ i : Fin d, |vec (g r) i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; omega
  have hcoord_le : ∀ (r : Fin n) (i : Fin d), |vec (g r) i| ≤ B - 1 := by
    intro r i
    have h1 : |vec (g r) i| ≤ ∑ j : Fin d, |vec (g r) j| :=
      Finset.single_le_sum (f := fun j : Fin d => |vec (g r) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin d, |vec (g r) j| ≤ ∑ s : Fin n, ∑ j : Fin d, |vec (g s) j| :=
      Finset.single_le_sum (f := fun s : Fin n => ∑ j : Fin d, |vec (g s) j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    dsimp [B]; omega
  let φ : IntHom H :=
    { toFun := fun x => Multiplicative.ofAdd (∑ i : Fin d, vec x i * B ^ i.1)
      map_one' := by
        have h0 : vec 1 = 0 := by dsimp [vec]; simp
        simp [h0]
      map_mul' := fun x y => by
        have hadd : vec (x * y) = vec x + vec y := by
          dsimp [vec]; rw [map_mul]; rfl
        simp only [hadd, Pi.add_apply, add_mul, Finset.sum_add_distrib, ofAdd_add] }
  refine ⟨hd, φ, fun r => ?_⟩
  classical
  let nzSet : Finset (Fin d) := Finset.univ.filter (fun i => vec (g r) i ≠ 0)
  have hnz_ne : nzSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hvec_nz r
    ext i
    by_contra hi
    have : i ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at this
    exact Finset.notMem_empty i this
  let i_max : Fin d := nzSet.max' hnz_ne
  have himax_nz : vec (g r) i_max ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem nzSet hnz_ne)).2
  have habove_zero : ∀ i : Fin d, i_max < i → vec (g r) i = 0 := by
    intro i hlt
    by_contra hnz
    have hmem : i ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
    exact not_le_of_gt hlt (Finset.le_max' nzSet i hmem)
  let LowSet : Finset (Fin d) := Finset.univ.filter (fun i => i.1 < i_max.1)
  have hsum_split :
      (∑ i : Fin d, vec (g r) i * B ^ i.1) =
        vec (g r) i_max * B ^ i_max.1 + ∑ i ∈ LowSet, vec (g r) i * B ^ i.1 := by
    rw [← Finset.sum_erase_add Finset.univ (fun i : Fin d => vec (g r) i * B ^ i.1)
      (Finset.mem_univ i_max), add_comm]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi hnot => ?_)
    · have hlt : i.1 < i_max.1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun h => hlt.ne (congrArg Fin.val h), Finset.mem_univ i⟩
    · have hne : i ≠ i_max := Finset.ne_of_mem_erase hi
      have hnot_lt : ¬ i.1 < i_max.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hgt : i_max < i := lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h => hne h.symm)
      rw [habove_zero i hgt, zero_mul]
  have hlow_bound : |∑ i ∈ LowSet, vec (g r) i * B ^ i.1| ≤ B ^ i_max.1 - 1 := by
    have hB_nn : 0 ≤ B := by omega
    calc
      |∑ i ∈ LowSet, vec (g r) i * B ^ i.1|
        ≤ ∑ i ∈ LowSet, |vec (g r) i * B ^ i.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ LowSet, (B - 1) * B ^ i.1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hB_nn i.1)]
          exact mul_le_mul_of_nonneg_right (hcoord_le r i) (pow_nonneg hB_nn i.1)
      _ = ∑ m ∈ Finset.range i_max.1, (B - 1) * B ^ m := by
          refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro m hm
            have hlt : m < i_max.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, hlt.trans i_max.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · intro _ _; rfl
      _ = B ^ i_max.1 - 1 := geom_base_sum B i_max.1
  have hlead_ge : B ^ i_max.1 ≤ |vec (g r) i_max * B ^ i_max.1| := by
    have hB_pos : 0 < B ^ i_max.1 := pow_pos (by omega : (0 : ℤ) < B) i_max.1
    have hv_ge1 : 1 ≤ |vec (g r) i_max| := Int.one_le_abs himax_nz
    rw [abs_mul, abs_of_pos hB_pos]
    nlinarith
  change ∑ i : Fin d, vec (g r) i * B ^ i.1 ≠ 0
  intro hzero
  rw [hsum_split] at hzero
  have heq_abs : |vec (g r) i_max * B ^ i_max.1| = |∑ i ∈ LowSet, vec (g r) i * B ^ i.1| := by
    have : vec (g r) i_max * B ^ i_max.1 = -(∑ i ∈ LowSet, vec (g r) i * B ^ i.1) := by omega
    rw [this, abs_neg]
  omega

/-- Canonical `H`-covariant `φ`-filtration generated by a finite measurable partition `p : X → ι`. -/
private def partitionCovariantFiltration {G X ι : Type*} [Group G] [mX : MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H)
    [Fintype ι] (p : X → ι) (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    CovariantFiltration S H φ where
  F := partitionHalfSpace S H φ p
  le_ambient m := by
    classical
    refine iSup₂_le fun g _ => ?_
    rintro _ ⟨B, -, rfl⟩
    have hset : (fun x => p (S.act g.1 x)) ⁻¹' B =
        ⋃ a ∈ Finset.univ.filter (fun a => a ∈ B), (S.act g.1) ⁻¹' (p ⁻¹' {a}) := by
      ext x; simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun a _ => (S.mp g.1).measurable (hp a)
  mono _ _ h12 := iSup₂_le fun g hg => le_iSup₂_of_le g (hg.trans h12) le_rfl
  covariant g m := by
    have heq : (partitionHalfSpace S H φ p m).comap (S.act g.1) =
        partitionHalfSpace S H φ p (m + evalInt φ g) := by
      apply le_antisymm
      · refine comap_iSup_le_of_forall (S.act g.1) _ _ fun h => ?_
        refine comap_iSup_le_of_forall (S.act g.1) _ _ fun hhm => ?_
        have hhg : evalInt φ (h * g) ≤ m + evalInt φ g := by
          rw [evalInt_mul]; omega
        have hcomp :
            (MeasurableSpace.comap (fun x => p (S.act h.1 x)) ⊤).comap (S.act g.1) =
            MeasurableSpace.comap (fun x => p (S.act (h * g).1 x)) ⊤ := by
          rw [MeasurableSpace.comap_comp]
          congr 1; ext x; simp [Function.comp, S.act_mul]
        rw [hcomp]
        exact le_iSup₂_of_le (h * g) hhg le_rfl
      · refine iSup₂_le fun h' hh' => ?_
        let h := h' * g⁻¹
        have hhm : evalInt φ h ≤ m := by
          have : h' = h * g := by dsimp [h]; group
          rw [this, evalInt_mul] at hh'
          omega
        have hcomp :
            MeasurableSpace.comap (fun x => p (S.act h'.1 x)) ⊤ =
            (MeasurableSpace.comap (fun x => p (S.act h.1 x)) ⊤).comap (S.act g.1) := by
          rw [MeasurableSpace.comap_comp]
          congr 1; ext x
          have hmul : h.1 * g.1 = h'.1 := by
            have : h * g = h' := by dsimp [h]; group
            exact congrArg Subtype.val this
          simp [Function.comp, ← S.act_mul, hmul]
        rw [hcomp]
        exact MeasurableSpace.comap_mono (le_iSup₂_of_le h hhm le_rfl)
    rw [heq]
    exact ⟨sigmaAlgebraLeAE_of_le le_rfl, sigmaAlgebraLeAE_of_le le_rfl⟩

private lemma measurable_of_partitionCovariantFiltration {G X ι : Type*} [Group G]
    [mX : MeasurableSpace X] {μ : Measure X} (S : MPSystem G X μ)
    (H : Subgroup G) (φ : IntHom H) [Fintype ι]
    (p : X → ι) (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) (val : ι → ℂ) :
    Measurable[(partitionCovariantFiltration S H φ p hp).F_infty] (fun x => val (p x)) := by
  have hle0 : MeasurableSpace.comap p ⊤ ≤
      (partitionCovariantFiltration S H φ p hp).F_infty := by
    refine le_trans ?_ (le_iSup (fun m : ℤ => partitionHalfSpace S H φ p m) 0)
    have h1 : evalInt φ (1 : H) ≤ 0 := by rw [evalInt_one]
    have hcomp : (fun x => p (S.act ((1 : H) : G) x)) = p := by
      ext x; simp [S.act_one]
    have hle : MeasurableSpace.comap (fun x => p (S.act ((1 : H) : G) x)) ⊤ ≤
        partitionHalfSpace S H φ p 0 :=
      le_iSup₂_of_le (f := fun (g : H) (_ : evalInt φ g ≤ 0) =>
        MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤) (1 : H) h1 le_rfl
    rwa [hcomp] at hle
  refine Measurable.mono ?_ hle0 le_rfl
  intro s _
  exact ⟨val ⁻¹' s, trivial, rfl⟩

private lemma measurable_clamp_ball {X : Type*} (m : MeasurableSpace X)
    (R : ℝ) {u : X → ℂ} (hu : StronglyMeasurable[m] u) :
    Measurable[m] (fun x => (R : ℂ) * clampUnitDisk (((R : ℂ))⁻¹ * u x)) := by
  let _ : MeasurableSpace X := m
  exact measurable_const.mul (measurable_clampUnitDisk.comp (measurable_const.mul hu.measurable))

/-- Simple-function + `lem_crs` `L¹` approximation engine reducing `𝔼[f_l | Π_H(X)] = 0` to a
sequence of bounded functions adapted to partition half-space filtrations with zero tail
conditional expectation. -/
private theorem exists_partition_halfspace_L1_approx
    {G : Type u} {X : Type v} {F : Type*} [Group G] [mX : MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) {d : ℕ} (hd : 1 ≤ d)
    (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (φ : IntHom H) (hφ_nz : ∃ g : H, evalInt φ g ≠ 0)
    (f_l : X → ℂ) (hfl_m : Measurable f_l) (hfl_b : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_0 : μ[f_l | abelianPinsker S H e] =ᵐ[μ] 0) :
    ∃ (f_seq : ℕ → X → ℂ),
      (∀ j, Measurable (f_seq j)) ∧
      (∀ j, ∃ C : ℝ, ∀ x, ‖f_seq j x‖ ≤ C) ∧
      Tendsto (fun j : ℕ => ∫ x, ‖f_l x - f_seq j x‖ ∂μ) atTop (𝓝 0) ∧
      ∀ j : ℕ, ∃ fil : CovariantFiltration S H φ,
        Measurable[fil.F_infty] (f_seq j) ∧ (μ[f_seq j | fil.F_neg_infty] =ᵐ[μ] 0) := by
  have : IsProbabilityMeasure μ := S.isProb
  rcases hfl_b with ⟨C₀, hC₀⟩
  let R : ℝ := max 1 C₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfl_R : ∀ x, ‖f_l x‖ ≤ R := fun x => (hC₀ x).trans (le_max_right _ _)
  have hPinsker_le : abelianPinsker S H e ≤ mX := by
    unfold abelianPinsker
    refine sSup_le ?_
    rintro _ ⟨A, hA_m, rfl, -⟩
    refine MeasurableSpace.generateFrom_le ?_
    rintro t rfl
    exact hA_m
  let s_sf : ℕ → MeasureTheory.SimpleFunc X ℂ := fun j =>
    SimpleFunc.approxOn f_l hfl_m (Metric.closedBall (0 : ℂ) R) 0
      (Metric.mem_closedBall_self hR_pos.le) j
  have hs_norm : ∀ (j : ℕ) (x : X), ‖s_sf j x‖ ≤ R := by
    intro j x
    have hmem := SimpleFunc.approxOn_mem hfl_m (s := Metric.closedBall (0 : ℂ) R)
      (Metric.mem_closedBall_self hR_pos.le) j x
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hs_L1 : Tendsto (fun j : ℕ => ∫ x, ‖f_l x - s_sf j x‖ ∂μ) atTop (𝓝 0) := by
    have hbd : ∀ j : ℕ, ∀ᵐ x ∂μ, ‖‖f_l x - s_sf j x‖‖ ≤ 2 * R := by
      intro j
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hfl_R x, hs_norm j x])
    have hint_j : ∀ j : ℕ, AEStronglyMeasurable (fun x => ‖f_l x - s_sf j x‖) μ :=
      fun j => (hfl_m.sub (s_sf j).measurable).norm.aestronglyMeasurable
    have h0 := tendsto_integral_of_dominated_convergence (fun _ => 2 * R)
      hint_j (integrable_const (2 * R)) hbd
      (Eventually.of_forall fun x => by
        have hx_mem : f_l x ∈ closure (Metric.closedBall (0 : ℂ) R) :=
          subset_closure (by simpa [Metric.mem_closedBall, dist_zero_right] using hfl_R x)
        have ht := SimpleFunc.tendsto_approxOn hfl_m
          (Metric.mem_closedBall_self hR_pos.le) hx_mem
        simpa using (tendsto_const_nhds.sub ht).norm)
    simpa using h0
  have hs_sub_fib : ∀ (j : ℕ) (a : ↥(s_sf j).range),
      MeasurableSet
        ((fun x : X => (⟨s_sf j x, (s_sf j).mem_range_self x⟩ : ↥(s_sf j).range)) ⁻¹' {a}) := by
    intro j a
    have hpre :
        (fun x : X => (⟨s_sf j x, (s_sf j).mem_range_self x⟩ : ↥(s_sf j).range)) ⁻¹' {a} =
          (s_sf j) ⁻¹' {a.1} := by
      ext x; simp [Subtype.ext_iff]
    rw [hpre]
    exact (s_sf j).measurableSet_fiber a.1
  let fil_of : ∀ j : ℕ, CovariantFiltration S H φ := fun j =>
    partitionCovariantFiltration S H φ
      (fun x : X => (⟨s_sf j x, (s_sf j).mem_range_self x⟩ : ↥(s_sf j).range))
      (hs_sub_fib j)
  have hcrs_j : ∀ j : ℕ, SigmaAlgebraLeAE μ (fil_of j).F_neg_infty (abelianPinsker S H e) := by
    intro j
    let ι_j := ↥(s_sf j).range
    let _ : MeasurableSpace ι_j := ⊤
    have : DiscreteMeasurableSpace ι_j := ⟨fun _ => trivial⟩
    let p_j : X → ι_j := fun x => ⟨s_sf j x, (s_sf j).mem_range_self x⟩
    have hp_j : Measurable p_j := by
      classical
      intro B _
      have hset : p_j ⁻¹' B = ⋃ a ∈ Finset.univ.filter (fun a : ι_j => a ∈ B),
          (s_sf j) ⁻¹' {a.1} := by
        ext x
        simp only [p_j, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_singleton_iff]
        constructor
        · intro hx
          exact ⟨⟨s_sf j x, (s_sf j).mem_range_self x⟩, hx, rfl⟩
        · rintro ⟨⟨v, hv⟩, hvB, hxv⟩
          have : (⟨s_sf j x, (s_sf j).mem_range_self x⟩ : ι_j) = ⟨v, hv⟩ :=
            Subtype.ext hxv
          rwa [this]
      rw [hset]
      exact Finset.measurableSet_biUnion _ fun a _ => (s_sf j).measurableSet_fiber a.1
    exact lem_crs S H hd e φ hφ_nz p_j hp_j
  let c_j : ℕ → X → ℂ := fun j x =>
    (R : ℂ) * clampUnitDisk (((R : ℂ))⁻¹ * μ[fun y => s_sf j y | (fil_of j).F_neg_infty] x)
  let f_seq : ℕ → X → ℂ := fun j x => s_sf j x - c_j j x
  have hneg_le_amb : ∀ j : ℕ, (fil_of j).F_neg_infty ≤ mX :=
    fun j => le_trans (iInf_le _ 0) ((fil_of j).le_ambient 0)
  have hneg_le_inf : ∀ j : ℕ, (fil_of j).F_neg_infty ≤ (fil_of j).F_infty :=
    fun j => le_trans (iInf_le _ 0) (le_iSup (fil_of j).F 0)
  have hcj_m_neg : ∀ j : ℕ, Measurable[(fil_of j).F_neg_infty] (c_j j) := fun j =>
    measurable_clamp_ball ((fil_of j).F_neg_infty) R
      (stronglyMeasurable_condExp (m := (fil_of j).F_neg_infty) (μ := μ)
        (f := fun y => s_sf j y))
  have hcj_ae : ∀ j : ℕ, c_j j =ᵐ[μ] μ[fun y => s_sf j y | (fil_of j).F_neg_infty] := by
    intro j
    have hae_le : ∀ᵐ x ∂μ, ‖μ[fun y => s_sf j y | (fil_of j).F_neg_infty] x‖ ≤ R :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall (hs_norm j))
    filter_upwards [hae_le] with x hx
    dsimp [c_j]
    have h1 : ‖((R : ℂ))⁻¹ * μ[fun y => s_sf j y | (fil_of j).F_neg_infty] x‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      exact (inv_mul_le_one₀ hR_pos).mpr hx
    rw [clampUnitDisk_eq_self h1, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_mul]
  have hcj_norm : ∀ (j : ℕ) (x : X), ‖c_j j x‖ ≤ R := by
    intro j x
    dsimp [c_j]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    exact mul_le_of_le_one_right hR_pos.le (norm_clampUnitDisk_le_one _)
  have hf_seq_m : ∀ j, Measurable (f_seq j) := fun j =>
    (s_sf j).measurable.sub ((hcj_m_neg j).mono (hneg_le_amb j) le_rfl)
  have hf_seq_b : ∀ j, ∃ C : ℝ, ∀ x, ‖f_seq j x‖ ≤ C := fun j =>
    ⟨2 * R, fun x => (norm_sub_le _ _).trans (by linarith [hs_norm j x, hcj_norm j x])⟩
  have hf_seq_L1 : Tendsto (fun j : ℕ => ∫ x, ‖f_l x - f_seq j x‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hs_L1.const_mul 2)
    have hfl_int : Integrable f_l μ :=
      Integrable.of_bound hfl_m.aestronglyMeasurable R (Eventually.of_forall hfl_R)
    have hfl_tail0 : μ[f_l | (fil_of j).F_neg_infty] =ᵐ[μ] 0 := by
      have htow := condExp_condExp_of_sigmaAlgebraLeAE
        (hneg_le_amb j) hPinsker_le (hcrs_j j) hfl_int
      refine htow.symm.trans ?_
      refine (condExp_congr_ae hfl_0).trans ?_
      simp
    have hs_int : Integrable (fun y => s_sf j y) μ :=
      Integrable.of_bound (s_sf j).measurable.aestronglyMeasurable R
        (Eventually.of_forall (hs_norm j))
    have hcj_diff_ce : c_j j =ᵐ[μ]
        μ[fun y => s_sf j y - f_l y | (fil_of j).F_neg_infty] := by
      have hsub := condExp_sub hs_int hfl_int (fil_of j).F_neg_infty
      filter_upwards [hcj_ae j, hsub, hfl_tail0] with x hx1 hx2 hx0
      simp only [Pi.sub_apply, Pi.zero_apply] at hx2 hx0 ⊢
      rw [hx1, ← sub_zero (μ[fun y => s_sf j y | (fil_of j).F_neg_infty] x), ← hx0, ← hx2]
      rfl
    have hcj_int_le : ∫ x, ‖c_j j x‖ ∂μ ≤ ∫ x, ‖f_l x - s_sf j x‖ ∂μ := by
      have hnorm_ce := norm_condExp_le (μ := μ) (m := (fil_of j).F_neg_infty)
        (fun y => s_sf j y - f_l y)
      have hae_le : (fun x => ‖c_j j x‖) ≤ᵐ[μ]
          μ[fun y => ‖f_l y - s_sf j y‖ | (fil_of j).F_neg_infty] := by
        have hsymm_n : (fun y => ‖s_sf j y - f_l y‖) = fun y => ‖f_l y - s_sf j y‖ := by
          ext y; exact norm_sub_rev _ _
        rw [hsymm_n] at hnorm_ce
        filter_upwards [hcj_diff_ce, hnorm_ce] with x hx1 hx2
        rw [hx1]; exact hx2
      have hcj_int : Integrable (fun x => ‖c_j j x‖) μ :=
        (Integrable.of_bound ((hcj_m_neg j).mono (hneg_le_amb j) le_rfl).aestronglyMeasurable R
          (Eventually.of_forall (hcj_norm j))).norm
      calc
        ∫ x, ‖c_j j x‖ ∂μ
          ≤ ∫ x, μ[fun y => ‖f_l y - s_sf j y‖ | (fil_of j).F_neg_infty] x ∂μ :=
            integral_mono_ae hcj_int integrable_condExp hae_le
        _ = ∫ x, ‖f_l x - s_sf j x‖ ∂μ := integral_condExp (hneg_le_amb j)
    have htri : ∀ x, ‖f_l x - f_seq j x‖ ≤ ‖f_l x - s_sf j x‖ + ‖c_j j x‖ := by
      intro x
      dsimp [f_seq]
      have : f_l x - (s_sf j x - c_j j x) = (f_l x - s_sf j x) + c_j j x := by ring
      rw [this]
      exact norm_add_le _ _
    have h1_int : Integrable (fun x => ‖f_l x - f_seq j x‖) μ :=
      (hfl_int.sub (Integrable.of_bound (hf_seq_m j).aestronglyMeasurable (2 * R)
        (Eventually.of_forall fun x => (norm_sub_le _ _).trans
          (by linarith [hs_norm j x, hcj_norm j x])))).norm
    have h2_int : Integrable (fun x => ‖f_l x - s_sf j x‖) μ := (hfl_int.sub hs_int).norm
    have h3_int : Integrable (fun x => ‖c_j j x‖) μ :=
      (Integrable.of_bound ((hcj_m_neg j).mono (hneg_le_amb j) le_rfl).aestronglyMeasurable R
        (Eventually.of_forall (hcj_norm j))).norm
    calc
      ∫ x, ‖f_l x - f_seq j x‖ ∂μ
        ≤ ∫ x, (‖f_l x - s_sf j x‖ + ‖c_j j x‖) ∂μ :=
          integral_mono h1_int (h2_int.add h3_int) htri
      _ = (∫ x, ‖f_l x - s_sf j x‖ ∂μ) + ∫ x, ‖c_j j x‖ ∂μ := integral_add h2_int h3_int
      _ ≤ 2 * ∫ x, ‖f_l x - s_sf j x‖ ∂μ := by linarith
  refine ⟨f_seq, hf_seq_m, hf_seq_b, hf_seq_L1, fun j => ⟨fil_of j, ?_, ?_⟩⟩
  · have hs_inf : Measurable[(fil_of j).F_infty] (fun x => s_sf j x) :=
      measurable_of_partitionCovariantFiltration S H φ
        (fun x : X => (⟨s_sf j x, (s_sf j).mem_range_self x⟩ : ↥(s_sf j).range))
        (hs_sub_fib j) Subtype.val
    have hc_inf : Measurable[(fil_of j).F_infty] (c_j j) :=
      (hcj_m_neg j).mono (hneg_le_inf j) le_rfl
    let _ : MeasurableSpace X := (fil_of j).F_infty
    exact hs_inf.sub hc_inf
  · have hs_int : Integrable (fun y => s_sf j y) μ :=
      Integrable.of_bound (s_sf j).measurable.aestronglyMeasurable R
        (Eventually.of_forall (hs_norm j))
    have hc_int : Integrable (c_j j) μ :=
      Integrable.of_bound ((hcj_m_neg j).mono (hneg_le_amb j) le_rfl).aestronglyMeasurable R
        (Eventually.of_forall (hcj_norm j))
    have hsub := condExp_sub hs_int hc_int (fil_of j).F_neg_infty
    have hc_idem : μ[c_j j | (fil_of j).F_neg_infty] =ᵐ[μ]
        μ[fun y => s_sf j y | (fil_of j).F_neg_infty] := by
      refine (condExp_congr_ae (hcj_ae j)).trans ?_
      rw [condExp_of_stronglyMeasurable (hneg_le_amb j)
        (stronglyMeasurable_condExp (m := (fil_of j).F_neg_infty) (μ := μ)
          (f := fun y => s_sf j y))
        integrable_condExp]
    filter_upwards [hsub, hc_idem] with x hx1 hx2
    change μ[fun y => s_sf j y - c_j j y | (fil_of j).F_neg_infty] x = 0
    have hfun : (fun y => s_sf j y - c_j j y) = (fun y => s_sf j y) - c_j j := rfl
    rw [hfun]
    simp only [Pi.sub_apply] at hx1
    rw [hx1, hx2, sub_self]

/-- **Corollary 6(a) (Case I)** (`cor_pinsker_a_caseI_of`):
When `H_{U,V}` is finitely generated abelian (`≃* ℤ^d × F`) and `U` and some `y_r(h₀)` have
infinite order, a `1`-transverse `φ : H_{U,V} → ℤ` exists and `𝔼[f₁ | Π_H(X)] = 0` yields all
conclusions of Theorem 5(b). -/
theorem cor_pinsker_a_caseI_of
    (h_halfspace_b_I : ThmHalfSpaceBCaseIType.{u, v})
    (h_gowers_b : LemGowersBType)
    {c : ℕ} {G : Type u} {X : Type v} {F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    {d : ℕ} (e : subgroupH_UV c U V ≃* Multiplicative (Fin d → ℤ) × F)
    (hUinf : ¬ IsOfFinOrder U)
    (hyinf : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀)) :
    (∃ φ : IntHom (subgroupH_UV c U V), IsTransverseCaseI c U V φ) ∧
    (∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
      (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
      (μ[f₁ | abelianPinsker S (subgroupH_UV c U V) e] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) := by
  let H := subgroupH_UV c U V
  rcases hyinf with ⟨h₀, hy₀_inf⟩
  let g_list : Fin 2 → H :=
    ![⟨U, Subgroup.subset_closure (Or.inl rfl)⟩,
      ⟨terminalEngelShift c U V h₀, Subgroup.subset_closure (Or.inr ⟨h₀, rfl⟩)⟩]
  have hinf_list : ∀ r : Fin 2, ¬ IsOfFinOrder (g_list r : G) := by
    intro r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · exact hUinf
    · exact hy₀_inf
  rcases exists_intHom_avoiding_list e (by omega : 1 ≤ 2) g_list hinf_list with
    ⟨hd, φ, hφ_avoid⟩
  have hφ_trans : IsTransverseCaseI c U V φ :=
    ⟨hφ_avoid 0, h₀, hφ_avoid 1⟩
  refine ⟨⟨φ, hφ_trans⟩, ?_⟩
  intro f₁ f₂ hf₁m hf₂m hf₁b hf₂b hf₁0
  rcases exists_partition_halfspace_L1_approx S H hd e φ
    ⟨g_list 0, hφ_avoid 0⟩ f₁ hf₁m hf₁b hf₁0 with
    ⟨f_seq, hf_seq_m, hf_seq_b, hL1, hfil_ex⟩
  let T_pair : Fin 2 → G := ![U, V]
  let f_pair : Fin 2 → X → ℂ := ![f₁, f₂]
  have horbit_eq : ∀ (g₁ g₂ : X → ℂ) (x : X),
      orbitProd S T_pair (![g₁, g₂]) x =
        fun n => g₁ (S.act (U ^ n) x) * g₂ (S.act (V ^ n) x) := by
    intro g₁ g₂ x; ext n
    simp [orbitProd, Fin.prod_univ_two, T_pair]
  have hupd_eq : ∀ j : ℕ, Function.update f_pair 0 (f_seq j) = ![f_seq j, f₂] := by
    intro j; ext r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [f_pair]
  have hseq_all : ∀ j : ℕ,
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N
          (orbitProd S T_pair (Function.update f_pair 0 (f_seq j)) x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (orbitProd S T_pair (Function.update f_pair 0 (f_seq j)) x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (orbitProd S T_pair (Function.update f_pair 0 (f_seq j)) x)) atTop (𝓝 0)) := by
    intro j
    rcases hfil_ex j with ⟨fil_j, hfm_inf, hf0_neg⟩
    rw [hupd_eq j]
    simp_rw [horbit_eq]
    exact h_halfspace_b_I hG S U V hU hUV φ hφ_trans fil_j
      (f_seq j) f₂ hfm_inf hf₂m (hf_seq_b j) hf₂b hf0_neg
  have htrans := L1_approx_transfer_orbitProd h_gowers_b S T_pair 0 f_pair
    (fun m => by
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
      · simpa [f_pair] using hf₁m
      · simpa [f_pair] using hf₂m)
    (fun m => by
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
      · simpa [f_pair] using hf₁b
      · simpa [f_pair] using hf₂b)
    f_seq hf_seq_m hf_seq_b (by simpa [f_pair] using hL1)
    (fun j => (hseq_all j).1) (fun hHK j => (hseq_all j).2.1 hHK)
    (fun w hw j => (hseq_all j).2.2 w hw)
  simpa only [f_pair, horbit_eq] using htrans

private lemma center_commutator_step2 {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    (a b : G) : ⁅a, b⁆ ∈ Subgroup.center G := by
  have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 = ⊥ := hG.2
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_zero] at hbot
  have hab1 : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [Subgroup.mem_center_iff]
  intro g
  have hc : ⁅⁅a, b⁆, g⁆ ∈ (⊥ : Subgroup G) := by
    rw [← hbot]
    exact Subgroup.commutator_mem_commutator hab1 (Subgroup.mem_top g)
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hc
  exact hc.eq.symm

/-- **Corollary 6(a) (Case II)** (`cor_pinsker_a_caseII_of`):
Existence of an `l`-transverse `φ : H → ℤ` and reduction to `Π_H(X)` for a `2`-step `k`-tuple
when `H ≃* ℤ^d × F` and all directions have infinite order. -/
theorem cor_pinsker_a_caseII_of
    (h_halfspace_b_II : ThmHalfSpaceBCaseIIType.{u, v})
    (h_gowers_b : LemGowersBType)
    {G : Type u} {X : Type v} {F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
        H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    (∃ φ : IntHom H, IsTransverseCaseII T l H φ) ∧
    (∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
      (μ[f l | abelianPinsker S H e] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0))) := by
  classical
  have hTl_H : T l ∈ H := by
    rcases hH with rfl | ⟨_, rfl⟩
    · rw [Subgroup.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg; rfl
    · exact Subgroup.subset_closure (Or.inl rfl)
  have hZ_le_H : Subgroup.center G ≤ H := by
    intro z hz
    rcases hH with rfl | ⟨_, rfl⟩
    · rw [Subgroup.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
      exact Subgroup.mem_center_iff.mp hz (T l)
    · exact Subgroup.subset_closure (Or.inr hz)
  have hC_H : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → T l * (T m)⁻¹ ∈ H := by
    intro m hne hcomm
    rcases hH with rfl | ⟨hnoC, _⟩
    · rw [Subgroup.mem_centralizer_iff]
      intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
      exact ((Commute.refl (T l)).mul_right hcomm.inv_right).eq
    · exact False.elim (hnoC m hne hcomm)
  have hN_H : ∀ m : Fin k, ⁅T l, T m⁆ ∈ H :=
    fun m => hZ_le_H (center_commutator_step2 hG (T l) (T m))
  let dir : Fin k → H := fun m =>
    if hml : m = l then ⟨T l, hTl_H⟩
    else if hcomm : Commute (T l) (T m) then ⟨T l * (T m)⁻¹, hC_H m hml hcomm⟩
    else ⟨⁅T l, T m⁆, hN_H m⟩
  have hdir_inf : ∀ m : Fin k, ¬ IsOfFinOrder (dir m : G) := by
    intro m
    dsimp [dir]
    by_cases hml : m = l
    · simp only [hml, ↓reduceDIte]; exact hTlinf
    · by_cases hcomm : Commute (T l) (T m)
      · simp only [hml, hcomm, ↓reduceDIte]; exact hCinf m hml hcomm
      · simp only [hml, hcomm, ↓reduceDIte]; exact hNinf m hml hcomm
  rcases exists_intHom_avoiding_list e (by omega : 1 ≤ k) dir hdir_inf with
    ⟨hd, φ, hφ_avoid⟩
  have hφ_trans : IsTransverseCaseII T l H φ := by
    refine ⟨⟨hTl_H, ?_⟩, ?_, ?_⟩
    · have := hφ_avoid l; dsimp [dir] at this; simpa using this
    · intro m hne hcomm
      refine ⟨hC_H m hne hcomm, ?_⟩
      have := hφ_avoid m; dsimp [dir] at this; simpa [hne, hcomm] using this
    · intro m hne hnc
      refine ⟨hN_H m, ?_⟩
      have := hφ_avoid m; dsimp [dir] at this; simpa [hne, hnc] using this
  refine ⟨⟨φ, hφ_trans⟩, ?_⟩
  intro f hfm hfb hfl0
  rcases exists_partition_halfspace_L1_approx S H hd e φ
    ⟨dir l, hφ_avoid l⟩ (f l) (hfm l) (hfb l) hfl0 with
    ⟨f_seq, hf_seq_m, hf_seq_b, hL1, hfil_ex⟩
  have hseq_all : ∀ j : ℕ,
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l (f_seq j)) x))
          atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (orbitProd S T (Function.update f l (f_seq j)) x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (orbitProd S T (Function.update f l (f_seq j)) x)) atTop (𝓝 0)) := by
    intro j
    rcases hfil_ex j with ⟨fil_j, hfm_inf, hf0_neg⟩
    exact h_halfspace_b_II hG S hk T hT l hTl H hH φ hφ_trans fil_j
      (Function.update f l (f_seq j))
      (by simpa using hfm_inf)
      (fun m => by
        by_cases hml : m = l
        · subst hml; simpa using hf_seq_m j
        · rw [Function.update_of_ne hml]; exact hfm m)
      (fun m => by
        by_cases hml : m = l
        · subst hml; simpa using hf_seq_b j
        · rw [Function.update_of_ne hml]; exact hfb m)
      (by simpa using hf0_neg)
  exact L1_approx_transfer_orbitProd h_gowers_b S T l f hfm hfb
    f_seq hf_seq_m hf_seq_b hL1
    (fun j => (hseq_all j).1) (fun hHK j => (hseq_all j).2.1 hHK)
    (fun w hw j => (hseq_all j).2.2 w hw)

private lemma isNilpotentOfStep_two_of_le_two {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (hc2 : c ≤ 2) : IsNilpotentOfStep 2 G := by
  rcases hG with ⟨hc1, hbot⟩
  have hceq : c = 1 ∨ c = 2 := by omega
  rcases hceq with rfl | rfl
  · refine ⟨by omega, ?_⟩
    rw [Subgroup.lowerCentralSeries_succ, hbot]
    exact Subgroup.commutator_bot_left ⊤
  · exact ⟨by omega, hbot⟩

private lemma exists_terminalEngelShift_ne_one {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (U V : G) (hUV : U ≠ V) :
    ∃ h₀ : Fin (engelLength c U V) → ℤ, terminalEngelShift c U V h₀ ≠ 1 := by
  classical
  by_cases hcomm : Commute U V
  · have hr1 : engelLength c U V = 1 := by unfold engelLength; simp [hcomm]
    refine ⟨fun _ => 1, ?_⟩
    unfold terminalEngelShift
    simp only [hcomm, ↓reduceDIte, zpow_one]
    intro hmul
    exact hUV (eq_of_mul_inv_eq_one hmul)
  · have hc2 : 2 ≤ c := by
      by_contra hc_lt
      have hc1 : c = 1 := by have := hG.1; omega
      have hbot := hG.2
      rw [hc1, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at hbot
      have hc_mem : ⁅U, V⁆ ∈ (⊥ : Subgroup G) := by
        rw [← hbot]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top U) (Subgroup.mem_top V)
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hc_mem
      exact hcomm hc_mem
    have hP2 : ∃ hr : 2 ≤ 2, ∃ h : Fin 2 → ℤ,
        engelX U V (2 - 1) (h ∘ Fin.cast (by omega)) ≠ 1 := by
      refine ⟨le_refl 2, fun _ => 1, ?_⟩
      change ⁅U ^ (1 : ℤ), V ^ (-(1 : ℤ))⁆ ≠ 1
      simp only [zpow_one, zpow_neg]
      intro h1
      rw [commutatorElement_eq_one_iff_commute] at h1
      exact hcomm (Commute.inv_right_iff.mp h1)
    have hspec := Nat.findGreatest_spec
      (P := fun r => ∃ hr : 2 ≤ r, ∃ h : Fin r → ℤ,
        engelX U V (r - 1) (h ∘ Fin.cast (by omega)) ≠ 1) hc2 hP2
    have hr_eq : engelLength c U V =
        Nat.findGreatest
          (fun r => ∃ hr : 2 ≤ r, ∃ h : Fin r → ℤ,
            engelX U V (r - 1) (h ∘ Fin.cast (by omega)) ≠ 1) c := by
      unfold engelLength; simp [hcomm]
    rw [← hr_eq] at hspec
    rcases hspec with ⟨hr2, h₀, hh₀⟩
    refine ⟨h₀, ?_⟩
    unfold terminalEngelShift
    have hr1 : 1 ≤ engelLength c U V := by omega
    simp [hcomm, hr1, hh₀]

private lemma abelianPinsker_le_ambient {G X F : Type*} [Group G] [mX : MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X} (S : MPSystem G X μ)
    (H : Subgroup G) {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F) :
    abelianPinsker S H e ≤ mX := by
  unfold abelianPinsker
  refine sSup_le ?_
  rintro _ ⟨A, hAm, rfl, -⟩
  refine MeasurableSpace.generateFrom_le ?_
  rintro t rfl
  exact hAm

private lemma condExp_sub_mean_eq_zero_of_trivial_pinsker
    {G X F : Type*} [Group G] [mX : MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X} (S : MPSystem G X μ)
    (H : Subgroup G) {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (htriv : IsTrivialSigmaAlgebraAE μ (abelianPinsker S H e))
    {g : X → ℂ} (hg : Integrable g μ) :
    μ[fun x => g x - ∫ y, g y ∂μ | abelianPinsker S H e] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := S.isProb
  have hg1 : Integrable (fun x => g x - ∫ y, g y ∂μ) μ :=
    hg.sub (integrable_const (∫ y, g y ∂μ))
  have h0 : ∫ x, (g x - ∫ y, g y ∂μ) ∂μ = 0 := by
    rw [integral_sub hg (integrable_const (∫ y, g y ∂μ)), integral_const]
    simp [Measure.real]
  have h1 := condExp_of_isTrivialSigmaAlgebraAE (abelianPinsker_le_ambient S H e) htriv hg1
  rwa [h0] at h1

set_option maxHeartbeats 800000 in
/-- **Corollary 6(b)** (`cor_pinsker_b_of`):
Simultaneous-nilsequence convergence (eq. (14)) for torsion-free `c`-step nilpotent actions whose
relevant finitely generated abelian subgroups `H_l` have trivial Pinsker factor `Π_{H_l}(X) = {∅, X}`. -/
theorem cor_pinsker_b_of
    (h_halfspace_b_I : ThmHalfSpaceBCaseIType.{u, v})
    (h_halfspace_b_II : ThmHalfSpaceBCaseIIType.{u, v})
    (h_gowers_b : LemGowersBType)
    (hHK : HostKraNilsequenceCriterion)
    (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G : Type u} {X : Type v} [Group G] [mX : MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (S : MPSystem G X μ) {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∃ (d : ℕ) (e : subgroupH_UV c (T i) (T j) ≃* Multiplicative (Fin d → ℤ) × PUnit),
          IsTrivialSigmaAlgebraAE μ (abelianPinsker S (subgroupH_UV c (T i) (T j)) e)) ∨
      (c ≤ 2 ∧
        (∀ m : Fin k, T m ∉ Subgroup.center G →
          ∃ (H : Subgroup G) (d : ℕ) (e : H ≃* Multiplicative (Fin d → ℤ) × PUnit),
            (H = Subgroup.centralizer ({T m} : Set G) ∨
              ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                H = Subgroup.closure ({T m} ∪ (Subgroup.center G : Set G)))) ∧
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S H e)) ∧
        (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂) ∧
        (∀ m : Fin k, T m ∈ Subgroup.center G →
          ∃ (e : Subgroup.zpowers (T m) ≃* Multiplicative (Fin 1 → ℤ) × PUnit),
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S (Subgroup.zpowers (T m)) e))))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) := by
  have : IsProbabilityMeasure μ := S.isProb
  classical
  let f₀ : Fin k → X → ℂ := fun m _ => ∫ y, f m y ∂μ
  let f₁ : Fin k → X → ℂ := fun m x => f m x - ∫ y, f m y ∂μ
  choose C_f hC_f using hfb
  have hf_int : ∀ m : Fin k, Integrable (f m) μ := fun m =>
    Integrable.of_bound (hfm m).aestronglyMeasurable (C_f m) (Eventually.of_forall (hC_f m))
  have hf₀_m : ∀ m, Measurable (f₀ m) := fun _ => measurable_const
  have hf₁_m : ∀ m, Measurable (f₁ m) := fun m => (hfm m).sub measurable_const
  have hf₀_b : ∀ m, ∃ C : ℝ, ∀ x, ‖f₀ m x‖ ≤ C :=
    fun m => ⟨‖∫ y, f m y ∂μ‖, fun _ => le_rfl⟩
  have hf₁_b : ∀ m, ∃ C : ℝ, ∀ x, ‖f₁ m x‖ ≤ C :=
    fun m => ⟨C_f m + ‖∫ y, f m y ∂μ‖, fun x => (norm_sub_le _ _).trans (by linarith [hC_f m x])⟩
  let f_sub : Finset (Fin k) → Fin k → X → ℂ :=
    fun A m => if m ∈ A then f₁ m else f₀ m
  have hf_sub_m : ∀ (A : Finset (Fin k)) (m : Fin k), Measurable (f_sub A m) := by
    intro A m; dsimp [f_sub]; split_ifs
    · exact hf₁_m m
    · exact hf₀_m m
  have hf_sub_b : ∀ (A : Finset (Fin k)) (m : Fin k), ∃ C : ℝ, ∀ x, ‖f_sub A m x‖ ≤ C := by
    intro A m; dsimp [f_sub]; split_ifs
    · exact hf₁_b m
    · exact hf₀_b m
  have hnonempty_vanish : ∀ A : Finset (Fin k), A.Nonempty →
      ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T (f_sub A) x)) atTop (𝓝 0) := by
    intro A hAne
    rcases hcases with ⟨hk2, hpair_triv⟩ | ⟨hc2, hnc_triv, huniq_Z, hZ_triv⟩
    · subst hk2
      rcases hAne with ⟨l, hlA⟩
      let j : Fin 2 := if l = 0 then 1 else 0
      have hlj : l ≠ j := by
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> decide
      rcases hpair_triv l j hlj with ⟨d, e_lj, htriv_lj⟩
      have hUV : T l ≠ T j := fun h => hlj (hTinj h)
      rcases exists_terminalEngelShift_ne_one hG (T l) (T j) hUV with ⟨h₀, hh₀_ne⟩
      have hcor := (cor_pinsker_a_caseI_of h_halfspace_b_I h_gowers_b hG S (T l) (T j)
        (hTne l) hUV e_lj (htf (T l) (hTne l)) ⟨h₀, htf _ hh₀_ne⟩).2
        (f₁ l) (f_sub A j) (hf₁_m l) (hf_sub_m A j) (hf₁_b l) (hf_sub_b A j)
        (condExp_sub_mean_eq_zero_of_trivial_pinsker S _ e_lj htriv_lj (hf_int l))
      filter_upwards [hcor.2.1 hHK] with x hx d₀ ψ hψ
      have horb : orbitProd S T (f_sub A) x =
          fun n => f₁ l (S.act ((T l) ^ n) x) * f_sub A j (S.act ((T j) ^ n) x) := by
        ext n
        unfold orbitProd
        rw [Fin.prod_univ_two]
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · have hj1 : j = 1 := rfl
          rw [hj1]; dsimp [f_sub]; simp [hlA]
        · have hj0 : j = 0 := rfl
          rw [hj0]; dsimp [f_sub]; simp [hlA, mul_comm]
      rw [horb]
      exact hx d₀ ψ hψ
    · have hG2 : IsNilpotentOfStep 2 G := isNilpotentOfStep_two_of_le_two hG hc2
      by_cases hex_nc : ∃ l ∈ A, T l ∉ Subgroup.center G
      · rcases hex_nc with ⟨l, hlA, hTl_notZ⟩
        rcases hnc_triv l hTl_notZ with ⟨H, d, e_H, hH_shape, htriv_H⟩
        have hfl_A_eq : f_sub A l = f₁ l := by
          dsimp [f_sub]; simp [hlA]
        have hce_A : μ[f_sub A l | abelianPinsker S H e_H] =ᵐ[μ] 0 := by
          rw [hfl_A_eq]
          exact condExp_sub_mean_eq_zero_of_trivial_pinsker S H e_H htriv_H (hf_int l)
        by_cases hk_ge2 : 2 ≤ k
        · have hcor := (cor_pinsker_a_caseII_of h_halfspace_b_II h_gowers_b hG2 S hk_ge2
            T hTinj l (hTne l) H hH_shape e_H (htf (T l) (hTne l))
            (fun m hm _ => htf _ (fun hmul => hm (hTinj (eq_of_mul_inv_eq_one hmul)).symm))
            (fun m _ hnc => htf _ (fun h1 => hnc (commutatorElement_eq_one_iff_commute.mp h1)))).2
            (f_sub A) (hf_sub_m A) (hf_sub_b A) hce_A
          exact hcor.2.1 hHK
        · have hk1 : k = 1 := by omega
          have hex_g₀ : ∃ g₀ : G, ¬ Commute (T l) g₀ := by
            by_contra hall_c
            push Not at hall_c
            apply hTl_notZ
            rw [Subgroup.mem_center_iff]
            exact fun g => (hall_c g).eq.symm
          rcases hex_g₀ with ⟨g₀, hg₀_nc⟩
          let T' : Fin 2 → G := ![T l, g₀]
          have hT'_inj : Function.Injective T' := by
            intro i₁ i₂ heq
            have hne_g₀ : T l ≠ g₀ := fun h => hg₀_nc (h ▸ Commute.refl (T l))
            rcases Fin.exists_fin_two.mp ⟨i₁, rfl⟩ with rfl | rfl <;>
              rcases Fin.exists_fin_two.mp ⟨i₂, rfl⟩ with rfl | rfl
            · rfl
            · exact False.elim (hne_g₀ heq)
            · exact False.elim (hne_g₀ heq.symm)
            · rfl
          have hH'_shape : H = Subgroup.centralizer ({T' 0} : Set G) ∨
              ((∀ m : Fin 2, m ≠ 0 → ¬ Commute (T' 0) (T' m)) ∧
                H = Subgroup.closure ({T' 0} ∪ (Subgroup.center G : Set G))) := by
            rcases hH_shape with h1 | ⟨_, h2⟩
            · exact Or.inl h1
            · refine Or.inr ⟨?_, h2⟩
              intro m hm0
              rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
              · exact False.elim (hm0 rfl)
              · exact hg₀_nc
          let f' : Fin 2 → X → ℂ := ![f₁ l, fun _ => 1]
          have hcor := (cor_pinsker_a_caseII_of h_halfspace_b_II h_gowers_b hG2 S
            (by omega : 2 ≤ 2) T' hT'_inj 0 (hTne l) H hH'_shape e_H (htf (T l) (hTne l))
            (fun m hm0 hcomm => by
              rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
              · exact False.elim (hm0 rfl)
              · exact False.elim (hg₀_nc hcomm))
            (fun m _ hnc => htf _ (fun h1 => hnc (commutatorElement_eq_one_iff_commute.mp h1)))).2
            f'
            (fun m => by
              rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
              · exact hf₁_m l
              · exact measurable_const)
            (fun m => by
              rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
              · exact hf₁_b l
              · exact ⟨1, fun _ => by dsimp [f']; norm_num⟩)
            (condExp_sub_mean_eq_zero_of_trivial_pinsker S H e_H htriv_H (hf_int l))
          filter_upwards [hcor.2.1 hHK] with x hx d₀ ψ hψ
          have horb : orbitProd S T (f_sub A) x = orbitProd S T' f' x := by
            subst hk1
            ext n
            have hl0 : l = 0 := Subsingleton.elim l 0
            subst hl0
            unfold orbitProd
            rw [Fin.prod_univ_one, Fin.prod_univ_two]
            dsimp [f', T', f_sub]
            simp [hlA]
          rw [horb]
          exact hx d₀ ψ hψ
      · push Not at hex_nc
        rcases hAne with ⟨l, hlA⟩
        have hTl_Z : T l ∈ Subgroup.center G := hex_nc l hlA
        have hA_sing : ∀ m ∈ A, m = l :=
          fun m hm => huniq_Z m l (hex_nc m hm) hTl_Z
        rcases hZ_triv l hTl_Z with ⟨e_Z, htriv_Z⟩
        have hH_eq : subgroupH_UV 2 (T l) 1 = Subgroup.zpowers (T l) := by
          unfold subgroupH_UV
          apply le_antisymm
          · rw [Subgroup.closure_le]
            rintro g (rfl | ⟨h, rfl⟩)
            · exact Subgroup.mem_zpowers (T l)
            · unfold terminalEngelShift
              have hcomm1 : Commute (T l) 1 := Commute.one_right (T l)
              simp only [hcomm1, ↓reduceDIte, inv_one, mul_one]
              exact Subgroup.zpow_mem_zpowers (T l) _
          · rw [Subgroup.zpowers_le]
            exact Subgroup.subset_closure (Or.inl rfl)
        let e_UV := (MulEquiv.subgroupCongr hH_eq).trans e_Z
        have hbox_eq : ∀ N : ℕ,
            (fgAbelianBox e_UV N).map ⟨Subtype.val, Subtype.val_injective⟩ =
              (fgAbelianBox e_Z N).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro N
          unfold fgAbelianBox
          rw [Finset.map_map, Finset.map_map]
          rfl
        have hpinsker_eq : abelianPinsker S (subgroupH_UV 2 (T l) 1) e_UV =
            abelianPinsker S (Subgroup.zpowers (T l)) e_Z := by
          unfold abelianPinsker
          simp_rw [hbox_eq]
        have htriv_UV : IsTrivialSigmaAlgebraAE μ
            (abelianPinsker S (subgroupH_UV 2 (T l) 1) e_UV) := by
          rwa [hpinsker_eq]
        have hy1_inf : ∃ h₀ : Fin (engelLength 2 (T l) 1) → ℤ,
            ¬ IsOfFinOrder (terminalEngelShift 2 (T l) 1 h₀) := by
          refine ⟨fun _ => 1, ?_⟩
          have hcomm1 : Commute (T l) 1 := Commute.one_right (T l)
          unfold terminalEngelShift
          simp only [hcomm1, ↓reduceDIte, inv_one, mul_one, zpow_one]
          exact htf (T l) (hTne l)
        let K_rest : ℂ := ∏ m ∈ Finset.univ.erase l, ∫ y, f m y ∂μ
        have hcor := (cor_pinsker_a_caseI_of h_halfspace_b_I h_gowers_b hG2 S
          (T l) 1 (hTne l) (hTne l) e_UV (htf (T l) (hTne l)) hy1_inf).2
          (f₁ l) (fun _ => K_rest) (hf₁_m l) measurable_const (hf₁_b l)
          ⟨‖K_rest‖, fun _ => le_rfl⟩
          (condExp_sub_mean_eq_zero_of_trivial_pinsker S _ e_UV htriv_UV (hf_int l))
        filter_upwards [hcor.2.1 hHK] with x hx d₀ ψ hψ
        have horb : orbitProd S T (f_sub A) x =
            fun n => f₁ l (S.act ((T l) ^ n) x) *
              (fun _ => K_rest) (S.act ((1 : G) ^ n) x) := by
          ext n
          unfold orbitProd
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_comm]
          congr 1
          · dsimp [f_sub]; simp [hlA]
          · dsimp [K_rest]
            refine Finset.prod_congr rfl fun m hm => ?_
            have hne : m ≠ l := Finset.ne_of_mem_erase hm
            have hnotA : m ∉ A := fun hmA => hne (hA_sing m hmA)
            dsimp [f_sub, f₀]; simp [hnotA]
        rw [horb]
        exact hx d₀ ψ hψ
  have hall_nonempty : ∀ᵐ x ∂μ, ∀ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
      ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T (f_sub A) x)) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro A
    by_cases hA : A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅
    · have hne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hA)
      filter_upwards [hnonempty_vanish A hne] with x hx _; exact hx
    · exact Eventually.of_forall fun _ h => False.elim (hA h)
  filter_upwards [hall_nonempty] with x hx d₀ ψ hψ
  rcases hLeib d₀ ψ hψ with ⟨L, hL⟩
  refine ⟨L, hL, ?_⟩
  have horbit_decomp : ∀ n : ℤ,
      orbitProd S T f x n =
        (∏ m : Fin k, ∫ y, f m y ∂μ) +
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
            orbitProd S T (f_sub A) x n := by
    intro n
    have hf_add : ∀ m : Fin k,
        f m (S.act ((T m) ^ n) x) = f₁ m (S.act ((T m) ^ n) x) + f₀ m (S.act ((T m) ^ n) x) := by
      intro m; dsimp [f₀, f₁]; ring
    unfold orbitProd
    simp_rw [hf_add]
    rw [Finset.prod_add]
    have hterm_eq : ∀ A ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ m ∈ A, f₁ m (S.act ((T m) ^ n) x)) *
          (∏ m ∈ (Finset.univ : Finset (Fin k)) \ A, f₀ m (S.act ((T m) ^ n) x)) =
        ∏ m : Fin k, f_sub A m (S.act ((T m) ^ n) x) := by
      intro A _
      have hunion : (Finset.univ : Finset (Fin k)) = A ∪ ((Finset.univ : Finset (Fin k)) \ A) := by
        rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.subset_univ A)]
      have hdisj : Disjoint A ((Finset.univ : Finset (Fin k)) \ A) :=
        Finset.disjoint_sdiff
      conv_rhs => rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun m hm => by dsimp [f_sub]; simp [hm]
      · refine Finset.prod_congr rfl fun m hm => by
          have hnot : m ∉ A := (Finset.mem_sdiff.mp hm).2
          dsimp [f_sub]; simp [hnot]
    rw [Finset.sum_congr rfl hterm_eq,
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin k)).powerset _
        (Finset.empty_mem_powerset _), add_comm]
    congr 1
  have hw_decomp : ∀ N : ℕ,
      weightedErgAvg N ψ (orbitProd S T f x) =
        (∏ m : Fin k, ∫ y, f m y ∂μ) * ergAvg N ψ +
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
            weightedErgAvg N ψ (orbitProd S T (f_sub A) x) := by
    intro N
    unfold weightedErgAvg ergAvg
    simp_rw [horbit_decomp, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [← Finset.sum_mul]; ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
  simp_rw [hw_decomp]
  have hrest_zero : Tendsto
      (fun N : ℕ => ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        weightedErgAvg N ψ (orbitProd S T (f_sub A) x))
      atTop (𝓝 0) := by
    let S_er := (Finset.univ : Finset (Fin k)).powerset.erase ∅
    have : ∀ E : Finset (Finset (Fin k)),
        (∀ A ∈ E, A ∈ S_er) →
        Tendsto (fun N : ℕ => ∑ A ∈ E, weightedErgAvg N ψ (orbitProd S T (f_sub A) x))
          atTop (𝓝 0) := by
      intro E
      induction E using Finset.induction_on with
      | empty => intro _; simp
      | @insert A E hAE ih =>
        intro hsub
        simp_rw [Finset.sum_insert hAE]
        have hA0 := hx A (hsub A (Finset.mem_insert_self A E)) d₀ ψ hψ
        have hE0 := ih (fun B hB => hsub B (Finset.mem_insert_of_mem hB))
        simpa using hA0.add hE0
    exact this S_er (fun _ h => h)
  simpa using (hL.const_mul (∏ m : Fin k, ∫ y, f m y ∂μ)).add hrest_zero

end Corollary6

end NilpotentGowers.Proofs.Pinsker
