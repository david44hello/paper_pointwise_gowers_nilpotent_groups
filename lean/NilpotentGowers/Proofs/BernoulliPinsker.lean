-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
import NilpotentGowers.Proofs.Gowers
import NilpotentGowers.Proofs.SmallVal
import NilpotentGowers.Proofs.EngelBox
import NilpotentGowers.Proofs.Malcev
import NilpotentGowers.Proofs.TwoStepPET
import NilpotentGowers.Proofs.BirkhoffMartingale
import NilpotentGowers.Proofs.HalfSpace
import NilpotentGowers.Proofs.Pinsker

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open NilpotentGowers.Proofs.BirkhoffMartingale
open NilpotentGowers.Proofs.HalfSpace
open NilpotentGowers.Proofs.Pinsker
open scoped BigOperators ENNReal NNReal commutatorElement Classical

namespace NilpotentGowers.Proofs.BernoulliPinsker

/-! ## Section 1: Restricted Bernoulli action and Shannon entropy inequalities -/

/-- Restriction of the Bernoulli shift `bernoulliMPSystem G Ω ν₀` to a subgroup `G₀ ≤ G`. -/
def restrictedBernoulliMPSystem (G Ω : Type*) [Group G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (G₀ : Subgroup G) :
    MPSystem G₀ (G → Ω) (Measure.infinitePi (fun _ : G => ν₀)) where
  isProb := inferInstance
  act g x := (bernoulliMPSystem G Ω ν₀).act g.1 x
  act_one x := (bernoulliMPSystem G Ω ν₀).act_one x
  act_mul g h x := (bernoulliMPSystem G Ω ν₀).act_mul g.1 h.1 x
  mp g := (bernoulliMPSystem G Ω ν₀).mp g.1

private lemma shannonEntropy_nonneg {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Y → ι) :
    0 ≤ shannonEntropy ν p := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma shannonEntropy_fintype_irrel {Y ι : Type*} [MeasurableSpace Y]
    (inst₁ inst₂ : Fintype ι) (ν : Measure Y) (p : Y → ι) :
    @shannonEntropy Y ι _ inst₁ ν p = @shannonEntropy Y ι _ inst₂ ν p := by
  unfold shannonEntropy
  have huniv : @Finset.univ ι inst₁ = @Finset.univ ι inst₂ := by
    ext a
    exact ⟨fun _ => @Fintype.complete ι inst₂ a, fun _ => @Fintype.complete ι inst₁ a⟩
  rw [huniv]

private lemma shannonEntropy_equiv_comp {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] (ν : Measure Y) (f : Y → α) (e : α ≃ β) :
    shannonEntropy ν (e ∘ f) = shannonEntropy ν f := by
  unfold shannonEntropy
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpre : (e ∘ f) ⁻¹' {e a} = f ⁻¹' {a} := by
    ext y; simp [Function.comp_apply, e.injective.eq_iff]
  rw [hpre]

private lemma shannonEntropy_comp_le {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : Y → α} (hf : Measurable f) (g : α → β) :
    shannonEntropy ν (g ∘ f) ≤ shannonEntropy ν f := by
  classical
  unfold shannonEntropy
  have hfiber : ∀ b : β,
      (ν ((g ∘ f) ⁻¹' {b})).toReal =
        ∑ a ∈ Finset.univ.filter (fun a => g a = b), (ν (f ⁻¹' {a})).toReal := by
    intro b
    have hset : (g ∘ f) ⁻¹' {b} =
        ⋃ a ∈ Finset.univ.filter (fun a => g a = b), f ⁻¹' {a} := by
      ext y; simp [Function.comp_apply]
    rw [hset, measure_biUnion_finset]
    · exact ENNReal.toReal_sum fun a _ => (measure_lt_top ν _).ne
    · intro a₁ _ a₂ _ hne; exact Disjoint.preimage f (Set.disjoint_singleton.mpr hne)
    · intro a _; exact hf MeasurableSet.of_discrete
  have hstep : ∀ b : β,
      Real.negMulLog (ν ((g ∘ f) ⁻¹' {b})).toReal ≤
        ∑ a ∈ Finset.univ.filter (fun a => g a = b), Real.negMulLog (ν (f ⁻¹' {a})).toReal := by
    intro b
    rw [hfiber b]
    have hnonneg : ∀ a ∈ Finset.univ.filter (fun a => g a = b), 0 ≤ (ν (f ⁻¹' {a})).toReal :=
      fun _ _ => ENNReal.toReal_nonneg
    have hle_sum : ∀ a ∈ Finset.univ.filter (fun a => g a = b),
        (ν (f ⁻¹' {a})).toReal ≤
          ∑ a' ∈ Finset.univ.filter (fun a' => g a' = b), (ν (f ⁻¹' {a'})).toReal :=
      fun a ha => Finset.single_le_sum hnonneg ha
    let S := ∑ a' ∈ Finset.univ.filter (fun a' => g a' = b), (ν (f ⁻¹' {a'})).toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg hnonneg
    by_cases hS0 : S = 0
    · change Real.negMulLog S ≤ _
      rw [hS0, Real.negMulLog_zero]
      exact Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      change -S * Real.log S ≤ _
      rw [show -S * Real.log S = ∑ a ∈ Finset.univ.filter (fun a => g a = b),
          -((ν (f ⁻¹' {a})).toReal) * Real.log S by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]]
      refine Finset.sum_le_sum fun a ha => ?_
      unfold Real.negMulLog
      by_cases ha0 : (ν (f ⁻¹' {a})).toReal = 0
      · simp [ha0]
      · have hapos : 0 < (ν (f ⁻¹' {a})).toReal := lt_of_le_of_ne (hnonneg a ha) (Ne.symm ha0)
        have hlog : Real.log (ν (f ⁻¹' {a})).toReal ≤ Real.log S :=
          Real.log_le_log hapos (hle_sum a ha)
        nlinarith
  calc ∑ b : β, Real.negMulLog (ν ((g ∘ f) ⁻¹' {b})).toReal
      ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => g a = b),
          Real.negMulLog (ν (f ⁻¹' {a})).toReal := Finset.sum_le_sum fun b _ => hstep b
    _ = ∑ a : α, Real.negMulLog (ν (f ⁻¹' {a})).toReal := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]

private lemma shannonEntropy_prod_le {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Y → α} {g : Y → β} (hf : Measurable f) (hg : Measurable g) :
    shannonEntropy ν (fun y => (f y, g y)) ≤ shannonEntropy ν f + shannonEntropy ν g := by
  classical
  let w : α → β → ℝ := fun a b => (ν ((fun y => (f y, g y)) ⁻¹' {(a, b)})).toReal
  have hw_nn : ∀ a b, 0 ≤ w a b := fun _ _ => ENNReal.toReal_nonneg
  have hmarg_a : ∀ a : α, (ν (f ⁻¹' {a})).toReal = ∑ b : β, w a b := by
    intro a
    have hset : f ⁻¹' {a} = ⋃ b ∈ (Finset.univ : Finset β), (fun y => (f y, g y)) ⁻¹' {(a, b)} := by
      ext y; simp
    rw [hset, measure_biUnion_finset]
    · exact ENNReal.toReal_sum fun b _ => (measure_lt_top ν _).ne
    · intro b₁ _ b₂ _ hne
      exact Disjoint.preimage (fun y => (f y, g y))
        (Set.disjoint_singleton.mpr (by intro h; exact hne (Prod.mk.inj h).2))
    · intro b _; exact (hf.prodMk hg) MeasurableSet.of_discrete
  have hmarg_b : ∀ b : β, (ν (g ⁻¹' {b})).toReal = ∑ a : α, w a b := by
    intro b
    have hset : g ⁻¹' {b} = ⋃ a ∈ (Finset.univ : Finset α), (fun y => (f y, g y)) ⁻¹' {(a, b)} := by
      ext y; simp
    rw [hset, measure_biUnion_finset]
    · exact ENNReal.toReal_sum fun a _ => (measure_lt_top ν _).ne
    · intro a₁ _ a₂ _ hne
      exact Disjoint.preimage (fun y => (f y, g y))
        (Set.disjoint_singleton.mpr (by intro h; exact hne (Prod.mk.inj h).1))
    · intro a _; exact (hf.prodMk hg) MeasurableSet.of_discrete
  have hsum_a : (∑ a : α, (ν (f ⁻¹' {a})).toReal) = 1 := by
    have hset : (Set.univ : Set Y) = ⋃ a ∈ (Finset.univ : Finset α), f ⁻¹' {a} := by ext y; simp
    have hm : (ν Set.univ).toReal = ∑ a : α, (ν (f ⁻¹' {a})).toReal := by
      rw [hset, measure_biUnion_finset]
      · exact ENNReal.toReal_sum fun a _ => (measure_lt_top ν _).ne
      · intro a₁ _ a₂ _ hne; exact Disjoint.preimage f (Set.disjoint_singleton.mpr hne)
      · intro a _; exact hf MeasurableSet.of_discrete
    simpa using hm.symm
  have hsum_b : (∑ b : β, (ν (g ⁻¹' {b})).toReal) = 1 := by
    have hset : (Set.univ : Set Y) = ⋃ b ∈ (Finset.univ : Finset β), g ⁻¹' {b} := by ext y; simp
    have hm : (ν Set.univ).toReal = ∑ b : β, (ν (g ⁻¹' {b})).toReal := by
      rw [hset, measure_biUnion_finset]
      · exact ENNReal.toReal_sum fun b _ => (measure_lt_top ν _).ne
      · intro b₁ _ b₂ _ hne; exact Disjoint.preimage g (Set.disjoint_singleton.mpr hne)
      · intro b _; exact hg MeasurableSet.of_discrete
    simpa using hm.symm
  have hsum_ab : (∑ a : α, ∑ b : β, w a b) = 1 := by simp_rw [← hmarg_a]; exact hsum_a
  let pa : α → ℝ := fun a => (ν (f ⁻¹' {a})).toReal
  let qb : β → ℝ := fun b => (ν (g ⁻¹' {b})).toReal
  have hpt : ∀ (a : α) (b : β),
      Real.negMulLog (w a b) ≤
        -w a b * Real.log (pa a) - w a b * Real.log (qb b) + (pa a * qb b - w a b) := by
    intro a b
    by_cases hw0 : w a b = 0
    · rw [hw0]; simp only [Real.negMulLog_zero, neg_zero, zero_mul, sub_zero, zero_add]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · have hwp : 0 < w a b := lt_of_le_of_ne (hw_nn a b) (Ne.symm hw0)
      have hpa_ge : w a b ≤ pa a := by
        dsimp [pa]; rw [hmarg_a a]
        exact Finset.single_le_sum (fun b' _ => hw_nn a b') (Finset.mem_univ b)
      have hqb_ge : w a b ≤ qb b := by
        dsimp [qb]; rw [hmarg_b b]
        exact Finset.single_le_sum (fun a' _ => hw_nn a' b) (Finset.mem_univ a)
      have hpap : 0 < pa a := lt_of_lt_of_le hwp hpa_ge
      have hqbp : 0 < qb b := lt_of_lt_of_le hwp hqb_ge
      have hlog := Real.log_le_sub_one_of_pos (show 0 < pa a * qb b / w a b by positivity)
      rw [Real.log_div (mul_pos hpap hqbp).ne' hwp.ne', Real.log_mul hpap.ne' hqbp.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hwp.le
      have hrhs : w a b * (pa a * qb b / w a b - 1) = pa a * qb b - w a b := by
        rw [mul_sub, mul_div_cancel₀ _ hwp.ne', mul_one]
      rw [hrhs] at hmul
      unfold Real.negMulLog
      nlinarith
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  calc (∑ a : α, ∑ b : β, Real.negMulLog (w a b))
      ≤ ∑ a : α, ∑ b : β,
          (-w a b * Real.log (pa a) - w a b * Real.log (qb b) + (pa a * qb b - w a b)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = (∑ a : α, Real.negMulLog (pa a)) + (∑ b : β, Real.negMulLog (qb b)) := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
        have hs1 : (∑ a : α, ∑ b : β, -(w a b) * Real.log (pa a)) =
            ∑ a : α, Real.negMulLog (pa a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, ← hmarg_a a]
          unfold Real.negMulLog; ring
        have hs2 : (∑ a : α, ∑ b : β, -(w a b * Real.log (qb b))) =
            ∑ b : β, Real.negMulLog (qb b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hmarg_b b]
          unfold Real.negMulLog; ring
        have hs3 : (∑ a : α, ∑ b : β, pa a * qb b) = 1 := by
          dsimp only [pa, qb]; simp_rw [← Finset.mul_sum, hsum_b, mul_one]; exact hsum_a
        have hs4 : (∑ a : α, ∑ b : β, -w a b) = -1 := by
          simp_rw [Finset.sum_neg_distrib]; rw [hsum_ab]
        rw [hs1, hs2, hs3, hs4]; ring

private lemma shannonEntropy_pi_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∀ (K : ℕ) (D : Y → Fin K → Bool), Measurable D →
      shannonEntropy ν D ≤ ∑ m : Fin K, shannonEntropy ν (fun y => D y m)
  | 0, D, _ => by
    unfold shannonEntropy
    have h1 : ∀ w : Fin 0 → Bool, (ν (D ⁻¹' {w})).toReal = 1 := by
      intro w
      have hpre : D ⁻¹' {w} = Set.univ := by ext y; simp [Subsingleton.elim (D y) w]
      rw [hpre]; simp
    rw [Finset.univ_unique, Finset.sum_singleton, h1, Real.negMulLog_one]; simp
  | K + 1, D, hD => by
    let e : Bool × (Fin K → Bool) ≃ (Fin (K + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => Bool)
    have hDeq : D = e ∘ (fun y => (D y 0, fun i : Fin K => D y i.succ)) := by
      funext y
      change D y = Fin.cons (α := fun _ => Bool) (D y 0) (fun i => D y i.succ)
      exact (Fin.cons_self_tail (D y)).symm
    have hm0 : Measurable (fun y => D y 0) := (measurable_pi_apply 0).comp hD
    have hmt : Measurable (fun y => fun i : Fin K => D y i.succ) :=
      Measurable.of_eval fun i : Fin K => (measurable_pi_apply i.succ).comp hD
    calc shannonEntropy ν D
        = shannonEntropy ν (fun y => (D y 0, fun i : Fin K => D y i.succ)) := by
          conv_lhs => rw [hDeq]
          exact shannonEntropy_equiv_comp ν _ e
      _ ≤ shannonEntropy ν (fun y => D y 0) +
            shannonEntropy ν (fun y => fun i : Fin K => D y i.succ) :=
          shannonEntropy_prod_le ν hm0 hmt
      _ ≤ shannonEntropy ν (fun y => D y 0) +
            ∑ m : Fin K, shannonEntropy ν (fun y => D y m.succ) :=
          add_le_add le_rfl (shannonEntropy_pi_le ν K _ hmt)
      _ = ∑ m : Fin (K + 1), shannonEntropy ν (fun y => D y m) := by
          rw [Fin.sum_univ_succ]

private lemma shannonEntropy_bool_le_two {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Y → Bool) :
    shannonEntropy ν p ≤ 2 := by
  unfold shannonEntropy
  have hterm : ∀ b : Bool, Real.negMulLog (ν (p ⁻¹' {b})).toReal ≤ 1 := by
    intro b
    have hnn : 0 ≤ (ν (p ⁻¹' {b})).toReal := ENNReal.toReal_nonneg
    have hle1 : (ν (p ⁻¹' {b})).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    by_cases h0 : (ν (p ⁻¹' {b})).toReal = 0
    · rw [h0, Real.negMulLog_zero]; norm_num
    · have hp : 0 < (ν (p ⁻¹' {b})).toReal := lt_of_le_of_ne hnn (Ne.symm h0)
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hp.le
      rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at hmul
      unfold Real.negMulLog; linarith
  calc ∑ b : Bool, Real.negMulLog (ν (p ⁻¹' {b})).toReal
      ≤ ∑ _b : Bool, (1 : ℝ) := Finset.sum_le_sum fun b _ => hterm b
    _ = 2 := by norm_num

private lemma ennreal_toReal_prod {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∏ a ∈ s, f a).toReal = ∏ a ∈ s, (f a).toReal := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.toReal_mul, ih]

private lemma shannonEntropy_iid_bool {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {q : Y → Bool} (hq : Measurable q) :
    ∀ (K : ℕ) (Q : Y → Fin K → Bool),
      (∀ w : Fin K → Bool, ν (Q ⁻¹' {w}) = ∏ m : Fin K, ν (q ⁻¹' {w m})) →
      shannonEntropy ν Q = (K : ℝ) * shannonEntropy ν q
  | 0, Q, hprod => by
    unfold shannonEntropy
    rw [Finset.univ_unique, Finset.sum_singleton, hprod _]; simp
  | K + 1, Q, hprod => by
    have hsum_q : (∑ b : Bool, (ν (q ⁻¹' {b})).toReal) = 1 := by
      have hset : (Set.univ : Set Y) = ⋃ b ∈ (Finset.univ : Finset Bool), q ⁻¹' {b} := by
        ext y; simp
      have hm : (ν Set.univ).toReal = ∑ b : Bool, (ν (q ⁻¹' {b})).toReal := by
        rw [hset, measure_biUnion_finset]
        · exact ENNReal.toReal_sum fun b _ => (measure_lt_top ν _).ne
        · intro b₁ _ b₂ _ hne; exact Disjoint.preimage q (Set.disjoint_singleton.mpr hne)
        · intro b _; exact hq MeasurableSet.of_discrete
      simpa using hm.symm
    have hsum_pi : ∀ (M : ℕ),
        (∑ w : Fin M → Bool, ∏ m : Fin M, (ν (q ⁻¹' {w m})).toReal) = 1 := by
      intro M
      rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => (ν (q ⁻¹' {b})).toReal)]
      simp_rw [hsum_q]; simp
    unfold shannonEntropy
    let e : Bool × (Fin K → Bool) ≃ (Fin (K + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (b : Bool) (w₀ : Fin K → Bool),
        Real.negMulLog (ν (Q ⁻¹' {e (b, w₀)})).toReal =
          (∏ m : Fin K, (ν (q ⁻¹' {w₀ m})).toReal) * Real.negMulLog (ν (q ⁻¹' {b})).toReal +
            (ν (q ⁻¹' {b})).toReal *
              Real.negMulLog (∏ m : Fin K, (ν (q ⁻¹' {w₀ m})).toReal) := by
      intro b w₀
      rw [hprod (e (b, w₀))]
      have he : e (b, w₀) = Fin.cons (α := fun _ => Bool) b w₀ := rfl
      rw [he, Fin.prod_univ_succ, ENNReal.toReal_mul, ennreal_toReal_prod]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact Real.negMulLog_mul _ _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsum_pi K, one_mul]
    rw [← Finset.sum_mul, hsum_q, one_mul]
    have hrec : ∀ (M : ℕ),
        (∑ w₀ : Fin M → Bool, Real.negMulLog (∏ m : Fin M, (ν (q ⁻¹' {w₀ m})).toReal)) =
          (M : ℝ) * ∑ b : Bool, Real.negMulLog (ν (q ⁻¹' {b})).toReal := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        let eM : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
          Fin.consEquiv (fun _ : Fin (M + 1) => Bool)
        rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
        have htM : ∀ (b : Bool) (u : Fin M → Bool),
            Real.negMulLog (∏ m : Fin (M + 1), (ν (q ⁻¹' {eM (b, u) m})).toReal) =
              (∏ m : Fin M, (ν (q ⁻¹' {u m})).toReal) * Real.negMulLog (ν (q ⁻¹' {b})).toReal +
                (ν (q ⁻¹' {b})).toReal *
                  Real.negMulLog (∏ m : Fin M, (ν (q ⁻¹' {u m})).toReal) := by
          intro b u
          have he : eM (b, u) = Fin.cons (α := fun _ => Bool) b u := rfl
          rw [he, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Real.negMulLog_mul _ _
        simp_rw [htM, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hsum_pi M, one_mul, ← Finset.sum_mul, hsum_q, one_mul, ih]
        push_cast; ring
    rw [hrec K]; push_cast; ring

private def binEnt (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

private lemma continuous_binEnt : Continuous binEnt :=
  Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

private lemma shannonEntropy_decide_eq_binEnt {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {A : Set Y} (hA : MeasurableSet A) :
    shannonEntropy ν (fun y => decide (y ∈ A)) = binEnt (ν A).toReal := by
  unfold shannonEntropy binEnt
  simp only [Fintype.sum_bool]
  have ht : (fun y : Y => decide (y ∈ A)) ⁻¹' {true} = A := by ext y; simp
  have hf : (fun y : Y => decide (y ∈ A)) ⁻¹' {false} = Aᶜ := by ext y; simp
  rw [ht, hf, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma binEnt_le_zero_to_zero_or_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hle : binEnt t ≤ 0) : t = 0 ∨ t = 1 := by
  have h1 : 0 ≤ Real.negMulLog t := Real.negMulLog_nonneg ht0 ht1
  have h2 : 0 ≤ Real.negMulLog (1 - t) := Real.negMulLog_nonneg (by linarith) (by linarith)
  have heq0 : Real.negMulLog t = 0 := by unfold binEnt at hle; linarith
  unfold Real.negMulLog at heq0
  have hmul : t * Real.log t = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | hlog0
  · exact Or.inl h0
  · by_cases ht0' : t = 0
    · exact Or.inl ht0'
    · right
      have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      rw [← Real.exp_log htp, hlog0, Real.exp_zero]

private lemma measurable_decide_mem {Y : Type*} [MeasurableSpace Y]
    {E : Set Y} (hE : MeasurableSet E) :
    Measurable (fun y : Y => decide (y ∈ E)) := by
  intro t _
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · have : (fun y : Y => decide (y ∈ E)) ⁻¹' t = Set.univ := by
      ext y; cases h : decide (y ∈ E) <;> simp_all
    rw [this]; exact MeasurableSet.univ
  · have : (fun y : Y => decide (y ∈ E)) ⁻¹' t = E := by
      ext y
      simp only [Set.mem_preimage]
      by_cases hy : y ∈ E
      · simp [hy, ht]
      · simp [hy, hf]
    rw [this]; exact hE
  · have : (fun y : Y => decide (y ∈ E)) ⁻¹' t = Eᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      by_cases hy : y ∈ E
      · simp [hy, ht]
      · simp [hy, hf]
    rw [this]; exact hE.compl
  · have : (fun y : Y => decide (y ∈ E)) ⁻¹' t = ∅ := by
      ext y; cases h : decide (y ∈ E) <;> simp_all
    rw [this]; exact MeasurableSet.empty

/-! ## Section 2: General Bernoulli cylinder approximation and trivial Pinsker factor -/

private def IsFinCylPi {G Ω : Type*} [MeasurableSpace Ω] (C : Set (G → Ω)) : Prop :=
  ∃ (J : Finset G) (S : Set (J → Ω)), MeasurableSet S ∧ C = J.restrict ⁻¹' S

private lemma isFinCylPi_measurableSet {G Ω : Type*} [MeasurableSpace Ω]
    {C : Set (G → Ω)} (hC : IsFinCylPi C) : MeasurableSet C := by
  rcases hC with ⟨J, S, hSm, rfl⟩
  exact (Measurable.of_eval fun u : J => measurable_pi_apply u.1) hSm

private lemma isFinCylPi_empty {G Ω : Type*} [MeasurableSpace Ω] :
    IsFinCylPi (∅ : Set (G → Ω)) :=
  ⟨∅, ∅, MeasurableSet.empty, rfl⟩

private lemma isFinCylPi_compl {G Ω : Type*} [MeasurableSpace Ω]
    {C : Set (G → Ω)} (hC : IsFinCylPi C) : IsFinCylPi Cᶜ := by
  rcases hC with ⟨J, S, hSm, rfl⟩
  exact ⟨J, Sᶜ, hSm.compl, rfl⟩

private lemma isFinCylPi_union {G Ω : Type*} [MeasurableSpace Ω] [DecidableEq G]
    {C₁ C₂ : Set (G → Ω)} (h₁ : IsFinCylPi C₁) (h₂ : IsFinCylPi C₂) :
    IsFinCylPi (C₁ ∪ C₂) := by
  rcases h₁ with ⟨J₁, S₁, hS₁, rfl⟩
  rcases h₂ with ⟨J₂, S₂, hS₂, rfl⟩
  let U := J₁ ∪ J₂
  let π₁ : (U → Ω) → (J₁ → Ω) := fun q u => q ⟨u.1, Finset.subset_union_left u.2⟩
  let π₂ : (U → Ω) → (J₂ → Ω) := fun q u => q ⟨u.1, Finset.subset_union_right u.2⟩
  have hπ₁ : Measurable π₁ := Measurable.of_eval fun u : J₁ => measurable_pi_apply _
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun u : J₂ => measurable_pi_apply _
  refine ⟨U, π₁ ⁻¹' S₁ ∪ π₂ ⁻¹' S₂, (hπ₁ hS₁).union (hπ₂ hS₂), ?_⟩
  ext x; rfl

private lemma approx_finCylPi_of_measurableSet {G Ω : Type*} [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    {A : Set (G → Ω)} (hA : MeasurableSet A) :
    ∀ ε : ℝ, 0 < ε → ∃ C : Set (G → Ω), IsFinCylPi C ∧
      (Measure.infinitePi (fun _ : G => ν₀) (symmDiff A C)).toReal < ε := by
  classical
  let μ := Measure.infinitePi (fun _ : G => ν₀)
  let P : Set (G → Ω) → Prop := fun E =>
    MeasurableSet E ∧ ∀ ε : ℝ, 0 < ε → ∃ C : Set (G → Ω), IsFinCylPi C ∧
      (μ (symmDiff E C)).toReal < ε
  have hP_empty : P ∅ := ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isFinCylPi_empty, by simpa using hε⟩⟩
  have hP_compl : ∀ E, P E → P Eᶜ := by
    rintro E ⟨hEm, hEa⟩
    refine ⟨hEm.compl, fun ε hε => ?_⟩
    obtain ⟨C, hC, hlt⟩ := hEa ε hε
    refine ⟨Cᶜ, isFinCylPi_compl hC, ?_⟩
    have hsd : symmDiff Eᶜ Cᶜ = symmDiff E C := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
    rwa [hsd]
  have hP_union : ∀ E₁ E₂, P E₁ → P E₂ → P (E₁ ∪ E₂) := by
    rintro E₁ E₂ ⟨h₁m, h₁a⟩ ⟨h₂m, h₂a⟩
    refine ⟨h₁m.union h₂m, fun ε hε => ?_⟩
    obtain ⟨C₁, hC₁, hlt₁⟩ := h₁a (ε / 2) (by linarith)
    obtain ⟨C₂, hC₂, hlt₂⟩ := h₂a (ε / 2) (by linarith)
    refine ⟨C₁ ∪ C₂, isFinCylPi_union hC₁ hC₂, ?_⟩
    have hsub : symmDiff (E₁ ∪ E₂) (C₁ ∪ C₂) ⊆ symmDiff E₁ C₁ ∪ symmDiff E₂ C₂ := by
      intro x hx; simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢; tauto
    have hle : μ (symmDiff (E₁ ∪ E₂) (C₁ ∪ C₂)) ≤ μ (symmDiff E₁ C₁) + μ (symmDiff E₂ C₂) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin : μ (symmDiff E₁ C₁) + μ (symmDiff E₂ C₂) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ _).ne, (measure_lt_top μ _).ne⟩
    have htr := (ENNReal.toReal_mono hfin hle).trans
      (ENNReal.toReal_add (measure_lt_top μ _).ne (measure_lt_top μ _).ne).le
    linarith
  let ms : MeasurableSpace (G → Ω) :=
    { MeasurableSet' := P
      measurableSet_empty := hP_empty
      measurableSet_compl := fun E hE => hP_compl E hE
      measurableSet_iUnion := fun f hf => by
        refine ⟨MeasurableSet.iUnion fun n => (hf n).1, fun ε hε => ?_⟩
        let B : ℕ → Set (G → Ω) := fun N => ⋃ n ∈ Finset.range N, f n
        have hB_P : ∀ N : ℕ, P (B N) := by
          intro N
          induction N with
          | zero => simpa [B] using hP_empty
          | succ N ih =>
            have hBeq : B (N + 1) = B N ∪ f N := by
              ext x
              simp only [B, Set.mem_iUnion, Set.mem_union, Finset.mem_range,
                Nat.lt_succ_iff_lt_or_eq]
              constructor
              · rintro ⟨n, hn | rfl, hx⟩
                · exact Or.inl ⟨n, hn, hx⟩
                · exact Or.inr hx
              · rintro (⟨n, hn, hx⟩ | hx)
                · exact ⟨n, Or.inl hn, hx⟩
                · exact ⟨N, Or.inr rfl, hx⟩
            rw [hBeq]; exact hP_union _ _ ih (hf N)
        have hB_mono : Monotone B := fun N₁ N₂ hle x hx => by
          simp only [B, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          obtain ⟨n, hn, hfx⟩ := hx
          exact ⟨n, lt_of_lt_of_le hn hle, hfx⟩
        have hB_iUnion : (⋃ N : ℕ, B N) = ⋃ n : ℕ, f n := by
          ext x
          simp only [B, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
        have htend : Tendsto (fun N => μ (B N)) atTop (𝓝 (μ (⋃ n, f n))) := by
          rw [← hB_iUnion]; exact tendsto_measure_iUnion_atTop hB_mono
        have htend_real : Tendsto (fun N => (μ (B N)).toReal) atTop (𝓝 ((μ (⋃ n, f n)).toReal)) :=
          (ENNReal.continuousAt_toReal (measure_lt_top μ _).ne).tendsto.comp htend
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_real (ε / 2) (by linarith)
        have hd0 := hN₀ N₀ (le_refl N₀)
        rw [Real.dist_eq] at hd0
        have hBN_sub : B N₀ ⊆ ⋃ n, f n := by rw [← hB_iUnion]; exact Set.subset_iUnion B N₀
        have hsd_eq : symmDiff (⋃ n, f n) (B N₀) = (⋃ n, f n) \ B N₀ := by
          ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
          have : x ∈ B N₀ → x ∈ ⋃ n, f n := fun hx => hBN_sub hx; tauto
        have hdiff_real : (μ (symmDiff (⋃ n, f n) (B N₀))).toReal < ε / 2 := by
          rw [hsd_eq, measure_sdiff hBN_sub (hB_P N₀).1.nullMeasurableSet (measure_lt_top μ _).ne,
            ENNReal.toReal_sub_of_le (measure_mono hBN_sub) (measure_lt_top μ _).ne]
          have := lt_of_le_of_lt (le_abs_self _) (by rwa [abs_sub_comm] at hd0)
          linarith
        obtain ⟨C, hC, hBC⟩ := (hB_P N₀).2 (ε / 2) (by linarith)
        refine ⟨C, hC, ?_⟩
        have hsub : symmDiff (⋃ n, f n) C ⊆ symmDiff (⋃ n, f n) (B N₀) ∪ symmDiff (B N₀) C := by
          intro x hx; simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
          by_cases hxB : x ∈ B N₀ <;> tauto
        have hle : μ (symmDiff (⋃ n, f n) C) ≤
            μ (symmDiff (⋃ n, f n) (B N₀)) + μ (symmDiff (B N₀) C) :=
          (measure_mono hsub).trans (measure_union_le _ _)
        have hfin : μ (symmDiff (⋃ n, f n) (B N₀)) + μ (symmDiff (B N₀) C) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ _).ne, (measure_lt_top μ _).ne⟩
        have htr := (ENNReal.toReal_mono hfin hle).trans
          (ENNReal.toReal_add (measure_lt_top μ _).ne (measure_lt_top μ _).ne).le
        linarith }
  have hle_ms : MeasurableSpace.pi ≤ ms := by
    unfold MeasurableSpace.pi
    refine iSup_le fun u => ?_
    rintro _ ⟨t, htm, rfl⟩
    let u₀ : ({u} : Finset G) := ⟨u, Finset.mem_singleton_self u⟩
    have hcyl : IsFinCylPi ((fun x : G → Ω => x u) ⁻¹' t) := by
      refine ⟨{u}, (fun q : ({u} : Finset G) → Ω => q u₀) ⁻¹' t,
        (measurable_pi_apply u₀) htm, ?_⟩
      ext x; rfl
    exact ⟨isFinCylPi_measurableSet hcyl, fun ε hε => ⟨_, hcyl, by simpa using hε⟩⟩
  exact (hle_ms A hA).2

/-- For any finite cylinder `C` on `(G → Ω, ν₀^{⊗G})` and any finitely generated torsion-free
abelian subgroup `H ≤ G₀` with `e : H ≃* ℤ^d × PUnit` (`d ≥ 1`), there is a stride `L ≥ 1`
such that the `M^d` shifts `h_shift v` (`v ∈ {0, ..., M-1}^d`) make `1_{T_{h_shift v}⁻¹ C}`
i.i.d. under `Measure.infinitePi (fun _ : G => ν₀)`. -/
private lemma bernoulli_finCyl_iid_block_entropy {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (G₀ : Subgroup G) (H : Subgroup G₀) {d : ℕ} (_hd : 1 ≤ d)
    (e : H ≃* Multiplicative (Fin d → ℤ) × PUnit)
    {C : Set (G → Ω)} (hC : IsFinCylPi C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ M : ℕ,
      let μ := Measure.infinitePi (fun _ : G => ν₀)
      let S₀ := restrictedBernoulliMPSystem G Ω ν₀ G₀
      let q : (G → Ω) → Bool := fun x => decide (x ∈ C)
      let h_shift : (Fin d → Fin M) → H :=
        fun v => e.symm (Multiplicative.ofAdd (fun i => (((v i : ℕ) * L : ℕ) : ℤ)), PUnit.unit)
      let eIdx : Fin (M ^ d) ≃ (Fin d → Fin M) :=
        ((Fintype.equivFin (Fin d → Fin M)).trans
          (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))).symm
      let Q : (G → Ω) → Fin (M ^ d) → Bool :=
        fun x m => q (S₀.act (h_shift (eIdx m)).1 x)
      shannonEntropy μ Q = ((M ^ d : ℕ) : ℝ) * shannonEntropy μ q := by
  rcases hC with ⟨J, Sset, hSm, rfl⟩
  let K_prod : Finset G := (J ×ˢ J).image (fun p => p.1 * p.2⁻¹)
  let coordMax : G → ℕ := fun g =>
    if hg₀ : g ∈ G₀ then
      if hgH : (⟨g, hg₀⟩ : G₀) ∈ H then
        Finset.univ.sup (fun i : Fin d =>
          (Multiplicative.toAdd (e ⟨⟨g, hg₀⟩, hgH⟩).1 i).natAbs)
      else 0
    else 0
  let R : ℕ := K_prod.sup coordMax
  let L : ℕ := R + 1
  have hL1 : 1 ≤ L := by omega
  refine ⟨L, hL1, fun M => ?_⟩
  let μ := Measure.infinitePi (fun _ : G => ν₀)
  let S₀ := restrictedBernoulliMPSystem G Ω ν₀ G₀
  let q : (G → Ω) → Bool := fun x => decide (x ∈ J.restrict ⁻¹' Sset)
  let h_shift : (Fin d → Fin M) → H :=
    fun v => e.symm (Multiplicative.ofAdd (fun i => (((v i : ℕ) * L : ℕ) : ℤ)), PUnit.unit)
  let eIdx : Fin (M ^ d) ≃ (Fin d → Fin M) :=
    ((Fintype.equivFin (Fin d → Fin M)).trans
      (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))).symm
  let Q : (G → Ω) → Fin (M ^ d) → Bool :=
    fun x m => q (S₀.act (h_shift (eIdx m)).1 x)
  have hq_meas : Measurable q :=
    measurable_decide_mem ((Measurable.of_eval fun u : J => measurable_pi_apply u.1) hSm)
  refine shannonEntropy_iid_bool μ hq_meas (M ^ d) Q (fun w => ?_)
  -- Prove injectivity of `(m, u) ↦ (h_shift (eIdx m))⁻¹ * u`
  let emb : Fin (M ^ d) × J ↪ G :=
    { toFun := fun mu => ((h_shift (eIdx mu.1)).1.1)⁻¹ * mu.2.1
      inj' := by
        rintro ⟨m₁, u₁, hu₁⟩ ⟨m₂, u₂, hu₂⟩ heq
        dsimp only at heq
        have hm_eq : m₁ = m₂ := by
          by_contra hne
          have hv_ne : eIdx m₁ ≠ eIdx m₂ := fun h => hne (eIdx.injective h)
          have hex : ∃ i₀ : Fin d, (eIdx m₁ i₀ : ℕ) ≠ (eIdx m₂ i₀ : ℕ) := by
            by_contra hall; push Not at hall
            exact hv_ne (funext fun i => Fin.ext (hall i))
          obtain ⟨i₀, hi₀⟩ := hex
          -- Compute `g := h_shift (eIdx m₂) * (h_shift (eIdx m₁))⁻¹ = u₂ * u₁⁻¹ ∈ K_prod`
          let h1 := h_shift (eIdx m₁)
          let h2 := h_shift (eIdx m₂)
          have hg_eq : h2.1.1 * h1.1.1⁻¹ = u₂ * u₁⁻¹ := by
            have hstep : h2.1.1 * (h1.1.1⁻¹ * u₁) = h2.1.1 * (h2.1.1⁻¹ * u₂) :=
              congrArg (h2.1.1 * ·) heq
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at hstep
            calc h2.1.1 * h1.1.1⁻¹ = (h2.1.1 * h1.1.1⁻¹ * u₁) * u₁⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel, mul_one]
              _ = u₂ * u₁⁻¹ := by rw [hstep]
          have hg_mem_K : h2.1.1 * h1.1.1⁻¹ ∈ K_prod := by
            rw [hg_eq]
            exact Finset.mem_image.mpr ⟨(u₂, u₁), Finset.mem_product.mpr ⟨hu₂, hu₁⟩, rfl⟩
          have hg_le_R : coordMax (h2.1.1 * h1.1.1⁻¹) ≤ R :=
            Finset.le_sup (f := coordMax) hg_mem_K
          have hg₀ : h2.1.1 * h1.1.1⁻¹ ∈ G₀ := G₀.mul_mem h2.1.2 (G₀.inv_mem h1.1.2)
          have hgH : (⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩ : G₀) ∈ H :=
            H.mul_mem h2.2 (H.inv_mem h1.2)
          have hsub_eq : (⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩ : H) = h2 * h1⁻¹ := by
            ext; rfl
          have hcoord_val : Multiplicative.toAdd (e ⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩).1 i₀ =
              (((eIdx m₂ i₀ : ℕ) * L : ℕ) : ℤ) - (((eIdx m₁ i₀ : ℕ) * L : ℕ) : ℤ) := by
            rw [hsub_eq, map_mul, map_inv]
            change Multiplicative.toAdd ((e h2).1 * (e h1).1⁻¹) i₀ = _
            have he2 : (e h2).1 = Multiplicative.ofAdd (fun i => (((eIdx m₂ i : ℕ) * L : ℕ) : ℤ)) := by
              dsimp [h2, h_shift]; rw [MulEquiv.apply_symm_apply]
            have he1 : (e h1).1 = Multiplicative.ofAdd (fun i => (((eIdx m₁ i : ℕ) * L : ℕ) : ℤ)) := by
              dsimp [h1, h_shift]; rw [MulEquiv.apply_symm_apply]
            rw [he2, he1, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd]
            simp [sub_eq_add_neg]
          have hnat_ge : L ≤ (Multiplicative.toAdd (e ⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩).1 i₀).natAbs := by
            rw [hcoord_val]
            have hfac : ((((eIdx m₂ i₀ : ℕ) * L : ℕ) : ℤ) - (((eIdx m₁ i₀ : ℕ) * L : ℕ) : ℤ)) =
                (((eIdx m₂ i₀ : ℕ) : ℤ) - ((eIdx m₁ i₀ : ℕ) : ℤ)) * (L : ℤ) := by
              push_cast; ring
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
            have hd_pos : 1 ≤ (((eIdx m₂ i₀ : ℕ) : ℤ) - ((eIdx m₁ i₀ : ℕ) : ℤ)).natAbs := by omega
            calc L = 1 * L := (one_mul L).symm
              _ ≤ _ := Nat.mul_le_mul_right L hd_pos
          have hcoord_le : (Multiplicative.toAdd (e ⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩).1 i₀).natAbs ≤ R := by
            have h1 : (Multiplicative.toAdd (e ⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩).1 i₀).natAbs ≤
                coordMax (h2.1.1 * h1.1.1⁻¹) := by
              dsimp only [coordMax]
              simp only [hg₀, hgH, ↓reduceDIte]
              exact Finset.le_sup
                (f := fun i : Fin d =>
                  (Multiplicative.toAdd (e ⟨⟨h2.1.1 * h1.1.1⁻¹, hg₀⟩, hgH⟩).1 i).natAbs)
                (Finset.mem_univ i₀)
            exact le_trans h1 hg_le_R
          omega
        subst hm_eq
        have hu_eq : u₁ = u₂ := mul_left_cancel heq
        subst hu_eq; rfl }
  -- Use `Measure.infinitePi_map_restrict`, `piCongrLeft`, and `infinitePi_map_curry`
  let I : Finset G := Finset.univ.map emb
  let eI : (Fin (M ^ d) × J) ≃ I :=
    { toFun := fun mu => ⟨emb mu, Finset.mem_map.mpr ⟨mu, Finset.mem_univ _, rfl⟩⟩
      invFun := fun g => Classical.choose (Finset.mem_map.mp g.2)
      left_inv := fun mu => by
        have hspec := Classical.choose_spec (Finset.mem_map.mp
          (Finset.mem_map.mpr ⟨mu, Finset.mem_univ _, rfl⟩ : emb mu ∈ I))
        exact emb.injective hspec.2
      right_inv := fun g => by
        ext
        exact (Classical.choose_spec (Finset.mem_map.mp g.2)).2 }
  let Φ : (G → Ω) → (Fin (M ^ d) → J → Ω) :=
    fun x m u => x (emb (m, u))
  have hΦ_eq : Φ = (MeasurableEquiv.curry (Fin (M ^ d)) J Ω) ∘
      (MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm ∘ I.restrict := by
    funext x m u
    change x (emb (m, u)) = x (eI (m, u)).1
    rfl
  have hmap_Φ : μ.map Φ =
      Measure.infinitePi (fun _ : Fin (M ^ d) => Measure.infinitePi (fun _ : J => ν₀)) := by
    have hm_c : Measurable (MeasurableEquiv.curry (Fin (M ^ d)) J Ω) :=
      (MeasurableEquiv.curry (Fin (M ^ d)) J Ω).measurable
    have hm_p : Measurable (MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm :=
      (MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm.measurable
    have hstep1 : μ.map Φ =
        ((μ.map I.restrict).map (MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm).map
          (MeasurableEquiv.curry (Fin (M ^ d)) J Ω) := by
      rw [hΦ_eq, ← Measure.map_map hm_c (hm_p.comp (Finset.measurable_restrict I)),
        ← Measure.map_map hm_p (Finset.measurable_restrict I)]
    rw [hstep1, Measure.infinitePi_map_restrict, ← Measure.infinitePi_eq_pi]
    have hstep2 : (Measure.infinitePi (fun _ : I => ν₀)).map
        (MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm =
        Measure.infinitePi (fun _ : Fin (M ^ d) × J => ν₀) := by
      have hfn : ⇑(MeasurableEquiv.piCongrLeft (fun _ => Ω) eI).symm =
          ⇑(MeasurableEquiv.piCongrLeft (fun _ => Ω) eI.symm) := by
        ext f mu
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hfn]
      exact Measure.infinitePi_map_piCongrLeft (fun _ : Fin (M ^ d) × J => ν₀) eI.symm
    rw [hstep2]
    exact Measure.infinitePi_map_curry (fun (_ : Fin (M ^ d)) (_ : J) => ν₀)
  let tSet : Bool → Set (J → Ω) := fun b => if b then Sset else Ssetᶜ
  have htSet_meas : ∀ b : Bool, MeasurableSet (tSet b) := fun b => by
    cases b <;> simp [tSet, hSm, hSm.compl]
  have hQ_pre : Q ⁻¹' {w} = Φ ⁻¹' (Set.univ.pi (fun m => tSet (w m))) := by
    ext x
    simp only [Q, q, Φ, S₀, restrictedBernoulliMPSystem, bernoulliMPSystem,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      funext_iff]
    refine forall_congr' fun m => ?_
    cases hwm : w m
    · simp only [tSet, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Set.mem_compl_iff]
      rfl
    · simp only [tSet, ↓reduceIte, decide_eq_true_eq]
      rfl
  have hq_pre : ∀ b : Bool, μ (q ⁻¹' {b}) = (Measure.infinitePi (fun _ : J => ν₀)) (tSet b) := by
    intro b
    have h1 : q ⁻¹' {b} = J.restrict ⁻¹' (tSet b) := by
      ext x; cases b <;> simp [q, tSet]
    rw [h1, ← Measure.map_apply (Finset.measurable_restrict J) (htSet_meas b),
      Measure.infinitePi_map_restrict, ← Measure.infinitePi_eq_pi]
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun m => Measurable.of_eval fun u => measurable_pi_apply (emb (m, u))
  have hpi_meas : MeasurableSet (Set.univ.pi (fun m => tSet (w m))) :=
    MeasurableSet.univ_pi fun m => htSet_meas (w m)
  rw [hQ_pre, ← Measure.map_apply hΦ_meas hpi_meas, hmap_Φ,
    ← Finset.coe_univ, Measure.infinitePi_pi _ (fun m _ => htSet_meas (w m))]
  refine Finset.prod_congr rfl fun m _ => (hq_pre (w m)).symm

private lemma eventually_lt_of_limsup_eq_zero {u v : ℕ → ℝ}
    (hlim : Filter.limsup u atTop = 0) (heq : ∀ N, u N = v N)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, v N < ε := by
  have huv : u = v := funext heq
  subst huv
  exact eventually_lt_of_limsup_lt (hlim.trans_lt hε) hbdd

private def nullConullMS {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :
    MeasurableSpace Y where
  MeasurableSet' s := MeasurableSet s ∧ (ν s = 0 ∨ ν sᶜ = 0)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl s := fun ⟨hsm, hsc⟩ =>
    ⟨hsm.compl, by rw [compl_compl]; exact hsc.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
    by_cases hall0 : ∀ n, ν (f n) = 0
    · exact Or.inl (measure_iUnion_null hall0)
    · obtain ⟨n₀, hn₀⟩ : ∃ n₀, ν (f n₀) ≠ 0 := by
        by_contra h; exact hall0 fun n => Classical.not_not.mp fun hn => h ⟨n, hn⟩
      have hc0 : ν (f n₀)ᶜ = 0 := ((hf n₀).2).resolve_left hn₀
      right
      refine measure_mono_null ?_ hc0
      rw [Set.compl_iUnion]; exact Set.iInter_subset _ n₀

/-- Every infinite finitely generated torsion-free abelian subgroup `H ≤ G₀` has trivial
Pinsker factor on the restricted Bernoulli shift `restrictedBernoulliMPSystem G Ω ν₀ G₀`. -/
theorem bernoulli_restricted_pinsker_trivial {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (G₀ : Subgroup G) (H : Subgroup G₀) {d : ℕ} (hd : 1 ≤ d)
    (e : H ≃* Multiplicative (Fin d → ℤ) × PUnit) :
    IsTrivialSigmaAlgebraAE (Measure.infinitePi (fun _ : G => ν₀))
      (abelianPinsker (restrictedBernoulliMPSystem G Ω ν₀ G₀) H e) := by
  let μ := Measure.infinitePi (fun _ : G => ν₀)
  let S₀ := restrictedBernoulliMPSystem G Ω ν₀ G₀
  let Fseq : ℕ → Finset G₀ := fun N =>
    (fgAbelianBox e N).map ⟨Subtype.val, Subtype.val_injective⟩
  have hFseq_card : ∀ N : ℕ, (Fseq N).card = N ^ d := by
    intro N
    dsimp only [Fseq, fgAbelianBox]
    rw [Finset.card_map, Finset.card_map, Finset.card_product, Fintype.card_piFinset]
    simp [Finset.prod_const]
  -- Every zero-entropy measurable set `A` is null or conull
  have hzero_triv : ∀ A : Set (G → Ω), MeasurableSet A →
      folnerPartitionEntropy S₀ Fseq (fun x => decide (x ∈ A)) = 0 →
      μ A = 0 ∨ μ Aᶜ = 0 := by
    intro A hA hent
    let pA : (G → Ω) → Bool := fun x => decide (x ∈ A)
    have hpA_meas : Measurable pA := measurable_decide_mem hA
    let uEnt : ℕ → ℝ :=
      fun N => ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S₀ (Fseq N) pA)
    have hu_nn : ∀ N, 0 ≤ uEnt N := fun N =>
      mul_nonneg (by positivity) (shannonEntropy_nonneg μ _)
    have hu_bdd : IsBoundedUnder (· ≤ ·) atTop uEnt := by
      refine ⟨2, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
      by_cases hN0 : N = 0
      · subst hN0; have : (Fseq 0).card = 0 := by rw [hFseq_card, zero_pow (by omega)]
        simp [uEnt, this]
      · have hcard_pos : (0 : ℝ) < ((Fseq N).card : ℝ) := by
          rw [hFseq_card]; positivity
        have hj_meas : Measurable (joinOver S₀ (Fseq N) pA) :=
          Measurable.of_eval fun g : Fseq N => hpA_meas.comp (S₀.mp g.1).measurable
        let eFin : Fseq N ≃ Fin (Fseq N).card :=
          (Fintype.equivFin (Fseq N)).trans (finCongr (Fintype.card_coe (Fseq N)))
        let eFun : (Fseq N → Bool) ≃ (Fin (Fseq N).card → Bool) :=
          Equiv.piCongrLeft' (fun _ => Bool) eFin
        have hent_le : shannonEntropy μ (joinOver S₀ (Fseq N) pA) ≤ 2 * ((Fseq N).card : ℝ) := by
          rw [← shannonEntropy_equiv_comp μ _ eFun]
          have hm_comp : Measurable (eFun ∘ joinOver S₀ (Fseq N) pA) :=
            Measurable.of_eval fun i : Fin (Fseq N).card =>
              (measurable_pi_apply (eFin.symm i)).comp hj_meas
          calc shannonEntropy μ (eFun ∘ joinOver S₀ (Fseq N) pA)
              ≤ ∑ m : Fin (Fseq N).card,
                  shannonEntropy μ (fun x => (eFun (joinOver S₀ (Fseq N) pA x)) m) :=
                shannonEntropy_pi_le μ _ _ hm_comp
            _ ≤ ∑ _m : Fin (Fseq N).card, (2 : ℝ) :=
                Finset.sum_le_sum fun m _ => shannonEntropy_bool_le_two μ _
            _ = 2 * ((Fseq N).card : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        dsimp [uEnt]
        calc ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S₀ (Fseq N) pA)
            ≤ ((Fseq N).card : ℝ)⁻¹ * (2 * ((Fseq N).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hent_le (inv_nonneg.mpr hcard_pos.le)
          _ = 2 := by field_simp
    have hu_tendsto : Tendsto uEnt atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt_ev : ∀ᶠ N in atTop, uEnt N < ε := by
        rw [folnerPartitionEntropy] at hent
        exact eventually_lt_of_limsup_eq_zero hent
          (fun N => congrArg (((Fseq N).card : ℝ)⁻¹ * ·)
            (shannonEntropy_fintype_irrel _ _ μ (joinOver S₀ (Fseq N) pA)))
          hu_bdd hε
      rw [Filter.eventually_atTop] at hlt_ev
      obtain ⟨N₀, hN₀⟩ := hlt_ev
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn N)]
      exact hN₀ N hN
    -- Step 2: For any finite cylinder `C`, `binEnt (μ C).toReal ≤ binEnt (μ (symmDiff A C)).toReal`
    have hcyl_ineq : ∀ C : Set (G → Ω), IsFinCylPi C →
        binEnt (μ C).toReal ≤ binEnt (μ (symmDiff A C)).toReal := by
      intro C hC
      have hCm : MeasurableSet C := isFinCylPi_measurableSet hC
      obtain ⟨L, hL1, hiid⟩ := bernoulli_finCyl_iid_block_entropy ν₀ G₀ H hd e hC
      let q : (G → Ω) → Bool := fun x => decide (x ∈ C)
      have hq_meas : Measurable q := measurable_decide_mem hCm
      have hfor_M : ∀ M : ℕ, 1 ≤ M →
          binEnt (μ C).toReal ≤
            ((L ^ d : ℕ) : ℝ) * uEnt (M * L) + binEnt (μ (symmDiff A C)).toReal := by
        intro M hM1
        let h_shift : (Fin d → Fin M) → H :=
          fun v => e.symm (Multiplicative.ofAdd (fun i => (((v i : ℕ) * L : ℕ) : ℤ)), PUnit.unit)
        let eIdx : Fin (M ^ d) ≃ (Fin d → Fin M) :=
          ((Fintype.equivFin (Fin d → Fin M)).trans
            (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))).symm
        let P_M : (G → Ω) → Fin (M ^ d) → Bool :=
          fun x m => pA (S₀.act (h_shift (eIdx m)).1 x)
        let Q_M : (G → Ω) → Fin (M ^ d) → Bool :=
          fun x m => q (S₀.act (h_shift (eIdx m)).1 x)
        let D_M : (G → Ω) → Fin (M ^ d) → Bool :=
          fun x m => xor (P_M x m) (Q_M x m)
        have hPM_m : Measurable P_M :=
          Measurable.of_eval fun m => hpA_meas.comp (S₀.mp _).measurable
        have hQM_m : Measurable Q_M :=
          Measurable.of_eval fun m => hq_meas.comp (S₀.mp _).measurable
        have hDM_m : Measurable D_M :=
          Measurable.of_eval fun m => fun t _ =>
            (((measurable_pi_apply m).comp hPM_m).prodMk ((measurable_pi_apply m).comp hQM_m))
              (t := (fun ab : Bool × Bool => xor ab.1 ab.2) ⁻¹' t) MeasurableSet.of_discrete
        have hQM_ent : shannonEntropy μ Q_M = ((M ^ d : ℕ) : ℝ) * binEnt (μ C).toReal := by
          rw [hiid M, shannonEntropy_decide_eq_binEnt μ hCm]
        let xorEquiv : (Fin (M ^ d) → Bool) × (Fin (M ^ d) → Bool) ≃
            (Fin (M ^ d) → Bool) × (Fin (M ^ d) → Bool) :=
          { toFun := fun uv => (uv.1, fun m => xor (uv.1 m) (uv.2 m))
            invFun := fun ud => (ud.1, fun m => xor (ud.1 m) (ud.2 m))
            left_inv := fun ⟨u, v⟩ => Prod.ext rfl (funext fun m => by
              dsimp only; cases u m <;> cases v m <;> rfl)
            right_inv := fun ⟨u, v⟩ => Prod.ext rfl (funext fun m => by
              dsimp only; cases u m <;> cases v m <;> rfl) }
        have hQM_le_PD : shannonEntropy μ Q_M ≤
            shannonEntropy μ P_M + ∑ m : Fin (M ^ d), shannonEntropy μ (fun x => D_M x m) := by
          have hcomp2 : (fun x => (P_M x, Q_M x)) = xorEquiv ∘ (fun x => (P_M x, D_M x)) := by
            funext x; refine Prod.ext rfl (funext fun m => ?_)
            dsimp [xorEquiv, D_M]; cases P_M x m <;> cases Q_M x m <;> rfl
          calc shannonEntropy μ Q_M
              ≤ shannonEntropy μ (fun x => (P_M x, Q_M x)) :=
                shannonEntropy_comp_le μ (hPM_m.prodMk hQM_m) Prod.snd
            _ = shannonEntropy μ (fun x => (P_M x, D_M x)) := by
                rw [hcomp2]; exact shannonEntropy_equiv_comp μ _ xorEquiv
            _ ≤ shannonEntropy μ P_M + shannonEntropy μ D_M :=
                shannonEntropy_prod_le μ hPM_m hDM_m
            _ ≤ shannonEntropy μ P_M +
                  ∑ m : Fin (M ^ d), shannonEntropy μ (fun x => D_M x m) :=
                add_le_add le_rfl (shannonEntropy_pi_le μ (M ^ d) D_M hDM_m)
        have hDm_ent : ∀ m : Fin (M ^ d),
            shannonEntropy μ (fun x => D_M x m) = binEnt (μ (symmDiff A C)).toReal := by
          intro m
          let g_m := (h_shift (eIdx m)).1
          have hD_eq : (fun x => D_M x m) = (fun x => decide (x ∈ symmDiff A C)) ∘ S₀.act g_m := by
            funext x
            change xor (decide (S₀.act g_m x ∈ A)) (decide (S₀.act g_m x ∈ C)) =
              decide (S₀.act g_m x ∈ symmDiff A C)
            by_cases h1 : S₀.act g_m x ∈ A <;> by_cases h2 : S₀.act g_m x ∈ C <;>
              simp [Set.mem_symmDiff, h1, h2]
          have hmp_inv : shannonEntropy μ ((fun x => decide (x ∈ symmDiff A C)) ∘ S₀.act g_m) =
              shannonEntropy μ (fun x => decide (x ∈ symmDiff A C)) := by
            unfold shannonEntropy
            refine Finset.sum_congr rfl fun b _ => ?_
            have hbm : MeasurableSet ((fun x => decide (x ∈ symmDiff A C)) ⁻¹' {b}) :=
              (measurable_decide_mem (hA.symmDiff hCm)) MeasurableSet.of_discrete
            rw [Set.preimage_comp, (S₀.mp g_m).measure_preimage hbm.nullMeasurableSet]
          rw [hD_eq, hmp_inv, shannonEntropy_decide_eq_binEnt μ (hA.symmDiff hCm)]
        have hPM_le_join : shannonEntropy μ P_M ≤
            shannonEntropy μ (joinOver S₀ (Fseq (M * L)) pA) := by
          have hmem_m : ∀ m : Fin (M ^ d), (h_shift (eIdx m)).1 ∈ Fseq (M * L) := by
            intro m
            refine Finset.mem_map.mpr ⟨h_shift (eIdx m), ?_, rfl⟩
            dsimp only [fgAbelianBox]
            refine Finset.mem_map.mpr
              ⟨(fun i => (eIdx m i : ℕ) * L, PUnit.unit), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
            rw [Fintype.mem_piFinset]
            intro i
            exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (eIdx m i).isLt (by omega))
          let π : (Fseq (M * L) → Bool) → (Fin (M ^ d) → Bool) :=
            fun w m => w ⟨(h_shift (eIdx m)).1, hmem_m m⟩
          have hj_meas : Measurable (joinOver S₀ (Fseq (M * L)) pA) :=
            Measurable.of_eval fun g : Fseq (M * L) => hpA_meas.comp (S₀.mp g.1).measurable
          exact shannonEntropy_comp_le μ hj_meas π
        simp_rw [hDm_ent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hQM_le_PD
        rw [hQM_ent] at hQM_le_PD
        have hcomb : ((M ^ d : ℕ) : ℝ) * binEnt (μ C).toReal ≤
            shannonEntropy μ (joinOver S₀ (Fseq (M * L)) pA) +
              ((M ^ d : ℕ) : ℝ) * binEnt (μ (symmDiff A C)).toReal := by linarith
        have hMd_pos : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) := by positivity
        have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by positivity
        have hdiv := (le_div_iff₀' hMd_pos).mpr hcomb
        have hrhs : (shannonEntropy μ (joinOver S₀ (Fseq (M * L)) pA) +
              ((M ^ d : ℕ) : ℝ) * binEnt (μ (symmDiff A C)).toReal) / ((M ^ d : ℕ) : ℝ) =
            ((L ^ d : ℕ) : ℝ) * uEnt (M * L) + binEnt (μ (symmDiff A C)).toReal := by
          dsimp [uEnt]
          rw [hFseq_card (M * L), mul_pow, Nat.cast_mul, add_div,
            mul_div_cancel_left₀ _ hMd_pos.ne']
          congr 1; field_simp
        rwa [hrhs] at hdiv
      have hsubseq : Tendsto (fun M : ℕ =>
          ((L ^ d : ℕ) : ℝ) * uEnt (M * L) + binEnt (μ (symmDiff A C)).toReal)
          atTop (𝓝 (binEnt (μ (symmDiff A C)).toReal)) := by
        have hmul_atTop : Tendsto (fun M : ℕ => M * L) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b =>
            ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_right a (by omega))⟩
        have h1 := (hu_tendsto.comp hmul_atTop).const_mul ((L ^ d : ℕ) : ℝ)
        simpa using h1.add_const (binEnt (μ (symmDiff A C)).toReal)
      refine ge_of_tendsto hsubseq ?_
      filter_upwards [eventually_ge_atTop 1] with M hM1
      exact hfor_M M hM1
    -- Step 3: Approximate `A` by finite cylinders `C_n`
    have hex_seq : ∀ n : ℕ, ∃ C : Set (G → Ω),
        IsFinCylPi C ∧ (μ (symmDiff A C)).toReal < (((n + 1 : ℕ) : ℝ))⁻¹ :=
      fun n => approx_finCylPi_of_measurableSet ν₀ hA (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
    choose C_seq hC_seq hsd_seq using hex_seq
    have hsd_tendsto : Tendsto (fun n : ℕ => (μ (symmDiff A (C_seq n))).toReal) atTop (𝓝 0) := by
      have hinv_t : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by push_cast; ring
      exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => (hsd_seq n).le) hinv_t
    have hmeas_tendsto : Tendsto (fun n : ℕ => (μ (C_seq n)).toReal) atTop (𝓝 ((μ A).toReal)) := by
      have hdist_le : ∀ n : ℕ,
          |(μ (C_seq n)).toReal - (μ A).toReal| ≤ (μ (symmDiff A (C_seq n))).toReal := by
        intro n
        have hsub1 : C_seq n ⊆ A ∪ symmDiff A (C_seq n) := by
          intro x hx; simp only [Set.mem_union, Set.mem_symmDiff]; tauto
        have hsub2 : A ⊆ C_seq n ∪ symmDiff A (C_seq n) := by
          intro x hx; simp only [Set.mem_union, Set.mem_symmDiff]; tauto
        have hle1 : (μ (C_seq n)).toReal ≤ (μ A).toReal + (μ (symmDiff A (C_seq n))).toReal := by
          have hm : μ (C_seq n) ≤ μ A + μ (symmDiff A (C_seq n)) :=
            (measure_mono hsub1).trans (measure_union_le _ _)
          exact (ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ _).ne, (measure_lt_top μ _).ne⟩) hm).trans
            (ENNReal.toReal_add (measure_lt_top μ _).ne (measure_lt_top μ _).ne).le
        have hle2 : (μ A).toReal ≤ (μ (C_seq n)).toReal + (μ (symmDiff A (C_seq n))).toReal := by
          have hm : μ A ≤ μ (C_seq n) + μ (symmDiff A (C_seq n)) :=
            (measure_mono hsub2).trans (measure_union_le _ _)
          exact (ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ _).ne, (measure_lt_top μ _).ne⟩) hm).trans
            (ENNReal.toReal_add (measure_lt_top μ _).ne (measure_lt_top μ _).ne).le
        rw [abs_le]; constructor <;> linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsd_tendsto ε hε
      refine ⟨N₀, fun n hn => ?_⟩
      have hd' := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd'
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hdist_le n) hd'
    have hbin_A_le0 : binEnt (μ A).toReal ≤ 0 := by
      have hlhs : Tendsto (fun n => binEnt (μ (C_seq n)).toReal) atTop (𝓝 (binEnt (μ A).toReal)) :=
        (continuous_binEnt.tendsto _).comp hmeas_tendsto
      have hrhs : Tendsto (fun n => binEnt (μ (symmDiff A (C_seq n))).toReal) atTop (𝓝 0) := by
        have hc := (continuous_binEnt.tendsto 0).comp hsd_tendsto
        rwa [binEnt_zero] at hc
      exact le_of_tendsto_of_tendsto' hlhs hrhs fun n => hcyl_ineq (C_seq n) (hC_seq n)
    have ht0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
    have ht1 : (μ A).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rcases binEnt_le_zero_to_zero_or_one ht0 ht1 hbin_A_le0 with h0 | h1
    · left
      exact (ENNReal.toReal_eq_zero_iff (μ A)).mp h0 |>.resolve_right (measure_lt_top μ A).ne
    · right
      rw [prob_compl_eq_one_sub hA]
      have hμA1 : μ A = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_lt_top μ A).ne, h1, ENNReal.ofReal_one]
      rw [hμA1, tsub_self]
  have hpinsker_le : abelianPinsker S₀ H e ≤ nullConullMS μ := by
    unfold abelianPinsker
    refine sSup_le ?_
    rintro m ⟨A, hAm, rfl, hent⟩
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    refine ⟨hAm, hzero_triv A hAm ?_⟩
    convert hent using 1
  intro A hA
  exact (hpinsker_le A hA).2

/-! ## Section 3: Algebraic helpers for finitely generated torsion-free nilpotent subgroups -/

private lemma subgroup_isNilpotentOfStep {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (G₀ : Subgroup G) :
    IsNilpotentOfStep c G₀ := by
  refine ⟨hG.1, ?_⟩
  have hmap : ∀ n : ℕ,
      (Subgroup.lowerCentralSeries (⊤ : Subgroup G₀) n).map G₀.subtype ≤
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top
  rw [eq_bot_iff]
  intro x hx
  have hxG : x.1 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) c :=
    hmap c ⟨x, hx, rfl⟩
  rw [hG.2, Subgroup.mem_bot] at hxG
  exact Subgroup.mem_bot.mpr (Subtype.ext hxG)

private lemma fg_torsionFree_abelian_equiv {G : Type*} [Group G]
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (H : Subgroup G) (hFG : Subgroup.FG H)
    (hab : ∀ x ∈ H, ∀ y ∈ H, Commute x y)
    (hne : ∃ g ∈ H, g ≠ 1) :
    ∃ (d : ℕ), 1 ≤ d ∧ Nonempty (H ≃* Multiplicative (Fin d → ℤ) × PUnit.{1}) := by
  let _ : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => Subtype.ext (hab a.1 a.2 b.1 b.2) }
  rcases hFG with ⟨S, hS⟩
  let S' : Finset (Additive H) := S.image Additive.ofMul
  have hspan : Submodule.span ℤ (Set.range (fun s : S' => s.1)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_cl : Additive.toMul x ∈ Subsemigroup.closure (S : Set H) := by
      rw [hS]; trivial
    refine Subsemigroup.closure_induction
      (p := fun g _ => Additive.ofMul g ∈ Submodule.span ℤ (Set.range (fun s : S' => s.1)))
      ?_ ?_ hx_cl
    · intro s hs
      have hs' : Additive.ofMul s ∈ S' := Finset.mem_image.mpr ⟨s, hs, rfl⟩
      exact Submodule.subset_span ⟨⟨Additive.ofMul s, hs'⟩, rfl⟩
    · intro a b _ _ iha ihb
      exact Submodule.add_mem _ iha ihb
  have : Module.IsTorsionFree ℤ (Additive H) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n a hna
    by_contra h
    push Not at h
    rcases h with ⟨hn0, ha0⟩
    have ha_ne1 : ((Additive.toMul a : H) : G) ≠ 1 := by
      intro h1; apply ha0
      apply Additive.toMul.injective
      exact Subtype.ext h1
    have hpow : ((Additive.toMul a : H) : G) ^ n.natAbs = 1 := by
      have hzpow : (Additive.toMul a : H) ^ n = 1 := by
        rw [← toMul_zsmul, hna]; rfl
      have hGpow : ((Additive.toMul a : H) : G) ^ n = 1 := by
        have := congrArg Subtype.val hzpow
        simpa using this
      rcases Int.natAbs_eq n with hn | hn
      · rw [hn, zpow_natCast] at hGpow; exact hGpow
      · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at hGpow; exact hGpow
    exact htf _ ha_ne1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, hpow⟩)
  have : Module.Free ℤ (Additive H) := Module.free_of_finite_type_torsion_free hspan
  have hS'_span : Submodule.span ℤ (S' : Set (Additive H)) = ⊤ := by
    rwa [show (S' : Set (Additive H)) = Set.range (fun s : S' => s.1) by ext y; simp]
  have : Module.Finite ℤ (Additive H) := Module.Finite.of_fg_top ⟨S', hS'_span⟩
  let b := Module.Free.chooseBasis ℤ (Additive H)
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (Additive H)) := Fintype.ofFinite _
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ (Additive H))
  let eIdx : Module.Free.ChooseBasisIndex ℤ (Additive H) ≃ Fin d := Fintype.equivFin _
  let bFin : Module.Basis (Fin d) ℤ (Additive H) := b.reindex eIdx
  let eAdd : Additive H ≃+ (Fin d → ℤ) := bFin.equivFun.toAddEquiv
  let eMul : H ≃* Multiplicative (Fin d → ℤ) := AddEquiv.toMultiplicative eAdd
  let e : H ≃* Multiplicative (Fin d → ℤ) × PUnit.{1} :=
    { toFun := fun x => (eMul x, PUnit.unit)
      invFun := fun p => eMul.symm p.1
      left_inv := fun x => eMul.symm_apply_apply x
      right_inv := fun ⟨p, _⟩ => Prod.ext (eMul.apply_symm_apply p) rfl
      map_mul' := fun x y => Prod.ext (map_mul eMul x y) rfl }
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    rcases hne with ⟨g, hgH, hg1⟩
    have h1 : e ⟨g, hgH⟩ = e 1 := by
      refine Prod.ext (Multiplicative.toAdd.injective (funext fun i => ?_)) rfl
      have hi := i.isLt
      omega
    have heq : (⟨g, hgH⟩ : H) = 1 := e.injective h1
    exact hg1 (congrArg Subtype.val heq)
  exact ⟨d, hd, ⟨e⟩⟩

private lemma zpowers_equiv_int {G : Type*} [Group G] {g : G} (hinf : ¬ IsOfFinOrder g) :
    Nonempty (Subgroup.zpowers g ≃* Multiplicative (Fin 1 → ℤ) × PUnit.{1}) := by
  let f : Multiplicative (Fin 1 → ℤ) →* Subgroup.zpowers g :=
    { toFun := fun v => ⟨g ^ (Multiplicative.toAdd v 0), Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun u v => by
        ext
        change g ^ (Multiplicative.toAdd u 0 + Multiplicative.toAdd v 0) =
          g ^ (Multiplicative.toAdd u 0) * g ^ (Multiplicative.toAdd v 0)
        exact zpow_add g _ _ }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v huv
      have hpow : g ^ (Multiplicative.toAdd u 0 - Multiplicative.toAdd v 0) = 1 := by
        rw [zpow_sub, mul_inv_eq_one]
        exact congrArg Subtype.val huv
      have hdiff0 : Multiplicative.toAdd u 0 - Multiplicative.toAdd v 0 = 0 := by
        by_contra hne
        have hnat : g ^ (Multiplicative.toAdd u 0 - Multiplicative.toAdd v 0).natAbs = 1 := by
          rcases Int.natAbs_eq (Multiplicative.toAdd u 0 - Multiplicative.toAdd v 0) with h | h
          · rw [h, zpow_natCast] at hpow; exact hpow
          · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hpow; exact hpow
        exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Int.natAbs_pos.mpr hne, hnat⟩)
      apply Multiplicative.toAdd.injective
      ext i; fin_cases i
      exact sub_eq_zero.mp hdiff0
    · rintro ⟨x, hx⟩
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd (fun _ => n), by ext; rfl⟩
  let e1 : Subgroup.zpowers g ≃* Multiplicative (Fin 1 → ℤ) :=
    (MulEquiv.ofBijective f hf_bij).symm
  exact ⟨{ toFun := fun x => (e1 x, PUnit.unit)
           invFun := fun p => e1.symm p.1
           left_inv := fun x => e1.symm_apply_apply x
           right_inv := fun ⟨p, _⟩ => Prod.ext (e1.apply_symm_apply p) rfl
           map_mul' := fun x y => Prod.ext (map_mul e1 x y) rfl }⟩

private lemma engelX_subtype {G : Type*} [Group G] (G₀ : Subgroup G) (U V : G₀) :
    ∀ (m : ℕ) (h : Fin (m + 1) → ℤ), (engelX U V m h).1 = engelX U.1 V.1 m h
  | 0, _ => by simp [engelX]
  | m + 1, h => by
    change (⁅U ^ h (Fin.last (m + 1)), engelX U V m (fun i => h i.castSucc)⁆ : G₀).1 =
      ⁅U.1 ^ h (Fin.last (m + 1)), engelX U.1 V.1 m (fun i => h i.castSucc)⁆
    unfold commutatorElement
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
    rw [engelX_subtype G₀ U V m]

private lemma engelLength_subtype {c : ℕ} {G : Type*} [Group G] (G₀ : Subgroup G) (U V : G₀) :
    engelLength c U V = engelLength c U.1 V.1 := by
  unfold engelLength
  have hcomm_iff : Commute U V ↔ Commute U.1 V.1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  by_cases hc : Commute U V
  · simp [hc, hcomm_iff.mp hc]
  · simp only [hc, hcomm_iff.not.mp hc, ↓reduceIte]
    have hP : ∀ r : ℕ,
        (∃ _ : 2 ≤ r, ∃ h : Fin r → ℤ,
          engelX U V (r - 1) (h ∘ Fin.cast (by omega)) ≠ 1) ↔
        (∃ _ : 2 ≤ r, ∃ h : Fin r → ℤ,
          engelX U.1 V.1 (r - 1) (h ∘ Fin.cast (by omega)) ≠ 1) := by
      intro r
      constructor
      · rintro ⟨hr2, h, hh⟩
        refine ⟨hr2, h, fun h1 => hh (Subtype.ext ?_)⟩
        have hex := engelX_subtype G₀ U V (r - 1) (h ∘ Fin.cast (by omega))
        rw [hex]; exact h1
      · rintro ⟨hr2, h, hh⟩
        refine ⟨hr2, h, fun h1 => hh ?_⟩
        have hex := engelX_subtype G₀ U V (r - 1) (h ∘ Fin.cast (by omega))
        rw [← hex]; exact congrArg Subtype.val h1
    have hfg_le : ∀ {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q],
        (∀ r, P r → Q r) → Nat.findGreatest P c ≤ Nat.findGreatest Q c := by
      intro P Q _ _ himp
      by_cases h0 : Nat.findGreatest P c = 0
      · omega
      · exact Nat.le_findGreatest (Nat.findGreatest_le (P := P) c)
          (himp _ (Nat.findGreatest_of_ne_zero rfl h0))
    exact le_antisymm (hfg_le fun r hr => (hP r).mp hr) (hfg_le fun r hr => (hP r).mpr hr)

private lemma terminalEngelShift_subtype {c : ℕ} {G : Type*} [Group G] (G₀ : Subgroup G)
    (U V : G₀) (h : Fin (engelLength c U V) → ℤ) :
    (terminalEngelShift c U V h).1 =
      terminalEngelShift c U.1 V.1 (fun i => h (Fin.cast (engelLength_subtype G₀ U V).symm i)) := by
  have hcomm_iff : Commute U V ↔ Commute U.1 V.1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  by_cases hc : Commute U V
  · conv_lhs => unfold terminalEngelShift
    conv_rhs => unfold terminalEngelShift
    simp only [hc, hcomm_iff.mp hc, ↓reduceDIte, Subgroup.coe_zpow, Subgroup.coe_mul,
      Subgroup.coe_inv]
    rfl
  · conv_lhs => unfold terminalEngelShift
    conv_rhs => unfold terminalEngelShift
    simp only [hc, hcomm_iff.not.mp hc, ↓reduceDIte]
    have hlen := engelLength_subtype (c := c) G₀ U V
    by_cases hr : 1 ≤ engelLength c U V
    · have hr' : 1 ≤ engelLength c U.1 V.1 := by omega
      simp only [hr, hr', ↓reduceDIte]
      rw [engelX_subtype]
      have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (v : Fin (n₁ + 1) → ℤ),
          engelX U.1 V.1 n₁ v = engelX U.1 V.1 n₂ (v ∘ Fin.cast (by omega)) := by
        rintro n₁ _ rfl v; rfl
      refine (hcast (engelLength c U V - 1) (engelLength c U.1 V.1 - 1) (by omega) _).trans ?_
      rfl
    · have hr' : ¬ 1 ≤ engelLength c U.1 V.1 := by omega
      simp only [hr, hr', ↓reduceDIte]; rfl

private lemma subgroupH_UV_subtype_le {c : ℕ} {G : Type*} [Group G] (G₀ : Subgroup G) (U V : G₀) :
    (subgroupH_UV c U V).map G₀.subtype ≤ subgroupH_UV c U.1 V.1 := by
  rw [Subgroup.map_le_iff_le_comap]
  unfold subgroupH_UV
  rw [Subgroup.closure_le]
  rintro x (rfl | ⟨h, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · change (terminalEngelShift c U V h).1 ∈ subgroupH_UV c U.1 V.1
    rw [terminalEngelShift_subtype]
    exact Subgroup.subset_closure (Or.inr ⟨_, rfl⟩)

private lemma isNilpotentOfStep_two_of_le_two {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (hc2 : c ≤ 2) : IsNilpotentOfStep 2 G := by
  rcases hG with ⟨hc1, hbot⟩
  have hceq : c = 1 ∨ c = 2 := by omega
  rcases hceq with rfl | rfl
  · refine ⟨by omega, ?_⟩
    rw [Subgroup.lowerCentralSeries_succ, hbot]
    exact Subgroup.commutator_bot_left ⊤
  · exact ⟨by omega, hbot⟩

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
  have hle : abelianPinsker S H e ≤ mX := by
    unfold abelianPinsker
    refine sSup_le ?_
    rintro _ ⟨A, hAm, rfl, -⟩
    exact MeasurableSpace.generateFrom_le (by rintro t rfl; exact hAm)
  have h1 := condExp_of_isTrivialSigmaAlgebraAE hle htriv hg1
  rwa [h0] at h1

private lemma ae_tendsto_sum_finset {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) (F : ι → X → ℕ → ℂ) (L : ι → X → ℂ)
    (h : ∀ i ∈ s, ∀ᵐ x ∂μ, Tendsto (fun N => F i x N) atTop (𝓝 (L i x))) :
    ∀ᵐ x ∂μ, Tendsto (fun N => ∑ i ∈ s, F i x N) atTop (𝓝 (∑ i ∈ s, L i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => by simp
  | @insert i t hi ih =>
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    filter_upwards [h1, h2] with x hx1 hx2
    simpa [Finset.sum_insert hi] using hx1.add hx2

/-! ## Section 4: Corollary 6(b) Bernoulli shift specialization -/

/-- Corollary 6(b) (Bernoulli shift specialization): Unconditional simultaneous-nilsequence
convergence (eq. (14)) for every Bernoulli shift `(Ω^G, ν₀^{⊗G})` of a countable torsion-free
`c`-step nilpotent group `G`. -/
theorem cor_pinsker_b_bernoulli (hHK : HostKraNilsequenceCriterion)
    (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∀ x ∈ subgroupH_UV c (T i) (T j), ∀ y ∈ subgroupH_UV c (T i) (T j), Commute x y) ∨
      (c ≤ 2 ∧
        (let G₀ : Subgroup G := Subgroup.closure (Set.range T)
         let ZG₀ : Subgroup G := G₀ ⊓ Subgroup.centralizer (G₀ : Set G)
         (∀ m : Fin k, T m ∉ Subgroup.center G →
           ∃ H₀ : Subgroup G,
             (H₀ = G₀ ⊓ Subgroup.centralizer ({T m} : Set G) ∨
               ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                 H₀ = Subgroup.closure ({T m} ∪ (ZG₀ : Set G)))) ∧
             (∀ x ∈ H₀, ∀ y ∈ H₀, Commute x y)) ∧
         (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂))))
    (f : Fin k → (G → Ω) → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    let μ := Measure.infinitePi (fun _ : G => ν₀)
    let S := bernoulliMPSystem G Ω ν₀
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) := by
  classical
  let μ := Measure.infinitePi (fun _ : G => ν₀)
  let G₀ : Subgroup G := Subgroup.closure (Set.range T)
  let S₀ := restrictedBernoulliMPSystem G Ω ν₀ G₀
  let T₀ : Fin k → G₀ := fun m => ⟨T m, Subgroup.subset_closure ⟨m, rfl⟩⟩
  have hG₀ : IsNilpotentOfStep c G₀ := subgroup_isNilpotentOfStep hG G₀
  have htf₀ : ∀ g : G₀, g ≠ 1 → ¬ IsOfFinOrder g := fun g hg hfin => by
    apply htf g.1 (fun h1 => hg (Subtype.ext h1))
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    rcases hfin with ⟨n, hn, hpow⟩
    exact ⟨n, hn, by simpa using congrArg Subtype.val hpow⟩
  have hT₀inj : Function.Injective T₀ := fun i j h => hTinj (congrArg Subtype.val h)
  have hT₀ne : ∀ m, T₀ m ≠ 1 := fun m h => hTne m (congrArg Subtype.val h)
  let Sgen₀ : Finset G₀ :=
    Finset.univ.image T₀ ∪ Finset.univ.image (fun m => (T₀ m)⁻¹)
  have hSgen₀ : IsSymmetricGenSet Sgen₀ := by
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · rcases Finset.mem_image.mp hg1 with ⟨m, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
      · rcases Finset.mem_image.mp hg2 with ⟨m, _, rfl⟩
        rw [inv_inv]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
    · rw [eq_top_iff]
      intro x _
      have hx_cl : x.1 ∈ Subgroup.closure (Set.range T) := x.2
      refine Subgroup.closure_induction
        (p := fun g _ => ∀ hg : g ∈ G₀, (⟨g, hg⟩ : G₀) ∈ Subgroup.closure (Sgen₀ : Set G₀))
        ?_ ?_ ?_ ?_ hx_cl x.2
      · rintro _ ⟨m, rfl⟩ _
        exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)))
      · intro _; exact Subgroup.one_mem _
      · intro a b ha hb iha ihb hab
        have ha' : a ∈ G₀ := ha
        have hb' : b ∈ G₀ := hb
        exact Subgroup.mul_mem _ (iha ha') (ihb hb')
      · intro a ha iha hinv
        have ha' : a ∈ G₀ := ha
        exact Subgroup.inv_mem _ (iha ha')
  have hFG_all : ∀ H : Subgroup G₀, Subgroup.FG H :=
    (NilpotentGowers.Proofs.lem_malcev_a hG₀ Sgen₀ hSgen₀).1
  have horb_eq : ∀ (g : Fin k → (G → Ω) → ℂ) (x : G → Ω),
      orbitProd (bernoulliMPSystem G Ω ν₀) T g x = orbitProd S₀ T₀ g x := fun g x => by
    ext n; unfold orbitProd; rfl
  -- Instantiated half-space Theorem 5(b) helpers
  have hHalfI : ThmHalfSpaceBCaseIType :=
    thm_halfspace_b_caseI_of
      NilpotentGowers.Proofs.thm_engel_a
      NilpotentGowers.Proofs.thm_engel_b
      NilpotentGowers.Proofs.Gowers.lem_gowers_b
      NilpotentGowers.Proofs.Gowers.lem_gowers_c
      NilpotentGowers.Proofs.Gowers.lem_gowers_d
      NilpotentGowers.Proofs.lem_smallval_a
      NilpotentGowers.Proofs.lem_malcev_b_engel
  have hHalfII : ThmHalfSpaceBCaseIIType :=
    thm_halfspace_b_caseII_of
      NilpotentGowers.Proofs.TwoStepPET.thm_2step
      NilpotentGowers.Proofs.Gowers.lem_gowers_b
      NilpotentGowers.Proofs.Gowers.lem_gowers_c
      NilpotentGowers.Proofs.Gowers.lem_gowers_d
      NilpotentGowers.Proofs.lem_smallval_a
  rcases hcases with ⟨hk2, habI⟩ | ⟨hc2, hnonC, huniqC⟩
  · -- Case I (`k = 2`): directly invoke `cor_pinsker_b_of` on `(G₀, S₀, T₀)`
    have hcases₀ :
        (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
          ∃ (d : ℕ) (e : subgroupH_UV c (T₀ i) (T₀ j) ≃* Multiplicative (Fin d → ℤ) × PUnit.{1}),
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S₀ (subgroupH_UV c (T₀ i) (T₀ j)) e)) := by
      refine ⟨hk2, fun i j hij => ?_⟩
      have hab₀ : ∀ x ∈ subgroupH_UV c (T₀ i) (T₀ j), ∀ y ∈ subgroupH_UV c (T₀ i) (T₀ j),
          Commute x y := by
        intro x hx y hy
        apply Subtype.ext
        exact habI i j hij x.1 (subgroupH_UV_subtype_le G₀ (T₀ i) (T₀ j) ⟨x, hx, rfl⟩)
          y.1 (subgroupH_UV_subtype_le G₀ (T₀ i) (T₀ j) ⟨y, hy, rfl⟩)
      have hne₀ : ∃ g ∈ subgroupH_UV c (T₀ i) (T₀ j), g ≠ 1 :=
        ⟨T₀ i, Subgroup.subset_closure (Or.inl rfl), hT₀ne i⟩
      obtain ⟨d, hd, ⟨e⟩⟩ := fg_torsionFree_abelian_equiv htf₀ _ (hFG_all _) hab₀ hne₀
      exact ⟨d, e, bernoulli_restricted_pinsker_trivial ν₀ G₀ _ hd e⟩
    have hres := cor_pinsker_b_of.{_, _, 0, 0, 0} hHalfI hHalfII NilpotentGowers.Proofs.Gowers.lem_gowers_b
      hHK hLeib hG₀ htf₀ S₀ hk T₀ hT₀inj hT₀ne (Or.inl hcases₀) f hfm hfb
    filter_upwards [hres] with x hx d₀ ψ hψ
    rw [horb_eq]
    exact hx d₀ ψ hψ
  · -- Case II (`c ≤ 2`): multilinear centering expansion over `A : Finset (Fin k)`
    have hG₀2 : IsNilpotentOfStep 2 G₀ := isNilpotentOfStep_two_of_le_two hG₀ hc2
    let μ_m : Fin k → ℂ := fun m => ∫ y, f m y ∂μ
    let g_m : Fin k → (G → Ω) → ℂ := fun m x => f m x - μ_m m
    have hgm_meas : ∀ m, Measurable (g_m m) := fun m => (hfm m).sub measurable_const
    have hgm_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖g_m m x‖ ≤ C := fun m => by
      obtain ⟨C, hC⟩ := hfb m
      exact ⟨C + ‖μ_m m‖, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) le_rfl)⟩
    have hfm_int : ∀ m, Integrable (f m) μ := fun m => by
      obtain ⟨C, hC⟩ := hfb m
      exact Integrable.of_bound (hfm m).aestronglyMeasurable C (Eventually.of_forall hC)
    let f_A : Finset (Fin k) → Fin k → (G → Ω) → ℂ := fun A m x =>
      if m ∈ A then g_m m x else μ_m m
    have hfA_meas : ∀ A m, Measurable (f_A A m) := fun A m => by
      dsimp only [f_A]; split_ifs; exacts [hgm_meas m, measurable_const]
    have hfA_bdd : ∀ A m, ∃ C : ℝ, ∀ x, ‖f_A A m x‖ ≤ C := fun A m => by
      dsimp only [f_A]; split_ifs
      · exact hgm_bdd m
      · exact ⟨‖μ_m m‖, fun _ => le_rfl⟩
    -- Single-slot vanishing for any `m` with `T m ∈ Subgroup.center G` or `k = 1`
    have hsingle_vanish : ∀ (m₀ : Fin k) (c₀ : ℂ),
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (fun n => c₀ * g_m m₀ (S₀.act ((T₀ m₀) ^ n) x))) atTop (𝓝 0) := by
      intro m₀ c₀
      obtain ⟨eZ⟩ := zpowers_equiv_int (htf₀ (T₀ m₀) (hT₀ne m₀))
      have htrivZ : IsTrivialSigmaAlgebraAE μ
          (abelianPinsker S₀ (Subgroup.zpowers (T₀ m₀)) eZ) :=
        bernoulli_restricted_pinsker_trivial ν₀ G₀ (Subgroup.zpowers (T₀ m₀)) (by omega) eZ
      have hH_eq : subgroupH_UV 2 (T₀ m₀) 1 = Subgroup.zpowers (T₀ m₀) := by
        unfold subgroupH_UV
        have hcomm1 : Commute (T₀ m₀) 1 := Commute.one_right _
        have hr1 : engelLength 2 (T₀ m₀) 1 = 1 := by unfold engelLength; simp [hcomm1]
        apply le_antisymm
        · rw [Subgroup.closure_le]
          rintro x (rfl | ⟨h, rfl⟩)
          · exact Subgroup.mem_zpowers (T₀ m₀)
          · unfold terminalEngelShift
            simp only [hcomm1, ↓reduceDIte, inv_one, mul_one]
            exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers (T₀ m₀)) _
        · rw [Subgroup.zpowers_le]
          exact Subgroup.subset_closure (Or.inl rfl)
      let eH : subgroupH_UV 2 (T₀ m₀) 1 ≃* Multiplicative (Fin 1 → ℤ) × PUnit.{1} :=
        (MulEquiv.subgroupCongr hH_eq).trans eZ
      have htrivH : IsTrivialSigmaAlgebraAE μ
          (abelianPinsker S₀ (subgroupH_UV 2 (T₀ m₀) 1) eH) :=
        bernoulli_restricted_pinsker_trivial ν₀ G₀ (subgroupH_UV 2 (T₀ m₀) 1) (by omega) eH
      have hUinf : ¬ IsOfFinOrder (T₀ m₀) := htf₀ (T₀ m₀) (hT₀ne m₀)
      have hyinf : ∃ h₀ : Fin (engelLength 2 (T₀ m₀) 1) → ℤ,
          ¬ IsOfFinOrder (terminalEngelShift 2 (T₀ m₀) 1 h₀) := by
        have hcomm1 : Commute (T₀ m₀) 1 := Commute.one_right _
        refine ⟨fun _ => 1, ?_⟩
        unfold terminalEngelShift
        simp only [hcomm1, ↓reduceDIte, inv_one, mul_one, zpow_one]
        exact hUinf
      have hcond0 : μ[g_m m₀ | abelianPinsker S₀ (subgroupH_UV 2 (T₀ m₀) 1) eH] =ᵐ[μ] 0 :=
        condExp_sub_mean_eq_zero_of_trivial_pinsker S₀ _ eH htrivH (hfm_int m₀)
      have hcor := (cor_pinsker_a_caseI_of hHalfI NilpotentGowers.Proofs.Gowers.lem_gowers_b
        hG₀2 S₀ (T₀ m₀) 1 (hT₀ne m₀) (hT₀ne m₀) eH hUinf hyinf).2
        (g_m m₀) (fun _ => c₀) (hgm_meas m₀) measurable_const (hgm_bdd m₀)
        ⟨‖c₀‖, fun _ => le_rfl⟩ hcond0 |>.2.1 hHK
      filter_upwards [hcor] with x hx d₀ ψ hψ
      have hfun_eq : (fun n : ℤ => c₀ * g_m m₀ (S₀.act ((T₀ m₀) ^ n) x)) =
          fun n : ℤ => g_m m₀ (S₀.act ((T₀ m₀) ^ n) x) * c₀ := by
        funext n; ring
      rw [hfun_eq]
      exact hx d₀ ψ hψ
    -- Every nonempty subset `A ⊆ Fin k` has a.e. simultaneous nilsequence vanishing
    have hnonempty_vanish : ∀ A : Finset (Fin k), A.Nonempty →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A A) x)) atTop (𝓝 0) := by
      intro A hAne
      by_cases hex_nc : ∃ l ∈ A, T l ∉ Subgroup.center G
      · rcases hex_nc with ⟨l, hlA, hl_nc⟩
        by_cases hk1 : k = 1
        · subst hk1
          have hA_eq : A = {l} := by
            ext m; simp [Subsingleton.elim m l, hlA]
          have hres := hsingle_vanish l 1
          filter_upwards [hres] with x hx d₀ ψ hψ
          have horb1 : orbitProd S₀ T₀ (f_A A) x =
              fun n => (1 : ℂ) * g_m l (S₀.act ((T₀ l) ^ n) x) := by
            ext n; unfold orbitProd
            rw [Finset.univ_unique, Finset.prod_singleton]
            have h0l : (default : Fin 1) = l := Subsingleton.elim _ _
            rw [h0l]; simp [f_A, hlA]
          rw [horb1]; exact hx d₀ ψ hψ
        · have hk2 : 2 ≤ k := by omega
          rcases hnonC l hl_nc with ⟨H₀, hH₀_def, hH₀_ab⟩
          let H : Subgroup G₀ := H₀.subgroupOf G₀
          have hH_def : H = Subgroup.centralizer ({T₀ l} : Set G₀) ∨
              ((∀ m : Fin k, m ≠ l → ¬ Commute (T₀ l) (T₀ m)) ∧
                H = Subgroup.closure ({T₀ l} ∪ (Subgroup.center G₀ : Set G₀))) := by
            rcases hH₀_def with rfl | ⟨hnoC, rfl⟩
            · left
              ext ⟨x, hx⟩
              simp only [H, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
                Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
              exact ⟨fun h => Subtype.ext h.2, fun h => ⟨hx, congrArg Subtype.val h⟩⟩
            · right
              refine ⟨fun m hml hc => hnoC m hml (congrArg Subtype.val hc), ?_⟩
              let ZG₀ : Subgroup G := G₀ ⊓ Subgroup.centralizer (G₀ : Set G)
              have hZG₀_eq : ZG₀.subgroupOf G₀ = Subgroup.center G₀ := by
                ext ⟨x, hx⟩
                simp only [ZG₀, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
                  Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
                exact ⟨fun h y => Subtype.ext (h.2 y.1 y.2),
                  fun h => ⟨hx, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩⟩
              have hcl_le : Subgroup.closure ({T l} ∪ (ZG₀ : Set G)) ≤ G₀ := by
                rw [Subgroup.closure_le]
                rintro y (rfl | hy)
                · exact Subgroup.subset_closure ⟨l, rfl⟩
                · exact hy.1
              apply le_antisymm
              · intro x hx
                change x.1 ∈ Subgroup.closure ({T l} ∪ (ZG₀ : Set G)) at hx
                refine Subgroup.closure_induction
                  (p := fun g _ => ∀ hg : g ∈ G₀,
                    (⟨g, hg⟩ : G₀) ∈ Subgroup.closure ({T₀ l} ∪ (Subgroup.center G₀ : Set G₀)))
                  ?_ ?_ ?_ ?_ hx x.2
                · rintro g (rfl | hgZ) hg
                  · exact Subgroup.subset_closure (Or.inl rfl)
                  · refine Subgroup.subset_closure (Or.inr ?_)
                    rw [← hZG₀_eq]; exact hgZ
                · intro _; exact Subgroup.one_mem _
                · intro a b ha hb iha ihb _
                  exact Subgroup.mul_mem _ (iha (hcl_le ha)) (ihb (hcl_le hb))
                · intro a ha iha _
                  exact Subgroup.inv_mem _ (iha (hcl_le ha))
              · rw [Subgroup.closure_le]
                rintro x (rfl | hxZ)
                · exact Subgroup.subset_closure (Or.inl rfl)
                · rw [← hZG₀_eq] at hxZ
                  exact Subgroup.subset_closure (Or.inr hxZ)
          have hH_ab : ∀ x ∈ H, ∀ y ∈ H, Commute x y := fun x hx y hy =>
            Subtype.ext (hH₀_ab x.1 hx y.1 hy)
          have hTl_H : T₀ l ∈ H := by
            rcases hH_def with h1 | ⟨_, h2⟩
            · rw [h1, Subgroup.mem_centralizer_iff]; intro g hg
              rw [Set.mem_singleton_iff.mp hg]
            · rw [h2]; exact Subgroup.subset_closure (Or.inl rfl)
          obtain ⟨d, hd, ⟨eH⟩⟩ := fg_torsionFree_abelian_equiv htf₀ H (hFG_all H) hH_ab
            ⟨T₀ l, hTl_H, hT₀ne l⟩
          have htrivH : IsTrivialSigmaAlgebraAE μ (abelianPinsker S₀ H eH) :=
            bernoulli_restricted_pinsker_trivial ν₀ G₀ H hd eH
          have hcond0 : μ[f_A A l | abelianPinsker S₀ H eH] =ᵐ[μ] 0 := by
            have heq : f_A A l = g_m l := by funext x; simp [f_A, hlA]
            rw [heq]
            exact condExp_sub_mean_eq_zero_of_trivial_pinsker S₀ H eH htrivH (hfm_int l)
          have hTlinf : ¬ IsOfFinOrder (T₀ l) := htf₀ (T₀ l) (hT₀ne l)
          have hCinf : ∀ m : Fin k, m ≠ l → Commute (T₀ l) (T₀ m) →
              ¬ IsOfFinOrder (T₀ l * (T₀ m)⁻¹) := fun m hml _ =>
            htf₀ _ (fun h1 => hml (hT₀inj (mul_inv_eq_one.mp h1)).symm)
          have hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T₀ l) (T₀ m) →
              ¬ IsOfFinOrder ⁅T₀ l, T₀ m⁆ := fun m _ hnc =>
            htf₀ _ (fun h1 => hnc (commutatorElement_eq_one_iff_commute.mp h1))
          exact (cor_pinsker_a_caseII_of hHalfII NilpotentGowers.Proofs.Gowers.lem_gowers_b
            hG₀2 S₀ hk2 T₀ hT₀inj l (hT₀ne l) H hH_def eH hTlinf hCinf hNinf).2
            (f_A A) (hfA_meas A) (hfA_bdd A) hcond0 |>.2.1 hHK
      · -- Every `m ∈ A` is central in `G`, so `A = {m₀}` is a singleton!
        push Not at hex_nc
        rcases hAne with ⟨m₀, hm₀A⟩
        have hA_eq : A = {m₀} := by
          ext m
          simp only [Finset.mem_singleton]
          exact ⟨fun hmA => huniqC m m₀ (hex_nc m hmA) (hex_nc m₀ hm₀A), fun h => h ▸ hm₀A⟩
        let c₀ : ℂ := ∏ m ∈ Finset.univ.erase m₀, μ_m m
        have hres := hsingle_vanish m₀ c₀
        filter_upwards [hres] with x hx d₀ ψ hψ
        have horb_s : orbitProd S₀ T₀ (f_A A) x =
            fun n => c₀ * g_m m₀ (S₀.act ((T₀ m₀) ^ n) x) := by
          ext n; unfold orbitProd
          rw [← Finset.prod_erase_mul (s := Finset.univ)
            (f := fun m => f_A A m (S₀.act ((T₀ m) ^ n) x)) (Finset.mem_univ m₀)]
          congr 1
          · refine Finset.prod_congr rfl fun m hm => ?_
            have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
            simp [f_A, hA_eq, hne]
          · simp [f_A, hm₀A]
        rw [horb_s]; exact hx d₀ ψ hψ
    -- Combine all `2^k` terms via multilinearity
    have hnonempty_all :
        ∀ᵐ x ∂μ, ∀ A ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
            Tendsto (fun N => weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A A) x)) atTop (𝓝 0) := by
      rw [ae_all_iff]
      intro A
      by_cases hA : A ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅
      · filter_upwards [hnonempty_vanish A (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA).1)]
          with x hx _
        exact hx
      · exact Eventually.of_forall fun _ h => False.elim (hA h)
    filter_upwards [hnonempty_all] with x hx d₀ ψ hψ
    rcases hLeib d₀ ψ hψ with ⟨L, hL⟩
    refine ⟨L, hL, ?_⟩
    -- Expand `orbitProd S₀ T₀ f x n = ∑ A, orbitProd S₀ T₀ (f_A A) x n`
    have hexpand : ∀ n : ℤ,
        orbitProd S₀ T₀ f x n = ∑ A : Finset (Fin k), orbitProd S₀ T₀ (f_A A) x n := by
      intro n
      unfold orbitProd
      have hsplit : ∀ m : Fin k, f m (S₀.act ((T₀ m) ^ n) x) =
          g_m m (S₀.act ((T₀ m) ^ n) x) + μ_m m := fun m => by dsimp [g_m]; ring
      simp_rw [hsplit]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ => ?_
      have h1 : (∏ i ∈ A, g_m i (S₀.act ((T₀ i) ^ n) x)) =
          ∏ i ∈ A, f_A A i (S₀.act ((T₀ i) ^ n) x) :=
        Finset.prod_congr rfl fun i hi => by simp [f_A, hi]
      have h2 : (∏ i ∈ Finset.univ \ A, μ_m i) =
          ∏ i ∈ Finset.univ \ A, f_A A i (S₀.act ((T₀ i) ^ n) x) :=
        Finset.prod_congr rfl fun i hi => by
          have hnot : i ∉ A := (Finset.mem_sdiff.mp hi).2
          simp [f_A, hnot]
      rw [h1, h2, ← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ A)]
    have havg_eq : (fun N : ℕ => weightedErgAvg N ψ (orbitProd (bernoulliMPSystem G Ω ν₀) T f x)) =
        fun N : ℕ => ∑ A : Finset (Fin k), weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A A) x) := by
      funext N
      rw [horb_eq]
      unfold weightedErgAvg
      simp_rw [hexpand, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [havg_eq]
    have hterm_tendsto : ∀ A : Finset (Fin k),
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A A) x)) atTop
          (𝓝 (if A = ∅ then (∏ m : Fin k, μ_m m) * L else 0)) := by
      intro A
      by_cases hA0 : A = ∅
      · subst hA0
        simp only [↓reduceIte]
        have heq0 : (fun N => weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A ∅) x)) =
            fun N => (∏ m : Fin k, μ_m m) * ergAvg N ψ := by
          funext N
          unfold weightedErgAvg ergAvg orbitProd
          simp only [f_A, Finset.notMem_empty, ↓reduceIte]
          rw [← Finset.sum_mul]
          ring
        rw [heq0]
        exact hL.const_mul _
      · simp only [hA0, ↓reduceIte]
        exact hx A (Finset.mem_erase.mpr ⟨hA0, Finset.mem_univ A⟩) d₀ ψ hψ
    have hsum_finset : ∀ (s : Finset (Finset (Fin k))),
        Tendsto (fun N => ∑ A ∈ s, weightedErgAvg N ψ (orbitProd S₀ T₀ (f_A A) x)) atTop
          (𝓝 (∑ A ∈ s, if A = ∅ then (∏ m : Fin k, μ_m m) * L else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A s hA ih =>
        simpa [Finset.sum_insert hA] using (hterm_tendsto A).add ih
    simpa [Finset.sum_ite_eq'] using hsum_finset Finset.univ

end NilpotentGowers.Proofs.BernoulliPinsker
