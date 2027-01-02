-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Witnesses
@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.MixingSharpness

/-! ## Section 1: Elementary polynomial-phase invariance and basic Gowers norm identities -/

theorem ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

theorem ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

theorem conjPow_mul (k : ℕ) (z₁ z₂ : ℂ) :
    conjPow k (z₁ * z₂) = conjPow k z₁ * conjPow k z₂ := by
  unfold conjPow
  split_ifs <;> simp

theorem norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

theorem conjPow_ofReal (k : ℕ) (r : ℝ) : conjPow k (r : ℂ) = (r : ℂ) := by
  unfold conjPow
  split_ifs <;> simp

theorem conjPow_ePhase (k : ℕ) (t : ℝ) :
    conjPow k (ePhase t) = ePhase ((-1 : ℝ) ^ k * t) := by
  unfold conjPow ePhase
  by_cases hk : Even k
  · simp [hk, hk.neg_one_pow]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    simp only [hk, ↓reduceIte, hodd.neg_one_pow, neg_one_mul, Complex.ofReal_neg]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem prod_ePhase {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ePhase (f i)) = ePhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ePhase_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ePhase_add, ih]

theorem bitWeight_eq_sum {q : ℕ} (ω : Fin q → Bool) :
    bitWeight ω = ∑ i : Fin q, if ω i = true then 1 else 0 := by
  rw [bitWeight, Finset.card_filter]

theorem bitWeight_cons {q : ℕ} (b : Bool) (ω : Fin q → Bool) :
    bitWeight (Fin.cons b ω) = (if b = true then 1 else 0) + bitWeight ω := by
  rw [bitWeight_eq_sum, Fin.sum_univ_succ, bitWeight_eq_sum]
  rfl

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem poly_sum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (Q : Polynomial ℝ) :
    (∑ i ∈ s, f i).comp Q = ∑ i ∈ s, (f i).comp Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

private theorem poly_shift_diff_coeff_zero {q : ℕ} (P : Polynomial ℝ)
    (hP : ∀ k, q + 1 ≤ k → P.coeff k = 0) (c : ℝ) :
    ∀ k, q ≤ k → (P - P.comp (Polynomial.X + Polynomial.C c)).coeff k = 0 := by
  have hP_sum : P = ∑ j ∈ Finset.range (q + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    ext n
    rw [poly_coeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < q + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
    · rw [Finset.sum_eq_zero]
      · exact hP n (by omega)
      · intro j hj
        have hjn : ¬ (n = j) := by
          have := Finset.mem_range.mp hj
          omega
        simp [hjn]
  intro k hk
  have hQ : P - P.comp (Polynomial.X + Polynomial.C c) =
      ∑ j ∈ Finset.range (q + 1),
        Polynomial.C (P.coeff j) * (Polynomial.X ^ j - (Polynomial.X + Polynomial.C c) ^ j) := by
    conv_lhs => rw [hP_sum]
    rw [poly_sum_comp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hQ, poly_coeff_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  suffices hpow : ((Polynomial.X + Polynomial.C c) ^ j).coeff k = if k = j then 1 else 0 by
    rw [hpow, sub_self, mul_zero]
  rw [add_pow, poly_coeff_sum]
  have hterm : ∀ m ∈ Finset.range (j + 1),
      (Polynomial.X ^ m * Polynomial.C c ^ (j - m) * (j.choose m : Polynomial ℝ)).coeff k =
        if k = m then c ^ (j - m) * (j.choose m : ℝ) else 0 := by
    intro m _
    have heq : Polynomial.X ^ m * Polynomial.C c ^ (j - m) * (j.choose m : Polynomial ℝ) =
        Polynomial.C (c ^ (j - m) * (j.choose m : ℝ)) * Polynomial.X ^ m := by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, mul_comm (Polynomial.X ^ m),
        ← Polynomial.C_mul]
    rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkj : k = j
  · subst hkj
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk'
  · simp only [hkj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have hkm : k ≠ m := by omega
    simp [hkm]

/-- Alternating Boolean-cube sum of a real polynomial of degree `< q` vanishes identically. -/
theorem poly_alt_sum_eq_zero :
    ∀ (q : ℕ) (P : Polynomial ℝ), (∀ k, q ≤ k → P.coeff k = 0) →
      ∀ (x : ℝ) (y : Fin q → ℝ),
        (∑ ω : Fin q → Bool,
          (-1 : ℝ) ^ (bitWeight ω) *
            P.eval (x + ∑ i : Fin q, if ω i then y i else 0)) = 0
  | 0, P, hP, _, _ => by
    have hP0 : P = 0 := by
      ext k
      exact hP k (Nat.zero_le k)
    simp [hP0]
  | q + 1, P, hP, x, y => by
    let e : Bool × (Fin q → Bool) ≃ (Fin (q + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (q + 1) => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hbool : ∀ (f : Bool → ℝ), (∑ b : Bool, f b) = f false + f true := by
      intro f
      simp [add_comm]
    rw [hbool, ← Finset.sum_add_distrib]
    let Q : Polynomial ℝ := P - P.comp (Polynomial.X + Polynomial.C (y 0))
    have hQ : ∀ k, q ≤ k → Q.coeff k = 0 := poly_shift_diff_coeff_zero P hP (y 0)
    have hcongr : ∀ ω₀ : Fin q → Bool,
        (-1 : ℝ) ^ bitWeight (e (false, ω₀)) *
            P.eval (x + ∑ i : Fin (q + 1), if e (false, ω₀) i then y i else 0) +
          (-1 : ℝ) ^ bitWeight (e (true, ω₀)) *
            P.eval (x + ∑ i : Fin (q + 1), if e (true, ω₀) i then y i else 0) =
          (-1 : ℝ) ^ bitWeight ω₀ *
            Q.eval (x + ∑ i : Fin q, if ω₀ i then y i.succ else 0) := by
      intro ω₀
      have he_false : e (false, ω₀) = Fin.cons (α := fun _ => Bool) false ω₀ := rfl
      have he_true : e (true, ω₀) = Fin.cons (α := fun _ => Bool) true ω₀ := rfl
      rw [he_false, he_true, bitWeight_cons false ω₀, bitWeight_cons true ω₀,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, zero_add,
        pow_add, pow_one, Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have harg : x + (y 0 + ∑ i : Fin q, if ω₀ i = true then y i.succ else 0) =
          x + ∑ i : Fin q, (if ω₀ i = true then y i.succ else 0) + y 0 := by ring
      rw [harg]
      ring
    simp_rw [hcongr]
    exact poly_alt_sum_eq_zero q Q hQ x (fun i => y i.succ)

/-- Multiplying a sequence by a polynomial phase `e(P(n))` with `deg(P) < q` (`q ≥ 1`)
leaves `gowersPow q N` unchanged. -/
theorem gowersPow_mul_ePhase_poly {q : ℕ} (_hq : 1 ≤ q) (N : ℕ)
    (P : Polynomial ℝ) (hdeg : P.natDegree < q) (a : ℤ → ℂ) :
    gowersPow q N (fun n => ePhase (P.eval (n : ℝ)) * a n) = gowersPow q N a := by
  unfold gowersPow gowersInner
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro v _
  have hon : ∀ m : ℤ,
      onInterval N (fun k => ePhase (P.eval (k : ℝ)) * a k) m =
        ePhase (P.eval (m : ℝ)) * onInterval N a m := by
    intro m
    unfold onInterval
    split_ifs <;> simp
  simp_rw [hon, conjPow_mul, Finset.prod_mul_distrib, conjPow_ePhase, prod_ePhase]
  have hPcoeff : ∀ k, q ≤ k → P.coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hk)
  have hsum :
      (∑ ω : Fin q → Bool,
        (-1 : ℝ) ^ bitWeight ω * P.eval (((n + bitDot ω v : ℤ) : ℝ))) = 0 := by
    have hcast : ∀ ω : Fin q → Bool,
        (((n + bitDot ω v : ℤ) : ℝ)) =
          (n : ℝ) + ∑ i : Fin q, if ω i then (v i : ℝ) else 0 := by
      intro ω
      unfold bitDot
      push_cast
      rfl
    simp_rw [hcast]
    exact poly_alt_sum_eq_zero q P hPcoeff (n : ℝ) (fun i => (v i : ℝ))
  rw [hsum, ePhase_zero, one_mul]

/-- Multiplying a sequence by a polynomial phase `e(P(n))` with `deg(P) < q` (`q ≥ 1`)
leaves `gowersNorm q N` unchanged. -/
theorem gowersNorm_mul_ePhase_poly {q : ℕ} (hq : 1 ≤ q) (N : ℕ)
    (P : Polynomial ℝ) (hdeg : P.natDegree < q) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => ePhase (P.eval (n : ℝ)) * a n) = gowersNorm q N a := by
  unfold gowersNorm
  rw [gowersPow_mul_ePhase_poly hq N P hdeg a]

theorem gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  exact Real.rpow_nonneg (le_max_left 0 _) _

/-- Exact identity `gowersNorm 1 N a = ‖ergAvg N a‖` for `N ≥ 1`. -/
theorem gowersNorm_one_eq_norm_ergAvg {N : ℕ} (_hN : 1 ≤ N) (a : ℤ → ℂ) :
    gowersNorm 1 N a = ‖ergAvg N a‖ := by
  have hpow : gowersPow 1 N a = (((‖ergAvg N a‖ ^ 2 : ℝ)) : ℂ) := by
    unfold gowersPow gowersInner
    have hprod : ∀ (n : ℤ) (_hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ))
        (v : Fin 1 → ℤ),
        (∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
          a n * starRingEnd ℂ (onInterval N a (n + v 0)) := by
      intro n hn v
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Equiv.prod_comp e]
      simp only [Fintype.prod_bool]
      have hf0 : bitWeight (e false) = 0 := by decide
      have hf1 : bitWeight (e true) = 1 := by decide
      have hd0 : bitDot (e false) v = 0 := by simp [e, bitDot]
      have hd1 : bitDot (e true) v = v 0 := by simp [e, bitDot]
      rw [hf0, hf1, hd0, hd1, add_zero]
      have hna : onInterval N a n = a n := by
        unfold onInterval
        rw [Finset.mem_Icc] at hn
        simp [hn]
      rw [hna]
      have hc0 : conjPow 0 (a n) = a n := by simp [conjPow]
      have hc1 : conjPow 1 (onInterval N a (n + v 0)) = starRingEnd ℂ (onInterval N a (n + v 0)) := by
        unfold conjPow; norm_num
      rw [hc0, hc1, mul_comm]
    have hsum_v : ∀ (n : ℤ) (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        (∑ v ∈ Fintype.piFinset (fun _ : Fin 1 => symBox N),
          ∏ ω : Fin 1 → Bool, conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
          a n * starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m) := by
      intro n hn
      rw [Finset.sum_congr rfl (fun v _ => hprod n hn v), ← Finset.mul_sum, map_sum]
      congr 1
      let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun k _ => k, fun k₁ k₂ h => congrFun h 0⟩
      have hpi : Fintype.piFinset (fun _ : Fin 1 => symBox N) = (symBox N).map emb := by
        ext v
        simp only [Fintype.mem_piFinset, Finset.mem_map]
        constructor
        · intro hv
          refine ⟨v 0, hv 0, ?_⟩
          ext i; rw [Fin.eq_zero i]; rfl
        · rintro ⟨k, hk, rfl⟩ _
          exact hk
      rw [hpi, Finset.sum_map]
      have hemb : ∀ k : ℤ, emb k 0 = k := fun _ => rfl
      simp_rw [hemb]
      have hfilt : (∑ k ∈ symBox N, starRingEnd ℂ (onInterval N a (n + k))) =
          ∑ k ∈ (symBox N).filter (fun k => 1 ≤ n + k ∧ n + k ≤ (N : ℤ)),
            starRingEnd ℂ (a (n + k)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        unfold onInterval
        split_ifs <;> simp
      rw [hfilt]
      rw [Finset.mem_Icc] at hn
      symm
      refine Finset.sum_bij (fun m _ => m - n) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, symBox, Finset.mem_Ioo]
        omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter] at hk
        exact ⟨n + k, Finset.mem_Icc.mpr hk.2, by ring⟩
      · intro m _; congr 2; ring
    rw [Finset.sum_congr rfl hsum_v, ← Finset.sum_mul]
    unfold ergAvg
    set Ssum : ℂ := ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n
    have hconjN : starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
    have hnorm : ((N : ℂ)⁻¹ * Ssum) * starRingEnd ℂ ((N : ℂ)⁻¹ * Ssum) =
        (((‖(N : ℂ)⁻¹ * Ssum‖ ^ 2 : ℝ)) : ℂ) := by
      simpa using Complex.mul_conj' ((N : ℂ)⁻¹ * Ssum)
    rw [← hnorm, map_mul, hconjN]
    ring
  unfold gowersNorm
  rw [hpow, Complex.ofReal_re, max_eq_right (sq_nonneg _)]
  change (‖ergAvg N a‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖ergAvg N a‖
  rw [← Real.rpow_natCast (‖ergAvg N a‖) 2, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem gowersNorm_one_weighted_eq_norm {N : ℕ} (hN : 1 ≤ N) (w a : ℤ → ℂ) :
    gowersNorm 1 N (fun n => w n * a n) = ‖weightedErgAvg N w a‖ := by
  rw [gowersNorm_one_eq_norm_ergAvg hN]
  rfl

/-- Positive-homogeneity of `gowersNorm q N` for `q ≥ 1`. -/
theorem gowersNorm_const_mul {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (c : ℂ) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => c * a n) = ‖c‖ * gowersNorm q N a := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m + 1 := ⟨q - 1, by omega⟩
  have hprod_c : (∏ ω : Fin (m + 1) → Bool, conjPow (bitWeight ω) c) =
      (((‖c‖ ^ (2 ^ (m + 1)) : ℝ)) : ℂ) := by
    let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Finset.prod_comm]
    have hbool : ∀ ω₀ : Fin m → Bool,
        (∏ b : Bool, conjPow (bitWeight (e (b, ω₀))) c) = (((‖c‖ ^ 2 : ℝ)) : ℂ) := by
      intro ω₀
      simp only [Fintype.prod_bool]
      have he_false : e (false, ω₀) = Fin.cons (α := fun _ => Bool) false ω₀ := rfl
      have he_true : e (true, ω₀) = Fin.cons (α := fun _ => Bool) true ω₀ := rfl
      rw [he_true, he_false, bitWeight_cons true ω₀, bitWeight_cons false ω₀]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      unfold conjPow
      by_cases hw : Even (bitWeight ω₀)
      · have h1 : ¬ Even (1 + bitWeight ω₀) := by
          rw [add_comm, Nat.even_add_one, not_not]
          exact hw
        simp only [hw, h1, ↓reduceIte]
        rw [mul_comm]
        simpa using Complex.mul_conj' c
      · have h1 : Even (1 + bitWeight ω₀) := by
          rw [add_comm, Nat.even_add_one]
          exact hw
        simp only [hw, h1, ↓reduceIte]
        simpa using Complex.mul_conj' c
    simp_rw [hbool]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← Complex.ofReal_pow, ← pow_mul, ← pow_succ']
  have hpow : gowersPow (m + 1) N (fun n => c * a n) =
      (((‖c‖ ^ (2 ^ (m + 1)) : ℝ)) : ℂ) * gowersPow (m + 1) N a := by
    unfold gowersPow gowersInner
    have hon : ∀ k : ℤ, onInterval N (fun n => c * a n) k = c * onInterval N a k := by
      intro k; unfold onInterval; split_ifs
      · rfl
      · rw [mul_zero]
    simp_rw [hon, conjPow_mul, Finset.prod_mul_distrib, hprod_c]
    simp_rw [← Finset.mul_sum]
    ring
  unfold gowersNorm
  rw [hpow, Complex.re_ofReal_mul]
  have hc_nonneg : 0 ≤ ‖c‖ ^ (2 ^ (m + 1)) := pow_nonneg (norm_nonneg c) _
  have hmax : max 0 (‖c‖ ^ (2 ^ (m + 1)) * (gowersPow (m + 1) N a).re) =
      ‖c‖ ^ (2 ^ (m + 1)) * max 0 (gowersPow (m + 1) N a).re := by
    conv_lhs => rw [← mul_zero (‖c‖ ^ (2 ^ (m + 1)))]
    rw [← mul_max_of_nonneg _ _ hc_nonneg]
  rw [hmax, Real.mul_rpow hc_nonneg (le_max_left 0 _)]
  congr 1
  rw [← Real.rpow_natCast ‖c‖ (2 ^ (m + 1)), ← Real.rpow_mul (norm_nonneg c)]
  have h2ne : ((2 ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel h2ne, Real.rpow_one]

/-- Iterated Gowers monotonicity: `‖b‖_{U^q} ≤ 2^{d/4} ‖b‖_{U^{q+d}}` for `q ≥ 1`. -/
theorem gowersNorm_le_add_of_mono {N q : ℕ} (hq : 1 ≤ q)
    (hmono : ∀ (r : ℕ), 1 ≤ r → ∀ (b : ℤ → ℂ),
      gowersNorm r N b ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (r + 1) N b)
    (d : ℕ) (b : ℤ → ℂ) :
    gowersNorm q N b ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d * gowersNorm (q + d) N b := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 := hmono (q + d) (by omega) b
    have hpos : 0 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by positivity
    calc gowersNorm q N b
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d * gowersNorm (q + d) N b := ih
      _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d *
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + d + 1) N b) :=
          mul_le_mul_of_nonneg_left h2 hpos
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (d + 1) * gowersNorm (q + (d + 1)) N b := by
          rw [pow_succ, ← add_assoc]; ring

/-- Iterated Gowers monotonicity combined with polynomial-phase invariance bounds any
polynomial-phase weighted average by `2^{deg(P)/4} ‖a‖_{U^{deg(P)+1}}`. -/
theorem weightedErgAvg_ePhase_poly_le {N : ℕ} (hN : 1 ≤ N)
    (hmono : ∀ (q : ℕ), 1 ≤ q → ∀ (b : ℤ → ℂ),
      gowersNorm q N b ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N b)
    (P : Polynomial ℝ) (a : ℤ → ℂ) :
    ‖weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ))) a‖ ≤
      ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree * gowersNorm (P.natDegree + 1) N a := by
  rw [← gowersNorm_one_weighted_eq_norm hN]
  calc gowersNorm 1 N (fun n => ePhase (P.eval (n : ℝ)) * a n)
      ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree *
          gowersNorm (1 + P.natDegree) N (fun n => ePhase (P.eval (n : ℝ)) * a n) :=
        gowersNorm_le_add_of_mono le_rfl hmono P.natDegree _
    _ = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree * gowersNorm (P.natDegree + 1) N a := by
        rw [Nat.add_comm 1 P.natDegree,
          gowersNorm_mul_ePhase_poly (by omega) N P (Nat.lt_succ_self _) a]

/-- Polynomial-phase weighted ergodic average bound for any `q ≥ 1` with `P.natDegree < q`. -/
theorem weightedErgAvg_ePhase_poly_le_of_lt {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (hmono : ∀ (r : ℕ), 1 ≤ r → ∀ (b : ℤ → ℂ),
      gowersNorm r N b ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (r + 1) N b)
    (P : Polynomial ℝ) (hdeg : P.natDegree < q) (a : ℤ → ℂ) :
    ‖weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ))) a‖ ≤
      ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (q - 1) * gowersNorm q N a := by
  rw [← gowersNorm_one_weighted_eq_norm hN]
  have h1 := gowersNorm_le_add_of_mono (q := 1) le_rfl hmono (q - 1)
    (fun n => ePhase (P.eval (n : ℝ)) * a n)
  have hq_eq : 1 + (q - 1) = q := by omega
  rw [hq_eq, gowersNorm_mul_ePhase_poly hq N P hdeg a] at h1
  exact h1

/-! ## Section 2: Quantitative multiple mixing (Theorem 9(a), Case I) -/

attribute [local instance] MalcevCoords.tor_normal

/-- A map `P : (Fin d → ℤ) → G` has polynomial Mal'cev coordinates modulo `MC.torSub`. -/
def HasMalcevPoly {c d : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (P : (Fin d → ℤ) → G) : Prop :=
  ∀ i : Fin MC.D, ∃ Q : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℤ,
    MvPolynomial.eval (fun j => (x j : ℚ)) Q = (MC.coord (QuotientGroup.mk (P x)) i : ℚ)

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
    (E : (Fin d → ℤ) → ℤ) (QE : MvPolynomial (Fin d) ℚ)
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

private theorem hasMalcevPoly_precomp {c d d' : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) {P : (Fin d' → ℤ) → G} (h : HasMalcevPoly MC P)
    (π : Fin d' → Fin d) :
    HasMalcevPoly MC (fun x : Fin d → ℤ => P (fun j => x (π j))) := by
  choose Q hQ using h
  intro i
  refine ⟨MvPolynomial.aeval (fun j => MvPolynomial.X (π j)) (Q i), fun x => ?_⟩
  rw [mvEval_aeval]
  simp only [MvPolynomial.eval_X]
  exact hQ i (fun j => x (π j))

private theorem hasMalcevPoly_engelX {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (U V : G) :
    ∀ j : ℕ, HasMalcevPoly MC (engelX U V j)
  | 0 => by
    change HasMalcevPoly MC (fun h => V ^ (-(h 0)))
    exact hasMalcevPoly_zpow MC (hasMalcevPoly_const MC V) (fun h => -(h 0))
      (-MvPolynomial.X 0) (fun _ => by simp)
  | j + 1 => by
    have ih := hasMalcevPoly_engelX MC U V j
    have hA : HasMalcevPoly MC (fun h : Fin (j + 1 + 1) → ℤ =>
        U ^ (h ⟨j + 1, Nat.lt_succ_self _⟩)) :=
      hasMalcevPoly_zpow MC (hasMalcevPoly_const MC U)
        (fun h => h ⟨j + 1, Nat.lt_succ_self _⟩)
        (MvPolynomial.X ⟨j + 1, Nat.lt_succ_self _⟩) (fun _ => by simp)
    have hB : HasMalcevPoly MC (fun h : Fin (j + 1 + 1) → ℤ =>
        engelX U V j (fun i => h i.castSucc)) :=
      hasMalcevPoly_precomp MC ih Fin.castSucc
    have hcomm : engelX U V (j + 1) =
        (fun h => (U ^ (h ⟨j + 1, Nat.lt_succ_self _⟩) * engelX U V j (fun i => h i.castSucc)) *
          (U ^ (h ⟨j + 1, Nat.lt_succ_self _⟩))⁻¹ *
          (engelX U V j (fun i => h i.castSucc))⁻¹) := by
      funext h
      simp [engelX, commutatorElement_def]
    rw [hcomm]
    exact hasMalcevPoly_mul MC
      (hasMalcevPoly_mul MC (hasMalcevPoly_mul MC hA hB) (hasMalcevPoly_inv MC hA))
      (hasMalcevPoly_inv MC hB)

private theorem hasMalcevPoly_terminalEngelShift {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (U V : G) :
    HasMalcevPoly MC (terminalEngelShift c U V) := by
  classical
  by_cases hcomm : Commute U V
  · have heq : terminalEngelShift c U V =
        fun h => (U * V⁻¹) ^ (h ⟨0, by unfold engelLength; simp [hcomm]⟩) := by
      funext h; unfold terminalEngelShift; simp [hcomm]
    rw [heq]
    exact hasMalcevPoly_zpow MC (hasMalcevPoly_const MC (U * V⁻¹))
      (fun h => h ⟨0, by unfold engelLength; simp [hcomm]⟩)
      (MvPolynomial.X ⟨0, by unfold engelLength; simp [hcomm]⟩) (fun _ => by simp)
  · by_cases hr : 1 ≤ engelLength c U V
    · have heq : terminalEngelShift c U V =
          fun h => engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (by omega)) := by
        funext h; unfold terminalEngelShift; simp [hcomm, hr]
      rw [heq]
      exact hasMalcevPoly_precomp MC
        (hasMalcevPoly_engelX MC U V (engelLength c U V - 1)) (Fin.cast (by omega))
    · have heq : terminalEngelShift c U V = fun _ => 1 := by
        funext h; unfold terminalEngelShift; simp [hcomm, hr]
      rw [heq]
      exact hasMalcevPoly_const MC 1

private def projLeft {m r : ℕ} (x : Fin (m + r) → ℤ) : Fin m → ℤ :=
  fun i => x (Fin.castAdd r i)

private def projRight {m r : ℕ} (x : Fin (m + r) → ℤ) : Fin r → ℤ :=
  fun j => x (Fin.natAdd m j)

private def pairVec {m r : ℕ} (v : Fin m → ℤ) (h : Fin r → ℤ) : Fin (m + r) → ℤ :=
  fun k => if hk : (k : ℕ) < m then v ⟨k, hk⟩ else h ⟨(k : ℕ) - m, by omega⟩

private theorem projLeft_pairVec {m r : ℕ} (v : Fin m → ℤ) (h : Fin r → ℤ) :
    projLeft (pairVec v h) = v := by
  funext i
  simp [projLeft, pairVec, i.isLt]

private theorem projRight_pairVec {m r : ℕ} (v : Fin m → ℤ) (h : Fin r → ℤ) :
    projRight (pairVec v h) = h := by
  funext j
  unfold projRight pairVec
  have hnot : ¬ (m + (j : ℕ) < m) := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  apply Fin.ext
  simp

private theorem pairVec_proj {m r : ℕ} (x : Fin (m + r) → ℤ) :
    pairVec (projLeft x) (projRight x) = x := by
  funext k
  unfold pairVec projLeft projRight
  by_cases hk : (k : ℕ) < m
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp
    omega

private theorem avgSymBox_nested {m r : ℕ} (N : ℕ)
    (F : (Fin m → ℤ) → (Fin r → ℤ) → ℝ) :
    avgSymBox N (fun v : Fin m → ℤ => avgSymBox N (fun h : Fin r → ℤ => F v h)) =
      avgSymBox N (fun x : Fin (m + r) → ℤ => F (projLeft x) (projRight x)) := by
  unfold avgSymBox
  rw [← Finset.mul_sum, ← mul_assoc]
  have hpow_inv : ((2 * (N : ℝ) - 1) ^ m)⁻¹ * ((2 * (N : ℝ) - 1) ^ r)⁻¹ =
      ((2 * (N : ℝ) - 1) ^ (m + r))⁻¹ := by
    rw [pow_add, mul_inv_rev, mul_comm]
  rw [hpow_inv]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => pairVec p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
    intro k
    unfold pairVec
    split_ifs with hk
    · exact hp.1 ⟨k, hk⟩
    · exact hp.2 ⟨(k : ℕ) - m, by omega⟩
  · rintro ⟨v₁, h₁⟩ _ ⟨v₂, h₂⟩ _ heq
    have hv : v₁ = v₂ := by
      rw [← projLeft_pairVec v₁ h₁, ← projLeft_pairVec v₂ h₂, heq]
    have hh : h₁ = h₂ := by
      rw [← projRight_pairVec v₁ h₁, ← projRight_pairVec v₂ h₂, heq]
    subst hv hh; rfl
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine ⟨⟨projLeft x, projRight x⟩, ?_, pairVec_proj x⟩
    simp only [Finset.mem_sigma, Fintype.mem_piFinset]
    exact ⟨fun i => hx (Fin.castAdd r i), fun j => hx (Fin.natAdd m j)⟩
  · rintro ⟨v, h⟩ _
    rw [projLeft_pairVec, projRight_pairVec]

private def engelVertex {G : Type*} [Group G] (c : ℕ) (U V : G) (s : ℕ)
    (ξ : (Fin (s + 1) → Bool) × Bool)
    (x : Fin ((s + 1) + engelLength c U V) → ℤ) : G :=
  U ^ (bitDot ξ.1 (projLeft x)) *
    (if ξ.2 then terminalEngelShift c U V (projRight x) else 1)

private def engelVertexDiff {G : Type*} [Group G] (c : ℕ) (U V : G) (s : ℕ)
    (ξ ξ' : (Fin (s + 1) → Bool) × Bool)
    (x : Fin ((s + 1) + engelLength c U V) → ℤ) : G :=
  engelVertex c U V s ξ x * (engelVertex c U V s ξ' x)⁻¹

private theorem hasMalcevPoly_engelVertexDiff {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (U V : G) (s : ℕ)
    (ξ ξ' : (Fin (s + 1) → Bool) × Bool) :
    HasMalcevPoly MC (engelVertexDiff c U V s ξ ξ') := by
  have hvert : ∀ η : (Fin (s + 1) → Bool) × Bool, HasMalcevPoly MC (engelVertex c U V s η) := by
    intro η
    have hU_part : HasMalcevPoly MC
        (fun x : Fin ((s + 1) + engelLength c U V) → ℤ => U ^ (bitDot η.1 (projLeft x))) := by
      refine hasMalcevPoly_zpow MC (hasMalcevPoly_const MC U)
        (fun x => bitDot η.1 (projLeft x))
        (∑ i : Fin (s + 1), if η.1 i then MvPolynomial.X (Fin.castAdd (engelLength c U V) i) else 0)
        (fun x => ?_)
      unfold bitDot projLeft
      push_cast
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases η.1 i <;> simp
    have hY_part : HasMalcevPoly MC
        (fun x : Fin ((s + 1) + engelLength c U V) → ℤ =>
          if η.2 then terminalEngelShift c U V (projRight x) else 1) := by
      cases hη2 : η.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hasMalcevPoly_const MC 1
      · simp only [↓reduceIte]
        exact hasMalcevPoly_precomp MC (hasMalcevPoly_terminalEngelShift MC U V)
          (Fin.natAdd (s + 1))
    exact hasMalcevPoly_mul MC hU_part hY_part
  exact hasMalcevPoly_mul MC (hvert ξ) (hasMalcevPoly_inv MC (hvert ξ'))

private theorem engelX_zero {G : Type*} [Group G] (U V : G) :
    ∀ j : ℕ, engelX U V j 0 = 1
  | 0 => by simp [engelX]
  | _ + 1 => by simp [engelX]

private theorem terminalEngelShift_zero {G : Type*} [Group G] (c : ℕ) (U V : G) :
    terminalEngelShift c U V 0 = 1 := by
  classical
  unfold terminalEngelShift
  split_ifs with hcomm hr
  · simp
  · convert engelX_zero U V (engelLength c U V - 1); rfl
  · rfl

private theorem engelVertexDiff_nonconst {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) (U V : G)
    (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (s : ℕ) (ξ ξ' : (Fin (s + 1) → Bool) × Bool) (hne : ξ ≠ ξ') :
    ∃ x y : Fin ((s + 1) + engelLength c U V) → ℤ,
      QuotientGroup.mk (s := MC.torSub) (engelVertexDiff c U V s ξ ξ' x) ≠
        QuotientGroup.mk (s := MC.torSub) (engelVertexDiff c U V s ξ ξ' y) := by
  have hy0 : engelVertexDiff c U V s ξ ξ' (pairVec 0 0) = 1 := by
    unfold engelVertexDiff engelVertex
    rw [projLeft_pairVec, projRight_pairVec, terminalEngelShift_zero]
    have hb1 : bitDot ξ.1 0 = 0 := by simp [bitDot]
    have hb2 : bitDot ξ'.1 0 = 0 := by simp [bitDot]
    simp [hb1, hb2]
  suffices hex : ∃ x : Fin ((s + 1) + engelLength c U V) → ℤ,
      ¬ IsOfFinOrder (engelVertexDiff c U V s ξ ξ' x) by
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, pairVec 0 0, ?_⟩
    rw [hy0]
    intro heq
    have hmem : engelVertexDiff c U V s ξ ξ' x ∈ MC.torSub := by
      simpa using QuotientGroup.eq.mp heq.symm
    have hmem' : engelVertexDiff c U V s ξ ξ' x ∈ (MC.torSub : Set G) := hmem
    rw [MC.tor_carrier] at hmem'
    exact hx hmem'
  by_cases h1 : ξ.1 = ξ'.1
  · have h2 : ξ.2 ≠ ξ'.2 := fun h => hne (Prod.ext h1 h)
    obtain ⟨h₀, hh₀⟩ := hy
    refine ⟨pairVec 0 h₀, ?_⟩
    unfold engelVertexDiff engelVertex
    rw [projLeft_pairVec, projRight_pairVec]
    have hb1 : bitDot ξ.1 0 = 0 := by simp [bitDot]
    have hb2 : bitDot ξ'.1 0 = 0 := by simp [bitDot]
    rw [hb1, hb2, zpow_zero, one_mul, one_mul]
    cases hξ : ξ.2 <;> cases hξ' : ξ'.2
    · exact absurd (hξ.trans hξ'.symm) h2
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rwa [isOfFinOrder_inv_iff]
    · simp only [↓reduceIte, Bool.false_eq_true, inv_one, mul_one]
      exact hh₀
    · exact absurd (hξ.trans hξ'.symm) h2
  · have hex_i : ∃ i₀ : Fin (s + 1), ξ.1 i₀ ≠ ξ'.1 i₀ := by
      by_contra hall
      exact h1 (funext fun i => Classical.not_not.mp fun hne_i => hall ⟨i, hne_i⟩)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let v₀ : Fin (s + 1) → ℤ := fun i => if i = i₀ then 1 else 0
    refine ⟨pairVec v₀ 0, ?_⟩
    unfold engelVertexDiff engelVertex
    rw [projLeft_pairVec, projRight_pairVec, terminalEngelShift_zero]
    simp only [ite_self, mul_one, ← zpow_neg, ← zpow_add]
    have hdot : ∀ ω : Fin (s + 1) → Bool, bitDot ω v₀ = if ω i₀ then 1 else 0 := by
      intro ω
      unfold bitDot v₀
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hdot ξ.1, hdot ξ'.1]
    cases hξ : ξ.1 i₀ <;> cases hξ' : ξ'.1 i₀
    · exact absurd (hξ.trans hξ'.symm) hi₀
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, zpow_neg, zpow_one]
      rwa [isOfFinOrder_inv_iff]
    · simp only [↓reduceIte, Bool.false_eq_true, neg_zero, add_zero, zpow_one]
      exact hU
    · exact absurd (hξ.trans hξ'.symm) hi₀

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
        have hle1 : a / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) hs.le
        have hpos1 : 0 < a / (a + b) := div_pos hap hs
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos1 hle1 hp1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
        have hle1 : b / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) hs.le
        have hpos1 : 0 < b / (a + b) := div_pos hbp hs
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos1 hle1 hp1
      have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
        have h11 : 1 = a / (a + b) + b / (a + b) := by
          rw [← add_div, div_self hs.ne']
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := h11
          _ ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := add_le_add h1 h2
          _ = a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := by
              rw [Real.div_rpow ha hs.le, Real.div_rpow hb hs.le]
          _ = (a ^ p + b ^ p) / (a + b) ^ p := by rw [add_div]
      have hmul := (le_div_iff₀ hsp).mp hsum
      linarith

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

private theorem measurable_gowersNorm_orbit {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (U V : G)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂) (q N : ℕ) :
    Measurable (fun x => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) := by
  have hterm : ∀ m : ℤ,
      Measurable (fun x => onInterval N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) m) := by
    intro m
    unfold onInterval
    split_ifs
    · exact (hf₁m.comp (S.mp (U ^ m)).measurable).mul (hf₂m.comp (S.mp (V ^ m)).measurable)
    · exact measurable_const
  have hconj : ∀ (k : ℕ) {g : X → ℂ}, Measurable g → Measurable (fun x => conjPow k (g x)) := by
    intro k g hg
    unfold conjPow
    split_ifs
    · exact hg
    · exact Complex.continuous_conj.measurable.comp hg
  have hpow : Measurable (fun x =>
      gowersPow q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) := by
    unfold gowersPow gowersInner
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun n _ => ?_
    refine Finset.measurable_sum _ fun v _ => ?_
    exact Finset.measurable_prod _ fun ω _ => hconj _ (hterm (n + bitDot ω v))
  unfold gowersNorm
  exact ((continuous_const.max Complex.continuous_re).measurable.comp hpow).pow_const _

private theorem measurable_weightedErgAvg_orbit {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (U V : G)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (w : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x =>
      weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) := by
  unfold weightedErgAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun n _ => ?_
  exact ((hf₁m.comp (S.mp (U ^ n)).measurable).mul (hf₂m.comp (S.mp (V ^ n)).measurable)).const_mul _

private theorem gowersNorm_trivial_bound (q N : ℕ) (M : ℝ) (hM : 0 ≤ M) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) := by
  unfold gowersNorm
  have hN_case : N = 0 ∨ 1 ≤ N := by omega
  rcases hN_case with rfl | hN1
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
                    rw [norm_conjPow]
                    unfold onInterval
                    split_ifs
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
                      rw [Fintype.card_piFinset_const]
                      push_cast
                      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ q
                      have hs : (symBox N).card = 2 * N - 1 := by
                        unfold symBox; rw [Int.card_Ioo]; omega
                      rw [hs]
                      have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
                      exact_mod_cast this
                    rw [hc1]
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
                    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
            calc ((N : ℝ) ^ (q + 1))⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), _‖
                ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q))) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = ((N : ℝ) ^ q)⁻¹ * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) := by
                  rw [pow_succ', mul_inv_rev, mul_assoc (((N : ℝ) ^ q)⁻¹),
                    inv_mul_cancel_left₀ hN_pos.ne']
              _ ≤ 1 * ((2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN1))
              _ = (2 * (N : ℝ)) ^ q * (1 + M) ^ (2 ^ q) := one_mul _
    have hmax_le : max 0 (gowersPow q N a).re ≤ (1 + (2 * (N : ℝ)) ^ q) * (1 + M) ^ (2 ^ q) := by
      refine max_le (by positivity) (hpow_norm.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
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

private theorem mul_le_one_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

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

/-- Core quantitative decay and lacunary Beppo Levi vanishing for a single element `g₁ ∈ D`. -/
private theorem mixing_single_elem_of.{u₁, u₂}
    (h_engel_a : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-(engelLength c U V : ℤ))))
    (h_engel_b : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))))
    (h_gowers_c : ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
      (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
        gowersNorm q N a ≤
          ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
            2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
      ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
          Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
        Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0)))
    (h_malcev_c : ∀ {c d : ℕ} {G : Type u₁} [Group G], IsNilpotentOfStep c G →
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
          C * (N : ℝ) ^ (-(1 : ℝ) / 2))
    {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (MC : MalcevCoords c G Sgen) (S : MPSystem G X μ)
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (g₁ f₂ : X → ℂ) (hg₁m : Measurable g₁) (hf₂m : Measurable f₂)
    (hg₁b : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) :
    let qMixSingle (s : ℕ) : Prop :=
      ∃ (β C_g : ℝ), (2 : ℝ) ^ (engelLength c U V) < β ∧ 0 < C_g ∧
        ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
          ∀ (Δ : ℕ), 1 ≤ Δ →
            (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
            ∀ (σ : G → Bool),
              ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₁ (S.act g w))) ∂μ‖ ≤
                C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
    (qMixSingle 0 →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ (s : ℕ), qMixSingle s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
        (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := S.isProb
  have hU_ne1 : U ≠ 1 := fun h => hU (h ▸ IsOfFinOrder.one)
  have hUV : U ≠ V := by
    intro hEq
    subst hEq
    obtain ⟨h₀, hh₀⟩ := hy
    have hshift : terminalEngelShift c U U h₀ = 1 := by
      simp [terminalEngelShift]
    exact hh₀ (hshift ▸ IsOfFinOrder.one)
  obtain ⟨C₁_raw, hC₁_raw⟩ := hg₁b
  obtain ⟨C₂_raw, hC₂_raw⟩ := hf₂b
  let M₁ : ℝ := max 1 C₁_raw
  let M₂ : ℝ := max 1 C₂_raw
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁_raw)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂_raw)
  have hM₁_bound : ∀ x, ‖g₁ x‖ ≤ M₁ := fun x => le_trans (hC₁_raw x) (le_max_right 1 C₁_raw)
  have hM₂_bound : ∀ x, ‖f₂ x‖ ≤ M₂ := fun x => le_trans (hC₂_raw x) (le_max_right 1 C₂_raw)
  let g₁' : X → ℂ := fun x => ((M₁⁻¹ : ℝ) : ℂ) * g₁ x
  let f₂' : X → ℂ := fun x => ((M₂⁻¹ : ℝ) : ℂ) * f₂ x
  have hg₁'m : Measurable g₁' := hg₁m.const_mul _
  have hf₂'m : Measurable f₂' := hf₂m.const_mul _
  have hg₁'1 : ∀ x, ‖g₁' x‖ ≤ 1 := by
    intro x
    simp only [g₁', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM₁_pos)]
    exact (inv_mul_le_iff₀ hM₁_pos).mpr (by simpa using hM₁_bound x)
  have hf₂'1 : ∀ x, ‖f₂' x‖ ≤ 1 := by
    intro x
    simp only [f₂', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM₂_pos)]
    exact (inv_mul_le_iff₀ hM₂_pos).mpr (by simpa using hM₂_bound x)
  have hbox_decay : ∀ (s : ℕ),
      (∃ (β C_g : ℝ), (2 : ℝ) ^ (engelLength c U V) < β ∧ 0 < C_g ∧
        ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
          ∀ (Δ : ℕ), 1 ≤ Δ →
            (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
            ∀ (σ : G → Bool),
              ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₁ (S.act g w))) ∂μ‖ ≤
                C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)) →
      ∃ (β C_good C_bad : ℝ),
        (2 : ℝ) ^ (engelLength c U V) < β ∧ 0 < C_good ∧ 0 < C_bad ∧
        ∀ (N : ℕ), 3 ≤ N →
          (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
              ‖engelBoxIntegral S c U V s g₁' v h‖)) ≤
            C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ∧
          (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
              ‖engelBoxIntegral S c U V s g₁' v h‖ ^ 2)) ≤
            C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
    intro s hQMix_s
    classical
    obtain ⟨β, C_g, hβ, hCg_pos, hmix⟩ := hQMix_s
    let r := engelLength c U V
    let d := (s + 1) + r
    let Idx := (Fin (s + 1) → Bool) × Bool
    let pairs : Finset (Idx × Idx) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hpair_mc : ∀ p : Idx × Idx, p ∈ pairs →
        ∃ C_p : ℝ, 0 < C_p ∧ ∀ (N : ℕ), 2 ≤ N →
          (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
            (fun x => (wordLength Sgen (engelVertexDiff c U V s p.1 p.2 x) : ℝ) ≤
              (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) /
              ((2 * (N : ℝ) - 1) ^ d) ≤
            C_p * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact h_malcev_c hG Sgen hSgen MC (engelVertexDiff c U V s p.1 p.2)
        (hasMalcevPoly_engelVertexDiff MC U V s p.1 p.2)
        (engelVertexDiff_nonconst MC U V hU hy s p.1 p.2 hne)
    choose C_pair hC_pair using fun (p : pairs) => hpair_mc p.1 p.2
    let C_bad : ℝ := 1 + ∑ p : pairs, C_pair p
    have hCbad_pos : 0 < C_bad := by
      have : 0 ≤ ∑ p : pairs, C_pair p := Finset.sum_nonneg fun p _ => (hC_pair p).1.le
      linarith
    let θ₀ : ℝ := (1 : ℝ) / (2 * (c : ℝ))
    have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr (by have := hG.1; omega)
    have hθ₀_pos : 0 < θ₀ := by positivity
    let C_good : ℝ := C_g * θ₀ ^ (-β)
    have hCgood_pos : 0 < C_good := mul_pos hCg_pos (Real.rpow_pos_of_pos hθ₀_pos _)
    refine ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, fun N hN3 => ?_⟩
    have hN2 : 2 ≤ N := by omega
    have hbox_pos : 0 < (2 * (N : ℝ) - 1) ^ d := by
      apply pow_pos
      have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
      linarith
    have hbox_le1 : ∀ (v : Fin (s + 1) → ℤ) (h : Fin r → ℤ),
        ‖engelBoxIntegral S c U V s g₁' v h‖ ≤ 1 := by
      intro v h
      unfold engelBoxIntegral
      calc ‖∫ w, (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
            conjPow (bitWeight ω + if ε then 1 else 0)
              (g₁' (S.act (U ^ (bitDot ω v) * (if ε then terminalEngelShift c U V h else 1)) w))) ∂μ‖
          ≤ ∫ w, ‖∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
              conjPow (bitWeight ω + if ε then 1 else 0)
                (g₁' (S.act (U ^ (bitDot ω v) * (if ε then terminalEngelShift c U V h else 1)) w))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun w => ?_)
            dsimp only
            rw [norm_prod]
            refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
            rw [norm_prod]
            refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => ?_
            rw [norm_conjPow]
            exact hg₁'1 _
        _ = 1 := by simp
    let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => symBox N)
    let badSet : Finset (Fin d → ℤ) :=
      B.filter (fun x => ∃ p ∈ pairs,
        (wordLength Sgen (engelVertexDiff c U V s p.1 p.2 x) : ℝ) ≤ (N : ℝ) ^ θ₀)
    have hbad_frac : (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d) ≤
        C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hsub : badSet ⊆ pairs.attach.biUnion (fun p =>
          B.filter (fun x =>
            (wordLength Sgen (engelVertexDiff c U V s p.1.1 p.1.2 x) : ℝ) ≤ (N : ℝ) ^ θ₀)) := by
        intro x hx
        simp only [badSet, Finset.mem_filter] at hx
        obtain ⟨hxB, p, hp, hle⟩ := hx
        rw [Finset.mem_biUnion]
        exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hxB, hle⟩⟩
      have hcard_le : (badSet.card : ℝ) ≤
          ∑ p : pairs, ((B.filter (fun x =>
            (wordLength Sgen (engelVertexDiff c U V s p.1.1 p.1.2 x) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d)
          ≤ (∑ p : pairs, ((B.filter (fun x =>
              (wordLength Sgen (engelVertexDiff c U V s p.1.1 p.1.2 x) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ)) /
              ((2 * (N : ℝ) - 1) ^ d) :=
            div_le_div_of_nonneg_right hcard_le hbox_pos.le
        _ = ∑ p : pairs, (((B.filter (fun x =>
              (wordLength Sgen (engelVertexDiff c U V s p.1.1 p.1.2 x) : ℝ) ≤ (N : ℝ) ^ θ₀)).card : ℝ) /
              ((2 * (N : ℝ) - 1) ^ d)) := by rw [Finset.sum_div]
        _ ≤ ∑ p : pairs, C_pair p * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
            Finset.sum_le_sum fun p _ => (hC_pair p).2 N hN2
        _ = (∑ p : pairs, C_pair p) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Finset.sum_mul]
        _ ≤ C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp [C_bad]
    have hgood_pt : ∀ x ∈ B, x ∉ badSet →
        ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖ ≤
          C_good * (Real.log (N : ℝ)) ^ (-β) := by
      intro x hxB hxGood
      simp only [badSet, Finset.mem_filter, hxB, true_and, not_exists, not_and, not_le] at hxGood
      let Δ : ℕ := ⌊(N : ℝ) ^ θ₀⌋₊ + 1
      have hΔ1 : 1 ≤ Δ := Nat.le_add_left 1 _
      have hΔ_all : ∀ ξ ξ' : Idx, ξ ≠ ξ' →
          Δ ≤ wordLength Sgen (engelVertex c U V s ξ x * (engelVertex c U V s ξ' x)⁻¹) := by
        intro ξ ξ' hne
        have hgt := hxGood (ξ, ξ') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hnn : 0 ≤ (N : ℝ) ^ θ₀ := by positivity
        exact (Nat.floor_lt hnn).mpr hgt
      have hinj : Function.Injective (fun ξ : Idx => engelVertex c U V s ξ x) := by
        intro ξ ξ' heq
        dsimp only at heq
        by_contra hne
        have hle := hΔ_all ξ ξ' hne
        change Δ ≤ wordLength Sgen (engelVertex c U V s ξ x * (engelVertex c U V s ξ' x)⁻¹) at hle
        rw [heq, mul_inv_cancel, wordLength_one] at hle
        omega
      let Fset : Finset G := Finset.univ.image (fun ξ : Idx => engelVertex c U V s ξ x)
      have hFcard : Fset.card = 2 ^ (s + 2) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        ring
      have hFsep : ∀ g ∈ Fset, ∀ g' ∈ Fset, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹) := by
        intro g hg g' hg' hgg'
        obtain ⟨ξ, _, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨ξ', _, rfl⟩ := Finset.mem_image.mp hg'
        exact hΔ_all ξ ξ' (fun h => hgg' (h ▸ rfl))
      let σ : G → Bool := fun g =>
        if h : ∃ ξ : Idx, engelVertex c U V s ξ x = g then
          let ξ := Classical.choose h
          decide (¬ Even (bitWeight ξ.1 + if ξ.2 then 1 else 0))
        else false
      have hσ_eq : ∀ ξ : Idx,
          σ (engelVertex c U V s ξ x) =
            decide (¬ Even (bitWeight ξ.1 + if ξ.2 then 1 else 0)) := by
        intro ξ
        have hex : ∃ η : Idx, engelVertex c U V s η x = engelVertex c U V s ξ x := ⟨ξ, rfl⟩
        simp only [σ, hex, ↓reduceDIte]
        have hch : Classical.choose hex = ξ := hinj (Classical.choose_spec hex)
        rw [hch]
      have hconj_parity : ∀ (k : ℕ) (z : ℂ),
          conjPow (if decide (¬ Even k) then 1 else 0) z = conjPow k z := by
        intro k z
        by_cases hk : Even k <;> simp [conjPow, hk]
      have hscale : engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x) =
          (((M₁⁻¹ ^ (2 ^ (s + 2)) : ℝ)) : ℂ) *
            ∫ w, (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₁ (S.act g w))) ∂μ := by
        unfold engelBoxIntegral
        have hrew : ∀ w : X,
            (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
              conjPow (bitWeight ω + if ε then 1 else 0)
                (g₁' (S.act (U ^ (bitDot ω (projLeft x)) *
                  (if ε then terminalEngelShift c U V (projRight x) else 1)) w))) =
            (((M₁⁻¹ ^ (2 ^ (s + 2)) : ℝ)) : ℂ) *
              (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₁ (S.act g w))) := by
          intro w
          rw [Finset.prod_image (fun ξ _ ξ' _ h => hinj h)]
          rw [Fintype.prod_prod_type]
          simp_rw [hσ_eq, hconj_parity]
          have hpull : ∀ (ω : Fin (s + 1) → Bool) (ε : Bool),
              conjPow (bitWeight ω + if ε then 1 else 0)
                (g₁' (S.act (engelVertex c U V s (ω, ε) x) w)) =
              ((M₁⁻¹ : ℝ) : ℂ) *
                conjPow (bitWeight ω + if ε then 1 else 0)
                  (g₁ (S.act (engelVertex c U V s (ω, ε) x) w)) := by
            intro ω ε
            simp only [g₁', conjPow_mul, conjPow_ofReal]
          have hinner : ∀ (ω : Fin (s + 1) → Bool) (ε : Bool),
              U ^ (bitDot ω (projLeft x)) *
                (if ε then terminalEngelShift c U V (projRight x) else 1) =
                engelVertex c U V s (ω, ε) x := fun _ _ => rfl
          have hcb : Fintype.card Bool = 2 := rfl
          simp_rw [hinner, hpull, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, hcb]
          push_cast
          congr 1
          rw [← pow_mul, mul_comm 2 (2 ^ (s + 1))]
          rfl
        simp_rw [hrew]
        exact integral_const_mul _ _
      have hM₁_inv_le1 : M₁⁻¹ ^ (2 ^ (s + 2)) ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr hM₁_pos.le) (inv_le_one_of_one_le₀ (le_max_left 1 C₁_raw))
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hM₁_pos.le) _)]
      have hβ_pos : 0 < β := lt_trans (by positivity) hβ
      calc M₁⁻¹ ^ (2 ^ (s + 2)) *
            ‖∫ w, (∏ g ∈ Fset, conjPow (if σ g then 1 else 0) (g₁ (S.act g w))) ∂μ‖
          ≤ 1 * (C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)) :=
            mul_le_mul hM₁_inv_le1 (hmix Fset hFcard Δ hΔ1 hFsep σ) (norm_nonneg _) zero_le_one
        _ = C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β) := one_mul _
        _ ≤ C_good * (Real.log (N : ℝ)) ^ (-β) := by
            have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
              have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
              linarith
            have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
            have hΔ_ge : (N : ℝ) ^ θ₀ ≤ 2 + (Δ : ℝ) := by
              have hlt : (N : ℝ) ^ θ₀ < (⌊(N : ℝ) ^ θ₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              have hcast : (Δ : ℝ) = (⌊(N : ℝ) ^ θ₀⌋₊ : ℝ) + 1 := by simp [Δ]
              linarith
            have hlog_ge : θ₀ * Real.log (N : ℝ) ≤ Real.log (2 + (Δ : ℝ)) := by
              rw [← Real.log_rpow (by linarith : (0 : ℝ) < (N : ℝ))]
              exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hΔ_ge
            have hrpow : (Real.log (2 + (Δ : ℝ))) ^ (-β) ≤
                (θ₀ * Real.log (N : ℝ)) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hθ₀_pos hlogN_pos) hlog_ge (by linarith)
            calc C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
                ≤ C_g * (θ₀ * Real.log (N : ℝ)) ^ (-β) :=
                  mul_le_mul_of_nonneg_left hrpow hCg_pos.le
              _ = C_good * (Real.log (N : ℝ)) ^ (-β) := by
                  rw [Real.mul_rpow hθ₀_pos.le hlogN_pos.le]
                  simp only [C_good]; ring
    have hBcard : (B.card : ℝ) = (2 * (N : ℝ) - 1) ^ d := by
      have hsym : (symBox N).card = 2 * N - 1 := by
        unfold symBox
        rw [Int.card_Ioo]
        omega
      rw [Fintype.card_piFinset_const, hsym]
      push_cast
      have h1 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h1]
    constructor
    · rw [avgSymBox_nested]
      unfold avgSymBox
      have hsum_split :
          (∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖) ≤
            (B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1 := by
        calc (∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖)
            ≤ ∑ x ∈ B, (if x ∈ badSet then (1 : ℝ) else C_good * (Real.log (N : ℝ)) ^ (-β)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              split_ifs with hbad
              · exact hbox_le1 _ _
              · exact hgood_pt x hx hbad
          _ ≤ ∑ x ∈ B, (C_good * (Real.log (N : ℝ)) ^ (-β) + if x ∈ badSet then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hnn : 0 ≤ C_good * (Real.log (N : ℝ)) ^ (-β) :=
                mul_nonneg hCgood_pos.le
                  (Real.rpow_nonneg (Real.log_nonneg (by have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3; linarith)) _)
              split_ifs <;> linarith
          _ = (B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
              have hfilt : B.filter (fun x => x ∈ badSet) = badSet := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
              rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      calc ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
            ∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖
          ≤ ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
              ((B.card : ℝ) * (C_good * (Real.log (N : ℝ)) ^ (-β)) + (badSet.card : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hbox_pos.le)
        _ = C_good * (Real.log (N : ℝ)) ^ (-β) + (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d) := by
            rw [hBcard, mul_add, inv_mul_cancel_left₀ hbox_pos.ne', mul_one, div_eq_inv_mul]
        _ ≤ C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
            add_le_add_right hbad_frac _
    · rw [avgSymBox_nested]
      unfold avgSymBox
      have hsum_split :
          (∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖ ^ 2) ≤
            (B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1 := by
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
          have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
        calc (∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖ ^ 2)
            ≤ ∑ x ∈ B, (if x ∈ badSet then (1 : ℝ) else C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              split_ifs with hbad
              · exact pow_le_one₀ (norm_nonneg _) (hbox_le1 _ _)
              · have h1 := hgood_pt x hx hbad
                calc ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖ ^ 2
                    ≤ (C_good * (Real.log (N : ℝ)) ^ (-β)) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) h1 2
                  _ = C_good ^ 2 * ((Real.log (N : ℝ)) ^ (-β)) ^ (2 : ℕ) := mul_pow _ _ 2
                  _ = C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) := by
                      rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (-β)) 2,
                        ← Real.rpow_mul hlogN_pos.le]
                      congr 2; ring
          _ ≤ ∑ x ∈ B, (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + if x ∈ badSet then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hnn : 0 ≤ C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) := by positivity
              split_ifs <;> linarith
          _ = (B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
              have hfilt : B.filter (fun x => x ∈ badSet) = badSet := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
              rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      calc ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
            ∑ x ∈ B, ‖engelBoxIntegral S c U V s g₁' (projLeft x) (projRight x)‖ ^ 2
          ≤ ((2 * (N : ℝ) - 1) ^ d)⁻¹ *
              ((B.card : ℝ) * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) + (badSet.card : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hbox_pos.le)
        _ = C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + (badSet.card : ℝ) / ((2 * (N : ℝ) - 1) ^ d) := by
            rw [hBcard, mul_add, inv_mul_cancel_left₀ hbox_pos.ne', mul_one, div_eq_inv_mul]
        _ ≤ C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
            add_le_add_right hbad_frac _
  have hlac_summable : ∀ (ρ : ℝ), 1 < ρ → ∀ (γ η C₁ C₂ : ℝ), 1 < γ → 0 < η → 0 ≤ C₁ → 0 ≤ C₂ →
      ∃ J₀ : ℕ, (∀ j, J₀ ≤ j → 3 ≤ ⌊ρ ^ j⌋₊) ∧
        Summable (fun k : ℕ =>
          C₁ * (Real.log (⌊ρ ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ) +
            C₂ * (⌊ρ ^ (k + J₀)⌋₊ : ℝ) ^ (-η)) := by
    intro ρ hρ1 γ η C₁ C₂ hγ1 hη0 hC₁ hC₂
    have hρ0 : 0 < ρ := by linarith
    have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
    obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (Real.log 4 / Real.log ρ + 1)
    have hJ₀_log : Real.log 4 + Real.log ρ < (J₀ : ℝ) * Real.log ρ := by
      have h1 : Real.log 4 / Real.log ρ + 1 < (J₀ : ℝ) := hJ₀
      have h2 := mul_lt_mul_of_pos_right h1 hlogρ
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
    have hfloor3 : ∀ j, J₀ ≤ j → 3 ≤ ⌊ρ ^ j⌋₊ := by
      intro j hj
      exact Nat.le_floor (by have := hρJ₀ j hj; norm_num at *; linarith)
    have hfloor_half : ∀ j, J₀ ≤ j → (ρ ^ j) / 2 ≤ (⌊ρ ^ j⌋₊ : ℝ) := by
      intro j hj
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
          (Real.log_nonneg (by have : 3 ≤ ⌊ρ ^ (k + J₀)⌋₊ := hfloor3 _ (Nat.le_add_left _ _); exact_mod_cast (by omega : 1 ≤ ⌊ρ ^ (k + J₀)⌋₊))) _))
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
        push_cast
        linarith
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
  let RatIn : Type := {ρ : ℚ // 1 < ρ ∧ ρ < 2}
  have : Countable RatIn := Subtype.countable
  constructor
  · intro hq0 w ⟨B_raw, hB_raw⟩
    let B : ℝ := max 1 B_raw
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B_raw)
    let w' : ℤ → ℂ := fun n => ((B⁻¹ : ℝ) : ℂ) * w n
    have hw'1 : ∀ n : ℤ, ‖w' n‖ ≤ 1 := by
      intro n
      simp only [w', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos)]
      exact (inv_mul_le_iff₀ hB_pos).mpr (by rw [mul_one]; exact le_trans (hB_raw n) (le_max_right 1 B_raw))
    obtain ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, hdecay0⟩ := hbox_decay 0 hq0
    let r := engelLength c U V
    let p : ℝ := (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
    have hp_pos : 0 < p := zpow_pos (by norm_num) _
    have hp_le1 : p ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : -((r + 1 : ℕ) : ℤ) ≤ 0)
      simpa only [zpow_zero] using hz
    have hp_eq : p = (2 * (2 : ℝ) ^ r)⁻¹ := by
      simp only [p, zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, mul_comm]
    let γ : ℝ := β / (2 : ℝ) ^ r
    have hγ1 : 1 < γ := (one_lt_div (by positivity)).mpr hβ
    let η : ℝ := p / 2
    have hη0 : 0 < η := by positivity
    have hae_rat : ∀ ρ : RatIn, ∀ᵐ x ∂μ,
        Tendsto (fun j : ℕ => gowersNorm 1 ⌊((ρ.1 : ℚ) : ℝ) ^ j⌋₊
          (fun n => w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)))) atTop (𝓝 0) := by
      intro ⟨ρ, hρ1, hρ2⟩
      have hρ1' : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
      obtain ⟨J₀, hJ₀3, hsum_lac⟩ := hlac_summable (ρ : ℝ) hρ1' γ η
        (2 * (C_good ^ 2) ^ p) (2 * C_bad ^ p) hγ1 hη0 (by positivity) (by positivity)
      let u : ℕ → X → ℝ := fun k x =>
        ‖weightedErgAvg ⌊(ρ : ℝ) ^ (k + J₀)⌋₊ w'
          (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖ ^ 2
      have hu_meas : ∀ k, Measurable (u k) := fun k =>
        ((measurable_weightedErgAvg_orbit S U V g₁' f₂' hg₁'m hf₂'m w' _).norm).pow_const 2
      have hu_nn : ∀ k x, 0 ≤ u k x := fun _ _ => sq_nonneg _
      have hu_bdd : ∀ k x, u k x ≤ 1 := by
        intro k x
        have hN3 := hJ₀3 (k + J₀) (Nat.le_add_left J₀ k)
        have hN1 : 1 ≤ ⌊(ρ : ℝ) ^ (k + J₀)⌋₊ := by omega
        set N := ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
        have hle1 : ‖weightedErgAvg N w'
            (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖ ≤ 1 := by
          unfold weightedErgAvg
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          rw [inv_mul_le_iff₀ hNpos, mul_one]
          calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖
              ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ‖w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [norm_mul (w' n), norm_mul (g₁' _)]
                exact mul_le_one_of_le_one (norm_nonneg _) (hw'1 n)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_le_one_of_le_one (norm_nonneg _) (hg₁'1 _) (norm_nonneg _) (hf₂'1 _))
            _ = (N : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
                have : ((N : ℤ) + 1 - 1).toNat = N := by omega
                rw [this]
        exact pow_le_one₀ (norm_nonneg _) hle1
      have hu_int : ∀ k, Integrable (u k) μ := fun k =>
        Integrable.of_bound (hu_meas k).aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn k x)]; exact hu_bdd k x)
      have hu_int_le : ∀ k, ∫ x, u k x ∂μ ≤
          (2 * (C_good ^ 2) ^ p) * (Real.log (⌊(ρ : ℝ) ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ) +
            (2 * C_bad ^ p) * (⌊(ρ : ℝ) ^ (k + J₀)⌋₊ : ℝ) ^ (-η) := by
        intro k
        set N := ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
        have hN3 : 3 ≤ N := hJ₀3 (k + J₀) (Nat.le_add_left J₀ k)
        have hN1 : 1 ≤ N := by omega
        have heng := h_engel_b hG S U V hU_ne1 hUV g₁' f₂' hg₁'m hf₂'m hg₁'1 hf₂'1 w' hw'1 N hN1
        have hdec := (hdecay0 N hN3).2
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
          have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
        have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
        have havg_nn : 0 ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V 0 g₁' v₁ h‖ ^ 2)) := by
          unfold avgSymBox
          refine mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _)) (Finset.sum_nonneg fun _ _ => ?_)
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
        calc ∫ x, u k x ∂μ
            ≤ 2 * (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V 0 g₁' v₁ h‖ ^ 2))) ^ p := heng
          _ ≤ 2 * (C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β) +
                C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg_nn hdec hp_pos.le) (by norm_num)
          _ ≤ 2 * ((C_good ^ 2 * (Real.log (N : ℝ)) ^ (-2 * β)) ^ p +
                (C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p) :=
              mul_le_mul_of_nonneg_left
                (add_rpow_le_rpow_add
                  (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlogN_pos.le _))
                  (mul_nonneg hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                  hp_pos hp_le1) (by norm_num)
          _ = (2 * (C_good ^ 2) ^ p) * (Real.log (N : ℝ)) ^ (-γ) +
                (2 * C_bad ^ p) * (N : ℝ) ^ (-η) := by
              rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hlogN_pos.le _),
                Real.mul_rpow hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
                ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul (Nat.cast_nonneg N)]
              have he1 : -2 * β * p = -γ := by
                rw [hp_eq]; simp only [γ]; field_simp
              have he2 : -(1 : ℝ) / 2 * p = -η := by simp only [η]; ring
              rw [he1, he2]; ring
      have hu_sum : Summable (fun k => ∫ x, u k x ∂μ) :=
        Summable.of_nonneg_of_le (fun k => integral_nonneg (hu_nn k)) hu_int_le hsum_lac
      have hae_u := ae_tendsto_zero_of_summable_integral hu_meas hu_nn hu_int hu_sum
      filter_upwards [hae_u] with x hx
      have hx_sqrt : Tendsto (fun k => Real.sqrt (u k x)) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hx
      have hx_gn : Tendsto (fun k => gowersNorm 1 ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
          (fun n => w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)))) atTop (𝓝 0) := by
        refine hx_sqrt.congr fun k => ?_
        have hN3 := hJ₀3 (k + J₀) (Nat.le_add_left J₀ k)
        simp only [u, Real.sqrt_sq (norm_nonneg _),
          gowersNorm_one_weighted_eq_norm (by omega : 1 ≤ ⌊(ρ : ℝ) ^ (k + J₀)⌋₊)]
      exact (tendsto_add_atTop_iff_nat J₀).mp hx_gn
    rw [← ae_all_iff] at hae_rat
    filter_upwards [hae_rat] with x hx
    have h1bdd : ∀ n : ℤ, ‖w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖ ≤ 1 := by
      intro n
      rw [norm_mul (w' n), norm_mul (g₁' _)]
      exact mul_le_one_of_le_one (norm_nonneg _) (hw'1 n)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_one_of_le_one (norm_nonneg _) (hg₁'1 _) (norm_nonneg _) (hf₂'1 _))
    have hgn_all : Tendsto (fun N : ℕ => gowersNorm 1 N
        (fun n => w' n * (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)))) atTop (𝓝 0) :=
      (h_gowers_c (q := 1) le_rfl _ h1bdd).2 fun ρ hρ1 hρ2 => hx ⟨ρ, hρ1, hρ2⟩
    have hnorm_w' : Tendsto (fun N : ℕ => ‖weightedErgAvg N w'
        (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))‖) atTop (𝓝 0) := by
      refine hgn_all.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      exact gowersNorm_one_weighted_eq_norm hN1 w' _
    have hw'_zero : Tendsto (fun N : ℕ => weightedErgAvg N w'
        (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_w'
    have hscale_w : ∀ N : ℕ,
        weightedErgAvg N w (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) =
          (((B * M₁ * M₂ : ℝ)) : ℂ) *
            weightedErgAvg N w' (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)) := by
      intro N
      unfold weightedErgAvg
      rw [← mul_assoc, mul_comm (((B * M₁ * M₂ : ℝ)) : ℂ) ((N : ℂ)⁻¹), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [w', g₁', f₂']
      have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
      have hM₁ne : ((M₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₁_pos.ne'
      have hM₂ne : ((M₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₂_pos.ne'
      push_cast
      field_simp
    simp_rw [hscale_w]
    simpa using hw'_zero.const_mul (((B * M₁ * M₂ : ℝ)) : ℂ)
  · intro s hqs
    obtain ⟨β, C_good, C_bad, hβ, hCgood_pos, hCbad_pos, hdecays⟩ := hbox_decay s hqs
    let r := engelLength c U V
    let p : ℝ := (2 : ℝ) ^ (-(r : ℤ))
    have hp_pos : 0 < p := zpow_pos (by norm_num) _
    have hp_le1 : p ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : -(r : ℤ) ≤ 0)
      simpa only [zpow_zero] using hz
    have hp_eq : p = ((2 : ℝ) ^ r)⁻¹ := by simp [p, zpow_neg]
    let γ : ℝ := β / (2 : ℝ) ^ r
    have hγ1 : 1 < γ := (one_lt_div (by positivity)).mpr hβ
    let η : ℝ := p / 2
    have hη0 : 0 < η := by positivity
    have hae_rat : ∀ ρ : RatIn, ∀ᵐ x ∂μ,
        Tendsto (fun j : ℕ => gowersNorm (s + 1) ⌊((ρ.1 : ℚ) : ℝ) ^ j⌋₊
          (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) atTop (𝓝 0) := by
      intro ⟨ρ, hρ1, hρ2⟩
      have hρ1' : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
      obtain ⟨J₀, hJ₀3, hsum_lac⟩ := hlac_summable (ρ : ℝ) hρ1' γ η
        ((2 : ℝ) ^ (s + 2) * C_good ^ p) ((2 : ℝ) ^ (s + 2) * C_bad ^ p)
        hγ1 hη0 (by positivity) (by positivity)
      let u : ℕ → X → ℝ := fun k x =>
        (gowersNorm (s + 1) ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
          (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) ^ (2 ^ (s + 1))
      have hu_meas : ∀ k, Measurable (u k) := fun k =>
        (measurable_gowersNorm_orbit S U V g₁' f₂' hg₁'m hf₂'m (s + 1) _).pow_const _
      have hu_nn : ∀ k x, 0 ≤ u k x := fun _ _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
      have hu_int : ∀ k, Integrable (u k) μ := by
        intro k
        set N := ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
        let B_k : ℝ := ((1 + (2 * (N : ℝ)) ^ (s + 1)) * (1 + 1) ^ (2 ^ (s + 1))) ^ (2 ^ (s + 1))
        refine Integrable.of_bound (hu_meas k).aestronglyMeasurable B_k (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn k x)]
        refine pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) ?_ _
        refine gowersNorm_trivial_bound (s + 1) N 1 zero_le_one _ fun n => ?_
        rw [norm_mul]
        exact mul_le_one_of_le_one (norm_nonneg _) (hg₁'1 _) (norm_nonneg _) (hf₂'1 _)
      have hu_int_le : ∀ k, ∫ x, u k x ∂μ ≤
          ((2 : ℝ) ^ (s + 2) * C_good ^ p) * (Real.log (⌊(ρ : ℝ) ^ (k + J₀)⌋₊ : ℝ)) ^ (-γ) +
            ((2 : ℝ) ^ (s + 2) * C_bad ^ p) * (⌊(ρ : ℝ) ^ (k + J₀)⌋₊ : ℝ) ^ (-η) := by
        intro k
        set N := ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
        have hN3 : 3 ≤ N := hJ₀3 (k + J₀) (Nat.le_add_left J₀ k)
        have hN1 : 1 ≤ N := by omega
        have heng := h_engel_a hG S U V hU_ne1 hUV g₁' f₂' hg₁'m hf₂'m hg₁'1 hf₂'1 s N hN1
        have hdec := (hdecays N hN3).1
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
          have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
        have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
        have havg_nn : 0 ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s g₁' v h‖)) := by
          unfold avgSymBox
          refine mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _)) (Finset.sum_nonneg fun _ _ => ?_)
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h2N1_pos.le _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
        calc ∫ x, u k x ∂μ
            ≤ (2 : ℝ) ^ (s + 2) * (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s g₁' v h‖))) ^ p := heng
          _ ≤ (2 : ℝ) ^ (s + 2) *
                (C_good * (Real.log (N : ℝ)) ^ (-β) + C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg_nn hdec hp_pos.le) (by positivity)
          _ ≤ (2 : ℝ) ^ (s + 2) *
                ((C_good * (Real.log (N : ℝ)) ^ (-β)) ^ p + (C_bad * (N : ℝ) ^ (-(1 : ℝ) / 2)) ^ p) :=
              mul_le_mul_of_nonneg_left
                (add_rpow_le_rpow_add
                  (mul_nonneg hCgood_pos.le (Real.rpow_nonneg hlogN_pos.le _))
                  (mul_nonneg hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                  hp_pos hp_le1) (by positivity)
          _ = ((2 : ℝ) ^ (s + 2) * C_good ^ p) * (Real.log (N : ℝ)) ^ (-γ) +
                ((2 : ℝ) ^ (s + 2) * C_bad ^ p) * (N : ℝ) ^ (-η) := by
              rw [Real.mul_rpow hCgood_pos.le (Real.rpow_nonneg hlogN_pos.le _),
                Real.mul_rpow hCbad_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
                ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul (Nat.cast_nonneg N)]
              have he1 : -β * p = -γ := by
                rw [hp_eq]; simp only [γ]; ring
              have he2 : -(1 : ℝ) / 2 * p = -η := by simp only [η]; ring
              rw [he1, he2]; ring
      have hu_sum : Summable (fun k => ∫ x, u k x ∂μ) :=
        Summable.of_nonneg_of_le (fun k => integral_nonneg (hu_nn k)) hu_int_le hsum_lac
      have hae_u := ae_tendsto_zero_of_summable_integral hu_meas hu_nn hu_int hu_sum
      filter_upwards [hae_u] with x hx
      let e_inv : ℝ := (1 : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ)
      have he_pos : 0 < e_inv := by positivity
      have hx_root : Tendsto (fun k => (u k x) ^ e_inv) atTop (𝓝 0) := by
        have hcont := (Real.continuous_rpow_const he_pos.le).tendsto 0
        rw [Real.zero_rpow he_pos.ne'] at hcont
        exact hcont.comp hx
      have hx_gn : Tendsto (fun k => gowersNorm (s + 1) ⌊(ρ : ℝ) ^ (k + J₀)⌋₊
          (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) atTop (𝓝 0) := by
        refine hx_root.congr fun k => ?_
        simp only [u, e_inv]
        rw [← Real.rpow_natCast _ (2 ^ (s + 1)),
          ← Real.rpow_mul (gowersNorm_nonneg _ _ _),
          mul_one_div_cancel (by positivity), Real.rpow_one]
      exact (tendsto_add_atTop_iff_nat J₀).mp hx_gn
    rw [← ae_all_iff] at hae_rat
    filter_upwards [hae_rat] with x hx
    have h1bdd : ∀ n : ℤ, ‖g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)‖ ≤ 1 := by
      intro n; rw [norm_mul]; exact mul_le_one_of_le_one (norm_nonneg _) (hg₁'1 _) (norm_nonneg _) (hf₂'1 _)
    have hgn_all : Tendsto (fun N : ℕ => gowersNorm (s + 1) N
        (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) atTop (𝓝 0) :=
      (h_gowers_c (by omega) _ h1bdd).2 fun ρ hρ1 hρ2 => hx ⟨ρ, hρ1, hρ2⟩
    have hscale_gn : ∀ N : ℕ,
        gowersNorm (s + 1) N (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) =
          (M₁ * M₂) * gowersNorm (s + 1) N
            (fun n => g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x)) := by
      intro N
      have heq_seq : (fun n : ℤ => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) =
          (fun n : ℤ => (((M₁ * M₂ : ℝ)) : ℂ) *
            (g₁' (S.act (U ^ n) x) * f₂' (S.act (V ^ n) x))) := by
        funext n
        simp only [g₁', f₂']
        have hM₁ne : ((M₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₁_pos.ne'
        have hM₂ne : ((M₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₂_pos.ne'
        push_cast
        field_simp
      rw [congrArg (gowersNorm (s + 1) N) heq_seq, gowersNorm_const_mul (by omega)]
      simp [abs_of_pos hM₁_pos, abs_of_pos hM₂_pos]
    simp_rw [hscale_gn]
    simpa using hgn_all.const_mul (M₁ * M₂)

/-- Theorem 9(a) (Case I, `c`-step pairs) in parallel `_of` form: quantitative multiple mixing
at order `2^{s+2}` with `β > 2^{r(U,V)}` implies fixed bounded-weight a.e. vanishing (`s = 0`),
a.e. Gowers `U^{s+1}` vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase a.e.
vanishing when satisfied for infinitely many `s ≥ 1`. -/
theorem thm_mixing_a_caseI_of.{u₁, u₂}
    (h_engel_a : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-(engelLength c U V : ℤ))))
    (h_engel_b : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))))
    (h_gowers_a : ∀ {N : ℕ}, 1 ≤ N →
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
        (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : (Fin q → Bool) → ℤ → ℂ),
        ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω)) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a b : ℤ → ℂ),
        gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
        gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0) ∧
      (∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ → ℂ),
        gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a))
    (h_gowers_b : ∀ {N q : ℕ}, 1 ≤ N → 1 ≤ q → ∀ {M : ℝ}, 0 ≤ M →
      ∀ (a b : ℤ → ℂ), (∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) →
      gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
      (gowersNorm q N a) ^ (2 ^ q) ≤
        gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
          ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
            (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖))
    (h_gowers_c : ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
      (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
        gowersNorm q N a ≤
          ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
            2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
      ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
          Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
        Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0)))
    (h_malcev_a : ∀ {c : ℕ} {G : Type u₁} [Group G], IsNilpotentOfStep c G →
      ∀ (S : Finset G), IsSymmetricGenSet S →
        (∀ H : Subgroup G, Subgroup.FG H) ∧ Nonempty (MalcevCoords c G S))
    (h_malcev_c : ∀ {c d : ℕ} {G : Type u₁} [Group G], IsNilpotentOfStep c G →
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
          C * (N : ℝ) ^ (-(1 : ℝ) / 2))
    (h_birkhoff : ∀ {X : Type u₂} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      {T : X → X}, MeasurePreserving T μ μ →
      ∀ (f : X → ℝ) (C : ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ C) →
        ∃ f_star : X → ℝ, Measurable f_star ∧ ∫ x, f_star x ∂μ = ∫ x, f x ∂μ ∧
          ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x))
            atTop (𝓝 (f_star x)))
    {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S : MPSystem G X μ)
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (D : Set (X → ℂ))
    (hD_meas : ∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0)
    (hD_dense : ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C)
    (hf₁0 : ∫ x, f₁ x ∂μ = 0) :
    let qMixAt (s : ℕ) : Prop :=
      ∃ β : ℝ, (2 : ℝ) ^ (engelLength c U V) < β ∧
        ∀ f ∈ D, ∃ C_f : ℝ, 0 < C_f ∧
          ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
            ∀ (Δ : ℕ), 1 ≤ Δ →
              (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
              ∀ (σ : G → Bool),
                ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (f (S.act g w))) ∂μ‖ ≤
                  C_f * (Real.log (2 + (Δ : ℝ))) ^ (-β)
    (qMixAt 0 →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ s : ℕ, 1 ≤ s → qMixAt s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    ((∃ᶠ s : ℕ in atTop, qMixAt s) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
        Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) := by
  let qMixAt (s : ℕ) : Prop :=
    ∃ β : ℝ, (2 : ℝ) ^ (engelLength c U V) < β ∧
      ∀ f ∈ D, ∃ C_f : ℝ, 0 < C_f ∧
        ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
          ∀ (Δ : ℕ), 1 ≤ Δ →
            (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
            ∀ (σ : G → Bool),
              ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (f (S.act g w))) ∂μ‖ ≤
                C_f * (Real.log (2 + (Δ : ℝ))) ^ (-β)
  have : IsProbabilityMeasure μ := S.isProb
  obtain ⟨MC⟩ := (h_malcev_a hG Sgen hSgen).2
  have hsingle : ∀ g₁ ∈ D,
      (qMixAt 0 →
        ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
          ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
            (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (s : ℕ), qMixAt s →
        ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
          (fun n => g₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) := by
    intro g₁ hg₁
    obtain ⟨hg₁m, hg₁b, _⟩ := hD_meas g₁ hg₁
    have hms := mixing_single_elem_of h_engel_a h_engel_b h_gowers_c h_malcev_c
      hG Sgen hSgen MC S U V hU hy g₁ f₂ hg₁m hf₂m hg₁b hf₂b
    refine ⟨fun ⟨β, hβ, hDf⟩ => ?_, fun s ⟨β, hβ, hDf⟩ => ?_⟩
    · obtain ⟨C_g, hCg, hbound⟩ := hDf g₁ hg₁
      exact hms.1 ⟨β, C_g, hβ, hCg, hbound⟩
    · obtain ⟨C_g, hCg, hbound⟩ := hDf g₁ hg₁
      exact hms.2 s ⟨β, C_g, hβ, hCg, hbound⟩
  have hlincomb : ∀ (m : ℕ) (cs : Fin m → ℂ) (gs : Fin m → X → ℂ), (∀ i, gs i ∈ D) →
      (Measurable (fun x => ∑ i : Fin m, cs i * gs i x)) ∧
      (∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ x, ‖∑ i : Fin m, cs i * gs i x‖ ≤ M_h) ∧
      (qMixAt 0 →
        ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
          ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
            (fun n => (∑ i : Fin m, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)))
            atTop (𝓝 0)) ∧
      (∀ (s : ℕ), 1 ≤ s → qMixAt s →
        ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
          (fun n => (∑ i : Fin m, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) := by
    intro m cs gs hgs
    have hgm : ∀ i, Measurable (gs i) := fun i => (hD_meas (gs i) (hgs i)).1
    choose C_i hC_i using fun i => (hD_meas (gs i) (hgs i)).2.1
    refine ⟨Finset.measurable_sum _ fun i _ => (hgm i).const_mul (cs i), ?_, ?_, ?_⟩
    · refine ⟨∑ i : Fin m, ‖cs i‖ * max 0 (C_i i),
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (le_max_left 0 _), fun x => ?_⟩
      calc ‖∑ i : Fin m, cs i * gs i x‖
          ≤ ∑ i : Fin m, ‖cs i * gs i x‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ‖cs i‖ * max 0 (C_i i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (le_trans (hC_i i x) (le_max_right 0 _)) (norm_nonneg _)
    · intro hq0 w hw
      have hae_i : ∀ i : Fin m, ∀ᵐ x ∂μ,
          Tendsto (fun N => weightedErgAvg N w
            (fun n => gs i (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) :=
        fun i => (hsingle (gs i) (hgs i)).1 hq0 w hw
      rw [← ae_all_iff] at hae_i
      filter_upwards [hae_i] with x hx
      have hlin_w : ∀ N : ℕ,
          weightedErgAvg N w
            (fun n => (∑ i : Fin m, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)) =
          ∑ i : Fin m, cs i * weightedErgAvg N w
            (fun n => gs i (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) := by
        intro N
        unfold weightedErgAvg
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro n _
        ring
      simp_rw [hlin_w]
      exact tendsto_finset_sum_zero Finset.univ fun i _ => by
        simpa using (hx i).const_mul (cs i)
    · intro s hs1 hqs
      have hae_i : ∀ i : Fin m, ∀ᵐ x ∂μ,
          Tendsto (fun N => gowersNorm (s + 1) N
            (fun n => gs i (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) :=
        fun i => (hsingle (gs i) (hgs i)).2 s hqs
      rw [← ae_all_iff] at hae_i
      filter_upwards [hae_i] with x hx
      have hsum_s : ∀ (S_idx : Finset (Fin m)),
          Tendsto (fun N => gowersNorm (s + 1) N
            (fun n => (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)))
            atTop (𝓝 0) := by
        intro S_idx
        classical
        induction S_idx using Finset.induction_on with
        | empty =>
          have hzero : ∀ N : ℕ,
              gowersNorm (s + 1) N (fun n => (0 : ℂ) * f₂ (S.act (V ^ n) x)) = 0 := by
            intro N
            have := gowersNorm_const_mul (by omega : 1 ≤ s + 1) N 0
              (fun n => f₂ (S.act (V ^ n) x))
            simpa using this
          simp_rw [Finset.sum_empty, hzero]
          exact tendsto_const_nhds
        | @insert j S_idx hj ih =>
          have hterm : Tendsto (fun N =>
              ‖cs j‖ * gowersNorm (s + 1) N
                (fun n => gs j (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) +
              gowersNorm (s + 1) N
                (fun n => (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)))
              atTop (𝓝 0) := by
            simpa using ((hx j).const_mul ‖cs j‖).add ih
          refine squeeze_zero' (Eventually.of_forall fun _ => gowersNorm_nonneg _ _ _) ?_ hterm
          filter_upwards [eventually_ge_atTop 1] with N hN1
          have htri := (h_gowers_a hN1).2.2.1 (s + 1) (by omega)
            (fun n => cs j * (gs j (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
            (fun n => (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x))
          have heq_fn :
              (fun n : ℤ => (∑ i ∈ insert j S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)) =
              (fun n : ℤ => cs j * (gs j (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) +
                (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)) := by
            funext n; rw [Finset.sum_insert hj]; ring
          rw [congrArg (gowersNorm (s + 1) N) heq_fn]
          calc gowersNorm (s + 1) N _
              ≤ gowersNorm (s + 1) N (fun n => cs j * (gs j (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) +
                  gowersNorm (s + 1) N (fun n => (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)) := htri
            _ = ‖cs j‖ * gowersNorm (s + 1) N (fun n => gs j (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) +
                  gowersNorm (s + 1) N (fun n => (∑ i ∈ S_idx, cs i * gs i (S.act (U ^ n) x)) * f₂ (S.act (V ^ n) x)) := by
                rw [gowersNorm_const_mul (by omega)]
      exact hsum_s Finset.univ
  obtain ⟨C₁_raw, hC₁_raw⟩ := hf₁b
  obtain ⟨C₂_raw, hC₂_raw⟩ := hf₂b
  let M₁ : ℝ := max 1 C₁_raw
  let M₂ : ℝ := max 1 C₂_raw
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁_raw)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂_raw)
  have hM₁_bound : ∀ x, ‖f₁ x‖ ≤ M₁ := fun x => le_trans (hC₁_raw x) (le_max_right 1 C₁_raw)
  have hM₂_bound : ∀ x, ‖f₂ x‖ ≤ M₂ := fun x => le_trans (hC₂_raw x) (le_max_right 1 C₂_raw)
  have happrox_ex : ∀ k : ℕ, ∃ (m : ℕ) (cs : Fin m → ℂ) (gs : Fin m → X → ℂ),
      (∀ i, gs i ∈ D) ∧ ∫ x, ‖f₁ x - ∑ i : Fin m, cs i * gs i x‖ ^ 2 ∂μ < ((8 : ℝ) ^ k)⁻¹ :=
    fun k => hD_dense f₁ hf₁m ⟨M₁, hM₁_bound⟩ hf₁0 (((8 : ℝ) ^ k)⁻¹) (by positivity)
  choose m_k cs_k gs_k hgs_k hL2_k using happrox_ex
  let h_k : ℕ → X → ℂ := fun k x => ∑ i : Fin (m_k k), cs_k k i * gs_k k i x
  let e_k : ℕ → X → ℝ := fun k x => ‖f₁ x - h_k k x‖
  have he_prop : ∀ k : ℕ, Measurable (e_k k) ∧ (∃ C_e : ℝ, ∀ x, 0 ≤ e_k k x ∧ e_k k x ≤ C_e) ∧
      Integrable (e_k k) μ ∧ ∫ x, e_k k x ∂μ ≤ 2 * ((2 : ℝ)⁻¹) ^ k := by
    intro k
    obtain ⟨hhm, ⟨Mh, _, hMhb⟩, _, _⟩ := hlincomb (m_k k) (cs_k k) (gs_k k) (hgs_k k)
    have hem : Measurable (e_k k) := (hf₁m.sub hhm).norm
    have heb : ∀ x, 0 ≤ e_k k x ∧ e_k k x ≤ M₁ + Mh := fun x =>
      ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add (hM₁_bound x) (hMhb x))⟩
    have he_int : Integrable (e_k k) μ :=
      Integrable.of_bound hem.aestronglyMeasurable (M₁ + Mh)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (heb x).1]; exact (heb x).2)
    have he2_int : Integrable (fun x => (e_k k x) ^ 2) μ :=
      Integrable.of_bound (hem.pow_const 2).aestronglyMeasurable ((M₁ + Mh) ^ 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (heb x).1 (heb x).2 2)
    have hpt_ineq : ∀ x, e_k k x ≤ (2 : ℝ) ^ k * (e_k k x) ^ 2 + ((2 : ℝ) ^ k)⁻¹ := by
      intro x
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hu : (2 : ℝ) ^ k * e_k k x ≤ ((2 : ℝ) ^ k * e_k k x) ^ 2 + 1 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ k * e_k k x - (1 : ℝ) / 2)]
      calc e_k k x
          = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * e_k k x) := by
            rw [inv_mul_cancel_left₀ h2k_pos.ne']
        _ ≤ ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k * e_k k x) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (2 : ℝ) ^ k * (e_k k x) ^ 2 + ((2 : ℝ) ^ k)⁻¹ := by
            rw [mul_pow, mul_add, mul_one, ← mul_assoc, sq ((2 : ℝ) ^ k),
              inv_mul_cancel_left₀ h2k_pos.ne']
    have hint_le : ∫ x, e_k k x ∂μ ≤ 2 * ((2 : ℝ)⁻¹) ^ k := by
      have hmono := integral_mono he_int
        ((he2_int.const_mul ((2 : ℝ) ^ k)).add (integrable_const (((2 : ℝ) ^ k)⁻¹))) hpt_ineq
      change ∫ x, e_k k x ∂μ ≤
        ∫ x, ((2 : ℝ) ^ k * (e_k k x) ^ 2 + ((2 : ℝ) ^ k)⁻¹) ∂μ at hmono
      rw [integral_add (he2_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const] at hmono
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
      have h8 : (2 : ℝ) ^ k * ((8 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [← inv_pow, ← inv_pow, ← mul_pow]
        have : (2 : ℝ) * (8 : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
        rw [this]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hL2 : ∫ x, (e_k k x) ^ 2 ∂μ ≤ ((8 : ℝ) ^ k)⁻¹ := (hL2_k k).le
      have hprod : (2 : ℝ) ^ k * ∫ x, (e_k k x) ^ 2 ∂μ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        (mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)).trans h8
      calc ∫ x, e_k k x ∂μ
          ≤ (2 : ℝ) ^ k * ∫ x, (e_k k x) ^ 2 ∂μ + ((2 : ℝ) ^ k)⁻¹ := hmono
        _ ≤ ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ k)⁻¹ := add_le_add hprod le_rfl
        _ = 2 * ((2 : ℝ)⁻¹) ^ k := by rw [inv_pow]; ring
    exact ⟨hem, ⟨M₁ + Mh, heb⟩, he_int, hint_le⟩
  have hbirk_ex : ∀ k : ℕ, ∃ e_star : X → ℝ,
      Measurable e_star ∧ ∫ x, e_star x ∂μ = ∫ x, e_k k x ∂μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e_k k ((S.act U)^[n] x))
        atTop (𝓝 (e_star x)) := by
    intro k
    obtain ⟨hem, ⟨Ce, heb⟩, _, _⟩ := he_prop k
    exact h_birkhoff (S.mp U) (e_k k) Ce hem heb
  choose e_star he_star_m he_star_int he_star_ae using hbirk_ex
  have he_star_nn : ∀ k : ℕ, ∀ᵐ x ∂μ, 0 ≤ e_star k x := by
    intro k
    obtain ⟨_, ⟨_, heb⟩, _, _⟩ := he_prop k
    filter_upwards [he_star_ae k] with x hx
    refine ge_of_tendsto' hx fun N => ?_
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (heb _).1)
  have he_star_integrable : ∀ k : ℕ, Integrable (e_star k) μ := by
    intro k
    obtain ⟨_, ⟨Ce, heb⟩, _, _⟩ := he_prop k
    have hae_le : ∀ᵐ x ∂μ, ‖e_star k x‖ ≤ Ce := by
      filter_upwards [he_star_ae k, he_star_nn k] with x hx hnn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine le_of_tendsto hx ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [inv_mul_le_iff₀ hNpos]
      calc (∑ n ∈ Finset.Icc 1 N, e_k k ((S.act U)^[n] x))
          ≤ ∑ _n ∈ Finset.Icc 1 N, Ce := Finset.sum_le_sum fun _ _ => (heb _).2
        _ = (N : ℝ) * Ce := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have : N + 1 - 1 = N := by omega
            rw [this]
    exact Integrable.of_bound (he_star_m k).aestronglyMeasurable Ce hae_le
  let e_star_pos : ℕ → X → ℝ := fun k x => max 0 (e_star k x)
  have hae_estar_zero : ∀ᵐ x ∂μ, Tendsto (fun k => e_star k x) atTop (𝓝 0) := by
    have hpos_ae : ∀ k, e_star_pos k =ᵐ[μ] e_star k := by
      intro k
      filter_upwards [he_star_nn k] with x hx
      exact max_eq_right hx
    have hpos_m : ∀ k, Measurable (e_star_pos k) := fun k =>
      measurable_const.max (he_star_m k)
    have hpos_nn : ∀ k x, 0 ≤ e_star_pos k x := fun _ _ => le_max_left 0 _
    have hpos_int : ∀ k, Integrable (e_star_pos k) μ := fun k =>
      (he_star_integrable k).congr (hpos_ae k).symm
    have hpos_sum : Summable (fun k => ∫ x, e_star_pos k x ∂μ) := by
      have hgeom : Summable (fun k : ℕ => 2 * ((2 : ℝ)⁻¹) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg (hpos_nn k)) (fun k => ?_) hgeom
      rw [integral_congr_ae (hpos_ae k), he_star_int k]
      exact (he_prop k).2.2.2
    have hae_pos := ae_tendsto_zero_of_summable_integral hpos_m hpos_nn hpos_int hpos_sum
    have hae_all_nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ e_star k x := ae_all_iff.mpr he_star_nn
    filter_upwards [hae_pos, hae_all_nn] with x hx hnn
    exact hx.congr fun k => max_eq_right (hnn k)
  have hdiff_sum_le : ∀ (k N : ℕ) (x : X),
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x) -
          h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)‖) ≤
        M₂ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x) := by
    intro k N x
    have hbij : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), e_k k (S.act (U ^ n) x)) =
        ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x) := by
      symm
      refine Finset.sum_bij (fun (m : ℕ) _ => (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; exact Int.ofNat.inj h
      · intro n hn
        rw [Finset.mem_Icc] at hn
        exact ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
      · intro m _; rw [act_zpow_nat_eq_iterate]
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₂_bound _) (norm_nonneg _)
  have hae_birk_all : ∀ᵐ x ∂μ, ∀ k : ℕ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e_k k ((S.act U)^[n] x))
        atTop (𝓝 (e_star k x)) := ae_all_iff.mpr he_star_ae
  have hpart1 : qMixAt 0 →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) := by
    intro hq0 w ⟨B_raw, hB_raw⟩
    let B : ℝ := max 1 B_raw
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B_raw)
    have hB_bound : ∀ n, ‖w n‖ ≤ B := fun n => le_trans (hB_raw n) (le_max_right 1 B_raw)
    have hae_w_hk : ∀ᵐ x ∂μ, ∀ k : ℕ,
        Tendsto (fun N => weightedErgAvg N w
          (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) :=
      ae_all_iff.mpr fun k =>
        (hlincomb (m_k k) (cs_k k) (gs_k k) (hgs_k k)).2.2.1 hq0 w ⟨B_raw, hB_raw⟩
    filter_upwards [hae_w_hk, hae_birk_all, hae_estar_zero] with x hwk hbirk he0
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := B * M₂
    have hK_pos : 0 < K := mul_pos hB_pos hM₂_pos
    obtain ⟨k, hk_ge⟩ := Metric.tendsto_atTop.mp he0 (ε / (3 * K)) (by positivity)
    have hk_mul : K * e_star k x < ε / 3 := by
      have hd : |e_star k x| < ε / (3 * K) := by simpa [Real.dist_eq] using hk_ge k (le_refl k)
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) hd) hK_pos
      field_simp at hlt; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hwk k) (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hbirk k) (ε / (3 * K)) (by positivity)
    refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
    have hN_geN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hN
    have hN_geN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hN
    have hwk_lt : ‖weightedErgAvg N w
        (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ < ε / 3 := by
      simpa [dist_zero_right] using hN₁ N hN_geN₁
    have hbirk_lt : (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x) <
        e_star k x + ε / (3 * K) := by
      have hd := hN₂ N hN_geN₂
      rw [Real.dist_eq] at hd
      exact sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hd)
    have hdiff_w :
        ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) -
          weightedErgAvg N w (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ≤
        K * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x)) := by
      unfold weightedErgAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (w n * (f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) -
              w n * (h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              (B * ‖f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x) -
                h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)‖) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_right (hB_bound n) (norm_nonneg _)
        _ ≤ (N : ℝ)⁻¹ * (B * (M₂ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hdiff_sum_le k N x) hB_pos.le) (by positivity)
        _ = K * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x)) := by
            simp only [K]; ring
    rw [dist_zero_right]
    calc ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖
        ≤ ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)) -
            weightedErgAvg N w (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ +
          ‖weightedErgAvg N w (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ :=
          norm_le_norm_sub_add _ _
      _ < K * (e_star k x + ε / (3 * K)) + ε / 3 :=
          add_lt_add (lt_of_le_of_lt hdiff_w (mul_lt_mul_of_pos_left hbirk_lt hK_pos)) hwk_lt
      _ = K * e_star k x + 2 * ε / 3 := by rw [mul_add]; field_simp; ring
      _ < ε := by linarith
  have hpart2 : ∀ s : ℕ, 1 ≤ s → qMixAt s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) := by
    intro s hs1 hqs
    set q := s + 1
    have hq : 1 ≤ q := by omega
    have hae_gn_hk : ∀ᵐ x ∂μ, ∀ k : ℕ,
        Tendsto (fun N => gowersNorm q N
          (fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) :=
      ae_all_iff.mpr fun k =>
        (hlincomb (m_k k) (cs_k k) (gs_k k) (hgs_k k)).2.2.2 s hs1 hqs
    filter_upwards [hae_gn_hk, hae_birk_all, hae_estar_zero] with x hgn hbirk he0
    let M : ℝ := M₁ * M₂
    have hM_pos : 0 < M := mul_pos hM₁_pos hM₂_pos
    let a : ℤ → ℂ := fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)
    have ha_bdd : ∀ n : ℤ, ‖a n‖ ≤ M := by
      intro n; simp only [a, M, norm_mul]
      exact mul_le_mul (hM₁_bound _) (hM₂_bound _) (norm_nonneg _) hM₁_pos.le
    have hpow_zero : Tendsto (fun N => (gowersNorm q N a) ^ (2 ^ q)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K₁ : ℝ := (2 * M) ^ (2 ^ q - 1)
      let K₂ : ℝ := ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) * M₂
      have hK₁_pos : 0 < K₁ := by positivity
      have hK₂_pos : 0 < K₂ := by positivity
      obtain ⟨k, hk_ge⟩ := Metric.tendsto_atTop.mp he0 (ε / (3 * K₂)) (by positivity)
      have hk_mul : K₂ * e_star k x < ε / 3 := by
        have hk_bound : |e_star k x| < ε / (3 * K₂) := by
          simpa [Real.dist_eq] using hk_ge k (le_refl k)
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) hk_bound) hK₂_pos
        field_simp at hlt
        linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hgn k) (ε / (3 * K₁)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hbirk k) (ε / (3 * K₂)) (by positivity)
      refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
      have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 _) hN
      have hN_geN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hN
      have hN_geN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hN
      let b_k : ℤ → ℂ := fun n => h_k k (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)
      obtain ⟨hub_a, hstab⟩ := h_gowers_b hN_ge1 hq hM_pos.le a b_k (fun n _ _ => ha_bdd n)
      have hub_2M : gowersNorm q N a ≤ 2 * M := by
        have hexp_le1 : (q : ℝ) / ((2 ^ q : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
        have hrpow_le2 : (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ))
              ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
            _ = 2 := Real.rpow_one 2
        exact hub_a.trans (mul_le_mul_of_nonneg_right hrpow_le2 hM_pos.le)
      have hgn_lt : gowersNorm q N b_k < ε / (3 * K₁) := by
        have hd := hN₁ N hN_geN₁
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg _ _ _)] at hd
        exact hd
      have hbirk_lt : (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x) <
          e_star k x + ε / (3 * K₂) := by
        have hd := hN₂ N hN_geN₂
        rw [Real.dist_eq] at hd
        exact sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hd)
      have hterm1 : gowersNorm q N b_k * (gowersNorm q N a) ^ (2 ^ q - 1) < ε / 3 := by
        calc gowersNorm q N b_k * (gowersNorm q N a) ^ (2 ^ q - 1)
            ≤ gowersNorm q N b_k * K₁ :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hub_2M _)
                (gowersNorm_nonneg _ _ _)
          _ < (ε / (3 * K₁)) * K₁ := mul_lt_mul_of_pos_right hgn_lt hK₁_pos
          _ = ε / 3 := by field_simp
      have hterm2 : ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
          (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b_k n‖) < 2 * ε / 3 := by
        have hsum_le := hdiff_sum_le k N x
        calc ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
              (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b_k n‖)
            ≤ ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
                (((N : ℝ))⁻¹ * (M₂ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
          _ = K₂ * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, e_k k ((S.act U)^[m] x)) := by
              simp only [K₂]; ring
          _ < K₂ * (e_star k x + ε / (3 * K₂)) :=
              mul_lt_mul_of_pos_left hbirk_lt hK₂_pos
          _ = K₂ * e_star k x + ε / 3 := by rw [mul_add]; field_simp
          _ < 2 * ε / 3 := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (gowersNorm_nonneg _ _ _) _)]
      linarith
    let e_inv : ℝ := (1 : ℝ) / ((2 ^ q : ℕ) : ℝ)
    have he_pos : 0 < e_inv := by positivity
    have hroot : Tendsto (fun N => ((gowersNorm q N a) ^ (2 ^ q)) ^ e_inv) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const he_pos.le).tendsto 0
      rw [Real.zero_rpow he_pos.ne'] at hcont
      exact hcont.comp hpow_zero
    refine hroot.congr fun N => ?_
    simp only [e_inv]
    rw [← Real.rpow_natCast _ (2 ^ q), ← Real.rpow_mul (gowersNorm_nonneg _ _ _),
      mul_one_div_cancel (by positivity), Real.rpow_one]
  refine ⟨hpart1, hpart2, fun hfreq => ?_⟩
  rw [Filter.frequently_atTop] at hfreq
  choose s_of hs_ge hs_qmix using fun q : ℕ => hfreq (max 1 q)
  have hae_sq : ∀ᵐ x ∂μ, ∀ q : ℕ,
      Tendsto (fun N => gowersNorm (s_of q + 1) N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) :=
    ae_all_iff.mpr fun q =>
      hpart2 (s_of q) (le_trans (le_max_left 1 q) (hs_ge q)) (hs_qmix q)
  have hconc_all_q : ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0) := by
    filter_upwards [hae_sq] with x hx q hq
    let d : ℕ := (s_of q + 1) - q
    have hqd : q + d = s_of q + 1 := by
      have : q ≤ s_of q := le_trans (le_max_right 1 q) (hs_ge q)
      omega
    have hupper : Tendsto (fun N =>
        ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d *
          gowersNorm (s_of q + 1) N
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
        atTop (𝓝 0) := by
      simpa using (hx q).const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ d)
    refine squeeze_zero' (Eventually.of_forall fun _ => gowersNorm_nonneg _ _ _) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hmono_d := gowersNorm_le_add_of_mono hq
      (fun r hr b => (h_gowers_a hN1).2.2.2.2 r hr b) d
      (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))
    rwa [hqd] at hmono_d
  refine ⟨hconc_all_q, ?_⟩
  filter_upwards [hconc_all_q] with x hx P
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun N =>
      ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree *
        gowersNorm (P.natDegree + 1) N
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
      atTop (𝓝 0) := by
    simpa using (hx (P.natDegree + 1) (by omega)).const_mul
      (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact weightedErgAvg_ePhase_poly_le hN1 (fun q hq b => (h_gowers_a hN1).2.2.2.2 q hq b) P _

/-- Corollary of `thm_mixing_a_caseI_of` when quantitative multiple mixing holds at every order
`2^{s+2}` (`s ≥ 0`). -/
theorem thm_mixing_a_caseI_forall_of.{u₁, u₂}
    (h_engel_a : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-(engelLength c U V : ℤ))))
    (h_engel_b : ∀ {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X]
      {μ : Measure X}, IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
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
            ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))))
    (h_gowers_a : ∀ {N : ℕ}, 1 ≤ N →
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
        (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : (Fin q → Bool) → ℤ → ℂ),
        ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω)) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a b : ℤ → ℂ),
        gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b) ∧
      (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
        gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0) ∧
      (∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ → ℂ),
        gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a))
    (h_gowers_b : ∀ {N q : ℕ}, 1 ≤ N → 1 ≤ q → ∀ {M : ℝ}, 0 ≤ M →
      ∀ (a b : ℤ → ℂ), (∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) →
      gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
      (gowersNorm q N a) ^ (2 ^ q) ≤
        gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
          ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
            (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖))
    (h_gowers_c : ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
      (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
        gowersNorm q N a ≤
          ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
            2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
      ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
          Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
        Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0)))
    (h_malcev_a : ∀ {c : ℕ} {G : Type u₁} [Group G], IsNilpotentOfStep c G →
      ∀ (S : Finset G), IsSymmetricGenSet S →
        (∀ H : Subgroup G, Subgroup.FG H) ∧ Nonempty (MalcevCoords c G S))
    (h_malcev_c : ∀ {c d : ℕ} {G : Type u₁} [Group G], IsNilpotentOfStep c G →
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
          C * (N : ℝ) ^ (-(1 : ℝ) / 2))
    (h_birkhoff : ∀ {X : Type u₂} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      {T : X → X}, MeasurePreserving T μ μ →
      ∀ (f : X → ℝ) (C : ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ C) →
        ∃ f_star : X → ℝ, Measurable f_star ∧ ∫ x, f_star x ∂μ = ∫ x, f x ∂μ ∧
          ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x))
            atTop (𝓝 (f_star x)))
    {c : ℕ} {G : Type u₁} {X : Type u₂} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S : MPSystem G X μ)
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (D : Set (X → ℂ))
    (hD_meas : ∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0)
    (hD_dense : ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε)
    (hQMix : ∀ (s : ℕ), ∃ β : ℝ, (2 : ℝ) ^ (engelLength c U V) < β ∧
      ∀ f ∈ D, ∃ C_f : ℝ, 0 < C_f ∧
        ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
          ∀ (Δ : ℕ), 1 ≤ Δ →
            (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
            ∀ (σ : G → Bool),
              ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (f (S.act g w))) ∂μ‖ ≤
                C_f * (Real.log (2 + (Δ : ℝ))) ^ (-β))
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C)
    (hf₁0 : ∫ x, f₁ x ∂μ = 0) :
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
      Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) := by
  have hmain := thm_mixing_a_caseI_of h_engel_a h_engel_b h_gowers_a h_gowers_b h_gowers_c
    h_malcev_a h_malcev_c h_birkhoff hG Sgen hSgen S U V hU hy D hD_meas hD_dense
    f₁ f₂ hf₁m hf₂m hf₁b hf₂b hf₁0
  have hfreq := Filter.frequently_atTop.mpr fun a : ℕ => ⟨a, le_rfl, hQMix a⟩
  exact ⟨hmain.1 (hQMix 0), (hmain.2.2 hfreq).1, (hmain.2.2 hfreq).2⟩

/-! ## Section 3: Sharpness of commutator transversality (Theorem 9(b), unconditional) -/

open scoped Classical

private def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private theorem fairCoin_apply (s : Set Bool) :
    fairCoin s =
      (2 : ℝ≥0∞)⁻¹ * (if true ∈ s then 1 else 0) +
        (2 : ℝ≥0∞)⁻¹ * (if false ∈ s then 1 else 0) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [fairCoin, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]

private instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  rw [fairCoin_apply]
  simp only [Set.mem_univ, ↓reduceIte, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairCoin_apply]
  cases b <;> simp

private theorem fairCoin_map_not : fairCoin.map Bool.not = fairCoin := by
  ext s _
  rw [Measure.map_apply measurable_from_top MeasurableSet.of_discrete, fairCoin_apply, fairCoin_apply]
  simp only [Set.mem_preimage, Bool.not_true, Bool.not_false]
  exact add_comm _ _

private abbrev X₁ : Type := ℤ → Bool
private def μ₁ : Measure X₁ := Measure.infinitePi (fun _ : ℤ => fairCoin)

private abbrev X₂ : Type := Heisenberg3 → Bool
private def μ₂ : Measure X₂ := Measure.infinitePi (fun _ : Heisenberg3 => fairCoin)

private abbrev X_mix : Type := X₁ × X₂
private def μ_mix : Measure X_mix := μ₁.prod μ₂

private instance : IsProbabilityMeasure μ₁ := by unfold μ₁; infer_instance
private instance : IsProbabilityMeasure μ₂ := by unfold μ₂; infer_instance
private instance : IsProbabilityMeasure μ_mix := by unfold μ_mix; infer_instance

private def act₁ (g : Heisenberg3) (x₁ : X₁) : X₁ :=
  fun k => x₁ (k + (g.a + g.b))

private def act₂ (g : Heisenberg3) (x₂ : X₂) : X₂ :=
  fun u => x₂ (g⁻¹ * u)

private theorem mp_act₁ (g : Heisenberg3) : MeasurePreserving (act₁ g) μ₁ μ₁ where
  measurable := by
    unfold act₁
    exact Measurable.of_eval fun k : ℤ => measurable_pi_apply (k + (g.a + g.b))
  map_eq := by
    unfold μ₁
    refine Measure.eq_infinitePi (fun _ : ℤ => fairCoin) fun s t _ => ?_
    have hm : Measurable (act₁ g) :=
      Measurable.of_eval fun k : ℤ => measurable_pi_apply (k + (g.a + g.b))
    rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    let sh : ℤ := g.a + g.b
    let emb : ℤ ↪ ℤ := ⟨fun k => k + sh, fun a b h => by dsimp at h; omega⟩
    have hpre : (act₁ g) ⁻¹' Set.pi (s : Set ℤ) t =
        Set.pi ((s.map emb : Finset ℤ) : Set ℤ) (fun k => t (k - sh)) := by
      ext x₁
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, act₁, emb]
      constructor
      · rintro hx k ⟨m, hm, rfl⟩
        change x₁ (m + sh) ∈ t (m + sh - sh)
        have hsub : m + sh - sh = m := by ring
        rw [hsub]
        exact hx m hm
      · intro hx m hm
        have hmem : ∃ a ∈ s, emb a = m + sh := ⟨m, hm, rfl⟩
        have h := hx (m + sh) hmem
        have hsub : m + sh - sh = m := by ring
        rwa [hsub] at h
    rw [hpre, Measure.infinitePi_pi (fun _ : ℤ => fairCoin) (fun _ _ => MeasurableSet.of_discrete),
      Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ => ?_
    change fairCoin (t (m + sh - sh)) = fairCoin (t m)
    have hsub : m + sh - sh = m := by ring
    rw [hsub]

private theorem mp_act₂ (g : Heisenberg3) : MeasurePreserving (act₂ g) μ₂ μ₂ where
  measurable := by
    unfold act₂
    exact Measurable.of_eval fun u : Heisenberg3 => measurable_pi_apply (g⁻¹ * u)
  map_eq := by
    unfold μ₂
    refine Measure.eq_infinitePi (fun _ : Heisenberg3 => fairCoin) fun s t _ => ?_
    have hm : Measurable (act₂ g) :=
      Measurable.of_eval fun u : Heisenberg3 => measurable_pi_apply (g⁻¹ * u)
    rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    let emb : Heisenberg3 ↪ Heisenberg3 := ⟨fun u => g⁻¹ * u, mul_right_injective g⁻¹⟩
    have hpre : (act₂ g) ⁻¹' Set.pi (s : Set Heisenberg3) t =
        Set.pi ((s.map emb : Finset Heisenberg3) : Set Heisenberg3) (fun u => t (g * u)) := by
      ext x₂
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, act₂, emb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro hx v ⟨u, hu, rfl⟩
        rw [mul_inv_cancel_left]
        exact hx u hu
      · intro hx u hu
        have h := hx (g⁻¹ * u) ⟨u, hu, rfl⟩
        rwa [mul_inv_cancel_left] at h
    rw [hpre, Measure.infinitePi_pi (fun _ : Heisenberg3 => fairCoin)
      (fun _ _ => MeasurableSet.of_discrete), Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    change fairCoin (t (g * (g⁻¹ * u))) = fairCoin (t u)
    rw [mul_inv_cancel_left]

private def S₁_sys : MPSystem Heisenberg3 X₁ μ₁ where
  isProb := inferInstance
  act := act₁
  act_one x₁ := by
    funext k
    change x₁ (k + (0 + 0)) = x₁ k
    simp
  act_mul g h x₁ := by
    funext k
    change x₁ (k + ((g.a + h.a) + (g.b + h.b))) = x₁ ((k + (g.a + g.b)) + (h.a + h.b))
    congr 1
    ring
  mp := mp_act₁

private def S₂_sys : MPSystem Heisenberg3 X₂ μ₂ where
  isProb := inferInstance
  act := act₂
  act_one x₂ := by funext u; simp [act₂]
  act_mul g h x₂ := by funext u; simp [act₂, mul_assoc]
  mp := mp_act₂

private def S_mix : MPSystem Heisenberg3 X_mix μ_mix :=
  prodMPSystem S₁_sys S₂_sys

private theorem S_mix_faithful (g : Heisenberg3) (hg : ∀ p : X_mix, S_mix.act g p = p) :
    g = 1 := by
  let x₁ : X₁ := fun _ => false
  let x₂ : X₂ := fun u => decide (u = 1)
  have h1 := congrArg (fun p : X_mix => p.2 1) (hg (x₁, x₂))
  change decide (g⁻¹ * 1 = 1) = decide ((1 : Heisenberg3) = 1) at h1
  simp only [mul_one, decide_true, decide_eq_true_eq] at h1
  exact inv_eq_one.mp h1

private def heisUHom : Multiplicative ℤ →* Heisenberg3 where
  toFun m := ⟨Multiplicative.toAdd m, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heisenberg3.ext
    · rfl
    · change (0 : ℤ) = 0 + 0; ring
    · change (0 : ℤ) = 0 + 0 - 0 * Multiplicative.toAdd y; ring

private def heisVHom : Multiplicative ℤ →* Heisenberg3 where
  toFun m := ⟨0, Multiplicative.toAdd m, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heisenberg3.ext
    · change (0 : ℤ) = 0 + 0; ring
    · rfl
    · change (0 : ℤ) = 0 + 0 - Multiplicative.toAdd x * 0; ring

private theorem heis_U_zpow (n : ℤ) : Heisenberg3.U ^ n = ⟨n, 0, 0⟩ := by
  have h1 : heisUHom (Multiplicative.ofAdd 1) = Heisenberg3.U := rfl
  rw [← h1, ← map_zpow]
  change (⟨Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n), 0, 0⟩ : Heisenberg3) =
    ⟨n, 0, 0⟩
  congr 1
  change n • (1 : ℤ) = n
  simp

private theorem heis_V_zpow (n : ℤ) : Heisenberg3.V ^ n = ⟨0, n, 0⟩ := by
  have h1 : heisVHom (Multiplicative.ofAdd 1) = Heisenberg3.V := rfl
  rw [← h1, ← map_zpow]
  change (⟨0, Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n), 0⟩ : Heisenberg3) =
    ⟨0, n, 0⟩
  congr 1
  change n • (1 : ℤ) = n
  simp

private theorem subUZ_b_zero {g : Heisenberg3} (hg : g ∈ Heisenberg3.subUZ) : g.b = 0 := by
  let H₀ : Subgroup Heisenberg3 :=
    { carrier := {x : Heisenberg3 | x.b = 0}
      one_mem' := rfl
      mul_mem' := fun {x y} hx hy => by
        change x.b + y.b = 0
        rw [hx, hy, add_zero]
      inv_mem' := fun {x} hx => by
        change -x.b = 0
        rw [hx, neg_zero] }
  have hle : Heisenberg3.subUZ ≤ H₀ := by
    unfold Heisenberg3.subUZ
    rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxZ
    · rfl
    · rw [Set.mem_singleton_iff.mp hxZ]; rfl
  exact hle hg

private def φ_mix : IntHom Heisenberg3.subUZ where
  toFun g := Multiplicative.ofAdd g.1.a
  map_one' := rfl
  map_mul' _ _ := rfl

private def F_mix (m : ℤ) : MeasurableSpace X_mix :=
  ⨆ (k : ℤ) (_ : k ≤ m), MeasurableSpace.comap (fun p : X_mix => p.1 k) inferInstance

private theorem F_mix_covariant_eq (g : Heisenberg3.subUZ) (m : ℤ) :
    MeasurableSpace.comap (S_mix.act g.1) (F_mix m) = F_mix (m + evalInt φ_mix g) := by
  have hdir : ∀ (h : Heisenberg3.subUZ) (m₀ : ℤ),
      F_mix (m₀ + evalInt φ_mix h) ≤ MeasurableSpace.comap (S_mix.act h.1) (F_mix m₀) := by
    intro h m₀
    unfold F_mix
    refine iSup₂_le fun k' hk' => ?_
    let k : ℤ := k' - evalInt φ_mix h
    have hk : k ≤ m₀ := by dsimp [k]; omega
    have hcomp : (fun p : X_mix => p.1 k') = (fun p : X_mix => p.1 k) ∘ S_mix.act h.1 := by
      funext p
      change p.1 k' = p.1 (k' - h.1.a + (h.1.a + h.1.b))
      rw [subUZ_b_zero h.2]
      exact congrArg p.1 (by ring)
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup₂ (f := fun (j : ℤ) (_ : j ≤ m₀) =>
      MeasurableSpace.comap (fun p : X_mix => p.1 j) inferInstance) k hk)
  apply le_antisymm
  · have hinv := hdir g⁻¹ (m + evalInt φ_mix g)
    have hm_eq : m + evalInt φ_mix g + evalInt φ_mix g⁻¹ = m := by
      have hmap : evalInt φ_mix g⁻¹ = -(evalInt φ_mix g) := by
        dsimp [evalInt, φ_mix]; rfl
      omega
    rw [hm_eq] at hinv
    have hmono := MeasurableSpace.comap_mono (g := S_mix.act g.1) hinv
    rw [MeasurableSpace.comap_comp] at hmono
    have hid : S_mix.act (g⁻¹ : Heisenberg3.subUZ).1 ∘ S_mix.act g.1 = id := by
      funext p
      change S_mix.act (g.1⁻¹) (S_mix.act g.1 p) = p
      rw [← S_mix.act_mul, inv_mul_cancel, S_mix.act_one]
    rwa [hid, MeasurableSpace.comap_id] at hmono
  · exact hdir g m

private def fil_mix : CovariantFiltration S_mix Heisenberg3.subUZ φ_mix where
  F := F_mix
  le_ambient m := by
    unfold F_mix
    refine iSup₂_le fun k _ => Measurable.comap_le ?_
    exact (measurable_pi_apply k).comp measurable_fst
  mono m₁ m₂ hm := by
    unfold F_mix
    exact iSup₂_mono' fun k hk => ⟨k, le_trans hk hm, le_rfl⟩
  covariant g m := by
    have heq := F_mix_covariant_eq g m
    refine ⟨fun s hs => ⟨s, heq ▸ hs, by simp⟩, fun s hs => ⟨s, heq.symm ▸ hs, by simp⟩⟩

private def f₁_mix (p : X_mix) : ℂ :=
  if p.1 0 then 1 else -1

private theorem measurable_f₁_mix : Measurable f₁_mix :=
  (measurable_from_top : Measurable (fun b : Bool => if b then (1 : ℂ) else -1)).comp
    ((measurable_pi_apply 0).comp measurable_fst)

private theorem norm_f₁_mix_le (p : X_mix) : ‖f₁_mix p‖ ≤ 1 := by
  unfold f₁_mix
  cases p.1 0 <;> simp

private theorem integrable_f₁_mix : Integrable f₁_mix μ_mix :=
  Integrable.of_bound measurable_f₁_mix.aestronglyMeasurable 1
    (ae_of_all _ norm_f₁_mix_le)

private theorem f₁_mix_orbit_prod_eq_one (n : ℤ) (p : X_mix) :
    f₁_mix (S_mix.act (Heisenberg3.U ^ n) p) * f₁_mix (S_mix.act (Heisenberg3.V ^ n) p) = 1 := by
  rw [heis_U_zpow, heis_V_zpow]
  unfold f₁_mix
  have h1 : (S_mix.act ⟨n, 0, 0⟩ p).1 0 = p.1 n := by
    change p.1 (0 + (n + 0)) = p.1 n; exact congrArg p.1 (by ring)
  have h2 : (S_mix.act ⟨0, n, 0⟩ p).1 0 = p.1 n := by
    change p.1 (0 + (0 + n)) = p.1 n; exact congrArg p.1 (by ring)
  rw [h1, h2]
  cases p.1 n <;> norm_num

private def flip₁ (x₁ : X₁) : X₁ :=
  fun k => (if k = 0 then Bool.not else id) (x₁ k)

private def flip0 : X_mix → X_mix :=
  Prod.map flip₁ id

private theorem mp_flip0 : MeasurePreserving flip0 μ_mix μ_mix := by
  have hmp₁ : MeasurePreserving flip₁ μ₁ μ₁ :=
    { measurable := Measurable.of_eval fun k : ℤ => by
        by_cases hk : k = 0
        · subst hk
          dsimp only [flip₁]
          simp only [↓reduceIte]
          exact measurable_from_top.comp (measurable_pi_apply 0)
        · dsimp only [flip₁]
          simp only [hk, ↓reduceIte, id_eq]
          exact measurable_pi_apply k
      map_eq := by
        unfold μ₁ flip₁
        rw [Measure.infinitePi_map_pi (fun _ : ℤ => fairCoin) (fun _ => measurable_from_top)]
        congr 1
        funext k
        by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte, fairCoin_map_not]
        · simp only [hk, ↓reduceIte, Measure.map_id] }
  exact hmp₁.prod (MeasurePreserving.id μ₂)

private theorem f₁_mix_flip0 (p : X_mix) : f₁_mix (flip0 p) = -f₁_mix p := by
  change (if !(p.1 0) then (1 : ℂ) else -1) = -(if p.1 0 then 1 else -1)
  cases p.1 0 <;> norm_num

private theorem setIntegral_f₁_mix_eq_zero_of_flip0_inv {s : Set X_mix}
    (hs : MeasurableSet s) (hinv : flip0 ⁻¹' s = s) :
    ∫ p in s, f₁_mix p ∂μ_mix = 0 := by
  rw [← integral_indicator hs]
  have heq : ∫ p, s.indicator f₁_mix p ∂μ_mix = -(∫ p, s.indicator f₁_mix p ∂μ_mix) := by
    calc ∫ p, s.indicator f₁_mix p ∂μ_mix
        = ∫ p, s.indicator f₁_mix p ∂(μ_mix.map flip0) := by rw [mp_flip0.map_eq]
      _ = ∫ p, s.indicator f₁_mix (flip0 p) ∂μ_mix :=
          integral_map mp_flip0.measurable.aemeasurable
            (by rw [mp_flip0.map_eq]; exact (integrable_f₁_mix.indicator hs).aestronglyMeasurable)
      _ = ∫ p, -(s.indicator f₁_mix p) ∂μ_mix := by
          congr 1
          funext p
          have hmem : flip0 p ∈ s ↔ p ∈ s := by
            change p ∈ flip0 ⁻¹' s ↔ p ∈ s
            rw [hinv]
          by_cases hp : p ∈ s
          · have hfp : flip0 p ∈ s := hmem.mpr hp
            simp [Set.indicator_of_mem hp, Set.indicator_of_mem hfp, f₁_mix_flip0]
          · have hfp : flip0 p ∉ s := fun h => hp (hmem.mp h)
            simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hfp]
      _ = -(∫ p, s.indicator f₁_mix p ∂μ_mix) := integral_neg _
  have h2 : (2 : ℂ) * ∫ p, s.indicator f₁_mix p ∂μ_mix = 0 := by
    rw [two_mul]
    conv_lhs => arg 1; rw [heq]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem integral_f₁_mix_eq_zero : ∫ p, f₁_mix p ∂μ_mix = 0 := by
  rw [← setIntegral_univ]
  exact setIntegral_f₁_mix_eq_zero_of_flip0_inv MeasurableSet.univ rfl

private def flip0InvMS : MeasurableSpace X_mix where
  MeasurableSet' s := flip0 ⁻¹' s = s
  measurableSet_empty := rfl
  measurableSet_compl s hs := by change (flip0 ⁻¹' s)ᶜ = sᶜ; rw [hs]
  measurableSet_iUnion f hf := by
    rw [Set.preimage_iUnion]
    exact Set.iUnion_congr hf

private theorem condExp_f₁_mix_F_neg_infty :
    μ_mix[f₁_mix | fil_mix.F_neg_infty] =ᵐ[μ_mix] 0 := by
  have hF_le_inv : fil_mix.F (-1) ≤ flip0InvMS := by
    change F_mix (-1) ≤ flip0InvMS
    unfold F_mix
    refine iSup₂_le fun k hk => ?_
    rintro _ ⟨t, _, rfl⟩
    change ((fun p : X_mix => p.1 k) ∘ flip0) ⁻¹' t = (fun p : X_mix => p.1 k) ⁻¹' t
    congr 1
    funext p
    have hk0 : k ≠ 0 := by omega
    simp [flip0, flip₁, hk0]
  have hneg_le_F : fil_mix.F_neg_infty ≤ fil_mix.F (-1) :=
    iInf_le fil_mix.F (-1)
  have hm_amb : fil_mix.F_neg_infty ≤ Prod.instMeasurableSpace :=
    le_trans hneg_le_F (fil_mix.le_ambient (-1))
  have hm_inv : fil_mix.F_neg_infty ≤ flip0InvMS :=
    le_trans hneg_le_F hF_le_inv
  have : IsFiniteMeasure (μ_mix.trim hm_amb) := isFiniteMeasure_trim hm_amb
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_amb integrable_f₁_mix
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
  simp only [Pi.zero_apply, integral_zero]
  exact (setIntegral_f₁_mix_eq_zero_of_flip0_inv (hm_amb s hs) (hm_inv s hs)).symm

private def eU_mix.{u} :
    Subgroup.zpowers Heisenberg3.U ≃* Multiplicative (Fin 1 → ℤ) × PUnit.{u + 1} where
  toFun g := (Multiplicative.ofAdd (fun _ => g.1.a), PUnit.unit)
  invFun q := ⟨Heisenberg3.U ^ (Multiplicative.toAdd q.1 0),
    zpow_mem (Subgroup.mem_zpowers Heisenberg3.U) _⟩
  left_inv g := by
    apply Subtype.ext
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hgn : g.1 = ⟨n, 0, 0⟩ := by rw [← hn, heis_U_zpow]
    have ha : g.1.a = n := by rw [hgn]
    change Heisenberg3.U ^ g.1.a = g.1
    rw [ha, hn]
  right_inv := by
    rintro ⟨v, ⟨⟩⟩
    apply Prod.ext
    · change Multiplicative.ofAdd
        (fun _ : Fin 1 => (Heisenberg3.U ^ (Multiplicative.toAdd v 0)).a) = v
      have ha : (Heisenberg3.U ^ (Multiplicative.toAdd v 0)).a = Multiplicative.toAdd v 0 := by
        rw [heis_U_zpow]
      rw [ha]
      have hv : (fun _ : Fin 1 => Multiplicative.toAdd v 0) = Multiplicative.toAdd v := by
        funext i; rw [Fin.eq_zero i]
      rw [hv]
      rfl
    · rfl
  map_mul' g₁ g₂ := by
    apply Prod.ext
    · change Multiplicative.ofAdd (fun _ : Fin 1 => g₁.1.a + g₂.1.a) =
        Multiplicative.ofAdd (fun _ : Fin 1 => g₁.1.a) *
          Multiplicative.ofAdd (fun _ : Fin 1 => g₂.1.a)
      rfl
    · rfl

private def FseqU (N : ℕ) : Finset Heisenberg3 :=
  (fgAbelianBox eU_mix.{0} N).map ⟨Subtype.val, Subtype.val_injective⟩

private theorem fgAbelianBox_eU_mix_eq.{u} (N : ℕ) :
    (fgAbelianBox eU_mix.{u} N).map ⟨Subtype.val, Subtype.val_injective⟩ = FseqU N := by
  ext g
  simp only [FseqU, fgAbelianBox, Finset.mem_map, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨⟨v, _⟩, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨v, PUnit.unit⟩, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨v, _⟩, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨v, PUnit.unit⟩, hv, rfl⟩, rfl⟩

private theorem FseqU_card (N : ℕ) : (FseqU N).card = N := by
  unfold FseqU fgAbelianBox
  rw [Finset.card_map, Finset.card_map, Finset.card_product, Fintype.card_piFinset_const]
  simp

private theorem mem_FseqU_of_lt {m N : ℕ} (hm : m < N) :
    Heisenberg3.U ^ (m : ℤ) ∈ FseqU N := by
  unfold FseqU fgAbelianBox
  simp only [Finset.mem_map, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
  refine ⟨eU_mix.{0}.symm (Multiplicative.ofAdd (fun _ => (m : ℤ)), PUnit.unit), ?_, rfl⟩
  exact ⟨(fun _ => m, PUnit.unit), fun _ => hm, rfl⟩

/-! ### Elementary Shannon entropy inequalities -/

private theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have h1 : Real.log x ≤ Real.log (x + y) := Real.log_le_log hxp (by linarith)
      have h2 : Real.log y ≤ Real.log (x + y) := Real.log_le_log hyp (by linarith)
      unfold Real.negMulLog
      nlinarith

private theorem negMulLog_sum_le {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    Real.negMulLog (∑ a ∈ s, w a) ≤ ∑ a ∈ s, Real.negMulLog (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀]
    have h0 : 0 ≤ w a₀ := hw a₀ (Finset.mem_insert_self a₀ s)
    have hs : 0 ≤ ∑ a ∈ s, w a := Finset.sum_nonneg fun a ha => hw a (Finset.mem_insert_of_mem ha)
    exact (negMulLog_add_le h0 hs).trans
      (add_le_add_right (ih fun a ha => hw a (Finset.mem_insert_of_mem ha)) _)

private theorem shannonEntropy_nonneg {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Y → ι) :
    0 ≤ shannonEntropy ν p := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun a _ => ?_
  refine Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem shannonEntropy_bool_le_two {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Y → Bool) :
    shannonEntropy ν p ≤ 2 := by
  unfold shannonEntropy
  have hle1 : ∀ b : Bool, Real.negMulLog (ν (p ⁻¹' {b})).toReal ≤ 1 := by
    intro b
    have h0 : 0 ≤ (ν (p ⁻¹' {b})).toReal := ENNReal.toReal_nonneg
    linarith [Real.negMulLog_le_one_sub_self h0]
  simp only [Fintype.sum_bool]
  linarith [hle1 true, hle1 false]

private theorem shannonEntropy_comp_le {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Y → α} (hf : Measurable f) (π : α → β) :
    shannonEntropy ν (π ∘ f) ≤ shannonEntropy ν f := by
  unfold shannonEntropy
  have hfiber : ∀ b : β,
      (ν ((π ∘ f) ⁻¹' {b})).toReal =
        ∑ a ∈ Finset.univ.filter (fun a => π a = b), (ν (f ⁻¹' {a})).toReal := by
    intro b
    have hset : (π ∘ f) ⁻¹' {b} =
        ⋃ a ∈ Finset.univ.filter (fun a => π a = b), f ⁻¹' {a} := by
      ext y; simp [eq_comm]
    rw [hset, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum (fun a _ => (measure_lt_top ν _).ne)]
    · intro a₁ _ a₂ _ hne
      exact Disjoint.preimage f (Set.disjoint_singleton.mpr hne)
    · intro a _; exact hf MeasurableSet.of_discrete
  calc (∑ b : β, Real.negMulLog (ν ((π ∘ f) ⁻¹' {b})).toReal)
      = ∑ b : β, Real.negMulLog (∑ a ∈ Finset.univ.filter (fun a => π a = b),
          (ν (f ⁻¹' {a})).toReal) := by
        refine Finset.sum_congr rfl fun b _ => by rw [hfiber b]
    _ ≤ ∑ b ∈ (Finset.univ : Finset β),
          ∑ a ∈ Finset.univ.filter (fun a => π a = b),
            Real.negMulLog (ν (f ⁻¹' {a})).toReal :=
        Finset.sum_le_sum fun b _ => negMulLog_sum_le _ _ (fun _ _ => ENNReal.toReal_nonneg)
    _ = ∑ a : α, Real.negMulLog (ν (f ⁻¹' {a})).toReal := by
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private theorem shannonEntropy_equiv_comp {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] (ν : Measure Y) (f : Y → α) (e : α ≃ β) :
    shannonEntropy ν (e ∘ f) = shannonEntropy ν f := by
  unfold shannonEntropy
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpre : (e ∘ f) ⁻¹' {e a} = f ⁻¹' {a} := by
    ext y; simp [e.injective.eq_iff]
  rw [hpre]

private theorem shannonEntropy_prod_le {Y α β : Type*} [MeasurableSpace Y]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Y → α} {g : Y → β} (hf : Measurable f) (hg : Measurable g) :
    shannonEntropy ν (fun y => (f y, g y)) ≤ shannonEntropy ν f + shannonEntropy ν g := by
  let w : α → β → ℝ := fun a b => (ν ((fun y => (f y, g y)) ⁻¹' {(a, b)})).toReal
  have hw_nn : ∀ a b, 0 ≤ w a b := fun _ _ => ENNReal.toReal_nonneg
  have hmarg_a : ∀ a : α, (ν (f ⁻¹' {a})).toReal = ∑ b : β, w a b := by
    intro a
    have hset : f ⁻¹' {a} = ⋃ b ∈ (Finset.univ : Finset β), (fun y => (f y, g y)) ⁻¹' {(a, b)} := by
      ext y; simp [Prod.ext_iff]
    rw [hset, measure_biUnion_finset]
    · exact ENNReal.toReal_sum fun b _ => (measure_lt_top ν _).ne
    · intro b₁ _ b₂ _ hne
      refine Set.disjoint_left.mpr fun y hy1 hy2 => hne ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hy1 hy2
      exact hy1.2.symm.trans hy2.2
    · intro b _; exact (hf.prodMk hg) MeasurableSet.of_discrete
  have hmarg_b : ∀ b : β, (ν (g ⁻¹' {b})).toReal = ∑ a : α, w a b := by
    intro b
    have hset : g ⁻¹' {b} = ⋃ a ∈ (Finset.univ : Finset α), (fun y => (f y, g y)) ⁻¹' {(a, b)} := by
      ext y; simp [Prod.ext_iff]
    rw [hset, measure_biUnion_finset]
    · exact ENNReal.toReal_sum fun a _ => (measure_lt_top ν _).ne
    · intro a₁ _ a₂ _ hne
      refine Set.disjoint_left.mpr fun y hy1 hy2 => hne ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hy1 hy2
      exact hy1.1.symm.trans hy2.1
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
  have hsum_ab : (∑ a : α, ∑ b : β, w a b) = 1 := by
    simp_rw [← hmarg_a]; exact hsum_a
  -- Pointwise log-sum bound: `negMulLog (w a b) + w a b * log pa + w a b * log qb ≤ pa * qb - w a b`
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
      have hrat_pos : 0 < pa a * qb b / w a b := by positivity
      have hlog := Real.log_le_sub_one_of_pos hrat_pos
      have hlog_eq : Real.log (pa a * qb b / w a b) =
          Real.log (pa a) + Real.log (qb b) - Real.log (w a b) := by
        rw [Real.log_div (mul_pos hpap hqbp).ne' hwp.ne', Real.log_mul hpap.ne' hqbp.ne']
      rw [hlog_eq] at hlog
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
          dsimp only [pa, qb]
          simp_rw [← Finset.mul_sum, hsum_b, mul_one]
          exact hsum_a
        have hs4 : (∑ a : α, ∑ b : β, -w a b) = -1 := by
          simp_rw [Finset.sum_neg_distrib]; rw [hsum_ab]
        rw [hs1, hs2, hs3, hs4]; ring

private theorem shannonEntropy_pi_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∀ (K : ℕ) (D : Y → Fin K → Bool), Measurable D →
      shannonEntropy ν D ≤ ∑ m : Fin K, shannonEntropy ν (fun y => D y m)
  | 0, D, _ => by
    unfold shannonEntropy
    have h1 : ∀ w : Fin 0 → Bool, (ν (D ⁻¹' {w})).toReal = 1 := by
      intro w
      have hpre : D ⁻¹' {w} = Set.univ := by
        ext y; simp [Subsingleton.elim (D y) w]
      rw [hpre]; simp
    rw [Finset.univ_unique, Finset.sum_singleton, h1, Real.negMulLog_one]
    simp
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

private theorem ennreal_toReal_prod {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∏ a ∈ s, f a).toReal = ∏ a ∈ s, (f a).toReal := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.toReal_mul, ih]

private theorem shannonEntropy_iid_bool {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {q : Y → Bool} (hq : Measurable q) :
    ∀ (K : ℕ) (Q : Y → Fin K → Bool),
      (∀ w : Fin K → Bool, ν (Q ⁻¹' {w}) = ∏ m : Fin K, ν (q ⁻¹' {w m})) →
      shannonEntropy ν Q = (K : ℝ) * shannonEntropy ν q
  | 0, Q, hprod => by
    unfold shannonEntropy
    rw [Finset.univ_unique, Finset.sum_singleton, hprod _]
    simp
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
      simp_rw [hsum_q]
      simp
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
    -- Now show `∑ w₀, negMulLog (∏ m, p_{w₀ m}) = K * shannonEntropy ν q` via dummy `Q₀`
    -- Even directly by induction on `K`!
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
    rw [hrec K]
    push_cast; ring

private def binEnt (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

private theorem continuous_binEnt : Continuous binEnt :=
  Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private theorem binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

private theorem shannonEntropy_decide_eq_binEnt {A : Set X_mix} (hA : MeasurableSet A) :
    shannonEntropy μ_mix (fun p => decide (p ∈ A)) = binEnt (μ_mix A).toReal := by
  unfold shannonEntropy binEnt
  simp only [Fintype.sum_bool]
  have ht : (fun p : X_mix => decide (p ∈ A)) ⁻¹' {true} = A := by ext p; simp
  have hf : (fun p : X_mix => decide (p ∈ A)) ⁻¹' {false} = Aᶜ := by ext p; simp
  rw [ht, hf, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem binEnt_le_zero_to_zero_or_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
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

/-! ### Finite cylinder approximation and i.i.d. `T_U` block independence -/

private def IsFinCyl (C : Set X_mix) : Prop :=
  ∃ (J₁ : Finset ℤ) (J₂ : Finset Heisenberg3)
    (S : Set ((J₁ → Bool) × (J₂ → Bool))),
    C = (fun p : X_mix => (J₁.restrict p.1, J₂.restrict p.2)) ⁻¹' S

private theorem isFinCyl_measurableSet {C : Set X_mix} (hC : IsFinCyl C) :
    MeasurableSet C := by
  obtain ⟨J₁, J₂, S, rfl⟩ := hC
  have hm : Measurable (fun p : X_mix => (J₁.restrict p.1, J₂.restrict p.2)) :=
    ((Measurable.of_eval fun k : J₁ => measurable_pi_apply k.1).comp measurable_fst).prodMk
      ((Measurable.of_eval fun u : J₂ => measurable_pi_apply u.1).comp measurable_snd)
  exact hm MeasurableSet.of_discrete

private theorem isFinCyl_empty : IsFinCyl ∅ :=
  ⟨∅, ∅, ∅, rfl⟩

private theorem isFinCyl_compl {C : Set X_mix} (hC : IsFinCyl C) : IsFinCyl Cᶜ := by
  obtain ⟨J₁, J₂, S, rfl⟩ := hC
  exact ⟨J₁, J₂, Sᶜ, rfl⟩

private theorem isFinCyl_union {C₁ C₂ : Set X_mix} (h₁ : IsFinCyl C₁) (h₂ : IsFinCyl C₂) :
    IsFinCyl (C₁ ∪ C₂) := by
  obtain ⟨J₁, J₂, S₁, rfl⟩ := h₁
  obtain ⟨K₁, K₂, S₂, rfl⟩ := h₂
  let U₁ := J₁ ∪ K₁
  let U₂ := J₂ ∪ K₂
  let π₁ : (U₁ → Bool) × (U₂ → Bool) → (J₁ → Bool) × (J₂ → Bool) :=
    fun q => (fun k => q.1 ⟨k.1, Finset.subset_union_left k.2⟩,
      fun u => q.2 ⟨u.1, Finset.subset_union_left u.2⟩)
  let π₂ : (U₁ → Bool) × (U₂ → Bool) → (K₁ → Bool) × (K₂ → Bool) :=
    fun q => (fun k => q.1 ⟨k.1, Finset.subset_union_right k.2⟩,
      fun u => q.2 ⟨u.1, Finset.subset_union_right u.2⟩)
  refine ⟨U₁, U₂, π₁ ⁻¹' S₁ ∪ π₂ ⁻¹' S₂, ?_⟩
  ext p
  exact Iff.rfl

private def approxCylProp (E : Set X_mix) : Prop :=
  MeasurableSet E ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : Set X_mix, IsFinCyl C ∧ (μ_mix (symmDiff E C)).toReal < ε

private theorem approxCylProp_empty : approxCylProp ∅ :=
  ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isFinCyl_empty, by simpa using hε⟩⟩

private theorem approxCylProp_compl {E : Set X_mix} (hE : approxCylProp E) : approxCylProp Eᶜ := by
  obtain ⟨hEm, hEa⟩ := hE
  refine ⟨hEm.compl, fun ε hε => ?_⟩
  obtain ⟨C, hC, hlt⟩ := hEa ε hε
  refine ⟨Cᶜ, isFinCyl_compl hC, ?_⟩
  have hsd : symmDiff Eᶜ Cᶜ = symmDiff E C := by
    ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
  rwa [hsd]

private theorem approxCylProp_union {E₁ E₂ : Set X_mix}
    (h₁ : approxCylProp E₁) (h₂ : approxCylProp E₂) : approxCylProp (E₁ ∪ E₂) := by
  obtain ⟨hE₁m, hE₁a⟩ := h₁
  obtain ⟨hE₂m, hE₂a⟩ := h₂
  refine ⟨hE₁m.union hE₂m, fun ε hε => ?_⟩
  obtain ⟨C₁, hC₁, hlt₁⟩ := hE₁a (ε / 2) (by linarith)
  obtain ⟨C₂, hC₂, hlt₂⟩ := hE₂a (ε / 2) (by linarith)
  refine ⟨C₁ ∪ C₂, isFinCyl_union hC₁ hC₂, ?_⟩
  have hsub : symmDiff (E₁ ∪ E₂) (C₁ ∪ C₂) ⊆ symmDiff E₁ C₁ ∪ symmDiff E₂ C₂ := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto
  have hle : μ_mix (symmDiff (E₁ ∪ E₂) (C₁ ∪ C₂)) ≤
      μ_mix (symmDiff E₁ C₁) + μ_mix (symmDiff E₂ C₂) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hfin : μ_mix (symmDiff E₁ C₁) + μ_mix (symmDiff E₂ C₂) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ_mix _).ne, (measure_lt_top μ_mix _).ne⟩
  have htr := (ENNReal.toReal_mono hfin hle).trans
    (ENNReal.toReal_add (measure_lt_top μ_mix _).ne (measure_lt_top μ_mix _).ne).le
  linarith

private def approxCylMS : MeasurableSpace X_mix where
  MeasurableSet' := approxCylProp
  measurableSet_empty := approxCylProp_empty
  measurableSet_compl _ := approxCylProp_compl
  measurableSet_iUnion f hf := by
    have symmDiff_tri : ∀ (E F G : Set X_mix),
        MeasurableSet E → MeasurableSet F → MeasurableSet G →
        (μ_mix (symmDiff E G)).toReal ≤
          (μ_mix (symmDiff E F)).toReal + (μ_mix (symmDiff F G)).toReal := by
      intro E F G _ _ _
      have hsub : symmDiff E G ⊆ symmDiff E F ∪ symmDiff F G := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
        by_cases hxF : x ∈ F <;> tauto
      have hle : μ_mix (symmDiff E G) ≤ μ_mix (symmDiff E F) + μ_mix (symmDiff F G) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have hfin : μ_mix (symmDiff E F) + μ_mix (symmDiff F G) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ_mix _).ne, (measure_lt_top μ_mix _).ne⟩
      exact (ENNReal.toReal_mono hfin hle).trans
        (ENNReal.toReal_add (measure_lt_top μ_mix _).ne (measure_lt_top μ_mix _).ne).le
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, fun ε hε => ?_⟩
    let B : ℕ → Set X_mix := fun N => ⋃ n ∈ Finset.range N, f n
    have hB_prop : ∀ N : ℕ, approxCylProp (B N) := by
      intro N
      induction N with
      | zero => simpa [B] using approxCylProp_empty
      | succ N ih =>
        have hBeq : B (N + 1) = B N ∪ f N := by
          ext x
          simp only [B, Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨n, hn | rfl, hx⟩
            · exact Or.inl ⟨n, hn, hx⟩
            · exact Or.inr hx
          · rintro (⟨n, hn, hx⟩ | hx)
            · exact ⟨n, Or.inl hn, hx⟩
            · exact ⟨N, Or.inr rfl, hx⟩
        rw [hBeq]
        exact approxCylProp_union ih (hf N)
    have hB_mono : Monotone B := fun N₁ N₂ hle x hx => by
      simp only [B, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨n, hn, hfx⟩ := hx
      exact ⟨n, lt_of_lt_of_le hn hle, hfx⟩
    have hB_iUnion : (⋃ N : ℕ, B N) = ⋃ n : ℕ, f n := by
      ext x
      simp only [B, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
    have htend : Tendsto (fun N => μ_mix (B N)) atTop (𝓝 (μ_mix (⋃ n, f n))) := by
      rw [← hB_iUnion]
      exact tendsto_measure_iUnion_atTop hB_mono
    have htend_real : Tendsto (fun N => (μ_mix (B N)).toReal) atTop
        (𝓝 ((μ_mix (⋃ n, f n)).toReal)) :=
      (ENNReal.continuousAt_toReal (measure_lt_top μ_mix _).ne).tendsto.comp htend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_real (ε / 2) (by linarith)
    have hd0 := hN₀ N₀ (le_refl N₀)
    rw [Real.dist_eq] at hd0
    have hBN_sub : B N₀ ⊆ ⋃ n, f n := by
      rw [← hB_iUnion]; exact Set.subset_iUnion B N₀
    have hsd_eq : symmDiff (⋃ n, f n) (B N₀) = (⋃ n, f n) \ B N₀ := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      have hsub_x : x ∈ B N₀ → x ∈ ⋃ n, f n := fun hx => hBN_sub hx
      tauto
    have hdiff_real : (μ_mix (symmDiff (⋃ n, f n) (B N₀))).toReal < ε / 2 := by
      rw [hsd_eq, measure_sdiff hBN_sub (hB_prop N₀).1.nullMeasurableSet
        (measure_lt_top μ_mix _).ne,
        ENNReal.toReal_sub_of_le (measure_mono hBN_sub) (measure_lt_top μ_mix _).ne]
      have := lt_of_le_of_lt (le_abs_self _) (by rwa [abs_sub_comm] at hd0)
      linarith
    obtain ⟨C, hC, hBC⟩ := (hB_prop N₀).2 (ε / 2) (by linarith)
    refine ⟨C, hC, ?_⟩
    have htri := symmDiff_tri (⋃ n, f n) (B N₀) C
      (MeasurableSet.iUnion fun n => (hf n).1) (hB_prop N₀).1 (isFinCyl_measurableSet hC)
    linarith

private theorem approx_finCyl_of_measurableSet {A : Set X_mix} (hA : MeasurableSet A) :
    ∀ ε : ℝ, 0 < ε → ∃ C : Set X_mix, IsFinCyl C ∧ (μ_mix (symmDiff A C)).toReal < ε := by
  have hcyl_in : ∀ C : Set X_mix, IsFinCyl C → approxCylProp C := fun C hC =>
    ⟨isFinCyl_measurableSet hC, fun ε hε => ⟨C, hC, by simpa using hε⟩⟩
  have hle_approx : Prod.instMeasurableSpace ≤ approxCylMS := by
    refine sup_le ?_ ?_
    · unfold MeasurableSpace.pi
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun k => ?_
      rw [MeasurableSpace.comap_comp]
      rintro _ ⟨t, _, rfl⟩
      refine hcyl_in _ ⟨{k}, ∅, (fun q => q.1 ⟨k, Finset.mem_singleton_self k⟩) ⁻¹' t, ?_⟩
      ext p; rfl
    · unfold MeasurableSpace.pi
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun u => ?_
      rw [MeasurableSpace.comap_comp]
      rintro _ ⟨t, _, rfl⟩
      refine hcyl_in _ ⟨∅, {u}, (fun q => q.2 ⟨u, Finset.mem_singleton_self u⟩) ⁻¹' t, ?_⟩
      ext p; rfl
  exact (hle_approx A hA).2

private theorem finCyl_iid_block_entropy {C : Set X_mix} (hC : IsFinCyl C) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ K : ℕ,
      let q : X_mix → Bool := fun p => decide (p ∈ C)
      let Q_K : X_mix → Fin K → Bool :=
        fun p m => q (S_mix.act (Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ)) p)
      shannonEntropy μ_mix Q_K = (K : ℝ) * shannonEntropy μ_mix q := by
  obtain ⟨J₁, J₂, S, rfl⟩ := hC
  let R : ℕ := max (J₁.sup Int.natAbs) (J₂.sup (fun u => u.a.natAbs))
  let L : ℕ := 2 * R + 1
  have hL1 : 1 ≤ L := by omega
  have hJ₁_bound : ∀ k ∈ J₁, |k| ≤ (R : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ R := le_trans (Finset.le_sup (f := Int.natAbs) hk) (le_max_left _ _)
    have habs : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
    rw [← habs]; exact_mod_cast hle
  have hJ₂_bound : ∀ u ∈ J₂, |u.a| ≤ (R : ℤ) := by
    intro u hu
    have hle : u.a.natAbs ≤ R :=
      le_trans (Finset.le_sup (f := fun v : Heisenberg3 => v.a.natAbs) hu) (le_max_right _ _)
    have habs : (u.a.natAbs : ℤ) = |u.a| := Int.natCast_natAbs u.a
    rw [← habs]; exact_mod_cast hle
  refine ⟨L, hL1, fun K => ?_⟩
  let α := (J₁ → Bool) × (J₂ → Bool)
  let proj : X_mix → α := fun p => (J₁.restrict p.1, J₂.restrict p.2)
  let q : X_mix → Bool := fun p => decide (p ∈ proj ⁻¹' S)
  let Q_K : X_mix → Fin K → Bool :=
    fun p m => q (S_mix.act (Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ)) p)
  refine shannonEntropy_iid_bool μ_mix ?_ K Q_K (fun w => ?_)
  · have hm_proj : Measurable proj :=
      ((Measurable.of_eval fun k : J₁ => measurable_pi_apply k.1).comp measurable_fst).prodMk
        ((Measurable.of_eval fun u : J₂ => measurable_pi_apply u.1).comp measurable_snd)
    intro t _
    exact hm_proj (t := (fun y : α => decide (y ∈ S)) ⁻¹' t) MeasurableSet.of_discrete
  · -- Single block atom measure `c₀ = 2^(-J₁.card) * 2^(-J₂.card)`
    let c₀ : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ J₁.card * ((2 : ℝ≥0∞)⁻¹) ^ J₂.card
    have hm_proj : Measurable proj :=
      ((Measurable.of_eval fun k : J₁ => measurable_pi_apply k.1).comp measurable_fst).prodMk
        ((Measurable.of_eval fun u : J₂ => measurable_pi_apply u.1).comp measurable_snd)
    have hsingle_atom : ∀ y : α, μ_mix (proj ⁻¹' {y}) = c₀ := by
      rintro ⟨y₁, y₂⟩
      have hrect : proj ⁻¹' {(y₁, y₂)} =
          (Set.pi (J₁ : Set ℤ) (fun k => if hk : k ∈ J₁ then {y₁ ⟨k, hk⟩} else Set.univ)) ×ˢ
            (Set.pi (J₂ : Set Heisenberg3)
              (fun u => if hu : u ∈ J₂ then {y₂ ⟨u, hu⟩} else Set.univ)) := by
        ext ⟨x₁, x₂⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_prod]
        dsimp only [proj, Finset.restrict]
        simp only [funext_iff, Subtype.forall, Set.mem_pi, Finset.mem_coe]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hk => by simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]; exact h1 k hk,
            fun u hu => by simp only [hu, ↓reduceDIte, Set.mem_singleton_iff]; exact h2 u hu⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hk => by simpa [hk] using h1 k hk,
            fun u hu => by simpa [hu] using h2 u hu⟩
      rw [hrect, μ_mix, Measure.prod_prod,
        μ₁, Measure.infinitePi_pi (fun _ : ℤ => fairCoin) (fun _ _ => trivial),
        μ₂, Measure.infinitePi_pi (fun _ : Heisenberg3 => fairCoin) (fun _ _ => trivial)]
      have hp1 : (∏ k ∈ J₁, fairCoin (if hk : k ∈ J₁ then {y₁ ⟨k, hk⟩} else Set.univ)) =
          ((2 : ℝ≥0∞)⁻¹) ^ J₁.card := by
        calc _ = ∏ _k ∈ J₁, (2 : ℝ≥0∞)⁻¹ := by
              refine Finset.prod_congr rfl fun k hk => ?_
              simp [hk, fairCoin_singleton]
          _ = ((2 : ℝ≥0∞)⁻¹) ^ J₁.card := Finset.prod_const _
      have hp2 : (∏ u ∈ J₂, fairCoin (if hu : u ∈ J₂ then {y₂ ⟨u, hu⟩} else Set.univ)) =
          ((2 : ℝ≥0∞)⁻¹) ^ J₂.card := by
        calc _ = ∏ _u ∈ J₂, (2 : ℝ≥0∞)⁻¹ := by
              refine Finset.prod_congr rfl fun u hu => ?_
              simp [hu, fairCoin_singleton]
          _ = ((2 : ℝ≥0∞)⁻¹) ^ J₂.card := Finset.prod_const _
      rw [hp1, hp2]
    have hq_val : ∀ b : Bool,
        μ_mix (q ⁻¹' {b}) =
          ∑ _y ∈ Finset.univ.filter (fun y : α => decide (y ∈ S) = b), c₀ := by
      intro b
      have hset : q ⁻¹' {b} =
          ⋃ y ∈ Finset.univ.filter (fun y : α => decide (y ∈ S) = b), proj ⁻¹' {y} := by
        ext p; simp [q]
      rw [hset, measure_biUnion_finset]
      · refine Finset.sum_congr rfl fun y _ => hsingle_atom y
      · intro y₁ _ y₂ _ hne; exact Disjoint.preimage proj (Set.disjoint_singleton.mpr hne)
      · intro y _; exact hm_proj MeasurableSet.of_discrete
    -- Multi-block projection `blockProj : X_mix → Fin K → α`
    let sh : Fin K → ℤ := fun m => (((m : ℕ) * L : ℕ) : ℤ)
    let blockProj : X_mix → Fin K → α :=
      fun p m => proj (S_mix.act (Heisenberg3.U ^ (sh m)) p)
    have hm_block : Measurable blockProj :=
      Measurable.of_eval fun m : Fin K => hm_proj.comp (S_mix.mp _).measurable
    -- Injectivity of shifted coordinates `(m, k) ↦ k + sh m` and `(m, u) ↦ (U ^ sh m)⁻¹ * u`
    have hsh_sep : ∀ {m₁ m₂ : Fin K}, (m₁ : ℕ) ≠ (m₂ : ℕ) → (L : ℤ) ≤ |sh m₁ - sh m₂| := by
      intro m₁ m₂ hne
      dsimp only [sh]
      push_cast
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm12 : (1 : ℤ) ≤ ((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) := by omega
        have hmul : (1 : ℤ) * (L : ℤ) ≤ (((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ)) * (L : ℤ) :=
          Int.mul_le_mul_of_nonneg_right hm12 (by positivity)
        have hsub_eq : ((m₁ : ℕ) : ℤ) * (L : ℤ) - ((m₂ : ℕ) : ℤ) * (L : ℤ) =
            -((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ)) * (L : ℤ)) := by ring
        rw [hsub_eq, abs_neg, abs_of_nonneg (by linarith)]
        linarith
      · have hm21 : (1 : ℤ) ≤ ((m₁ : ℕ) : ℤ) - ((m₂ : ℕ) : ℤ) := by omega
        have hmul : (1 : ℤ) * (L : ℤ) ≤ (((m₁ : ℕ) : ℤ) - ((m₂ : ℕ) : ℤ)) * (L : ℤ) :=
          Int.mul_le_mul_of_nonneg_right hm21 (by positivity)
        have hsub_eq : ((m₁ : ℕ) : ℤ) * (L : ℤ) - ((m₂ : ℕ) : ℤ) * (L : ℤ) =
            (((m₁ : ℕ) : ℤ) - ((m₂ : ℕ) : ℤ)) * (L : ℤ) := by ring
        rw [hsub_eq, abs_of_nonneg (by linarith)]
        linarith
    let emb₁ : Fin K × J₁ ↪ ℤ :=
      { toFun := fun mk => mk.2.1 + sh mk.1
        inj' := by
          rintro ⟨m₁, k₁, hk₁⟩ ⟨m₂, k₂, hk₂⟩ heq
          dsimp only at heq
          have hb₁ := hJ₁_bound k₁ hk₁
          have hb₂ := hJ₁_bound k₂ hk₂
          rw [abs_le] at hb₁ hb₂
          have hm_eq : (m₁ : ℕ) = (m₂ : ℕ) := by
            by_contra hne
            have hdiff := hsh_sep hne
            have hsmall : |sh m₁ - sh m₂| ≤ 2 * (R : ℤ) := by
              have : sh m₁ - sh m₂ = k₂ - k₁ := by linarith
              rw [this, abs_le]; constructor <;> linarith
            dsimp [L] at hdiff
            linarith
          have hfin : m₁ = m₂ := Fin.ext hm_eq
          subst hfin
          have hk_eq : k₁ = k₂ := by linarith
          subst hk_eq; rfl }
    let emb₂ : Fin K × J₂ ↪ Heisenberg3 :=
      { toFun := fun mu => (Heisenberg3.U ^ (sh mu.1))⁻¹ * mu.2.1
        inj' := by
          rintro ⟨m₁, u₁, hu₁⟩ ⟨m₂, u₂, hu₂⟩ heq
          dsimp only at heq
          have ha_eq : ((Heisenberg3.U ^ (sh m₁))⁻¹ * u₁).a =
              ((Heisenberg3.U ^ (sh m₂))⁻¹ * u₂).a := congrArg Heisenberg3.a heq
          have ha_val : ∀ (m : Fin K) (u : Heisenberg3),
              ((Heisenberg3.U ^ (sh m))⁻¹ * u).a = u.a - sh m := by
            intro m u
            rw [← zpow_neg, heis_U_zpow]
            change -(sh m) + u.a = u.a - sh m
            ring
          rw [ha_val, ha_val] at ha_eq
          have hb₁ := hJ₂_bound u₁ hu₁
          have hb₂ := hJ₂_bound u₂ hu₂
          rw [abs_le] at hb₁ hb₂
          have hm_eq : (m₁ : ℕ) = (m₂ : ℕ) := by
            by_contra hne
            have hdiff := hsh_sep hne
            have hsmall : |sh m₁ - sh m₂| ≤ 2 * (R : ℤ) := by
              have : sh m₁ - sh m₂ = u₁.a - u₂.a := by linarith
              rw [this, abs_le]; constructor <;> linarith
            dsimp [L] at hdiff
            linarith
          have hfin : m₁ = m₂ := Fin.ext hm_eq
          subst hfin
          have hu_eq : u₁ = u₂ := mul_left_cancel heq
          subst hu_eq; rfl }
    have hmulti_atom : ∀ Y : Fin K → α, μ_mix (blockProj ⁻¹' {Y}) = ∏ _m : Fin K, c₀ := by
      intro Y
      let I₁ : Finset ℤ := Finset.univ.map emb₁
      let I₂ : Finset Heisenberg3 := Finset.univ.map emb₂
      let t₁ : ℤ → Set Bool := fun z =>
        if hz : ∃ mk : Fin K × J₁, emb₁ mk = z then
          let mk := Classical.choose hz
          {(Y mk.1).1 mk.2}
        else Set.univ
      let t₂ : Heisenberg3 → Set Bool := fun v =>
        if hv : ∃ mu : Fin K × J₂, emb₂ mu = v then
          let mu := Classical.choose hv
          {(Y mu.1).2 mu.2}
        else Set.univ
      have ht₁_eq : ∀ mk : Fin K × J₁, t₁ (emb₁ mk) = {(Y mk.1).1 mk.2} := by
        intro mk
        have hex : ∃ mk' : Fin K × J₁, emb₁ mk' = emb₁ mk := ⟨mk, rfl⟩
        simp only [t₁, hex, ↓reduceDIte]
        have hch : Classical.choose hex = mk := emb₁.injective (Classical.choose_spec hex)
        rw [hch]
      have ht₂_eq : ∀ mu : Fin K × J₂, t₂ (emb₂ mu) = {(Y mu.1).2 mu.2} := by
        intro mu
        have hex : ∃ mu' : Fin K × J₂, emb₂ mu' = emb₂ mu := ⟨mu, rfl⟩
        simp only [t₂, hex, ↓reduceDIte]
        have hch : Classical.choose hex = mu := emb₂.injective (Classical.choose_spec hex)
        rw [hch]
      have hrect : blockProj ⁻¹' {Y} = Set.pi (I₁ : Set ℤ) t₁ ×ˢ Set.pi (I₂ : Set Heisenberg3) t₂ := by
        ext ⟨x₁, x₂⟩
        simp only [blockProj, proj, Finset.restrict, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_prod, Set.mem_pi, Finset.mem_coe, I₁, I₂, Finset.mem_map, Finset.mem_univ,
          true_and, forall_exists_index, forall_apply_eq_imp_iff, funext_iff, Prod.ext_iff]
        simp_rw [ht₁_eq, ht₂_eq, Set.mem_singleton_iff]
        have hc1 : ∀ (m : Fin K) (k : J₁),
            (S_mix.act (Heisenberg3.U ^ (sh m)) (x₁, x₂)).1 k.1 = x₁ (emb₁ (m, k)) := by
          intro m k
          rw [heis_U_zpow]
          change x₁ (k.1 + (sh m + 0)) = x₁ (k.1 + sh m)
          rw [add_zero]
        have hc2 : ∀ (m : Fin K) (u : J₂),
            (S_mix.act (Heisenberg3.U ^ (sh m)) (x₁, x₂)).2 u.1 = x₂ (emb₂ (m, u)) :=
          fun _ _ => rfl
        constructor
        · intro h
          refine ⟨fun ⟨m, k⟩ => ?_, fun ⟨m, u⟩ => ?_⟩
          · rw [← hc1 m k]; exact (h m).1 k
          · rw [← hc2 m u]; exact (h m).2 u
        · rintro ⟨h1, h2⟩ m
          refine ⟨fun k => ?_, fun u => ?_⟩
          · rw [hc1 m k]; exact h1 (m, k)
          · rw [hc2 m u]; exact h2 (m, u)
      rw [hrect, μ_mix, Measure.prod_prod,
        μ₁, Measure.infinitePi_pi (fun _ : ℤ => fairCoin) (fun _ _ => trivial),
        μ₂, Measure.infinitePi_pi (fun _ : Heisenberg3 => fairCoin) (fun _ _ => trivial)]
      rw [Finset.prod_map, Finset.prod_map]
      simp_rw [ht₁_eq, ht₂_eq, fairCoin_singleton]
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp [c₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm J₁.card K, mul_comm J₂.card K]
    have hset : Q_K ⁻¹' {w} =
        ⋃ Y ∈ Fintype.piFinset (fun m : Fin K =>
          Finset.univ.filter (fun y : α => decide (y ∈ S) = w m)),
          blockProj ⁻¹' {Y} := by
      ext p
      simp only [Q_K, q, blockProj, proj, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iUnion, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        funext_iff]
      exact ⟨fun h => ⟨fun m => (J₁.restrict (S_mix.act (Heisenberg3.U ^ sh m) p).1,
        J₂.restrict (S_mix.act (Heisenberg3.U ^ sh m) p).2), h, fun _ => rfl⟩,
        fun ⟨Y, hY, hpY⟩ m => by rw [hpY m]; exact hY m⟩
    change μ_mix (Q_K ⁻¹' {w}) = ∏ m : Fin K, μ_mix (q ⁻¹' {w m})
    rw [hset, measure_biUnion_finset]
    · simp_rw [hmulti_atom, hq_val, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset,
        Nat.cast_prod]
      rw [← Finset.prod_mul_distrib]
    · intro Y₁ _ Y₂ _ hne; exact Disjoint.preimage blockProj (Set.disjoint_singleton.mpr hne)
    · intro Y _; exact hm_block MeasurableSet.of_discrete

private theorem shannonEntropy_fintype_irrel {Y ι : Type*} [MeasurableSpace Y]
    (inst₁ inst₂ : Fintype ι) (ν : Measure Y) (p : Y → ι) :
    @shannonEntropy Y ι _ inst₁ ν p = @shannonEntropy Y ι _ inst₂ ν p := by
  unfold shannonEntropy
  have huniv : @Finset.univ ι inst₁ = @Finset.univ ι inst₂ := by
    ext a
    exact ⟨fun _ => @Fintype.complete ι inst₂ a, fun _ => @Fintype.complete ι inst₁ a⟩
  rw [huniv]

private theorem eventually_lt_of_limsup_eq_zero {u v : ℕ → ℝ}
    (hlim : Filter.limsup u atTop = 0) (heq : ∀ N, u N = v N)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, v N < ε := by
  have huv : u = v := funext heq
  subst huv
  exact eventually_lt_of_limsup_lt (hlim.trans_lt hε) hbdd

private theorem measurable_decide_mem {E : Set X_mix} (hE : MeasurableSet E) :
    Measurable (fun p : X_mix => decide (p ∈ E)) := by
  intro t _
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · have : (fun p : X_mix => decide (p ∈ E)) ⁻¹' t = Set.univ := by
      ext p; cases h : decide (p ∈ E) <;> simp_all
    rw [this]; exact MeasurableSet.univ
  · have : (fun p : X_mix => decide (p ∈ E)) ⁻¹' t = E := by
      ext p; by_cases hp : p ∈ E <;> simp [hp, ht, hf]
    rw [this]; exact hE
  · have : (fun p : X_mix => decide (p ∈ E)) ⁻¹' t = Eᶜ := by
      ext p; by_cases hp : p ∈ E <;> simp [hp, ht, hf]
    rw [this]; exact hE.compl
  · have : (fun p : X_mix => decide (p ∈ E)) ⁻¹' t = ∅ := by
      ext p; cases h : decide (p ∈ E) <;> simp_all
    rw [this]; exact MeasurableSet.empty

private theorem zero_entropy_set_trivial {A : Set X_mix} (hA : MeasurableSet A)
    (hent : folnerPartitionEntropy S_mix FseqU (fun p => decide (p ∈ A)) = 0) :
    μ_mix A = 0 ∨ μ_mix Aᶜ = 0 := by
  let pA : X_mix → Bool := fun p => decide (p ∈ A)
  have hpA_meas : Measurable pA := measurable_decide_mem hA
  -- First show `(N : ℝ)⁻¹ * shannonEntropy μ_mix (joinOver S_mix (FseqU N) pA) → 0`
  let uEnt : ℕ → ℝ :=
    fun N => ((FseqU N).card : ℝ)⁻¹ * shannonEntropy μ_mix (joinOver S_mix (FseqU N) pA)
  have hu_nn : ∀ N, 0 ≤ uEnt N := fun N =>
    mul_nonneg (by positivity) (shannonEntropy_nonneg μ_mix _)
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop uEnt := by
    refine ⟨2, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
    by_cases hN0 : N = 0
    · subst hN0; simp [uEnt, FseqU_card]
    · have hNpos : (0 : ℝ) < ((FseqU N).card : ℝ) := by
        rw [FseqU_card]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hj_meas : Measurable (joinOver S_mix (FseqU N) pA) :=
        Measurable.of_eval fun g : FseqU N => hpA_meas.comp (S_mix.mp g.1).measurable
      -- Reindex `FseqU N → Bool` to `Fin (FseqU N).card → Bool`
      let eFin : FseqU N ≃ Fin (FseqU N).card :=
        (Fintype.equivFin (FseqU N)).trans (finCongr (Fintype.card_coe (FseqU N)))
      let eFun : (FseqU N → Bool) ≃ (Fin (FseqU N).card → Bool) :=
        Equiv.piCongrLeft' (fun _ => Bool) eFin
      have hent_le : shannonEntropy μ_mix (joinOver S_mix (FseqU N) pA) ≤
          2 * ((FseqU N).card : ℝ) := by
        rw [← shannonEntropy_equiv_comp μ_mix _ eFun]
        have hm_comp : Measurable (eFun ∘ joinOver S_mix (FseqU N) pA) :=
          Measurable.of_eval fun i : Fin (FseqU N).card =>
            (measurable_pi_apply (eFin.symm i)).comp hj_meas
        calc shannonEntropy μ_mix (eFun ∘ joinOver S_mix (FseqU N) pA)
            ≤ ∑ m : Fin (FseqU N).card,
                shannonEntropy μ_mix (fun p => (eFun (joinOver S_mix (FseqU N) pA p)) m) :=
              shannonEntropy_pi_le μ_mix _ _ hm_comp
          _ ≤ ∑ _m : Fin (FseqU N).card, (2 : ℝ) :=
              Finset.sum_le_sum fun m _ => shannonEntropy_bool_le_two μ_mix _
          _ = 2 * ((FseqU N).card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      dsimp [uEnt]
      calc ((FseqU N).card : ℝ)⁻¹ * shannonEntropy μ_mix (joinOver S_mix (FseqU N) pA)
          ≤ ((FseqU N).card : ℝ)⁻¹ * (2 * ((FseqU N).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hent_le (inv_nonneg.mpr hNpos.le)
        _ = 2 := by field_simp
  have hu_tendsto : Tendsto uEnt atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_ev : ∀ᶠ N in atTop, uEnt N < ε := by
      rw [folnerPartitionEntropy] at hent
      exact eventually_lt_of_limsup_eq_zero hent
        (fun N => congrArg (((FseqU N).card : ℝ)⁻¹ * ·)
          (shannonEntropy_fintype_irrel _ _ μ_mix (joinOver S_mix (FseqU N) pA)))
        hu_bdd hε
    rw [Filter.eventually_atTop] at hlt_ev
    obtain ⟨N₀, hN₀⟩ := hlt_ev
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn N)]
    exact hN₀ N hN
  -- Step 2: For any finite cylinder `C`, `binEnt (μ_mix C).toReal ≤ binEnt (μ_mix (symmDiff A C)).toReal`
  have hcyl_ineq : ∀ C : Set X_mix, IsFinCyl C →
      binEnt (μ_mix C).toReal ≤ binEnt (μ_mix (symmDiff A C)).toReal := by
    intro C hC
    have hCm : MeasurableSet C := isFinCyl_measurableSet hC
    obtain ⟨L, hL1, hiid⟩ := finCyl_iid_block_entropy hC
    let q : X_mix → Bool := fun p => decide (p ∈ C)
    have hq_meas : Measurable q := measurable_decide_mem hCm
    have hfor_K : ∀ K : ℕ, 1 ≤ K →
        binEnt (μ_mix C).toReal ≤
          (L : ℝ) * uEnt (K * L) + binEnt (μ_mix (symmDiff A C)).toReal := by
      intro K hK1
      let P_K : X_mix → Fin K → Bool :=
        fun p m => pA (S_mix.act (Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ)) p)
      let Q_K : X_mix → Fin K → Bool :=
        fun p m => q (S_mix.act (Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ)) p)
      let D_K : X_mix → Fin K → Bool :=
        fun p m => xor (P_K p m) (Q_K p m)
      have hPK_m : Measurable P_K :=
        Measurable.of_eval fun m : Fin K => hpA_meas.comp (S_mix.mp _).measurable
      have hQK_m : Measurable Q_K :=
        Measurable.of_eval fun m : Fin K => hq_meas.comp (S_mix.mp _).measurable
      have hDK_m : Measurable D_K :=
        Measurable.of_eval fun m : Fin K => fun t _ =>
          (((measurable_pi_apply m).comp hPK_m).prodMk ((measurable_pi_apply m).comp hQK_m))
            (t := (fun ab : Bool × Bool => xor ab.1 ab.2) ⁻¹' t) MeasurableSet.of_discrete
      -- `Q_K` entropy equals `K * binEnt (μ_mix C).toReal`
      have hQK_ent : shannonEntropy μ_mix Q_K = (K : ℝ) * binEnt (μ_mix C).toReal := by
        rw [hiid K, shannonEntropy_decide_eq_binEnt hCm]
      -- `Q_K = snd ∘ (P_K, Q_K)` and `(P_K, Q_K) = xorEquiv ∘ (P_K, D_K)`
      let xorEquiv : (Fin K → Bool) × (Fin K → Bool) ≃ (Fin K → Bool) × (Fin K → Bool) :=
        { toFun := fun uv => (uv.1, fun m => xor (uv.1 m) (uv.2 m))
          invFun := fun ud => (ud.1, fun m => xor (ud.1 m) (ud.2 m))
          left_inv := fun ⟨u, v⟩ => by
            refine Prod.ext rfl ?_
            funext m; dsimp only; cases u m <;> cases v m <;> rfl
          right_inv := fun ⟨u, d⟩ => by
            refine Prod.ext rfl ?_
            funext m; dsimp only; cases u m <;> cases d m <;> rfl }
      have hQK_le_PD : shannonEntropy μ_mix Q_K ≤
          shannonEntropy μ_mix P_K + ∑ m : Fin K, shannonEntropy μ_mix (fun p => D_K p m) := by
        have hcomp2 : (fun p => (P_K p, Q_K p)) = xorEquiv ∘ (fun p => (P_K p, D_K p)) := by
          funext p
          refine Prod.ext rfl ?_
          funext m; dsimp [xorEquiv, D_K]; cases P_K p m <;> cases Q_K p m <;> rfl
        calc shannonEntropy μ_mix Q_K
            ≤ shannonEntropy μ_mix (fun p => (P_K p, Q_K p)) :=
              shannonEntropy_comp_le μ_mix (hPK_m.prodMk hQK_m) Prod.snd
          _ = shannonEntropy μ_mix (fun p => (P_K p, D_K p)) := by
              rw [hcomp2]; exact shannonEntropy_equiv_comp μ_mix _ xorEquiv
          _ ≤ shannonEntropy μ_mix P_K + shannonEntropy μ_mix D_K :=
              shannonEntropy_prod_le μ_mix hPK_m hDK_m
          _ ≤ shannonEntropy μ_mix P_K +
                ∑ m : Fin K, shannonEntropy μ_mix (fun p => D_K p m) :=
              add_le_add le_rfl (shannonEntropy_pi_le μ_mix K D_K hDK_m)
      -- Each `D_K · m` has entropy `binEnt (μ_mix (symmDiff A C)).toReal`
      have hDm_ent : ∀ m : Fin K,
          shannonEntropy μ_mix (fun p => D_K p m) = binEnt (μ_mix (symmDiff A C)).toReal := by
        intro m
        let g_m := Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ)
        have hD_eq : (fun p => D_K p m) = (fun p => decide (p ∈ symmDiff A C)) ∘ S_mix.act g_m := by
          funext p
          change xor (decide (S_mix.act g_m p ∈ A)) (decide (S_mix.act g_m p ∈ C)) =
            decide (S_mix.act g_m p ∈ symmDiff A C)
          by_cases h1 : S_mix.act g_m p ∈ A <;> by_cases h2 : S_mix.act g_m p ∈ C <;>
            simp [Set.mem_symmDiff, h1, h2]
        have hmp_inv : shannonEntropy μ_mix ((fun p => decide (p ∈ symmDiff A C)) ∘ S_mix.act g_m) =
            shannonEntropy μ_mix (fun p => decide (p ∈ symmDiff A C)) := by
          unfold shannonEntropy
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Set.preimage_comp, (S_mix.mp g_m).measure_preimage]
          have hsdm : MeasurableSet (symmDiff A C) := hA.symmDiff hCm
          by_cases hb : b = true
          · subst hb
            have : (fun p => decide (p ∈ symmDiff A C)) ⁻¹' {true} = symmDiff A C := by
              ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
            rw [this]; exact hsdm.nullMeasurableSet
          · have hbf : b = false := by cases b <;> simp_all
            subst hbf
            have : (fun p => decide (p ∈ symmDiff A C)) ⁻¹' {false} = (symmDiff A C)ᶜ := by
              ext p
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
                decide_eq_false_iff_not]
            rw [this]; exact hsdm.compl.nullMeasurableSet
        rw [hD_eq, hmp_inv, shannonEntropy_decide_eq_binEnt (hA.symmDiff hCm)]
      -- `P_K` is a projection of `joinOver S_mix (FseqU (K * L)) pA`
      have hPK_le_join : shannonEntropy μ_mix P_K ≤
          shannonEntropy μ_mix (joinOver S_mix (FseqU (K * L)) pA) := by
        have hmem_m : ∀ m : Fin K,
            Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ) ∈ FseqU (K * L) := by
          intro m
          exact mem_FseqU_of_lt (Nat.mul_lt_mul_of_pos_right m.isLt (by omega))
        let π : (FseqU (K * L) → Bool) → (Fin K → Bool) :=
          fun w m => w ⟨Heisenberg3.U ^ (((m : ℕ) * L : ℕ) : ℤ), hmem_m m⟩
        have hPK_comp : P_K = π ∘ joinOver S_mix (FseqU (K * L)) pA := rfl
        have hj_meas : Measurable (joinOver S_mix (FseqU (K * L)) pA) :=
          Measurable.of_eval fun g : FseqU (K * L) => hpA_meas.comp (S_mix.mp g.1).measurable
        rw [hPK_comp]
        exact shannonEntropy_comp_le μ_mix hj_meas π
      simp_rw [hDm_ent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hQK_le_PD
      rw [hQK_ent] at hQK_le_PD
      have hcomb : (K : ℝ) * binEnt (μ_mix C).toReal ≤
          shannonEntropy μ_mix (joinOver S_mix (FseqU (K * L)) pA) +
            (K : ℝ) * binEnt (μ_mix (symmDiff A C)).toReal := by
        linarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
      have hdiv := (le_div_iff₀' hK_pos).mpr hcomb
      have hrhs : (shannonEntropy μ_mix (joinOver S_mix (FseqU (K * L)) pA) +
            (K : ℝ) * binEnt (μ_mix (symmDiff A C)).toReal) / (K : ℝ) =
          (L : ℝ) * uEnt (K * L) + binEnt (μ_mix (symmDiff A C)).toReal := by
        dsimp [uEnt]
        rw [FseqU_card, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hK_pos.ne']
        congr 1
        field_simp
      rwa [hrhs] at hdiv
    -- Let `K → ∞` in `hfor_K`
    have hsubseq : Tendsto (fun K : ℕ =>
        (L : ℝ) * uEnt (K * L) + binEnt (μ_mix (symmDiff A C)).toReal)
        atTop (𝓝 (binEnt (μ_mix (symmDiff A C)).toReal)) := by
      have hmul_atTop : Tendsto (fun K : ℕ => K * L) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_right a (by omega))⟩
      have h1 := (hu_tendsto.comp hmul_atTop).const_mul (L : ℝ)
      simpa using h1.add_const (binEnt (μ_mix (symmDiff A C)).toReal)
    refine ge_of_tendsto hsubseq ?_
    filter_upwards [eventually_ge_atTop 1] with K hK1
    exact hfor_K K hK1
  -- Step 3: Approximate `A` by finite cylinders `C_n` with `(μ_mix (symmDiff A C_n)).toReal < (n + 1)⁻¹`
  have hex_seq : ∀ n : ℕ, ∃ C : Set X_mix,
      IsFinCyl C ∧ (μ_mix (symmDiff A C)).toReal < (((n + 1 : ℕ) : ℝ))⁻¹ :=
    fun n => approx_finCyl_of_measurableSet hA (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  choose C_seq hC_seq hsd_seq using hex_seq
  have hsd_tendsto : Tendsto (fun n : ℕ => (μ_mix (symmDiff A (C_seq n))).toReal)
      atTop (𝓝 0) := by
    have hinv_t : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by push_cast; ring
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => (hsd_seq n).le) hinv_t
  have hmeas_tendsto : Tendsto (fun n : ℕ => (μ_mix (C_seq n)).toReal)
      atTop (𝓝 ((μ_mix A).toReal)) := by
    have hdist_le : ∀ n : ℕ,
        |(μ_mix (C_seq n)).toReal - (μ_mix A).toReal| ≤
          (μ_mix (symmDiff A (C_seq n))).toReal := by
      intro n
      have hsub1 : C_seq n ⊆ A ∪ symmDiff A (C_seq n) := by
        intro x hx; simp only [Set.mem_union, Set.mem_symmDiff]; tauto
      have hsub2 : A ⊆ C_seq n ∪ symmDiff A (C_seq n) := by
        intro x hx; simp only [Set.mem_union, Set.mem_symmDiff]; tauto
      have hle1 : (μ_mix (C_seq n)).toReal ≤
          (μ_mix A).toReal + (μ_mix (symmDiff A (C_seq n))).toReal := by
        have hm : μ_mix (C_seq n) ≤ μ_mix A + μ_mix (symmDiff A (C_seq n)) :=
          (measure_mono hsub1).trans (measure_union_le _ _)
        exact (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ_mix _).ne, (measure_lt_top μ_mix _).ne⟩) hm).trans
          (ENNReal.toReal_add (measure_lt_top μ_mix _).ne (measure_lt_top μ_mix _).ne).le
      have hle2 : (μ_mix A).toReal ≤
          (μ_mix (C_seq n)).toReal + (μ_mix (symmDiff A (C_seq n))).toReal := by
        have hm : μ_mix A ≤ μ_mix (C_seq n) + μ_mix (symmDiff A (C_seq n)) :=
          (measure_mono hsub2).trans (measure_union_le _ _)
        exact (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(measure_lt_top μ_mix _).ne, (measure_lt_top μ_mix _).ne⟩) hm).trans
          (ENNReal.toReal_add (measure_lt_top μ_mix _).ne (measure_lt_top μ_mix _).ne).le
      rw [abs_le]; constructor <;> linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsd_tendsto ε hε
    refine ⟨N₀, fun n hn => ?_⟩
    have hd := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hdist_le n) hd
  have hbin_A_le0 : binEnt (μ_mix A).toReal ≤ 0 := by
    have hlhs : Tendsto (fun n => binEnt (μ_mix (C_seq n)).toReal)
        atTop (𝓝 (binEnt (μ_mix A).toReal)) :=
      (continuous_binEnt.tendsto _).comp hmeas_tendsto
    have hrhs : Tendsto (fun n => binEnt (μ_mix (symmDiff A (C_seq n))).toReal)
        atTop (𝓝 0) := by
      have hc := (continuous_binEnt.tendsto 0).comp hsd_tendsto
      rwa [binEnt_zero] at hc
    exact le_of_tendsto_of_tendsto' hlhs hrhs fun n => hcyl_ineq (C_seq n) (hC_seq n)
  have ht0 : 0 ≤ (μ_mix A).toReal := ENNReal.toReal_nonneg
  have ht1 : (μ_mix A).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rcases binEnt_le_zero_to_zero_or_one ht0 ht1 hbin_A_le0 with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff (μ_mix A)).mp h0 |>.resolve_right (measure_lt_top μ_mix A).ne
  · right
    rw [prob_compl_eq_one_sub hA]
    have hμA1 : μ_mix A = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_lt_top μ_mix A).ne, h1, ENNReal.ofReal_one]
    rw [hμA1, tsub_self]

private def nullConullMS : MeasurableSpace X_mix where
  MeasurableSet' s := MeasurableSet s ∧ (μ_mix s = 0 ∨ μ_mix sᶜ = 0)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl s := fun ⟨hsm, hsc⟩ =>
    ⟨hsm.compl, by rw [compl_compl]; exact hsc.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
    by_cases hall0 : ∀ n, μ_mix (f n) = 0
    · exact Or.inl (measure_iUnion_null hall0)
    · obtain ⟨n₀, hn₀⟩ : ∃ n₀, μ_mix (f n₀) ≠ 0 := by
        by_contra h; exact hall0 fun n => Classical.not_not.mp fun hn => h ⟨n, hn⟩
      have hc0 : μ_mix (f n₀)ᶜ = 0 := ((hf n₀).2).resolve_left hn₀
      right
      refine measure_mono_null ?_ hc0
      rw [Set.compl_iUnion]
      exact Set.iInter_subset _ n₀

private theorem condExp_f₁_mix_pinskerU.{u} :
    μ_mix[f₁_mix | abelianPinsker S_mix (Subgroup.zpowers Heisenberg3.U) eU_mix.{u}] =ᵐ[μ_mix] 0 := by
  have hpinsker_le : abelianPinsker S_mix (Subgroup.zpowers Heisenberg3.U) eU_mix.{u} ≤
      nullConullMS := by
    unfold abelianPinsker
    refine sSup_le ?_
    rintro m ⟨A, hAm, rfl, hent⟩
    have hbox_eq :
        (fun N => (fgAbelianBox eU_mix.{u} N).map ⟨Subtype.val, Subtype.val_injective⟩) =
          FseqU := funext fgAbelianBox_eU_mix_eq.{u}
    rw [hbox_eq] at hent
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨hAm, zero_entropy_set_trivial hAm hent⟩
  have hnc_le_amb : nullConullMS ≤ Prod.instMeasurableSpace :=
    fun _ hs => hs.1
  have hm_amb : abelianPinsker S_mix (Subgroup.zpowers Heisenberg3.U) eU_mix.{u} ≤
      Prod.instMeasurableSpace :=
    le_trans hpinsker_le hnc_le_amb
  have : IsFiniteMeasure (μ_mix.trim hm_amb) := isFiniteMeasure_trim hm_amb
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_amb integrable_f₁_mix
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
  simp only [Pi.zero_apply, integral_zero]
  obtain ⟨_, h0 | hc0⟩ := hpinsker_le s hs
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · have hrestr : μ_mix.restrict s = μ_mix :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc0)
    rw [hrestr, integral_f₁_mix_eq_zero]

/-- Theorem 9(b) (Unconditional): Sharpness of commutator transversality via the faithful
diagonal Bernoulli `H_3(ℤ)`-action on `({false, true}^ℤ) × ({false, true}^{H_3(ℤ)})`. -/
theorem thm_mixing_b :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (S : MPSystem Heisenberg3 X μ)
      (φ : IntHom Heisenberg3.subUZ)
      (fil : CovariantFiltration S Heisenberg3.subUZ φ)
      (eU : Subgroup.zpowers Heisenberg3.U ≃* Multiplicative (Fin 1 → ℤ) × PUnit)
      (f₁ f₂ : X → ℂ),
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      (evalInt φ ⟨Heisenberg3.U, Subgroup.subset_closure (Or.inl rfl)⟩ = 1) ∧
      (evalInt φ ⟨Heisenberg3.Z, Subgroup.subset_closure (Or.inr rfl)⟩ = 0) ∧
      Measurable f₁ ∧ Measurable f₂ ∧
      (∀ x, ‖f₁ x‖ ≤ 1) ∧ (∀ x, ‖f₂ x‖ ≤ 1) ∧
      (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) ∧
      (μ[f₁ | abelianPinsker S (Subgroup.zpowers Heisenberg3.U) eU] =ᵐ[μ] 0) ∧
      (∀ (n : ℤ) (x : X),
        f₁ (S.act (Heisenberg3.U ^ n) x) * f₂ (S.act (Heisenberg3.V ^ n) x) = 1) := by
  refine ⟨X_mix, inferInstance, μ_mix, S_mix, φ_mix, fil_mix, eU_mix, f₁_mix, f₁_mix,
    S_mix_faithful, rfl, rfl, measurable_f₁_mix, measurable_f₁_mix,
    norm_f₁_mix_le, norm_f₁_mix_le,
    condExp_f₁_mix_F_neg_infty, condExp_f₁_mix_pinskerU, f₁_mix_orbit_prod_eq_one⟩

end NilpotentGowers.Proofs.MixingSharpness
