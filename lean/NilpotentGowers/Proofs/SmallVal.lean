-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs

@[expose] public section
noncomputable section

open scoped BigOperators NNReal

namespace NilpotentGowers.Proofs

/-! ## Lemma 12: Polynomial small-value count -/

private lemma card_symBox_sv {N : ℕ} (hN : 1 ≤ N) : (symBox N).card = 2 * N - 1 := by
  unfold symBox
  rw [Int.card_Ioo]
  omega

/-- Helper extracting integer cardinality bound from `MvPolynomial.schwartz_zippel_totalDegree`. -/
private lemma schwartz_zippel_card_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial (Fin d) R} (hP : P ≠ 0)
    (S : Finset R) (hS : 1 ≤ S.card) :
    ((Fintype.piFinset (fun _ : Fin d => S)).filter (fun x => MvPolynomial.eval x P = 0)).card ≤
      P.totalDegree * S.card ^ (d - 1) := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP S
  have hSpos : (0 : NNRat) < (S.card : NNRat) := by exact_mod_cast hS
  have hpow_eq : (S.card : NNRat) ^ d = (S.card : NNRat) * (S.card : NNRat) ^ (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  rw [hpow_eq] at hsz
  have hmul := (div_le_iff₀ (mul_pos hSpos (pow_pos hSpos (d - 1)))).mp hsz
  have hsimp : (P.totalDegree : NNRat) / (S.card : NNRat) *
      ((S.card : NNRat) * (S.card : NNRat) ^ (d - 1)) =
      (P.totalDegree : NNRat) * (S.card : NNRat) ^ (d - 1) := by
    rw [div_mul_eq_mul_div, mul_comm (S.card : NNRat), ← mul_assoc,
      mul_div_cancel_right₀ _ hSpos.ne']
  rw [hsimp] at hmul
  exact_mod_cast hmul

/-- Lemma 12(a): Schwartz–Zippel zero count on `(-N, N)^d ∩ ℤ^d` (`N ≥ 1`),
derived directly from Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`. -/
theorem lem_smallval_a {d N : ℕ} (hN : 1 ≤ N)
    (P : MvPolynomial (Fin d) ℚ) (hP : P ≠ 0) (hdeg : 1 ≤ P.totalDegree)
    (_hint : ∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) :
    ((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
      (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card ≤
      P.totalDegree * (2 * N - 1) ^ (d - 1) := by
  classical
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hP0 : P.totalDegree = 0 := by
      rw [P.eq_C_of_isEmpty]
      exact MvPolynomial.totalDegree_C _
    omega
  let S : Finset ℚ := (symBox N).image (Int.cast : ℤ → ℚ)
  have hScard : S.card = 2 * N - 1 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, card_symBox_sv hN]
  have hcard_eq :
      ((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card =
      ((Fintype.piFinset (fun _ : Fin d => S)).filter
        (fun x => MvPolynomial.eval x P = 0)).card := by
    refine Finset.card_bij (fun x _ i => (x i : ℚ)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      exact ⟨fun i => Finset.mem_image_of_mem _ (hx.1 i), hx.2⟩
    · intro x₁ _ x₂ _ h
      funext i
      exact Int.cast_injective (congrFun h i)
    · intro y hy
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      have hex : ∀ i, ∃ z ∈ symBox N, (z : ℚ) = y i := fun i => Finset.mem_image.mp (hy.1 i)
      choose x hxmem hxeq using hex
      refine ⟨x, ?_, funext hxeq⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨hxmem, ?_⟩
      simpa [funext hxeq] using hy.2
  rw [hcard_eq, ← hScard]
  exact schwartz_zippel_card_le hd hP S (by rw [hScard]; omega)

/-- Number of integers in a closed ball of radius `R ≥ 0` around a complex number `ζ`. -/
private lemma card_int_ball_le (s : Finset ℤ) (ζ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ((s.filter fun n : ℤ => ‖(n : ℂ) - ζ‖ ≤ R).card : ℝ) ≤ 2 * R + 3 := by
  let a : ℤ := ⌊ζ.re - R⌋
  let b : ℤ := ⌈ζ.re + R⌉
  have hsub : s.filter (fun n : ℤ => ‖(n : ℂ) - ζ‖ ≤ R) ⊆ Finset.Icc a b := by
    intro n hn
    have hnorm : ‖(n : ℂ) - ζ‖ ≤ R := (Finset.mem_filter.mp hn).2
    have hre : |(n : ℝ) - ζ.re| ≤ R := by
      calc |(n : ℝ) - ζ.re| = |((n : ℂ) - ζ).re| := by simp
        _ ≤ ‖(n : ℂ) - ζ‖ := Complex.abs_re_le_norm _
        _ ≤ R := hnorm
    rw [abs_le] at hre
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
  have hcard_le : (s.filter (fun n : ℤ => ‖(n : ℂ) - ζ‖ ≤ R)).card ≤ (Finset.Icc a b).card :=
    Finset.card_le_card hsub
  have hab : ((Finset.Icc a b).card : ℝ) ≤ 2 * R + 3 := by
    rw [Int.card_Icc]
    by_cases hle : b + 1 - a ≤ 0
    · rw [Int.toNat_of_nonpos hle]; simp; linarith
    · push Not at hle
      have hcast : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hle.le
      rw [hcast]
      push_cast
      have h1 : (b : ℝ) < ζ.re + R + 1 := Int.ceil_lt_add_one _
      have h2 : ζ.re - R - 1 < (a : ℝ) := Int.sub_one_lt_floor _
      linarith
  exact le_trans (by exact_mod_cast hcard_le) hab

/-- For a univariate polynomial `p ∈ ℂ[X]` of degree `D₁ ≥ 1` with `‖p.leadingCoeff‖ ≥ 1`,
at most `D₁ * (2 * B + 5)` integers `n ∈ s` satisfy `‖p.eval n‖ ≤ B` (for `B ≥ 0`). -/
private lemma card_int_poly_small_le' (s : Finset ℤ) (p : Polynomial ℂ)
    (hdeg : 1 ≤ p.natDegree) (hlc : 1 ≤ ‖p.leadingCoeff‖) {B : ℝ} (hB : 0 ≤ B) :
    ((s.filter fun n : ℤ => ‖p.eval (n : ℂ)‖ ≤ B).card : ℝ) ≤
      (p.natDegree : ℝ) * (2 * B + 5) := by
  classical
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hroots_card : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have hpow_mprod : ∀ (s : Multiset ℝ) {a : ℝ}, 0 ≤ a → (∀ x ∈ s, a ≤ x) → a ^ s.card ≤ s.prod := by
    intro s a ha hge
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b t ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
      have hb : a ≤ b := hge b (Multiset.mem_cons_self b t)
      have ht : a ^ t.card ≤ t.prod := ih fun x hx => hge x (Multiset.mem_cons_of_mem hx)
      exact mul_le_mul hb ht (pow_nonneg ha _) (le_trans ha hb)
  have hcover : s.filter (fun n : ℤ => ‖p.eval (n : ℂ)‖ ≤ B) ⊆
      p.roots.toFinset.biUnion (fun r => s.filter fun n : ℤ => ‖(n : ℂ) - r‖ ≤ B + 1) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have heval : ‖p.eval (n : ℂ)‖ =
        ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖(n : ℂ) - r‖).prod := by
      rw [hsplits.eval_eq_prod_roots (n : ℂ), norm_mul, hnorm_mprod, Multiset.map_map]
      rfl
    have hprod_le : (p.roots.map fun r => ‖(n : ℂ) - r‖).prod ≤ B := by
      have h1 : 1 * (p.roots.map fun r => ‖(n : ℂ) - r‖).prod ≤
          ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖(n : ℂ) - r‖).prod := by
        apply mul_le_mul_of_nonneg_right hlc
        exact Multiset.prod_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
          exact norm_nonneg _
      linarith [heval ▸ hn.2]
    by_contra hnot
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_filter, not_exists,
      not_and, not_le] at hnot
    have hge1 : ∀ x ∈ p.roots.map (fun r => ‖(n : ℂ) - r‖), B + 1 ≤ x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact (hnot r hr hn.1).le
    have hpow_le : (B + 1) ^ p.roots.card ≤ (p.roots.map fun r => ‖(n : ℂ) - r‖).prod := by
      have hcard_eq : (p.roots.map fun r => ‖(n : ℂ) - r‖).card = p.roots.card := Multiset.card_map _ _
      rw [← hcard_eq]
      exact hpow_mprod _ (by linarith) hge1
    have hB1 : B + 1 ≤ (B + 1) ^ p.roots.card := by
      calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
        _ ≤ (B + 1) ^ p.roots.card := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hcard_le : ((s.filter fun n : ℤ => ‖p.eval (n : ℂ)‖ ≤ B).card : ℝ) ≤
      ∑ r ∈ p.roots.toFinset, ((s.filter fun n : ℤ => ‖(n : ℂ) - r‖ ≤ B + 1).card : ℝ) := by
    have h3 : (s.filter fun n : ℤ => ‖p.eval (n : ℂ)‖ ≤ B).card ≤
        ∑ r ∈ p.roots.toFinset, (s.filter fun n : ℤ => ‖(n : ℂ) - r‖ ≤ B + 1).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    exact_mod_cast h3
  calc ((s.filter fun n : ℤ => ‖p.eval (n : ℂ)‖ ≤ B).card : ℝ)
      ≤ ∑ r ∈ p.roots.toFinset, (2 * (B + 1) + 3) := by
          refine le_trans hcard_le (Finset.sum_le_sum fun r _ => card_int_ball_le s r (by linarith))
    _ = (p.roots.toFinset.card : ℝ) * (2 * B + 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (p.natDegree : ℝ) * (2 * B + 5) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have : p.roots.toFinset.card ≤ p.natDegree := by
            rw [← hroots_card]; exact Multiset.toFinset_card_le _
          exact_mod_cast this

/-- Clear denominators of a rational multivariate polynomial. -/
private lemma exists_int_clear_den {d : ℕ} (P : MvPolynomial (Fin d) ℚ) :
    ∃ (q : ℕ) (P_int : MvPolynomial (Fin d) ℤ),
      1 ≤ q ∧ MvPolynomial.map (Int.castRingHom ℚ) P_int = (q : ℚ) • P := by
  classical
  let q : ℕ := ∏ m ∈ P.support, (P.coeff m).den
  have hq : 1 ≤ q := Finset.one_le_prod fun m _ => (P.coeff m).pos
  let P_int : MvPolynomial (Fin d) ℤ :=
    ∑ m ∈ P.support, MvPolynomial.monomial m
      ((P.coeff m).num * ((q / (P.coeff m).den : ℕ) : ℤ))
  refine ⟨q, P_int, hq, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
  have hcoeff : P_int.coeff m =
      if m ∈ P.support then (P.coeff m).num * ((q / (P.coeff m).den : ℕ) : ℤ) else 0 := by
    simp only [P_int, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  rw [hcoeff]
  by_cases hm : m ∈ P.support
  · simp only [hm, ↓reduceIte]
    change (((P.coeff m).num * ((q / (P.coeff m).den : ℕ) : ℤ) : ℤ) : ℚ) = (q : ℚ) * P.coeff m
    have hdvd : (P.coeff m).den ∣ q := Finset.dvd_prod_of_mem _ hm
    have hmul : ((P.coeff m).den : ℚ) * ((q / (P.coeff m).den : ℕ) : ℚ) = (q : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hrat : (P.coeff m) * ((P.coeff m).den : ℚ) = ((P.coeff m).num : ℚ) :=
      Rat.mul_den_eq_num (P.coeff m)
    rw [Int.cast_mul, Int.cast_natCast, ← hrat, mul_assoc, hmul, mul_comm]
  · simp only [hm, ↓reduceIte, MvPolynomial.notMem_support_iff.mp hm, map_zero, mul_zero]

/-- Lemma 12(b): Polynomial small-value count (eq. (24)) for a nonzero integer-valued polynomial
`P ∈ ℚ[x_1, ..., x_d]` of total degree `D ≥ 1`, uniform in `N ≥ 1` and `M ≥ 0`. -/
theorem lem_smallval_b {d : ℕ}
    (P : MvPolynomial (Fin d) ℚ) (hP : P ≠ 0) (hdeg : 1 ≤ P.totalDegree)
    (_hint : ∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (M : ℝ), 0 ≤ M →
      (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => |(MvPolynomial.eval (fun i => (x i : ℚ)) P : ℝ)| ≤ M)).card : ℝ) ≤
        C_P * (M + 1) * ((2 * (N : ℝ) - 1) ^ (d - 1)) := by
  classical
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : P.totalDegree = 0 := by rw [P.eq_C_of_isEmpty]; exact MvPolynomial.totalDegree_C _
    omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hex_var : ∃ i₀ : Fin (d' + 1), 1 ≤ P.degreeOf i₀ := by
    have hsup : ∃ m ∈ P.support, 1 ≤ m.sum (fun _ e => e) := by
      have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun m => m.sum (fun _ e => e)) hne
      refine ⟨m, hm, ?_⟩
      have hle : P.totalDegree ≤ m.sum (fun _ e => e) :=
        Finset.sup_le fun m' hm' => hmax m' hm'
      omega
    rcases hsup with ⟨m, hm, hm1⟩
    by_contra hall
    push Not at hall
    have hzero : ∀ i, m i = 0 := by
      intro i
      have h1 : m i ≤ P.degreeOf i := MvPolynomial.monomial_le_degreeOf i hm
      have h2 : P.degreeOf i < 1 := hall i
      omega
    have : m.sum (fun _ e => e) = 0 := by simp [Finsupp.sum_fintype, hzero]
    omega
  rcases hex_var with ⟨i₀, hi₀⟩
  let σ : Fin (d' + 1) ≃ Fin (d' + 1) := Equiv.swap 0 i₀
  let P' : MvPolynomial (Fin (d' + 1)) ℚ := MvPolynomial.rename σ P
  have hP'ne : P' ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.rename_injective _ σ.injective) (by simpa [P'] using h))
  obtain ⟨q, P_int, hq1, hPint_eq⟩ := exists_int_clear_den P'
  have hPint_ne : P_int ≠ 0 := by
    intro h
    rw [h, map_zero] at hPint_eq
    have hqne : (q : ℚ) ≠ 0 := by positivity
    have : P' = 0 := by
      have := congrArg ((q : ℚ)⁻¹ • ·) hPint_eq.symm
      simpa [hqne] using this
    exact hP'ne this
  let Q_int : Polynomial (MvPolynomial (Fin d') ℤ) := MvPolynomial.finSuccEquiv ℤ d' P_int
  let D₁ : ℕ := Q_int.natDegree
  let lead_int : MvPolynomial (Fin d') ℤ := Q_int.leadingCoeff
  have hQ_ne : Q_int ≠ 0 := by
    intro h
    exact hPint_ne ((MvPolynomial.finSuccEquiv ℤ d').injective (by simpa [Q_int] using h))
  have hlead_ne : lead_int ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hD₁ : 1 ≤ D₁ := by
    have hdeg_P' : 1 ≤ P'.degreeOf 0 := by
      have h1 : P'.degreeOf (σ i₀) = P.degreeOf i₀ :=
        MvPolynomial.degreeOf_rename_of_injective σ.injective i₀
      have h2 : σ i₀ = 0 := Equiv.swap_apply_right 0 i₀
      rw [h2] at h1
      omega
    have hsupp_eq : P_int.support = P'.support := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
      have hc := congrArg (fun f : MvPolynomial (Fin (d' + 1)) ℚ => f.coeff m) hPint_eq
      rw [MvPolynomial.coeff_map, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hc
      have hqne : (q : ℚ) ≠ 0 := by positivity
      constructor
      · intro hne h0
        rw [h0, mul_zero] at hc
        exact hne (Int.cast_eq_zero.mp hc)
      · intro hne h0
        rw [h0, map_zero] at hc
        exact hne ((mul_eq_zero.mp hc.symm).resolve_left hqne)
    have hdeg_Pint : P_int.degreeOf 0 = P'.degreeOf 0 := by
      simp [MvPolynomial.degreeOf_eq_sup, hsupp_eq]
    have hnat : Q_int.natDegree = P_int.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P_int
    omega
  let D_lead : ℕ := lead_int.totalDegree
  let C_P : ℝ := (D_lead : ℝ) + (D₁ : ℝ) * (2 * (q : ℝ) + 5) + 1
  refine ⟨C_P, by positivity, fun N hN M hM => ?_⟩
  have hcard_swap :
      ((Fintype.piFinset (fun _ : Fin (d' + 1) => symBox N)).filter
        (fun x => |(MvPolynomial.eval (fun i => (x i : ℚ)) P : ℝ)| ≤ M)).card =
      ((Fintype.piFinset (fun _ : Fin (d' + 1) => symBox N)).filter
        (fun x => |(MvPolynomial.eval (fun i => (x i : ℚ)) P' : ℝ)| ≤ M)).card := by
    refine Finset.card_bij (fun x _ i => x (σ.symm i)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun i => hx.1 (σ.symm i), ?_⟩
      have hev : MvPolynomial.eval (fun i => (x (σ.symm i) : ℚ)) P' =
          MvPolynomial.eval (fun i => (x i : ℚ)) P := by
        simp [P', MvPolynomial.eval_rename, Function.comp_def]
      rw [hev]; exact hx.2
    · intro x₁ _ x₂ _ h
      funext i
      have := congrFun h (σ i)
      simpa using this
    · intro y hy
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      refine ⟨fun i => y (σ i), ?_, by funext i; simp⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => hy.1 (σ i), ?_⟩
      have hev : MvPolynomial.eval (fun i => (y i : ℚ)) P' =
          MvPolynomial.eval (fun i => (y (σ i) : ℚ)) P := by
        simp [P', MvPolynomial.eval_rename, Function.comp_def]
      rw [← hev]; exact hy.2
  rw [hcard_swap]
  let box_all := Fintype.piFinset (fun _ : Fin (d' + 1) => symBox N)
  let box_tail := Fintype.piFinset (fun _ : Fin d' => symBox N)
  let S_filt := box_all.filter (fun x => |(MvPolynomial.eval (fun i => (x i : ℚ)) P' : ℝ)| ≤ M)
  let S_bad := S_filt.filter (fun x => MvPolynomial.eval (Fin.tail x) lead_int = 0)
  let S_good := S_filt.filter (fun x => MvPolynomial.eval (Fin.tail x) lead_int ≠ 0)
  have hsplit : S_filt.card = S_bad.card + S_good.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S_filt)
      (p := fun x => MvPolynomial.eval (Fin.tail x) lead_int = 0)]
  have hbad_le : (S_bad.card : ℝ) ≤ (D_lead : ℝ) * ((2 * (N : ℝ) - 1) ^ d') := by
    have hbad_sub : S_bad.card ≤
        ((box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0).card) * (symBox N).card := by
      have h1 : S_bad.card ≤
          (symBox N ×ˢ (box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x 0, Fin.tail x)) ?_ ?_
        · intro x hx
          have hx1 := Finset.mem_filter.mp hx
          have hx2 := Finset.mem_filter.mp hx1.1
          have hx3 := Fintype.mem_piFinset.mp hx2.1
          exact Finset.mem_product.mpr ⟨hx3 0,
            Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hx3 i.succ, hx1.2⟩⟩
        · intro x₁ _ x₂ _ h
          simp only [Prod.mk.injEq] at h
          funext i
          refine Fin.cases ?_ ?_ i
          · exact h.1
          · intro j; exact congrFun h.2 j
      rw [Finset.card_product, mul_comm] at h1
      exact h1
    have hsz_lead : ((box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0).card : ℝ) *
        ((symBox N).card : ℝ) ≤ (D_lead : ℝ) * ((2 * (N : ℝ) - 1) ^ d') := by
      by_cases hd'0 : d' = 0
      · subst hd'0
        have hzero : (box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x' _
          rw [lead_int.eq_C_of_isEmpty] at hlead_ne ⊢
          simpa using MvPolynomial.C_ne_zero.mp hlead_ne
        rw [hzero]; simp
      · have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero hd'0
        have hScard : (symBox N).card = 2 * N - 1 := card_symBox_sv hN
        have hnat := schwartz_zippel_card_le hd'1 hlead_ne (symBox N) (by rw [hScard]; omega)
        have hnat2 : (box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0).card *
            (symBox N).card ≤ D_lead * (2 * N - 1) ^ d' := by
          calc _ ≤ D_lead * (2 * N - 1) ^ (d' - 1) * (2 * N - 1) := by
                  rw [hScard] at hnat ⊢; exact Nat.mul_le_mul_right _ hnat
            _ = D_lead * ((2 * N - 1) ^ (d' - 1) * (2 * N - 1)) := by ring
            _ = D_lead * (2 * N - 1) ^ d' := by
                  rw [← pow_succ, show d' - 1 + 1 = d' by omega]
        have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul]; simp
        have hreal : (((box_tail.filter fun x' => MvPolynomial.eval x' lead_int = 0).card *
            (symBox N).card : ℕ) : ℝ) ≤ (D_lead : ℝ) * (2 * (N : ℝ) - 1) ^ d' := by
          rw [← hcast]; exact_mod_cast hnat2
        simpa [Nat.cast_mul] using hreal
    exact le_trans (by exact_mod_cast hbad_sub) hsz_lead
  have hgood_le : (S_good.card : ℝ) ≤
      ((2 * (N : ℝ) - 1) ^ d') * ((D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) := by
    let good_tails := box_tail.filter fun x' => MvPolynomial.eval x' lead_int ≠ 0
    have hcard_eq : S_good.card ≤
        ∑ x' ∈ good_tails,
          ((symBox N).filter fun x₀ : ℤ =>
            |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M).card := by
      have hbiU : S_good.card ≤
          (good_tails.biUnion fun x' =>
            ((symBox N).filter fun x₀ : ℤ =>
              |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M).image
                fun x₀ => (Fin.cons x₀ x' : Fin (d' + 1) → ℤ)).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [S_good, S_filt, box_all, good_tails, box_tail, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_image, Fintype.mem_piFinset] at hx ⊢
        refine ⟨Fin.tail x, ⟨fun i => hx.1.1 i.succ, hx.2⟩, x 0, ⟨hx.1.1 0, ?_⟩, ?_⟩
        · have hcons : (Fin.cons (x 0) (Fin.tail x) : Fin (d' + 1) → ℤ) = x := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          simpa [hcons] using hx.1.2
        · funext i; refine Fin.cases rfl (fun _ => rfl) i
      refine le_trans hbiU (le_trans Finset.card_biUnion_le ?_)
      exact Finset.sum_le_sum fun x' _ => Finset.card_image_le
    have hcast_le : (S_good.card : ℝ) ≤
        ∑ x' ∈ good_tails,
          (((symBox N).filter fun x₀ : ℤ =>
            |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M).card : ℝ) := by
      exact_mod_cast hcard_eq
    have hterm_le : ∀ x' ∈ good_tails,
        (((symBox N).filter fun x₀ : ℤ =>
          |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M).card : ℝ) ≤
          (D₁ : ℝ) * (2 * ((q : ℝ) * M) + 5) := by
      intro x' hx'
      have hne_lead : MvPolynomial.eval x' lead_int ≠ 0 := (Finset.mem_filter.mp hx').2
      let evC : MvPolynomial (Fin d') ℤ →+* ℂ :=
        (Int.castRingHom ℂ).comp (MvPolynomial.eval x')
      let pC : Polynomial ℂ := Q_int.map evC
      have hlc_ne : evC lead_int ≠ 0 := by
        change ((MvPolynomial.eval x' lead_int : ℤ) : ℂ) ≠ 0
        exact Int.cast_ne_zero.mpr hne_lead
      have hpC_deg : pC.natDegree = D₁ :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero evC hlc_ne
      have hpC_lc : 1 ≤ ‖pC.leadingCoeff‖ := by
        have hlc_eq : pC.leadingCoeff = ((MvPolynomial.eval x' lead_int : ℤ) : ℂ) := by
          rw [Polynomial.leadingCoeff, hpC_deg, Polynomial.coeff_map]
          rfl
        rw [hlc_eq, Complex.norm_intCast]
        have hge1 : (1 : ℤ) ≤ |MvPolynomial.eval x' lead_int| := Int.one_le_abs hne_lead
        exact_mod_cast hge1
      have hsub_filt :
          ((symBox N).filter fun x₀ : ℤ =>
            |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M) ⊆
          ((symBox N).filter fun x₀ : ℤ => ‖pC.eval (x₀ : ℂ)‖ ≤ (q : ℝ) * M) := by
        intro x₀ hx₀
        rw [Finset.mem_filter] at hx₀ ⊢
        refine ⟨hx₀.1, ?_⟩
        have hev_int : pC.eval (x₀ : ℂ) =
            ((MvPolynomial.eval (Fin.cons x₀ x' : Fin (d' + 1) → ℤ) P_int : ℤ) : ℂ) := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' x₀ P_int
          have hmap : pC = (Q_int.map (MvPolynomial.eval x')).map (Int.castRingHom ℂ) := by
            simp only [pC, evC, Polynomial.map_map]
          rw [hmap]
          change Polynomial.eval ((Int.castRingHom ℂ) x₀)
            ((Q_int.map (MvPolynomial.eval x')).map (Int.castRingHom ℂ)) = _
          rw [Polynomial.eval_map_apply, ← h1]
          rfl
        have hev_rat : ((MvPolynomial.eval (Fin.cons x₀ x' : Fin (d' + 1) → ℤ) P_int : ℤ) : ℚ) =
            (q : ℚ) * MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' := by
          have h1 := congrArg (MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ))) hPint_eq
          rw [MvPolynomial.eval_map, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at h1
          have h2 : MvPolynomial.eval₂ (Int.castRingHom ℚ)
              (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P_int =
              ((MvPolynomial.eval (Fin.cons x₀ x' : Fin (d' + 1) → ℤ) P_int : ℤ) : ℚ) := by
            exact (MvPolynomial.hom_eval₂ P_int (RingHom.id ℤ) (Int.castRingHom ℚ)
              (Fin.cons x₀ x' : Fin (d' + 1) → ℤ)).symm
          rw [h2] at h1
          exact h1
        have hnorm_eq : ‖pC.eval (x₀ : ℂ)‖ =
            (q : ℝ) * |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| := by
          rw [hev_int, Complex.norm_intCast]
          have hreal : ((MvPolynomial.eval (Fin.cons x₀ x' : Fin (d' + 1) → ℤ) P_int : ℤ) : ℝ) =
              (q : ℝ) * (MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ) := by
            exact_mod_cast hev_rat
          rw [hreal, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ))]
        rw [hnorm_eq]
        exact mul_le_mul_of_nonneg_left hx₀.2 (by positivity)
      have hcard_sub : (((symBox N).filter fun x₀ : ℤ =>
            |(MvPolynomial.eval (fun i => ((Fin.cons x₀ x' : Fin (d' + 1) → ℤ) i : ℚ)) P' : ℝ)| ≤ M).card : ℝ) ≤
          (((symBox N).filter fun x₀ : ℤ => ‖pC.eval (x₀ : ℂ)‖ ≤ (q : ℝ) * M).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      have hpoly_bd := card_int_poly_small_le' (symBox N) pC (hpC_deg ▸ hD₁) hpC_lc
        (B := (q : ℝ) * M) (by positivity)
      rw [hpC_deg] at hpoly_bd
      exact le_trans hcard_sub hpoly_bd
    calc (S_good.card : ℝ)
        ≤ ∑ _x' ∈ good_tails, ((D₁ : ℝ) * (2 * ((q : ℝ) * M) + 5)) :=
            le_trans hcast_le (Finset.sum_le_sum hterm_le)
      _ = (good_tails.card : ℝ) * ((D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (box_tail.card : ℝ) * ((D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = ((2 * (N : ℝ) - 1) ^ d') * ((D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) := by
            have hbc : box_tail.card = (2 * N - 1) ^ d' := by
              simp [box_tail, Fintype.card_piFinset, card_symBox_sv hN]
            have hcast : (((2 * N - 1) ^ d' : ℕ) : ℝ) = (2 * (N : ℝ) - 1) ^ d' := by
              rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul]; simp
            rw [hbc, hcast]
  have hS_real : (S_filt.card : ℝ) = (S_bad.card : ℝ) + (S_good.card : ℝ) := by
    exact_mod_cast hsplit
  have h2Npos : (0 : ℝ) ≤ (2 * (N : ℝ) - 1) ^ d' := by
    have : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    positivity
  change (S_filt.card : ℝ) ≤ C_P * (M + 1) * (2 * (N : ℝ) - 1) ^ d'
  rw [hS_real]
  calc (S_bad.card : ℝ) + (S_good.card : ℝ)
      ≤ (D_lead : ℝ) * (2 * (N : ℝ) - 1) ^ d' +
          (2 * (N : ℝ) - 1) ^ d' * ((D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) := add_le_add hbad_le hgood_le
    _ = ((D_lead : ℝ) + (D₁ : ℝ) * (2 * (q : ℝ) * M + 5)) * (2 * (N : ℝ) - 1) ^ d' := by ring
    _ ≤ (C_P * (M + 1)) * (2 * (N : ℝ) - 1) ^ d' := by
          apply mul_le_mul_of_nonneg_right _ h2Npos
          have hD1 : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg _
          have hDl : (0 : ℝ) ≤ (D_lead : ℝ) := Nat.cast_nonneg _
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
          dsimp only [C_P]
          nlinarith

end NilpotentGowers.Proofs
