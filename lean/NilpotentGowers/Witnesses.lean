-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators commutatorElement

namespace NilpotentGowers.Witnesses

/-! ## Non-vacuous witnesses for core definitions (Heisenberg3, Engel length, Solenoid6) -/

theorem heisenberg3_comm_UV : ⁅Heisenberg3.U, Heisenberg3.V⁆ = Heisenberg3.Z := by
  decide

theorem heisenberg3_Z_ne_one : Heisenberg3.Z ≠ (1 : Heisenberg3) := by
  decide

theorem heisenberg3_comm_UZ : Commute Heisenberg3.U Heisenberg3.Z := by
  change Heisenberg3.U * Heisenberg3.Z = Heisenberg3.Z * Heisenberg3.U
  apply Heisenberg3.ext <;> decide

theorem heisenberg3_comm_VZ : Commute Heisenberg3.V Heisenberg3.Z := by
  change Heisenberg3.V * Heisenberg3.Z = Heisenberg3.Z * Heisenberg3.V
  apply Heisenberg3.ext <;> decide

theorem heisenberg3_not_comm_UV : ¬ Commute Heisenberg3.U Heisenberg3.V := by
  intro h
  have hc : (Heisenberg3.U * Heisenberg3.V).c = (Heisenberg3.V * Heisenberg3.U).c :=
    congrArg Heisenberg3.c h
  change (0 : ℤ) = -1 at hc
  omega

theorem heisenberg3_comm_eq (x y : Heisenberg3) :
    ⁅x, y⁆ = ⟨0, 0, x.a * y.b - x.b * y.a⟩ := by
  change (x * y) * x⁻¹ * y⁻¹ = _
  apply Heisenberg3.ext
  · change (((x.a + y.a) + (-x.a)) + (-y.a)) = 0; ring
  · change (((x.b + y.b) + (-x.b)) + (-y.b)) = 0; ring
  · change (((x.c + y.c - x.b * y.a) + (-x.c - x.a * x.b) - (x.b + y.b) * (-x.a)) +
      (-y.c - y.a * y.b) - ((x.b + y.b) + (-x.b)) * (-y.a)) = x.a * y.b - x.b * y.a; ring

theorem heisenberg3_commutator_mem_center (x y : Heisenberg3) :
    ⁅x, y⁆ ∈ Subgroup.center Heisenberg3 := by
  rw [heisenberg3_comm_eq, Subgroup.mem_center_iff]
  intro z
  apply Heisenberg3.ext
  · change z.a + 0 = 0 + z.a; ring
  · change z.b + 0 = 0 + z.b; ring
  · change z.c + (x.a * y.b - x.b * y.a) - z.b * 0 =
      (x.a * y.b - x.b * y.a) + z.c - 0 * z.a; ring

theorem heisenberg3_isNilpotentOfStep2 : IsNilpotentOfStep 2 Heisenberg3 := by
  refine ⟨by norm_num, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_zero, eq_bot_iff]
  rw [Subgroup.commutator_le]
  intro x hx y _
  have hxZ : x ∈ Subgroup.center Heisenberg3 := by
    refine Subgroup.commutator_le.mpr ?_ hx
    intro a _ b _
    exact heisenberg3_commutator_mem_center a b
  rw [Subgroup.mem_center_iff] at hxZ
  have hxy : x * y = y * x := (hxZ y).symm
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  exact hxy

theorem heisenberg3_engelLength_UV : engelLength 2 Heisenberg3.U Heisenberg3.V = 2 := by
  classical
  unfold engelLength
  simp only [heisenberg3_not_comm_UV, ↓reduceIte]
  apply le_antisymm
  · exact Nat.findGreatest_le 2
  · apply Nat.le_findGreatest (le_refl 2)
    refine ⟨le_refl 2, fun _ => 1, ?_⟩
    decide

theorem heisenberg3_solenoidAct_one (x : ℤ → Solenoid6) :
    solenoidAct 1 x = x := by
  funext k
  change ((solenoidAlpha3.toEquiv : Equiv.Perm Solenoid6) ^ (0 : ℤ))
    (((solenoidAlpha2.toEquiv : Equiv.Perm Solenoid6) ^ ((0 : ℤ) - 0 * (k - 0))) (x (k - 0))) = x k
  simp

theorem heisenberg3_solenoidAct_mul (g h : Heisenberg3) (x : ℤ → Solenoid6) :
    solenoidAct (g * h) x = solenoidAct g (solenoidAct h x) := by
  funext k
  simp only [solenoidAct]
  let e2 : Equiv.Perm Solenoid6 := solenoidAlpha2.toEquiv
  let e3 : Equiv.Perm Solenoid6 := solenoidAlpha3.toEquiv
  have hcomm_equiv : Commute e2 e3 := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    funext j
    change (2 : ℕ) • ((3 : ℕ) • s.1 j) = (3 : ℕ) • ((2 : ℕ) • s.1 j)
    rw [smul_comm]
  have hcomm : ∀ (a b : ℤ) (t : Solenoid6),
      (e2 ^ a) ((e3 ^ b) t) = (e3 ^ b) ((e2 ^ a) t) := by
    intro a b t
    have hpow := (hcomm_equiv.zpow_left a).zpow_right b
    exact congrArg (fun f : Equiv.Perm Solenoid6 => f t) hpow
  change (e3 ^ (g * h).b) ((e2 ^ ((g * h).c - (g * h).b * (k - (g * h).a))) (x (k - (g * h).a))) =
    (e3 ^ g.b) ((e2 ^ (g.c - g.b * (k - g.a)))
      ((e3 ^ h.b) ((e2 ^ (h.c - h.b * (k - g.a - h.a))) (x (k - g.a - h.a)))))
  rw [hcomm (g.c - g.b * (k - g.a)) h.b]
  have hm3 : ∀ (a b : ℤ) (t : Solenoid6), (e3 ^ a) ((e3 ^ b) t) = (e3 ^ (a + b)) t := by
    intro a b t; rw [zpow_add]; rfl
  have hm2 : ∀ (a b : ℤ) (t : Solenoid6), (e2 ^ a) ((e2 ^ b) t) = (e2 ^ (a + b)) t := by
    intro a b t; rw [zpow_add]; rfl
  rw [hm3, hm2]
  have ha : k - (g * h).a = k - g.a - h.a := by
    change k - (g.a + h.a) = k - g.a - h.a; ring
  have hb : (g * h).b = g.b + h.b := rfl
  have hc : (g * h).c - (g * h).b * (k - (g * h).a) =
      (g.c - g.b * (k - g.a)) + (h.c - h.b * (k - g.a - h.a)) := by
    change (g.c + h.c - g.b * h.a) - (g.b + h.b) * (k - (g.a + h.a)) = _
    ring
  rw [hc, ha, hb]

end NilpotentGowers.Witnesses
