-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers

/-! ## Section 1: Basic complex/combinatorial helpers and finite-interval Gowers norms (§1.1) -/

/-- Complex conjugation iterated `k` times: identity if `k` is even, complex conjugate if odd. -/
noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

/-- Hamming weight `|ω|` of a Boolean cube vertex `ω ∈ {0,1}^q`. -/
def bitWeight {q : ℕ} (ω : Fin q → Bool) : ℕ :=
  (Finset.univ.filter fun i => ω i = true).card

/-- Dot product `ω · v = ∑_{j} ω_j v_j` for `ω ∈ {0,1}^q` and `v ∈ ℤ^q`. -/
def bitDot {q : ℕ} (ω : Fin q → Bool) (v : Fin q → ℤ) : ℤ :=
  ∑ i : Fin q, if ω i then v i else 0

/-- Truncation `a · 1_{[1,N]}` of a sequence `a : ℤ → ℂ` to `[1, N] ∩ ℤ`. -/
def onInterval (N : ℕ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then a n else 0

/-- Symmetric integer box `(-N, N) ∩ ℤ = {-(N-1), ..., N-1}` of size `2N - 1` (for `N ≥ 1`). -/
def symBox (N : ℕ) : Finset ℤ :=
  Finset.Ioo (-(N : ℤ)) (N : ℤ)

/-- Uniform average `𝔼_{h ∈ (-N,N)^m} F(h)` over the symmetric integer cube `(-N, N)^m ∩ ℤ^m`. -/
noncomputable def avgSymBox {m : ℕ} (N : ℕ) (F : (Fin m → ℤ) → ℝ) : ℝ :=
  ((2 * (N : ℝ) - 1) ^ m)⁻¹ *
    ∑ h ∈ Fintype.piFinset (fun _ : Fin m => symBox N), F h

/-- The `2^q`-linear Gowers form `⟨(a_ω)⟩_{U^q([1,N])}` for sequences truncated to `[1, N]`. -/
noncomputable def gowersInner (q N : ℕ) (a : (Fin q → Bool) → ℤ → ℂ) : ℂ :=
  ((N : ℂ) ^ (q + 1))⁻¹ *
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
        ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (a ω) (n + bitDot ω v))

/-- The unrooted finite-interval Gowers quantity `‖a · 1_{[1,N]}‖_{U^q([1,N])}^{2^q}` (eq. (3)). -/
noncomputable def gowersPow (q N : ℕ) (a : ℤ → ℂ) : ℂ :=
  gowersInner q N (fun _ => a)

/-- The finite-interval Gowers `U^q([1,N])`-norm `‖a · 1_{[1,N]}‖_{U^q([1,N])}`. -/
noncomputable def gowersNorm (q N : ℕ) (a : ℤ → ℂ) : ℝ :=
  (max 0 (gowersPow q N a).re) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ))

/-- Standard additive character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Cesàro average `(1/N) ∑_{n=1}^N a(n)`. -/
noncomputable def ergAvg (N : ℕ) (a : ℤ → ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n

/-- Weighted Cesàro average `(1/N) ∑_{n=1}^N w(n) a(n)`. -/
noncomputable def weightedErgAvg (N : ℕ) (w a : ℤ → ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * a n

/-! ## Section 2: Nilsequences and the two published external criteria ([HK], [Leibman]) -/

/-- A basic `d`-step nilsequence `ψ(n) = F(g^n x_0)` on a compact quotient `N_0 / Γ` of a
`d`-step nilpotent topological group `N_0` by a discrete cocompact subgroup `Γ` (constant for `d = 0`). -/
def IsBasicNilsequence (d : ℕ) (ψ : ℤ → ℂ) : Prop :=
  if d = 0 then
    ∃ c : ℂ, ∀ n : ℤ, ψ n = c
  else
    ∃ (N₀ : Type) (_ : Group N₀) (_ : TopologicalSpace N₀) (_ : IsTopologicalGroup N₀)
      (Γ : Subgroup N₀) (_ : CompactSpace (N₀ ⧸ Γ)) (_ : DiscreteTopology Γ)
      (g : N₀) (x₀ : N₀ ⧸ Γ) (F : C(N₀ ⧸ Γ, ℂ)),
      Subgroup.lowerCentralSeries (⊤ : Subgroup N₀) d = ⊥ ∧
      ∀ n : ℤ, ψ n = F ((g ^ n : N₀) • x₀)

/-- A `d`-step nilsequence is a uniform limit on `ℤ` of basic `d`-step nilsequences. -/
def IsNilsequence (d : ℕ) (ψ : ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ψ₀ : ℤ → ℂ, IsBasicNilsequence d ψ₀ ∧ ∀ n : ℤ, ‖ψ n - ψ₀ n‖ < ε

/-- The Host–Kra uniformity condition (eq. (22)) for `a : ℤ → ℂ` at order `q ≥ 1`. -/
def SatisfiesHKCondition (q : ℕ) (a : ℤ → ℂ) : Prop :=
  Tendsto
    (fun H : ℕ =>
      limsup
        (fun N : ℕ =>
          ((H : ℝ) ^ q)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖((N : ℂ))⁻¹ *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ∏ η : Fin q → Bool,
                    conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖)
        atTop)
    atTop (𝓝 0)

/-- Published external input [HK] (Host–Kra, J. Anal. Math. 108 (2009), Prop. 2.2 & Cor. 2.14):
for `q ≥ 2`, `1`-bounded sequences satisfying eq. (22) are orthogonal to all `(q-1)`-step nilsequences. -/
def HostKraNilsequenceCriterion : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
    SatisfiesHKCondition q a →
    ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
      Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0)

/-- Published external input [Leibman] (Leibman, ETDS 25 (2005), Theorem A):
every finite-step nilsequence has a convergent Cesàro mean. -/
def LeibmanNilsequenceLimit : Prop :=
  ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
    ∃ L : ℂ, Tendsto (fun N : ℕ => ergAvg N ψ) atTop (𝓝 L)

/-! ## Section 3: Measure-preserving left `G`-systems and nilpotent group basics -/

/-- A measure-preserving left action of a group `G` on a probability space `(X, μ)`. -/
structure MPSystem (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  isProb : IsProbabilityMeasure μ
  act : G → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  mp : ∀ g, MeasurePreserving (act g) μ μ

/-- Orbit product `g_x(n) = ∏_{m=1}^k f_m(T_m^n x)` (eq. (2)). -/
def orbitProd {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ) (x : X) (n : ℤ) : ℂ :=
  ∏ m : Fin k, f m (S.act ((T m) ^ n) x)

/-- Product (diagonal) left `G`-system on `(X₀ × X₁, μ₀ ⊗ μ₁)`. -/
noncomputable def prodMPSystem {G X₀ X₁ : Type*} [Group G]
    [MeasurableSpace X₀] [MeasurableSpace X₁] {μ₀ : Measure X₀} {μ₁ : Measure X₁}
    (S₀ : MPSystem G X₀ μ₀) (S₁ : MPSystem G X₁ μ₁) :
    MPSystem G (X₀ × X₁) (μ₀.prod μ₁) where
  isProb := by
    have := S₀.isProb
    have := S₁.isProb
    infer_instance
  act g p := (S₀.act g p.1, S₁.act g p.2)
  act_one p := Prod.ext (S₀.act_one p.1) (S₁.act_one p.2)
  act_mul g h p := Prod.ext (S₀.act_mul g h p.1) (S₁.act_mul g h p.2)
  mp g := by
    have := S₀.isProb
    have := S₁.isProb
    exact (S₀.mp g).prod (S₁.mp g)

/-- Bernoulli shift `(Ω^G, ν₀^{⊗G})` of a group `G` with base probability space `(Ω, ν₀)`
and left-shift action `(T_g x)(u) = x(g⁻¹ u)` (Corollary 6(b)). -/
noncomputable def bernoulliMPSystem (G Ω : Type*) [Group G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] :
    MPSystem G (G → Ω) (Measure.infinitePi (fun _ : G => ν₀)) where
  isProb := inferInstance
  act g x u := x (g⁻¹ * u)
  act_one x := by funext u; simp
  act_mul g h x := by funext u; simp [mul_assoc]
  mp g := by
    have hfg : (fun (x : G → Ω) (u : G) => x (g⁻¹ * u)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : G => Ω) (Equiv.mulLeft g)) := by
      ext x u
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [hfg]
    exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : G => Ω) (Equiv.mulLeft g)).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : G => ν₀) (Equiv.mulLeft g)⟩

/-- A group `G` is `c`-step nilpotent (`c ≥ 1`) when its `(c+1)`-st lower central subgroup
`G_{c+1} = lowerCentralSeries ⊤ c` is trivial. -/
def IsNilpotentOfStep (c : ℕ) (G : Type*) [Group G] : Prop :=
  1 ≤ c ∧ Subgroup.lowerCentralSeries (⊤ : Subgroup G) c = ⊥

/-- A finite symmetric generating set `S` for `G`. -/
def IsSymmetricGenSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- Word length `|g|_G` relative to a finite symmetric generating set `S`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

/-- The set of torsion (finite-order) elements of `G`. -/
def torsionSet (G : Type*) [Group G] : Set G :=
  {g : G | IsOfFinOrder g}

/-! ## Section 4: Definition 1 — Engel length, terminal Engel commutator, and box integral -/

/-- Recursive Engel commutator maps `x_{j+1} : ℤ^{j+1} → G_{j+1}`:
`x_1(h_1) = V^{-h_1}` and `x_{j+1}(h_1,...,h_{j+1}) = [U^{h_{j+1}}, x_j(h_1,...,h_j)]`. -/
def engelX {G : Type*} [Group G] (U V : G) : (j : ℕ) → (Fin (j + 1) → ℤ) → G
  | 0, h => V ^ (-(h 0))
  | j + 1, h => ⁅U ^ (h ⟨j + 1, Nat.lt_succ_self _⟩), engelX U V j (fun i => h i.castSucc)⁆

/-- Engel length `r(U, V) ∈ {1, ..., c}` of `V` with respect to `U` (Definition 1). -/
noncomputable def engelLength {G : Type*} [Group G] (c : ℕ) (U V : G) : ℕ :=
  open Classical in
  if Commute U V then 1
  else Nat.findGreatest
    (fun r => ∃ hr : 2 ≤ r, ∃ h : Fin r → ℤ,
      engelX U V (r - 1) (h ∘ Fin.cast (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hr))) ≠ 1) c

/-- Terminal commuting shift `y_r : ℤ^r → C_G(U)` (Definition 1). -/
noncomputable def terminalEngelShift {G : Type*} [Group G] (c : ℕ) (U V : G)
    (h : Fin (engelLength c U V) → ℤ) : G :=
  open Classical in
  if hcomm : Commute U V then
    (U * V⁻¹) ^ (h ⟨0, Eq.subst (motive := fun n => 0 < n) (ite_cond_eq_true _ _ (eq_true hcomm)).symm Nat.zero_lt_one⟩)
  else if hr : 1 ≤ engelLength c U V then
    engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (Nat.sub_add_cancel hr))
  else
    1

/-- The subgroup `H_{U,V} = ⟨U, {y_r(h) : h ∈ ℤ^r}⟩ ≤ C_G(U)` (Definition 1). -/
noncomputable def subgroupH_UV {G : Type*} [Group G] (c : ℕ) (U V : G) : Subgroup G :=
  Subgroup.closure ({U} ∪ Set.range (terminalEngelShift c U V))

/-- The commuting `(s+2)`-fold box integral `I_{U, y_r}(f_1; v, h)` (eq. (5)). -/
noncomputable def engelBoxIntegral {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (c : ℕ) (U V : G) (s : ℕ) (f₁ : X → ℂ)
    (v : Fin (s + 1) → ℤ) (h : Fin (engelLength c U V) → ℤ) : ℂ :=
  ∫ w,
    (∏ ω : Fin (s + 1) → Bool,
      ∏ ε : Bool,
        conjPow (bitWeight ω + if ε then 1 else 0)
          (f₁ (S.act (U ^ (bitDot ω v) * (if ε then terminalEngelShift c U V h else 1)) w))) ∂μ

/-! ## Section 5: Two-phase 2-step central-box structure (Theorem 3) -/

/-- Left-to-right ordered product `∏_{t=0}^{t₀-1} (if τ t then d t else 1)`. -/
def orderedBitProd {G : Type*} [Group G] : {n : ℕ} → (Fin n → G) → (Fin n → Bool) → G
  | 0, _, _ => 1
  | n + 1, d, τ =>
      orderedBitProd (fun i : Fin n => d i.castSucc) (fun i : Fin n => τ i.castSucc) *
        (if τ ⟨n, Nat.lt_succ_self n⟩ then d ⟨n, Nat.lt_succ_self n⟩ else 1)

/-- Vertex shift `g_{ω,τ,ε}(v, h)` in Theorem 3 (eq. (7)). -/
def twoStepVertexShift {G : Type*} [Group G] {s t₀ L p : ℕ}
    (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G)
    (z : Fin L → (Fin p → ℤ) → G)
    (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ)
    (ω : Fin (s + 1) → Bool) (τ : Fin t₀ → Bool) (ε : Fin L → Bool) : G :=
  T_l ^ (bitDot ω v) *
    orderedBitProd (fun t => d t h) τ *
    orderedBitProd (fun j => z j h) ε

/-- The `2^{s+1+t₀+L}`-vertex box integral `𝒥_s(f_l; v, h)` of Theorem 3 (eq. (8)). -/
noncomputable def twoStepBoxIntegral {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {s t₀ L p : ℕ}
    (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G)
    (z : Fin L → (Fin p → ℤ) → G)
    (f_l : X → ℂ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ) : ℂ :=
  ∫ w,
    (∏ ω : Fin (s + 1) → Bool,
      ∏ τ : Fin t₀ → Bool,
        ∏ ε : Fin L → Bool,
          conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
            (f_l (S.act (twoStepVertexShift T_l d z v h ω τ ε) w))) ∂μ

/-- A map `q : (Fin p → ℤ) → G` takes values in `Z(G)` as a finite product of powers of
commutators `[T_i, T_j]` with integer-valued polynomial exponents of degree `≤ 2`. -/
def IsCentralPolyDegLe2 {G : Type*} [Group G] {k p : ℕ} (T : Fin k → G)
    (q : (Fin p → ℤ) → G) : Prop :=
  ∃ (m : ℕ) (idx₁ idx₂ : Fin m → Fin k)
    (P : Fin m → MvPolynomial (Fin p) ℚ) (val : Fin m → (Fin p → ℤ) → ℤ),
    (∀ r, (P r).totalDegree ≤ 2) ∧
    (∀ r (h : Fin p → ℤ), MvPolynomial.eval (fun i => (h i : ℚ)) (P r) = (val r h : ℚ)) ∧
    ∀ h : Fin p → ℤ,
      q h = orderedBitProd (fun r => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val r h)) (fun _ => true)

/-! ## Section 6: Homomorphisms to `ℤ`, covariant filtrations, transversality (Def. 4), and entropy -/

/-- A group homomorphism `φ : H → ℤ` (represented cleanly via `H →* Multiplicative ℤ`). -/
abbrev IntHom (H : Type*) [Group H] := H →* Multiplicative ℤ

/-- Evaluate `φ : IntHom H` as an integer. -/
def evalInt {H : Type*} [Group H] (φ : IntHom H) (h : H) : ℤ :=
  Multiplicative.toAdd (φ h)

/-- Inclusion of sub-σ-algebras modulo `μ`-null sets. -/
def SigmaAlgebraLeAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m₁ m₂ : MeasurableSpace X) : Prop :=
  ∀ s : Set X, m₁.MeasurableSet' s →
    ∃ t : Set X, m₂.MeasurableSet' t ∧ μ (symmDiff s t) = 0

/-- Equality of sub-σ-algebras modulo `μ`-null sets. -/
def SigmaAlgebraEqAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m₁ m₂ : MeasurableSpace X) : Prop :=
  @SigmaAlgebraLeAE X mX μ m₁ m₂ ∧ @SigmaAlgebraLeAE X mX μ m₂ m₁

/-- A sub-σ-algebra is trivial modulo `μ`-null sets (`{∅, X}`). -/
def IsTrivialSigmaAlgebraAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m : MeasurableSpace X) : Prop :=
  ∀ s : Set X, m.MeasurableSet' s → μ s = 0 ∨ μ sᶜ = 0

/-- An `H`-covariant `φ`-filtration `(ℱ_m)_{m ∈ ℤ}` on `(X, μ, G)`. -/
structure CovariantFiltration {G X : Type*} [Group G] [mX : MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) where
  F : ℤ → MeasurableSpace X
  le_ambient : ∀ m : ℤ, F m ≤ mX
  mono : Monotone F
  covariant : ∀ (g : H) (m : ℤ),
    SigmaAlgebraEqAE μ (MeasurableSpace.comap (S.act g.1) (F m)) (F (m + evalInt φ g))

/-- The asymptotic future σ-algebra `ℱ_∞ = ⋁_{m ∈ ℤ} ℱ_m`. -/
def CovariantFiltration.F_infty {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) : MeasurableSpace X :=
  ⨆ m : ℤ, fil.F m

/-- The asymptotic past/tail σ-algebra `ℱ_{-∞} = ⋂_{m ∈ ℤ} ℱ_m`. -/
def CovariantFiltration.F_neg_infty {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) : MeasurableSpace X :=
  ⨅ m : ℤ, fil.F m

/-- Definition 4, Case I: `1`-transversality of `φ : H_{U,V} → ℤ` for a `c`-step pair `(U, V)`. -/
def IsTransverseCaseI {G : Type*} [Group G] (c : ℕ) (U V : G)
    (φ : IntHom (subgroupH_UV c U V)) : Prop :=
  evalInt φ ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ ≠ 0 ∧
  ∃ h : Fin (engelLength c U V) → ℤ,
    evalInt φ ⟨terminalEngelShift c U V h, Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩ ≠ 0

/-- Definition 4, Case II: `l`-transversality of `φ : H → ℤ` for a `2`-step `k`-tuple. -/
def IsTransverseCaseII {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (l : Fin k)
    (H : Subgroup G) (φ : IntHom H) : Prop :=
  (∃ hTl : T l ∈ H, evalInt φ ⟨T l, hTl⟩ ≠ 0) ∧
  (∀ m : Fin k, m ≠ l → Commute (T l) (T m) →
    ∃ hTm : T l * (T m)⁻¹ ∈ H, evalInt φ ⟨T l * (T m)⁻¹, hTm⟩ ≠ 0) ∧
  (∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) →
    ∃ hcm : ⁅T l, T m⁆ ∈ H, evalInt φ ⟨⁅T l, T m⁆, hcm⟩ ≠ 0)

/-! ## Section 7: Partition entropy, Følner entropy, and abelian-subgroup Pinsker factor -/

/-- Shannon entropy `H(p)` of a finite measurable partition `p : X → ι`. -/
noncomputable def shannonEntropy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (p : X → ι) : ℝ :=
  ∑ a : ι, Real.negMulLog (μ (p ⁻¹' {a})).toReal

/-- Conditional Shannon entropy `H(p | m)` of a finite measurable partition `p : X → ι`
given a sub-σ-algebra `m`. -/
noncomputable def condEntropy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (p : X → ι) (m : MeasurableSpace X) : ℝ :=
  ∫ x, (∑ a : ι, Real.negMulLog (μ[Set.indicator (p ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x)) ∂μ

/-- The join partition `⋁_{g ∈ F} T_g^{-1} p` represented as `x ↦ (g ↦ p (T_g x))`. -/
def joinOver {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (F : Finset G) (p : X → ι) (x : X) : F → ι :=
  fun g => p (S.act g.1 x)

/-- Følner entropy `h_G(p)` of a finite partition along a Følner sequence `Fseq : ℕ → Finset G`. -/
noncomputable def folnerPartitionEntropy {G X ι : Type*} [Group G] [MeasurableSpace X]
    [Fintype ι] {μ : Measure X} (S : MPSystem G X μ) (Fseq : ℕ → Finset G) (p : X → ι) : ℝ :=
  open Classical in
  limsup (fun N : ℕ => ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S (Fseq N) p)) atTop

/-- System Følner entropy `h_G(X) = sup_p h_G(p) ∈ [0, ∞]` over all finite measurable partitions. -/
noncomputable def systemFolnerEntropy {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (Fseq : ℕ → Finset G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (p : X → Fin n) (_ : Measurable p),
    ENNReal.ofReal (folnerPartitionEntropy S Fseq p)

/-- The half-space filtration `ℋ_m(p) = ⋁_{φ(g) ≤ m} T_g^{-1}(p)` generated by a partition `p`. -/
def partitionHalfSpace {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) (p : X → ι) (m : ℤ) :
    MeasurableSpace X :=
  ⨆ (g : H) (_ : evalInt φ g ≤ m), MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤

/-- The half-space tail `𝒯_φ(p) = ⋂_{m ∈ ℤ} ℋ_m(p)`. -/
def partitionHalfSpaceTail {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) (p : X → ι) : MeasurableSpace X :=
  ⨅ m : ℤ, partitionHalfSpace S H φ p m

/-- Standard Følner boxes `B_N × F` for a finitely generated abelian subgroup `H` given an
isomorphism `e : H ≃* (Multiplicative (Fin d → ℤ)) × F` with finite `F`. -/
def fgAbelianBox {H F : Type*} [Group H] [Group F] [Fintype F] {d : ℕ}
    (e : H ≃* Multiplicative (Fin d → ℤ) × F) (N : ℕ) : Finset H :=
  ((Fintype.piFinset (fun _ : Fin d => Finset.range N)) ×ˢ (Finset.univ : Finset F)).map
    ⟨fun p => e.symm (Multiplicative.ofAdd (fun i => (p.1 i : ℤ)), p.2), by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      have h' := e.symm.injective h
      simp only [Prod.mk.injEq] at h'
      have h1 : (fun i => (p1 i : ℤ)) = (fun i => (q1 i : ℤ)) :=
        Multiplicative.ofAdd.injective h'.1
      exact Prod.ext (funext fun i => Int.ofNat.inj (congrFun h1 i)) h'.2⟩

/-- Abelian-subgroup Pinsker factor `Π_H(X)` for a finitely generated abelian subgroup `H`
via a decomposition `e : H ≃* Multiplicative (Fin d → ℤ) × F` (independent of `e` up to equivalence). -/
noncomputable def abelianPinsker {G X : Type*} [Group G] [mX : MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) {F : Type*} [Group F] [Fintype F] {d : ℕ}
    (e : H ≃* Multiplicative (Fin d → ℤ) × F) : MeasurableSpace X :=
  open Classical in
  sSup {m : MeasurableSpace X | ∃ A : Set X, mX.MeasurableSet' A ∧
    m = MeasurableSpace.generateFrom {A} ∧
    @folnerPartitionEntropy G X Bool _ mX _ μ S
      (fun N => (fgAbelianBox e N).map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun x => decide (x ∈ A)) = 0}

/-! ## Section 8: Concrete Heisenberg group `H_3(ℤ)` and 6-adic solenoid `Σ_6` (§5, §6, §7) -/

/-- The discrete Heisenberg group `H_3(ℤ) = ⟨U, V, Z : [U,V] = Z, [U,Z] = [V,Z] = 1⟩`,
represented in normal form `U^a V^b Z^c`. -/
structure Heisenberg3 where
  a : ℤ
  b : ℤ
  c : ℤ

@[ext]
theorem Heisenberg3.ext {x y : Heisenberg3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y :=
  Heisenberg3.rec
    (fun xa xb xc => Heisenberg3.rec
      (fun ya yb yc (ha : xa = ya) (hb : xb = yb) (hc : xc = yc) =>
        congr (congr (congrArg Heisenberg3.mk ha) hb) hc) y) x ha hb hc

instance : DecidableEq Heisenberg3 := fun x y =>
  if h : x.a = y.a ∧ x.b = y.b ∧ x.c = y.c then
    isTrue (by cases x; cases y; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)

def Heisenberg3.mulDef (x y : Heisenberg3) : Heisenberg3 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c - x.b * y.a⟩

def Heisenberg3.oneDef : Heisenberg3 := ⟨0, 0, 0⟩

def Heisenberg3.invDef (x : Heisenberg3) : Heisenberg3 :=
  ⟨-x.a, -x.b, -x.c - x.a * x.b⟩

instance : Group Heisenberg3 where
  one := Heisenberg3.oneDef
  mul := Heisenberg3.mulDef
  inv := Heisenberg3.invDef
  mul_assoc x y z := by
    apply Heisenberg3.ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c - x.b * y.a) + z.c - (x.b + y.b) * z.a =
        x.c + (y.c + z.c - y.b * z.a) - x.b * (y.a + z.a); ring
  one_mul x := by
    apply Heisenberg3.ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c - 0 * x.a = x.c; ring
  mul_one x := by
    apply Heisenberg3.ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 - x.b * 0 = x.c; ring
  inv_mul_cancel x := by
    apply Heisenberg3.ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c - x.a * x.b) + x.c - (-x.b) * x.a = 0; ring

namespace Heisenberg3

def U : Heisenberg3 := ⟨1, 0, 0⟩
def V : Heisenberg3 := ⟨0, 1, 0⟩
def Z : Heisenberg3 := ⟨0, 0, 1⟩

/-- Standard symmetric generating set `{U^{±1}, V^{±1}, Z^{±1}}` of `H_3(ℤ)`. -/
def stdGenSet : Finset Heisenberg3 :=
  {U, U⁻¹, V, V⁻¹, Z, Z⁻¹}

/-- The left Følner sequence `F_N = {V^b U^a Z^c : |a|,|b| ≤ N, |c| ≤ N^2}` (Theorem 7(a)). -/
def folnerBox (N : ℕ) : Finset Heisenberg3 :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    Finset.Icc (-((N : ℤ) ^ 2)) ((N : ℤ) ^ 2)).image
    (fun p => V ^ p.1.2 * U ^ p.1.1 * Z ^ p.2)

/-- Subgroup `⟨U, Z⟩ ≤ H_3(ℤ)`. -/
def subUZ : Subgroup Heisenberg3 := Subgroup.closure {U, Z}

/-- Subgroup `⟨V, Z⟩ ≤ H_3(ℤ)`. -/
def subVZ : Subgroup Heisenberg3 := Subgroup.closure {V, Z}

/-- Rectangular Følner sequence `F_N = {U^a Z^c : 0 ≤ a, c < N}` of `⟨U, Z⟩` (Theorem 8(c)(i)). -/
def folnerBoxUZ (N : ℕ) : Finset Heisenberg3 :=
  (Finset.range N ×ˢ Finset.range N).image (fun p => U ^ (p.1 : ℤ) * Z ^ (p.2 : ℤ))

/-- Rectangular Følner sequence `F_N = {V^b Z^c : 0 ≤ b, c < N}` of `⟨V, Z⟩` (Theorem 8(c)(i)). -/
def folnerBoxVZ (N : ℕ) : Finset Heisenberg3 :=
  (Finset.range N ×ˢ Finset.range N).image (fun p => V ^ (p.1 : ℤ) * Z ^ (p.2 : ℤ))

end Heisenberg3

/-- The compact abelian 6-adic solenoid `Σ_6 = {(t_j)_{j≥0} ∈ 𝕋^ℕ : 6 t_{j+1} = t_j}`. -/
def solenoidSubgroup : AddSubgroup (ℕ → AddCircle (1 : ℝ)) where
  carrier := {t | ∀ j : ℕ, (6 : ℕ) • t (j + 1) = t j}
  zero_mem' j := by simp
  add_mem' {x y} hx hy j := by simp [smul_add, hx j, hy j]
  neg_mem' {x} hx j := by simp [hx j]

abbrev Solenoid6 : Type := ↥solenoidSubgroup

/-- The solenoid subgroup is closed in `ℕ → AddCircle 1`, hence compact. -/
theorem isClosed_solenoidSubgroup : IsClosed (solenoidSubgroup : Set (ℕ → AddCircle (1 : ℝ))) := by
  have h : (solenoidSubgroup : Set (ℕ → AddCircle (1 : ℝ))) =
      ⋂ j : ℕ, {t : ℕ → AddCircle (1 : ℝ) | (6 : ℕ) • t (j + 1) = t j} := by
    ext t; simp [solenoidSubgroup]
  rw [h]
  refine isClosed_iInter fun j => isClosed_eq ?_ (continuous_apply j)
  exact Continuous.comp (continuous_zsmul (6 : ℤ)) (continuous_apply (j + 1))

instance : CompactSpace Solenoid6 :=
  isCompact_iff_compactSpace.mp isClosed_solenoidSubgroup.isCompact

/-- Dual automorphism `α_2` (multiplication by 2) on `Σ_6`. -/
def solenoidAlpha2 : AddAut Solenoid6 where
  toFun t := ⟨fun j => (2 : ℕ) • t.1 j, fun j => by
    have ht := t.2 j
    calc (6 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = (2 : ℕ) • ((6 : ℕ) • t.1 (j + 1)) := by
          rw [smul_comm]
      _ = (2 : ℕ) • t.1 j := by rw [ht]⟩
  invFun t := ⟨fun j => (3 : ℕ) • t.1 (j + 1), fun j => by
    have ht := t.2 (j + 1)
    calc (6 : ℕ) • ((3 : ℕ) • t.1 (j + 2)) = (3 : ℕ) • ((6 : ℕ) • t.1 (j + 2)) := by
          rw [smul_comm]
      _ = (3 : ℕ) • t.1 (j + 1) := by rw [ht]⟩
  left_inv t := by
    ext j
    change (3 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  right_inv t := by
    ext j
    change (2 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  map_add' x y := by ext j; exact smul_add (2 : ℕ) (x.1 j) (y.1 j)

/-- Dual automorphism `α_3` (multiplication by 3) on `Σ_6`. -/
def solenoidAlpha3 : AddAut Solenoid6 where
  toFun t := ⟨fun j => (3 : ℕ) • t.1 j, fun j => by
    have ht := t.2 j
    calc (6 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = (3 : ℕ) • ((6 : ℕ) • t.1 (j + 1)) := by
          rw [smul_comm]
      _ = (3 : ℕ) • t.1 j := by rw [ht]⟩
  invFun t := ⟨fun j => (2 : ℕ) • t.1 (j + 1), fun j => by
    have ht := t.2 (j + 1)
    calc (6 : ℕ) • ((2 : ℕ) • t.1 (j + 2)) = (2 : ℕ) • ((6 : ℕ) • t.1 (j + 2)) := by
          rw [smul_comm]
      _ = (2 : ℕ) • t.1 (j + 1) := by rw [ht]⟩
  left_inv t := by
    ext j
    change (2 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  right_inv t := by
    ext j
    change (3 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  map_add' x y := by ext j; exact smul_add (3 : ℕ) (x.1 j) (y.1 j)

/-- Explicit `H_3(ℤ)` automorphism action on `Σ_6^ℤ` (eq. (15)/(34)):
`(T_{U^a V^b Z^c} x)_k = α_3^b α_2^{c - b(k-a)}(x_{k-a})`. -/
def solenoidAct (g : Heisenberg3) (x : ℤ → Solenoid6) : ℤ → Solenoid6 :=
  fun k =>
    ((solenoidAlpha3.toEquiv : Equiv.Perm Solenoid6) ^ g.b)
      (((solenoidAlpha2.toEquiv : Equiv.Perm Solenoid6) ^ (g.c - g.b * (k - g.a))) (x (k - g.a)))

/-- Normalized Haar probability measure on `Σ_6` (`m_{Σ_6}(Σ_6) = 1`). -/
noncomputable def solenoidHaarMeasure : Measure Solenoid6 :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Solenoid6)

/-- Normalized product Haar measure on `Σ_6^ℤ`. -/
noncomputable def solenoidProductMeasure : Measure (ℤ → Solenoid6) :=
  Measure.infinitePi (fun _ : ℤ => solenoidHaarMeasure)

/-! ## Section 9: Stationary real Gaussian actions and positive-definite covariances (§6) -/

/-- A function `φ : G → ℝ` is symmetric and positive-definite. -/
def IsSymmPosDef {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  (∀ g, φ g⁻¹ = φ g) ∧
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i * starRingEnd ℂ (c j) * (φ ((g i)⁻¹ * g j) : ℂ)).re

/-- A stationary centered real Gaussian left `G`-system on `(G → ℝ, μ_φ)` with covariance `φ`. -/
structure StationaryGaussianSystem (G : Type*) [Group G] (φ : G → ℝ) (μ : Measure (G → ℝ)) where
  isProb : IsProbabilityMeasure μ
  isGaussian : IsGaussianProcess (fun (u : G) (y : G → ℝ) => y u) μ
  centered : ∀ u : G, ∫ y, y u ∂μ = 0
  cov : ∀ u u' : G, ∫ y, y u * y u' ∂μ = φ (u⁻¹ * u')
  mp : ∀ g : G, MeasurePreserving (fun (y : G → ℝ) (u : G) => y (g⁻¹ * u)) μ μ

/-- The `MPSystem` induced by a `StationaryGaussianSystem`. -/
def StationaryGaussianSystem.toMPSystem {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) : MPSystem G (G → ℝ) μ where
  isProb := GS.isProb
  act g y u := y (g⁻¹ * u)
  act_one y := by funext u; simp
  act_mul g h y := by funext u; simp [mul_assoc]
  mp := GS.mp

/-- Centered normalized Gaussian exponential `ẽ_t(y) = (1/2)(e^{i W(y)} - 𝔼[e^{i W}])` (eq. (36)). -/
noncomputable def centeredGaussianExp {G : Type*} [Group G] (μ : Measure (G → ℝ))
    (F : Finset G) (t : F → ℝ) (y : G → ℝ) : ℂ :=
  let W : (G → ℝ) → ℝ := fun z => ∑ u : F, t u * z u.1
  (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (W y : ℂ)) - ∫ z, Complex.exp (Complex.I * (W z : ℂ)) ∂μ)

/-- Fourier coefficient `ν̂(n) = ∫_𝕋 e(-n θ) dν(θ)` of a Borel measure `ν` on `AddCircle 1`. -/
noncomputable def torusFourierCoeff (ν : Measure (AddCircle (1 : ℝ))) (n : ℤ) : ℂ :=
  ∫ θ, AddCircle.toCircle (-(n • θ)) ∂ν

/-- The Heisenberg covariance `φ(U^a V^b Z^c) = 1_{a=0} ν̂(b) ν̂(c)` (eq. (17)). -/
noncomputable def heisRieszCov (ν : Measure (AddCircle (1 : ℝ))) (g : Heisenberg3) : ℝ :=
  if g.a = 0 then (torusFourierCoeff ν g.b).re * (torusFourierCoeff ν g.c).re else 0

/-! ## Section 10: Mal'cev polynomial coordinate system structure (Lemma 13) -/

/-- Mal'cev coordinate system attached to a finitely generated `c`-step nilpotent group `G`
(Lemma 13(a)(i)–(iii)). -/
structure MalcevCoords (c : ℕ) (G : Type*) [Group G] (S : Finset G) where
  torSub : Subgroup G
  tor_carrier : (torSub : Set G) = torsionSet G
  tor_normal : torSub.Normal
  tor_finite : Finite torSub
  hatG : ℕ → Subgroup (G ⧸ torSub)
  hatG_one : hatG 1 = ⊤
  hatG_gt : ∀ r, c < r → hatG r = ⊥
  hatG_anti : ∀ r, 1 ≤ r → hatG (r + 1) ≤ hatG r
  hatG_normal : ∀ r, (hatG r).Normal
  hatG_isolated : ∀ r, 1 ≤ r → r ≤ c + 1 → ∀ x : G ⧸ torSub,
    x ∈ hatG r ↔ ∃ m : ℕ, 1 ≤ m ∧
      x ^ m ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ torSub)) (r - 1)
  hatG_comm : ∀ r s, 1 ≤ r → 1 ≤ s → ⁅hatG r, hatG s⁆ ≤ hatG (r + s)
  D : ℕ
  weight : Fin D → ℕ
  weight_bounds : ∀ i, 1 ≤ weight i ∧ weight i ≤ c
  weight_mono : Monotone weight
  basis : Fin D → (G ⧸ torSub)
  basis_mem : ∀ i, basis i ∈ hatG (weight i)
  basis_indep : ∀ (r : ℕ) (a : Fin D → ℤ), 1 ≤ r → r ≤ c →
    orderedBitProd (fun i => if weight i = r then (basis i) ^ (a i) else 1) (fun _ => true) ∈
      hatG (r + 1) →
    ∀ i, weight i = r → a i = 0
  coord : (G ⧸ torSub) → (Fin D → ℤ)
  coord_bijective : Function.Bijective coord
  normal_form : ∀ x : G ⧸ torSub,
    x = orderedBitProd (fun i => (basis i) ^ (coord x i)) (fun _ => true)
  mulPoly : Fin D → MvPolynomial (Fin D ⊕ Fin D) ℚ
  mul_eq : ∀ x y i,
    MvPolynomial.eval (Sum.elim (fun j => (coord x j : ℚ)) (fun j => (coord y j : ℚ))) (mulPoly i) =
      (coord (x * y) i : ℚ)
  invPoly : Fin D → MvPolynomial (Fin D) ℚ
  inv_eq : ∀ x i,
    MvPolynomial.eval (fun j => (coord x j : ℚ)) (invPoly i) = (coord x⁻¹ i : ℚ)
  powPoly : Fin D → MvPolynomial (Fin D ⊕ Unit) ℚ
  pow_eq : ∀ x (m : ℤ) i,
    MvPolynomial.eval (Sum.elim (fun j => (coord x j : ℚ)) (fun _ => (m : ℚ))) (powPoly i) =
      (coord (x ^ m) i : ℚ)
  C_G : ℝ
  C_G_pos : 0 < C_G
  quot_word_bound : ∀ (x : G ⧸ torSub) (i : Fin D),
    open Classical in
    |(coord x i : ℝ)| ≤
      C_G * (1 + (wordLength (S.image (QuotientGroup.mk (s := torSub))) x : ℝ)) ^ (weight i)
  word_bound : ∀ (g : G) (i : Fin D),
    |(coord (QuotientGroup.mk g) i : ℝ)| ≤ C_G * (1 + (wordLength S g : ℝ)) ^ (weight i)

end NilpotentGowers
