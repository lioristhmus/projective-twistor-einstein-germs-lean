module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

/-!
# Appendix H.4 Pure Definitions: Metric Closed-Star Refinements, Whole-Diagram Compact Core,
Darboux Refinement, Sheaf-Local Transport, Linear/Translation Pullbacks, Inner Conjugation,
Unitary Twisting, Calibrated-Affine Composition, Order-0 Symbol Law, and Moving-Point
Operator Locality (`D_h_4_op_equivalence_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) providing the shared
geometric and algebraic primitives for Theorem H.4 (`T_h_4a`, `T_h_4a_sheaf_contact_quant`,
`T_h_4b1`, `T_h_4b2`, `T_h_4c1`, `T_h_4c2`, `T_h_4`):

1. **Whole-diagram compact core & constructive metric closed-star refinement
   (`eq:gg-quantization-whole-diagram-core`, manuscript L4711–4719)**:
   `h4DiagramCore`, `h4ClosedStar`, `h4ClosedStarRadius`, `h4IsClosedStarRefinement`, and
   `h4IsCompositeShrink` (finite composite preimage shrinking retaining compact cores `S_v^0` and
   passive compact `B_0`).
2. **Darboux calibrated affine refinement & relative half-canonical root cocycle**:
   `h4IsDarbouxCalibratedAffine` (`C.alpha i y w = p81ContactForm y w` on `C.U i`),
   `h4IsCalibratedAffineFiniteRefinement`, `h4P1Phase`, `h4P1RootTrans` (explicit 4-chart
   half-canonical square root of `det D(p1p1Coord σ τ)`), and `h4CompAffHom`.
3. **Order-independent sheaf-local transport, inner conjugation, linear/translation module
   pullbacks, germ standard action, unitary cocycle twisting, and identity physical comparison**:
   `h4TransportSheaf`, `h4AdUnit`, `h4LinearBasePhase`, `h4LinearBaseOp`, `h4LinearModPull`,
   `h4TransModPull`, `h4GermStdModAct`, `h4IsOpModSemiOn`, `h4TwistOpTuple`, and
   `h4IdOpComparison`.
4. **Order-0 principal-symbol action law and moving-point operator locality / refinement**:
   `h4HasOrder0SymbolLawAt`, `h4HasOrder0SymbolLaw`, `h4IsOpLocalDataNear`, and
   `h4IsOpRefinementNear`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Whole-Diagram Compact Core and Constructive Metric Closed-Star Refinement -/

/-- Whole-diagram compact core `K = ⋃_v q_v(p_v⁻¹(S_v^0))`
(`eq:gg-quantization-whole-diagram-core`, manuscript L4714). -/
def h4DiagramCore {V : Type} [Fintype V] {Y_tot : Type}
    (S F : V → Type) (p : ∀ v, F v → S v) (q : ∀ v, F v → Y_tot)
    (S0 : ∀ v, Set (S v)) : Set Y_tot :=
  ⋃ v : V, (q v) '' ((p v) ⁻¹' (S0 v))

/-- Closed star of chart `W a` in a family `W : κ → Set X`: the union of all `closure (W b)`
meeting `closure (W a)`. -/
def h4ClosedStar {κ X : Type} [TopologicalSpace X] (W : κ → Set X) (a : κ) : Set X :=
  ⋃ b : κ, if (closure (W a) ∩ closure (W b)).Nonempty then closure (W b) else ∅

/-- Explicit metric closed-star radius `ρ = min(λ / 9, d / 5) < min(λ / 8, d / 4)`, ensuring
closed-star diameter `≤ 6 ρ < λ` and buffer `4 ρ < d` (manuscript L4719). -/
def h4ClosedStarRadius (lam d : ℝ) : ℝ :=
  min (lam / 9) (d / 5)

/-- Finite closed-star refinement predicate (manuscript L4717–4719):
a finite open cover `{W_a}_{a : κ}` of `K` with `closure (W a) ⊆ Kplus`, selected anchor points
`x_a ∈ W a ∩ K` with `x_a ∈ K_chart (idx a)`, and every closed star `h4ClosedStar W a` contained
in a single quantization parent `V_nbhd y` (`y ∈ Kplus`). -/
def h4IsClosedStarRefinement {κ ι Y : Type} [Fintype κ] [TopologicalSpace Y]
    (K Kplus : Set Y) (K_chart : ι → Set Y) (V_nbhd : Y → Set Y)
    (W : κ → Set Y) (idx : κ → ι) : Prop :=
  (∀ a : κ, IsOpen (W a)) ∧
  K ⊆ ⋃ a : κ, W a ∧
  (∀ a : κ, closure (W a) ⊆ Kplus) ∧
  (∀ a : κ, ∃ x : Y, x ∈ W a ∩ K ∧ x ∈ K_chart (idx a)) ∧
  (∀ a : κ, ∃ y ∈ Kplus, h4ClosedStar W a ⊆ V_nbhd y)

/-- Finite composite preimage shrinking predicate (manuscript L4719):
given a finite diagram of vertices `V`, finite directed edges `E`, passive compact `B0`, vertex
compact cores `S0 v`, initial open parents `W_init v`, and edge maps `f_e`, shrunk open
neighborhoods `W_shr v` retain `B0 × S0 v`, stay buffered inside `W_init v`, and satisfy
`f_e(W_shr (src e)) ⊆ W_init (tgt e)` for every edge `e : E`. -/
def h4IsCompositeShrink {V E B : Type} [Fintype V] [Fintype E]
    (X : V → Type) [∀ v, TopologicalSpace (X v)] [TopologicalSpace B]
    (src tgt : E → V) (B0 : Set B) (S0 : ∀ v, Set (X v))
    (W_init W_shr : ∀ v, Set (B × X v))
    (f : ∀ e : E, B × X (src e) → B × X (tgt e)) : Prop :=
  (∀ v : V, IsOpen (W_shr v) ∧ B0 ×ˢ S0 v ⊆ W_shr v ∧ closure (W_shr v) ⊆ W_init v) ∧
  (∀ e : E, ∀ p ∈ W_shr (src e), f e p ∈ W_init (tgt e))

/-! ### 2. Darboux Calibrated Affine Refinements, Half-Canonical Root, and Affine Composition -/

/-- Darboux contact-form normalization on a `CalibratedAffineTuple`: every chart contact form
`C.alpha i` equals the standard Darboux 1-form `p81ContactForm` on `C.U i`. -/
def h4IsDarbouxCalibratedAffine {ι : Type} (C : CalibratedAffineTuple ι) : Prop :=
  ∀ i : ι, ∀ y ∈ C.U i, ∀ w : Fin 5 → ℂ, C.alpha i y w = p81ContactForm y w

/-- Finite chartwise restriction refinement between calibrated affine tuples `C` and `C'` via
`ref : κ → ι` (`[Fintype κ]`), preserving skies, affine lifts, transitions, and optical roots. -/
def h4IsCalibratedAffineFiniteRefinement {ι κ : Type} [Fintype κ]
    (C : CalibratedAffineTuple ι) (C' : CalibratedAffineTuple κ) (ref : κ → ι) : Prop :=
  (∀ a : κ, C'.U a ⊆ C.U (ref a)) ∧
  (∀ a b : κ, C'.O a b ⊆ C.O (ref a) (ref b)) ∧
  (∀ a b : κ, ∀ y ∈ C'.O a b,
    C'.phi a b y = C.phi (ref a) (ref b) y ∧
    C'.c a b y = C.c (ref a) (ref b) y ∧
    C'.a a b y = C.a (ref a) (ref b) y) ∧
  (∀ a : κ, ∀ y ∈ C'.U a, C'.alpha a y = C.alpha (ref a) y) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
      AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
    (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z) ∧
      C'.tau x ab1 ab2 z a = C.tau x ab1 ab2 z (ref a))) ∧
  C'.e0 = C.e0 ∧ C'.beta0 = C.beta0

/-- Constant half-canonical phase factor on `ℙ¹` charts (`false ↦ 1`, `true ↦ i`), yielding
`(h4P1Phase a / h4P1Phase b * z⁻¹)^2 = -z⁻² = d(z⁻¹)/dz` on `a ≠ b`. -/
def h4P1Phase (b : Bool) : ℂ :=
  if b then Complex.I else 1

/-- Exact 4-chart cocycle of the relative half-canonical root `R = K_{ℙ¹ × ℙ¹}^{1/2} = 𝒪(-1,-1)`
obeying `(h4P1RootTrans σ τ q)^2 = det D(p1p1Coord σ τ)(q)` and the exact 1-cocycle law. -/
def h4P1RootTrans (σ τ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  (if σ.1 = τ.1 then 1 else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) *
    (if σ.2 = τ.2 then 1 else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹)

/-- Canonical composition `h23 ∘ h12 : C1 → C3` of calibrated affine comparisons across an
intermediate calibrated affine tuple `C2`, independent of intermediate chart choice on overlaps. -/
def h4CompAffHom {ι₁ ι₂ ι₃ : Type}
    (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) :
    CalibratedAffineHom ι₁ ι₃ where
  base := fun x => h23.base (h12.base x)
  Vsrc := fun i =>
    {y ∈ h12.Vsrc i | ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j}
  Vtgt := fun k =>
    {w ∈ h23.Vtgt k | ∃ j : ι₂, AtlasInChart C2.O (h23.fInv (k, w)) j ∧
      atlasCoord C2.phi (h23.fInv (k, w)) j ∈ h12.Vtgt j}
  f := fun p =>
    if h : ∃ j : ι₂, AtlasInChart C2.O (h12.f p) j ∧
        atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j then
      h23.f (h.choose, atlasCoord C2.phi (h12.f p) h.choose)
    else h23.f (h12.f p)
  fInv := fun p =>
    if h : ∃ j : ι₂, AtlasInChart C2.O (h23.fInv p) j ∧
        atlasCoord C2.phi (h23.fInv p) j ∈ h12.Vtgt j then
      h12.fInv (h.choose, atlasCoord C2.phi (h23.fInv p) h.choose)
    else h12.fInv (h23.fInv p)
  unit := fun i k y =>
    if h : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧
        atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j then
      h23.unit h.choose k (atlasCoord C2.phi (h12.f (i, y)) h.choose) * h12.unit i h.choose y
    else 1
  shift := fun i k y =>
    if h : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧
        atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j then
      (h23.unit h.choose k (atlasCoord C2.phi (h12.f (i, y)) h.choose))⁻¹ *
        h12.shift i h.choose y +
      h23.shift h.choose k (atlasCoord C2.phi (h12.f (i, y)) h.choose)
    else 0

/-! ### 3. Sheaf-Local Transport, Linear/Translation Pullbacks, Inner Conjugation, and Twisting -/

/-- Stalkwise `ℂ`-linear sheaf-local wrapper around `f4NormalTransportZ B Φ Ψ` at fixed time `t0`:
selects a sheaf-local `f1IsSheafLocalOpMap D_src D_tgt φ (Φ t0)` agreeing with
`f4NormalTransportZ B Φ Ψ m P t0` on every conic open sub-pair `(V_src, V_tgt)` whenever one
exists (proved constructively from `T_f_4` Clause 8 via stalkwise linear extension). -/
def h4TransportSheaf (D_src D_tgt : Set F1PhasePt)
    (B : ℂ → F1ZSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (t0 : ℂ) : F1ZSym → F1ZSym :=
  if h : ∃ φ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap D_src D_tgt φ (Φ t0) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo (Φ t0) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ P) (f4NormalTransportZ B Φ Ψ m P t0) then
    h.choose
  else fun _ => f1ZZero

/-- Exact cotangent lift `(y, p) ↦ (M y, (M⁻¹)ᵀ p)` of an invertible linear base map
`M : Matrix (Fin 3) (Fin 3) ℂ`. -/
def h4LinearBasePhase (M : Matrix (Fin 3) (Fin 3) ℂ) (q : F1PhasePt) : F1PhasePt :=
  (M.mulVec q.1, M⁻¹.transpose.mulVec q.2)

/-- Exact half-density microdifferential quantization of `h4LinearBasePhase M` (pure classical
pullback preserving normal product, Weyl product, and formal adjoint identically). -/
def h4LinearBaseOp (M : Matrix (Fin 3) (Fin 3) ℂ) (P : F1ZSym) : F1ZSym :=
  fun d y p => P d (M.mulVec y) (M⁻¹.transpose.mulVec p)

/-- Exact `ℳ_0` module pullback `(r, q, t) ↦ J0 * v r (A q) (lam0 * t)` intertwining the linear
base-scaling operator map `h4LinearBaseOp (blockDiag lam0⁻¹ A)`. -/
def h4LinearModPull (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 J0 : ℂ) (v : H3ModForm) : H3ModForm :=
  fun r q t => J0 * v r (A.mulVec q) (lam0 * t)

/-- Exact `ℳ_0` module `q`-translation pullback `(r, q, t) ↦ v r (q + q0) t` intertwining
`h2ContactTransOpLift (0, q0, 0)`. -/
def h4TransModPull (q0 : H3ModQ) (v : H3ModForm) : H3ModForm :=
  fun r q t => v r (q + q0) t

/-- Stalkwise `ℂ`-linear sheaf-local inner conjugation `Ad(U)(P) = U ∘ P ∘ U^*` on conic open `D`
by a normalized order-0 unitary symbol `U`: selects a genuine `f1IsSheafLocalOpMap D D φ id`
agreeing with `f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)` on every conic open `V ⊆ D` and
every analytic symbol `P` of order `m` (proved constructively via stalkwise linear extension). -/
def h4AdUnit (D : Set F1PhasePt) (U : F1ZSym) : F1ZSym → F1ZSym :=
  if h : ∃ φ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap D D φ id ∧
      ∀ (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m V P →
        f1ZEqOn V (φ P) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) then
    h.choose
  else fun _ => f1ZZero

/-- Order-independent pointwise standard `ℳ_0` action on `OpModSec`, reading local analytic orders
`(m, d)` of `(P, v)` near `(q, t)`. -/
def h4GermStdModAct (P : F1ZSym) (v : OpModSec) : OpModSec :=
  fun k q t =>
    if hP : ∃ m : ℤ, ∃ (V : Set H3ModQ) (rZ rTheta : ℝ),
        0 < rZ ∧ 0 < rTheta ∧ IsOpen V ∧ (![q.1, q.2] : H3ModQ) ∈ V ∧
        f1ZIsAnalytic m (h3Tube V rZ rTheta) P then
      if hv : ∃ d : ℤ, ∃ W : Set ((ℂ × ℂ) × ℂ), (q, t) ∈ W ∧ opModIsAnalytic d W v then
        opStdModAct hP.choose hv.choose P v k q t
      else 0
    else 0

/-- Analytic-guarded `ℂ`-linear filtered `ψ`-semilinear intertwiner predicate on `OpModSec`
between conic open domains `(W_src, W_tgt)` over phase-space open `U_src`. -/
def h4IsOpModSemiOn (U_src : Set F1PhasePt) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ))
    (act_src act_tgt : F1ZSym → OpModSec → OpModSec)
    (ψ : F1ZSym → F1ZSym) (τ : OpModSec → OpModSec) : Prop :=
  (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
    opModEqOn W_src m1 m2 → opModEqOn W_tgt (τ m1) (τ m2)) ∧
  (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
    opModEqOn W_tgt (τ (opModAdd m1 m2)) (opModAdd (τ m1) (τ m2))) ∧
  (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
    opModEqOn W_tgt (τ (opModSmul c v)) (opModSmul c (τ v))) ∧
  (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (τ v)) ∧
  (∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
    opModEqOn W_tgt (τ (act_src P v)) (act_tgt (ψ P) (τ v)))

/-- Gauge-twist an independent operator tuple `O` by a family of order-0 unitary normalized
1-cochains `W : ι → ι → F1ZSym` (with `W i i = 1`): replaces `phiOp i j` by
`h4AdUnit (O.OOp i j) (W i j) ∘ phiOp i j`, `COp i j k` by
`W i j * phiOp i j (W j k) * COp i j k * (W i k)^*`, and `tauMod x i j` by
`modAct x i (W i j) ∘ tauMod x i j`, leaving `opToCalibratedAffine O` literally identical. -/
def h4TwistOpTuple {ι : Type} (O : IndependentOperatorTuple ι) (W : ι → ι → F1ZSym) :
    IndependentOperatorTuple ι where
  UOp := O.UOp
  OOp := O.OOp
  O3Op := O.O3Op
  O4Op := O.O4Op
  phiOp := fun i j P => h4AdUnit (O.OOp i j) (W i j) (O.phiOp i j P)
  COp := fun i j k =>
    f1ZProd 0 0
      (f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (W j k))) (O.COp i j k))
      (f1ZAdjoint 0 (W i k))
  UY := O.UY
  OY := O.OY
  phiY := O.phiY
  alphaY := O.alphaY
  cY := O.cY
  u1Torsor := O.u1Torsor
  u1Shift := O.u1Shift
  Q := O.Q
  tau := O.tau
  e0 := O.e0
  beta0 := O.beta0
  modPatch := O.modPatch
  modDom := O.modDom
  modAct := O.modAct
  tauMod := fun x i j v => O.modAct x i (W i j) (O.tauMod x i j v)
  rootTrans := O.rootTrans
  rootSquareId := O.rootSquareId
  baseCanonFactor := O.baseCanonFactor
  totalCanonCocycle := O.totalCanonCocycle
  coneLocSys := O.coneLocSys
  coneFrame := O.coneFrame
  skyFrame := O.skyFrame

/-- Canonical identity physical operator comparison `(idCalibratedAffineHom, spin, phiOp, TOp_id, tauMod)`
on any `O : IndependentOperatorTuple ι` with arbitrary spin label `spin ∈ SL_2 × SL_2` (valid for
both `spin = 1` and `spin = FullSpinGroup.central = (-1, -1)`). -/
def h4IdOpComparison {ι : Type} (O : IndependentOperatorTuple ι)
    (spin : FullSpinGroup.Spin) : OpPhysicalComparison ι ι where
  affHom := idCalibratedAffineHom (opToCalibratedAffine O)
  spin := spin
  kOp := fun i j P => O.phiOp j i P
  TOp := fun i1 i2 j1 j2 =>
    f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))
  FMod := fun i j v => O.tauMod 0 j i v

/-! ### 4. Order-0 Principal-Symbol Action Law and Moving-Point Operator Locality / Refinement -/

/-- Order-0 principal-symbol action law at sky parameter `x : MPt`: for every compatible conic
open pair `(U, W)`, every analytic order-0 symbol `P` on `U`, and every analytic order-0 module
section `v` on `W`, the principal symbol of `O.modAct x i P v` is the product of `f1Principal 0 P`
at the symplectization lift with `opModPrincipal 0 v`. Generalizes the `f1FirstUnitClass`
(`σ_0(P) = 1`) clause of `OpIsLocallyStandardModuleAtV2` to arbitrary order-0 symbols. -/
def h4HasOrder0SymbolLawAt {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  ∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (P : F1ZSym) (v : OpModSec),
    OpModDomLiftsInto O x i U W →
    f1ZIsAnalytic 0 U P → opModIsAnalytic 0 W v →
    ∀ pt ∈ W,
      opModPrincipal 0 (O.modAct x i P v) pt.1 pt.2 =
        f1Principal 0 P
          (f1ContactToPhase
            (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2) *
          opModPrincipal 0 v pt.1 pt.2

/-- Neighborhood order-0 principal-symbol action law around the marked sky `0 : MPt`. -/
def h4HasOrder0SymbolLaw {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  ∀ᶠ x in 𝓝 (0 : MPt), h4HasOrder0SymbolLawAt O x

/-- Full local independent operator data of `O` on an open neighborhood `W ∈ 𝓝 x0` of a (possibly
moving) base point `x0 : MPt`: holomorphic sky family `Q`, sky incidence `IsSkyAt`, affine `tau`
overlap law, phase-space sky coverage (`UOp`/`OOp`/`O3Op`/`O4Op`), locally standard module
`OpIsLocallyStandardModuleAtV2`, order-0 symbol action law `h4HasOrder0SymbolLawAt`, and
nonvanishing trivialized cone framing (`coneFrame`, `coneLocSys`). -/
def h4IsOpLocalDataNear {ι : Type} (O : IndependentOperatorTuple ι) (x0 : MPt) : Prop :=
  ∃ W ∈ 𝓝 x0, IsOpen W ∧
    (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) ∧
    ∀ x ∈ W,
      IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        O.tau x ab1 ab2 z j =
          (O.cY i j (atlasCoord O.phiY (O.Q x ab1 ab2 z) i))⁻¹ * O.tau x ab1 ab2 z i +
            O.u1Shift i j (atlasCoord O.phiY (O.Q x ab1 ab2 z) i)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
        (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
        (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
        (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
      OpIsLocallyStandardModuleAtV2 O x ∧
      h4HasOrder0SymbolLawAt O x ∧
      O.coneFrame x ≠ 0 ∧
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem h ∧
        h ((false, false), false) f1CalibratedConePt = O.coneFrame x

/-- Finite refinement compatibility of `O'` with `O` via `ref` on an open neighborhood of a
(possibly moving) base point `x0 : MPt`, matching `IsOpFiniteRefinementV2` at `0 : MPt`. -/
def h4IsOpRefinementNear {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple κ)
    (ref : κ → ι) (x0 : MPt) : Prop :=
  ∀ᶠ x in 𝓝 x0,
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧
        AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
        O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a))) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
      (∀ a b : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b)) ∧
    (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
    (∀ a U W m d P v, OpModDomLiftsInto O' x a U W →
      f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
    (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt →
      opModIsAnalytic d W_src v →
      opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
    (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q)

end ProjectiveTwistorEinsteinGerms.Cards

end
