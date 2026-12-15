module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The calibrated affine sky graph and section transport at the specified base. -/
def h4c2c_affineSkyMapAt {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (x : MPt) : Prop :=
  ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    let a' := (r1 ab1 z.1).1
    let b' := (r2 ab2 z.2).1
    let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f
      (C1.Q x ab1 ab2 z) (C2.Q (h.base x) a' b' z') ∧
    ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
      let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
      y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
      AtlasInChart C2.O (C2.Q (h.base x) a' b' z') j →
      C2.tau (h.base x) a' b' z' j = (h.unit i j y)⁻¹ * C1.tau x ab1 ab2 z i + h.shift i j y

/-- Coverage in the original module patches by specified open chart sets. -/
def h4c2c_chartsCoverSky {ι α : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (ref : α → ι) (U : α → Set P9Pt) : Prop :=
  ∀ (a b : Bool) (z : ℂ × ℂ), ∃ j : α,
    let τ := O.modPatch (ref j)
    (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
    AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) (ref j) ∧
    atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) (ref j) ∈ U j

/-- The data of one exact restriction to specified open chart sets. -/
structure H4C2cChosenRefinement {ι α : Type} [Fintype α]
    (Lam : ℂ) (O : IndependentOperatorTuple ι) (ref : α → ι) (U : α → Set P9Pt) where
  object : IndependentOperatorTuple α
  toHom : CalibratedAffineHom ι α
  fromHom : CalibratedAffineHom α ι
  independent : IsIndependentOperatorObjectV2 Lam object
  finite : IsOpFiniteRefinementV2 O object ref
  orderZero : h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw object
  chart : object.UY = U
  phase : ∀ a, object.UOp a = {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ U a}
  phi : ∀ a b, object.phiY a b = O.phiY (ref a) (ref b)
  toBase : toHom.base = id
  fromBase : fromHom.base = id
  toSrc : ∀ i, toHom.Vsrc i = {y ∈ O.UY i | ∃ a : α, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ U a}
  toUnit : ∀ i a y, toHom.unit i a y = O.cY i (ref a) y
  fromUnit : ∀ a i y, fromHom.unit a i y = O.cY (ref a) i y
  forward : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine object) toHom
  backward : IsCalibratedAffineComparison (opToCalibratedAffine object) (opToCalibratedAffine O) fromHom
  toTgt : toHom.Vtgt = U
  fromSrc : fromHom.Vsrc = U
  fromTgt : fromHom.Vtgt = toHom.Vsrc
  toInv : toHom.fInv = (fun p => (ref p.1, p.2))
  fromMap : fromHom.f = (fun p => (ref p.1, p.2))
  moving : ∀ x, h4IsOpLocalDataNear O x → h4c2c_chartsCoverSky O x ref U →
    h4IsOpLocalDataNear object x ∧ h4IsOpRefinementNear O object ref x ∧
    (∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ toHom.Vsrc i) ∧
    ∀ᶠ x' in 𝓝 x, h4c2c_affineSkyMapAt (opToCalibratedAffine O) (opToCalibratedAffine object) toHom x'

/-- The parent target phase domain whose endpoints lie in the specified cells. -/
def h4c2c_cellPhase {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (B K : Set P9Pt) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j | f1PhaseToContact q ∈ K ∧
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ B}

end ProjectiveTwistorEinsteinGerms.Cards

end
