module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Reindex the point-facing fields of the very same admitted tuple.
Its ambient operator and contact charts stay in their original coordinates. -/
def h4ReindexPointV1 {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt) :
    IndependentOperatorTuple ι :=
  { O with
    Q := O.Q ∘ f
    tau := O.tau ∘ f
    modDom := O.modDom ∘ f
    modAct := O.modAct ∘ f
    tauMod := O.tauMod ∘ f
    rootTrans := fun i j => O.rootTrans i j ∘ f
    rootSquareId := fun i j => O.rootSquareId i j ∘ f
    baseCanonFactor := fun i j => O.baseCanonFactor i j ∘ f
    totalCanonCocycle := fun i j => O.totalCanonCocycle i j ∘ f
    coneLocSys := O.coneLocSys ∘ f
    coneFrame := O.coneFrame ∘ f
    skyFrame := O.skyFrame ∘ f }

def h4RecenterPointV1 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) :
    IndependentOperatorTuple ι :=
  h4ReindexPointV1 O (fun u => x + u)

/-- Source-point coordinates of the same physical comparison. The atlas
comparison, chart unit and shift are the original maps. -/
def h4RecenterArrowSourceV1 {ι κ : Type} (h : CalibratedAffineHom ι κ) (x : MPt) :
    CalibratedAffineHom ι κ :=
  { h with base := fun u => h.base (x + u) }

/-- The original source phase window above the retained point. -/
def h4ModSrcPhaseAtV1 {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (x : MPt) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  {p ∈ O1.modDom x i |
    let P := O1.Q x σ.1 σ.2 p.1
    AtlasInChart O1.OY P i ∧
    let y := atlasCoord O1.phiY P i
    y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j ∧
      f1ContactToPhase (atlasCoord O2.phiY (h.f (i, y)) j) ((h.unit i j y)⁻¹ * p.2) ∈
        opCompDtgt O1 O2 h i j}

/-- The original target phase window above the image of the retained point. -/
def h4ModTgtPhaseAtV1 {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (x : MPt) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let τ := O2.modPatch j
  {p ∈ O2.modDom (h.base x) j |
    let P := O2.Q (h.base x) τ.1 τ.2 p.1
    AtlasInChart O2.OY P j ∧
      f1ContactToPhase (atlasCoord O2.phiY P j) p.2 ∈ opCompDtgt O1 O2 h i j}

/-- Patch alignment for the moving source above x. -/
def h4ModSrcAtV1 {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (x : MPt) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  {p ∈ h4ModSrcPhaseAtV1 O1 O2 h x i j |
    ∃ q : ℂ × ℂ, (q, p.2) ∈ h4ModTgtPhaseAtV1 O1 O2 h x i j ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q x σ.1 σ.2 p.1) (O2.Q (h.base x) τ.1 τ.2 q)}

/-- Patch alignment for the moving target above h.base x. -/
def h4ModTgtAtV1 {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (x : MPt) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  {p ∈ h4ModTgtPhaseAtV1 O1 O2 h x i j |
    ∃ q : ℂ × ℂ, (q, p.2) ∈ h4ModSrcPhaseAtV1 O1 O2 h x i j ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q x σ.1 σ.2 q) (O2.Q (h.base x) τ.1 τ.2 p.1)}

end ProjectiveTwistorEinsteinGerms.Cards

end
