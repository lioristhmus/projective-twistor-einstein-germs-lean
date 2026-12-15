module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- At the fixed mark, read the actual contact coordinate in the specified module patch. -/
def h912LegCoordV1 {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (u : ℂ × ℂ) : P9Pt :=
  atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u) i

/-- A selected old label and a refinement label represent the same angular point.
The overlap, including its two orientations, is in the old object. The frame
on the refinement is inherited from its ancestor, which can differ from i. -/
def h912ActualLabelV1 {ι κ : Type}
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (r : κ → ι)
    (i : ι) (a : κ) (u v : ℂ × ℂ) : Prop :=
  let j := r a
  let σ := O.modPatch i
  let τ := O.modPatch j
  let x := h912LegCoordV1 O i u
  let y := h912LegCoordV1 R a v
  R.modPatch a = τ ∧ P1P1Same σ.1 σ.2 u τ.1 τ.2 v ∧
  p1p1Coord σ τ u = v ∧ p1p1Coord τ σ v = u ∧
  AtlasSame O.OY O.phiY (i,x) (j,y) ∧ AtlasSame O.OY O.phiY (j,y) (i,x) ∧
  h912LegCoordV1 O j v = y ∧ R.skyFrame 0 a = O.skyFrame 0 j ∧
  R.coneFrame = O.coneFrame ∧ R.coneLocSys = O.coneLocSys ∧
  O.cY j i y * O.skyFrame 0 j v = O.rootTrans j i 0 τ.1 τ.2 v * O.skyFrame 0 i u ∧
  ∀ t : ℂ, t ≠ 0 →
    (u,t) ∈ opModDomOv O 0 i j ∧ (v,t) ∈ opModDomOv O 0 j i ∧
    (v,t) ∈ R.modDom 0 a ∧ f1ContactToPhase y t ∈ R.UOp a ∧
    f1ContactToPhase x t ∈ O.OOp i j ∧ f1ContactToPhase y t ∈ O.OOp j i ∧
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactToPhase y t) =
      f1ContactToPhase x ((O.cY j i y)⁻¹ * t) ∧
    f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase x t) =
      f1ContactToPhase y ((O.cY i j x)⁻¹ * t)

/-- Both directions use these very operator maps. The conic parents are
restricted inside the domains of the two units in the leg data. -/
def h912ActualPhasePairV1 {ι κ : Type}
    (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    (c : OpPhysicalComparison ι κ) (d : OpPhysicalComparison κ ι)
    (W : ι → Set P9Pt) (Z : κ → Set P9Pt)
    (i : ι) (j : κ) (u v : ℂ × ℂ) : Prop :=
  let h := c.affHom
  let g := d.affHom
  let A := h4RoundtripPhaseSideV1 O I h g W i j
  let B := h4RoundtripPhaseSideV1 I O g h Z j i
  let Φ := opCompPhaseMap O h i j
  let Ψ := opCompPhaseMap I g j i
  let x := h912LegCoordV1 O i u
  let y := h912LegCoordV1 I j v
  AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
    (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u) (I.Q 0 (I.modPatch j).1 (I.modPatch j).2 v) ∧
  AtlasMapsTo I.OY I.phiY O.OY O.phiY g.Vsrc g.f
    (I.Q 0 (I.modPatch j).1 (I.modPatch j).2 v) (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u) ∧
  h.unit i j x ≠ 0 ∧ g.unit j i y * h.unit i j x = 1 ∧
  (g.unit j i y)⁻¹ * h.shift i j x + g.shift j i y = 0 ∧
  ∃ U V : Set F1PhasePt,
    IsOpen U ∧ f1IsConic U ∧ U ⊆ opCompDtgt I O g j i ∧ U ⊆ A ∩ Ψ ⁻¹' B ∧
    IsOpen V ∧ f1IsConic V ∧ V ⊆ opCompDtgt O I h i j ∧ V ⊆ B ∩ Φ ⁻¹' A ∧
    ContinuousOn Ψ U ∧ ContinuousOn Φ V ∧ MapsTo Ψ U V ∧ MapsTo Φ V U ∧
    (∀ q ∈ U, Φ (Ψ q) = q) ∧ (∀ q ∈ V, Ψ (Φ q) = q) ∧
    ∀ t : ℂ, t ≠ 0 →
      let qs := f1ContactToPhase x t
      let qt := f1ContactToPhase y ((h.unit i j x)⁻¹ * t)
      qs ∈ U ∧ qt ∈ V ∧ Φ qt = qs ∧ Ψ qs = qt

/-- A genuine rooted open window for the given physical comparison.
The graph at the centre and the marked map are those of this comparison.
In particular the comparison's own inverse on module tests is applicable. -/
def h912ActualModuleArrowV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    (c : OpPhysicalComparison ι κ)
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt)
    (i : ι) (j : κ) (u v : ℂ × ℂ) : Prop :=
  ∃ R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct,
    R.P.i = i ∧ R.P.j = j ∧ R.center = ![v.1,v.2] ∧ R.P.angle R.center = ![u.1,u.2] ∧
    h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod ∧
    ∃ Vs Vt : Set H3ModQ, IsOpen Vs ∧ IsOpen Vt ∧
      (![u.1,u.2] : H3ModQ) ∈ Vs ∧ (![v.1,v.2] : H3ModQ) ∈ Vt ∧
      Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      MapsTo R.P.angle Vt Vs ∧ MapsTo R.P.angleInv Vs Vt ∧
      OpCompModBiPair O I c.affHom i j (h1SymbolCone Vs) (h1SymbolCone Vt)

/-- Read the given normalized isomorphism on the diagonal of the actual
refinement at the specified angle. Its inner composite retains the original
middle index. An unrelated chart of the other refinement is never substituted. -/
def h912ActualIdentityV1 {ι : Type}
    (R : IndependentOperatorTuple ι) (c : OpPhysicalComparison ι ι)
    (U : ι → ι → F1ZSym) (a : ι) (u : ℂ × ℂ) : Prop :=
  ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ V ⊆ R.UOp a ∧
    (∀ t : ℂ, t ≠ 0 → (u,t) ∈ R.modDom 0 a ∧ h1SymbolSkyLift R 0 a (u,t) ∈ V) ∧
    g5IsNormalizedUnitary V (U a a) ∧
    (∀ B, IsOpen B → f1IsConic B → B ⊆ V →
      ∀ m A, f1ZIsAnalytic m B A → f1ZEqOn B (c.kOp a a A)
        (g5Ad (U a a) m (R.phiOp a a A))) ∧
    ∀ B : Set ((ℂ × ℂ) × ℂ), IsOpen B → (∀ p ∈ B, p.2 ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → (p.1,t * p.2) ∈ B) →
      B ⊆ R.modDom 0 a → ∀ d w, opModIsAnalytic d B w →
      opModEqOn B (c.FMod a a w) (R.modAct 0 a (U a a) (R.tauMod 0 a a w))

end ProjectiveTwistorEinsteinGerms.Cards

end
