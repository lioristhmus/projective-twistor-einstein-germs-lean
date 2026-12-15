module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_physical_hom_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The same local standard presentation used in a chosen angular calibration. -/
def h4RootAtlasStandardAtV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) id retained) (x : MPt) : Prop :=
  ∀ a, x ∈ C.X a → ∀ W, IsOpen W → W ⊆ C.V a →
    (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModIsAnalytic 0 (h1SymbolCone W) (C.standard a x v)) ∧
    (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModEqOn (h1SymbolCone W) (C.standard a x (opModSmul b v))
        (opModSmul b (C.standard a x v)))

/-- A ball in a previously chosen physical parent, carrying a member of each
original angular root atlas along the actual comparison. -/
structure H4RootedPhysicalParentV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k))
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt) where
  P : H4FinitePhysicalParentV1 O1 O2 h k
  mem_parent : P ∈ parents
  s : α
  t : β
  source_index : Cs.index s = P.i
  target_index : Ct.index t = P.j
  source_base : (0 : MPt) ∈ Cs.X s
  target_base : h.base 0 ∈ Ct.X t
  center : H3ModQ
  radius : ℝ
  positive_radius : 0 < radius
  in_parent : Metric.ball center radius ⊆ P.target
  in_target : Metric.ball center radius ⊆ Ct.V t
  in_source : Set.MapsTo P.angle (Metric.ball center radius) (Cs.V s)

def H4RootedPhysicalParentV1.window {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k)}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt}
    (R : H4RootedPhysicalParentV1 parents Cs Ct) : Set H3ModQ := Metric.ball R.center R.radius

/-- The gain of the actual comparison in the two retained angular root
coordinates, with the contact and sky frames read in the original charts. -/
def H4RootedPhysicalParentV1.gamma {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k)}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt}
    (R : H4RootedPhysicalParentV1 parents Cs Ct) (q : H3ModQ) : ℂ :=
  let P := R.P
  let qs := (P.angle q 0,P.angle q 1)
  let a_s := (Cs.line R.s).frame.line (0,P.angle q) 1 *
    opModPrincipal 0 (Cs.standard R.s 0 (P.iso1Inv opModGen0)) qs 1
  let a_t := (Ct.line R.t).frame.line (h.base 0,q) 1 *
    opModPrincipal 0 (Ct.standard R.t (h.base 0) (P.iso2Inv opModGen0)) (q 0,q 1) 1
  a_t * P.J q / a_s

def H4RootedPhysicalParentV1.contactFactor {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k)}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt}
    (R : H4RootedPhysicalParentV1 parents Cs Ct) (q : H3ModQ) : ℂ :=
  let P := R.P
  let qs := (P.angle q 0,P.angle q 1)
  let qt := (q 0,q 1)
  let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 qs) P.i
  (h.unit P.i P.j y)⁻¹ * O2.skyFrame (h.base 0) P.j qt / O1.skyFrame 0 P.i qs

def H4RootedPhysicalParentV1.eta {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k)}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt}
    (R : H4RootedPhysicalParentV1 parents Cs Ct) (q : H3ModQ) : ℂ :=
  R.gamma q / R.contactFactor q

def h4FixedRootAtlasLineV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) id retained)
    {a : α} {x : MPt} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i) :
    H1SlitProjectiveGermLineV1 (fun _ => O) id i {x} (A.V a) (A.standard a) := by
  subst i
  let C := A.line a
  have hSub : ({x} : Set MPt) ⊆ A.X a := Set.singleton_subset_iff.mpr hx
  let hProd : ({x} : Set MPt) ×ˢ A.V a ⊆ A.X a ×ˢ A.V a :=
    fun _ hp => ⟨hSub hp.1,hp.2⟩
  exact ⟨⟨C.frame.line,C.frame.line_analytic.mono hProd,
    C.frame.relativeSquare,C.frame.relativeSquare_analytic.mono hProd,
    fun q hq => C.frame.relativeSquare_ne q (hProd hq),
    C.frame.baseFrame,C.frame.baseFrame_analytic.mono hSub,
    fun y hy => C.frame.baseFrame_ne y (hSub hy)⟩,
    fun y hy => C.model y (hSub hy),
    fun y hy => C.model_reads y (hSub hy)⟩

/-- The normalization sends the chosen marked coefficient to the prescribed
physical coefficient in the actual two slit readings. The two slit points
can be evaluated separately, with their own original flat coordinates. -/
def h4RootedSlitMarkComparisonV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k)}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt}
    (R : H4RootedPhysicalParentV1 parents Cs Ct) : Prop :=
  ∀ q ∈ R.window, ∀ (Vs Vt : Set H3ModQ),
    IsOpen Vs → ∀ hVs : Vs ⊆ R.P.source ∩ Cs.V R.s,
    IsOpen Vt → ∀ hVt : Vt ⊆ R.P.target ∩ Ct.V R.t, Set.MapsTo R.P.angle Vt Vs →
    ∀ (Us Ut : Set F1PhasePt)
      (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
      (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
      (Is It : F1ConeCoverIdx) (zs zt : F1QuadricPt),
      zs ∈ f1SkyConeSlitDom Is → zt ∈ f1SkyConeSlitDom It →
      let ps := h1RootOpMarkV1 Is zs
      let pt := h1RootOpMarkV1 It zt
      ps.1 = (R.P.angle q 0,R.P.angle q 1) → pt.1 = (q 0,q 1) →
      ∀ (hs : ps ∈ h1SymbolCone Vs) (ht : pt ∈ h1SymbolCone Vt),
      ∀ v : H1SymbolSection (h1SymbolCone Vs),
      opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val) →
      let f := fun w => opModSmul ((O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center) (R.P.forward w)
      let hs' : ps ∈ h1SymbolCone (Cs.V R.s) := ⟨(hVs hs.1).2,hs.2⟩
      let ht' : pt ∈ h1SymbolCone (Ct.V R.t) := ⟨(hVt ht.1).2,ht.2⟩
      let source := h1GermSlitReadV1 (h4FixedRootAtlasLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs hs' (Quot.mk _ ⟨Us,_,Ls,hs,v⟩)
      let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
      let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
      let ks := O1.skyFrame 0 R.P.i ps.1
      let kt := O2.skyFrame (h.base 0) R.P.j pt.1
      let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 ps.1) R.P.i
      ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) (f v.val),
        let target := h1GermSlitReadV1 (h4FixedRootAtlasLineV1 Ct R.target_base R.target_index)
          (h.base 0) (Set.mem_singleton _) (Ct.flat (h.base 0)) It zt ht'
          (Quot.mk _ ⟨Ut,_,Lt,ht,⟨f v.val,hf⟩⟩)
        target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt ∧
        (source = (ks * O1.coneFrame 0) * νs →
          target = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) * νt)

end ProjectiveTwistorEinsteinGerms.Cards

end
