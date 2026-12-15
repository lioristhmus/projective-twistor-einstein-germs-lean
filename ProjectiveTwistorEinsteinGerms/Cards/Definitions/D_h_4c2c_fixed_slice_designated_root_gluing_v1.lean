module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_root_normalized_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

def h4RootSliceStandardAtV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop}
    {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained) : Prop :=
  ∀ a, x ∈ C.X a → ∀ W, IsOpen W → W ⊆ C.V a →
    (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModIsAnalytic 0 (h1SymbolCone W) (C.standard a x v)) ∧
    (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
      opModEqOn (h1SymbolCone W) (C.standard a x (opModSmul b v))
        (opModSmul b (C.standard a x v)))

def h4SingleRootSliceLineV1 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop}
    {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i) :
    H1SlitProjectiveGermLineV1 (fun _ => O) id i {x} (A.V a) (A.standard a) := by
  subst i
  let C := A.line a
  have hSub : ({x} : Set MPt) ⊆ A.X a := Set.singleton_subset_iff.mpr hx
  let hProd : ({x} : Set MPt) ×ˢ A.V a ⊆ A.X a ×ˢ A.V a :=
    fun _ hp => ⟨hSub hp.1,hp.2⟩
  refine ⟨⟨C.frame.line,C.frame.line_analytic.mono hProd,
    C.frame.relativeSquare,C.frame.relativeSquare_analytic.mono hProd,
    fun q hq => C.frame.relativeSquare_ne q (hProd hq),
    C.frame.baseFrame,C.frame.baseFrame_analytic.mono hSub,
    fun y hy => C.frame.baseFrame_ne y (hSub hy)⟩,
    ?_,?_⟩
  · intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact C.model x hx
  · intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact C.model_reads x hx

/-- A ball in a previously chosen physical parent, carrying a member of each
original angular root atlas along the actual comparison. -/
structure H4RootedPhysicalSliceWindowV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt) where
  P : H4FinitePhysicalParentV1 O1 O2 h k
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

def H4RootedPhysicalSliceWindowV1.window {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : Set H3ModQ := Metric.ball R.center R.radius

/-- The gain of the actual comparison in the two retained angular root
coordinates, with the contact and sky frames read in the original charts. -/
def H4RootedPhysicalSliceWindowV1.gamma {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (q : H3ModQ) : ℂ :=
  let P := R.P
  let qs := (P.angle q 0,P.angle q 1)
  let a_s := (Cs.line R.s).frame.line (0,P.angle q) 1 *
    opModPrincipal 0 (Cs.standard R.s 0 (P.iso1Inv opModGen0)) qs 1
  let a_t := (Ct.line R.t).frame.line (h.base 0,q) 1 *
    opModPrincipal 0 (Ct.standard R.t (h.base 0) (P.iso2Inv opModGen0)) (q 0,q 1) 1
  a_t * P.J q / a_s

def H4RootedPhysicalSliceWindowV1.contactFactor {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (q : H3ModQ) : ℂ :=
  let P := R.P
  let qs := (P.angle q 0,P.angle q 1)
  let qt := (q 0,q 1)
  let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 qs) P.i
  (h.unit P.i P.j y)⁻¹ * O2.skyFrame (h.base 0) P.j qt / O1.skyFrame 0 P.i qs

def H4RootedPhysicalSliceWindowV1.eta {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (q : H3ModQ) : ℂ :=
  R.gamma q / R.contactFactor q

/-- The normalization sends the chosen marked coefficient to the prescribed
physical coefficient in the actual two slit readings. The two slit points
can be evaluated separately, with their own original flat coordinates. -/
def h4SliceWindowSlitMarkComparisonV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : Prop :=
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
      let source := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs hs' (Quot.mk _ ⟨Us,_,Ls,hs,v⟩)
      let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
      let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
      let ks := O1.skyFrame 0 R.P.i ps.1
      let kt := O2.skyFrame (h.base 0) R.P.j pt.1
      let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 ps.1) R.P.i
      ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) (f v.val),
        let target := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
          (h.base 0) (Set.mem_singleton _) (Ct.flat (h.base 0)) It zt ht'
          (Quot.mk _ ⟨Ut,_,Lt,ht,⟨f v.val,hf⟩⟩)
        target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt ∧
        (source = (ks * O1.coneFrame 0) * νs →
          target = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) * νt)


/-- The actual normalized module atlas on all designated pairs, including
its true local inverse and the overlap equations with the input operator units. -/
def h4HasSliceGluedModuleMapsV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym)
    (TOp : ι → ι → κ → κ → F1ZSym)
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt) : Prop :=
  ∃ (cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct))
    (FMod GMod : ι → κ → OpModSec → OpModSec),
    let ρ := O2.coneFrame (h.base 0) / O1.coneFrame 0
    let F := fun (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) v =>
      opModSmul (ρ / R.eta R.center) (R.P.forward v)
    let G := fun (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) v =>
      opModSmul (ρ / R.eta R.center)⁻¹ (R.P.reverse v)
    (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w,
      P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧
      (![w.1,w.2] : H3ModQ) ∈ R.window) ∧
    (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1,q.2]) ∧
    f1IsConeLocalSystemIso (O1.coneLocSys 0) f1TrivialConeLocalSystem (Cs.flat 0) ∧
    f1IsConeLocalSystemIso (O2.coneLocSys (h.base 0)) f1TrivialConeLocalSystem (Ct.flat (h.base 0)) ∧
    ρ ≠ 0 ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct, AnalyticOnNhd ℂ R.eta R.window ∧
      ∀ q ∈ R.window, R.eta q ≠ 0 ∧ R.eta q = R.eta R.center) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct, h4SliceWindowSlitMarkComparisonV1 R) ∧
    (∀ (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (V_s V_t : Set H3ModQ),
      IsOpen V_s → V_s ⊆ R.P.source → IsOpen V_t → V_t ⊆ R.window →
      Set.MapsTo R.P.angle V_t V_s → Set.MapsTo R.P.angleInv V_s V_t →
      let W_s := h1SymbolCone V_s
      let W_t := h1SymbolCone V_t
      (∀ d v, opModIsAnalytic d W_s v →
        opModIsAnalytic d W_t (F R v) ∧ opModEqOn W_s (G R (F R v)) v) ∧
      (∀ d w, opModIsAnalytic d W_t w →
        opModIsAnalytic d W_s (G R w) ∧ opModEqOn W_t (F R (G R w)) w)) ∧
    (∀ (P Q : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct),
      P.P.i = Q.P.i → P.P.j = Q.P.j →
      ∀ u ∈ P.window, u ∈ Q.window → ∀ N : Set H3ModQ, IsOpen N → Q.P.angle u ∈ N →
      ∃ V : Set H3ModQ, IsOpen V ∧ u ∈ V ∧ V ⊆ P.window ∩ Q.window ∧
        ∀ d m, opModIsAnalytic d (h1SymbolCone N) m → opModEqOn (h1SymbolCone V) (F P m) (F Q m)) ∧
    (∀ (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (V_s V_t : Set H3ModQ),
      IsOpen V_s → V_s ⊆ P.P.source → IsOpen V_t → V_t ⊆ P.window →
      Set.MapsTo P.P.angle V_t V_s → Set.MapsTo P.P.angleInv V_s V_t →
      let A := FMod P.P.i P.P.j
      let B := GMod P.P.i P.P.j
      let W_s := h1SymbolCone V_s
      let W_t := h1SymbolCone V_t
      (∀ d v, opModIsAnalytic d W_s v → opModEqOn W_t (A v) (F P v) ∧
        opModIsAnalytic d W_t (A v) ∧ opModEqOn W_s (B (A v)) v) ∧
      (∀ d w, opModIsAnalytic d W_t w → opModEqOn W_s (B w) (G P w) ∧
        opModIsAnalytic d W_s (B w) ∧ opModEqOn W_t (A (B w)) w)) ∧
    (∀ (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (V_s V_t : Set H3ModQ),
      IsOpen V_s → V_s ⊆ P.P.source → IsOpen V_t → V_t ⊆ P.window →
      Set.MapsTo P.P.angle V_t V_s →
      ∀ U_s U_t,
        OpModDomLiftsInto O1 0 P.P.i U_s (h1SymbolCone V_s) →
        OpModDomLiftsInto O2 (h.base 0) P.P.j U_t (h1SymbolCone V_t) →
        U_t ⊆ opCompDtgt O1 O2 h P.P.i P.P.j →
        Set.MapsTo (opCompPhaseMap O1 h P.P.i P.P.j) U_t U_s →
        ∀ m d Q v, f1ZIsAnalytic m U_s Q → opModIsAnalytic d (h1SymbolCone V_s) v →
          opModEqOn (h1SymbolCone V_t)
            (FMod P.P.i P.P.j (O1.modAct 0 P.P.i Q v))
            (O2.modAct (h.base 0) P.P.j (k P.P.i P.P.j Q) (FMod P.P.i P.P.j v))) ∧
    ∀ (P Q : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct), ∀ u ∈ P.window, ∀ v ∈ Q.window,
      P1P1Same (O2.modPatch P.P.j).1 (O2.modPatch P.P.j).2 (u 0,u 1)
        (O2.modPatch Q.P.j).1 (O2.modPatch Q.P.j).2 (v 0,v 1) →
      ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t →
        Q.P.angle v ∈ N_s → u ∈ N_t →
      ∃ (B_s1 B_s2 B_t B_t2 : Set H3ModQ) (U_s1 U_s2 U_t U_t2 : Set F1PhasePt),
        let x2 := h.base 0
        let W_s1 := h1SymbolCone B_s1
        let W_s2 := h1SymbolCone B_s2
        let W_t := h1SymbolCone B_t
        let W_t2 := h1SymbolCone B_t2
        IsOpen B_s1 ∧ IsOpen B_s2 ∧ IsOpen B_t ∧ IsOpen B_t2 ∧
        OpModDomLiftsInto O1 0 P.P.i U_s1 W_s1 ∧ OpModDomLiftsInto O1 0 Q.P.i U_s2 W_s2 ∧
        OpModDomLiftsInto O2 x2 P.P.j U_t W_t ∧ OpModDomLiftsInto O2 x2 Q.P.j U_t2 W_t2 ∧
        ((P.P.angle u 0,P.P.angle u 1),(1 : ℂ)) ∈ W_s1 ∧
        ((Q.P.angle v 0,Q.P.angle v 1),(1 : ℂ)) ∈ W_s2 ∧
        ((u 0,u 1),(1 : ℂ)) ∈ W_t ∧ ((v 0,v 1),(1 : ℂ)) ∈ W_t2 ∧
        B_s1 ⊆ P.P.source ∧ B_s2 ⊆ Q.P.source ∧
        B_t ⊆ P.window ∧ B_t2 ⊆ Q.window ∧ B_s2 ⊆ N_s ∧ B_t ⊆ N_t ∧
        OpModOvPair O1 0 P.P.i Q.P.i W_s2 W_s1 ∧ OpModOvPair O2 x2 P.P.j Q.P.j W_t2 W_t ∧
        Set.MapsTo P.P.angle B_t B_s1 ∧ Set.MapsTo P.P.angleInv B_s1 B_t ∧
        Set.MapsTo Q.P.angle B_t2 B_s2 ∧ Set.MapsTo Q.P.angleInv B_s2 B_t2 ∧
        f1ZIsAnalytic 0 U_t (TOp P.P.i Q.P.i P.P.j Q.P.j) ∧
        ∀ d m, opModIsAnalytic d W_s2 m →
          opModEqOn W_t (FMod P.P.i P.P.j (O1.tauMod 0 P.P.i Q.P.i m))
            (O2.modAct x2 P.P.j (TOp P.P.i Q.P.i P.P.j Q.P.j)
              (O2.tauMod x2 P.P.j Q.P.j (FMod Q.P.i Q.P.j m)))

end ProjectiveTwistorEinsteinGerms.Cards

end
