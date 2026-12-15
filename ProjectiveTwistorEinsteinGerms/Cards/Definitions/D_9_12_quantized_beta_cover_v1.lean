module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joint_beta_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Common parameters for all quantizations, independent of the chosen
transversal. Keep the entire old parameter, amplitude and moving point. -/
def thm912UnpackPointV1 (k : ℕ) :
    H1PassiveParameterV1 (k+4) ≃L[ℂ] H1PassivePointV1 k :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [H1PassivePointV1,H1PassiveParameterV1,GenerationParam,MPt,FixedTangent.Index])

def thm912PackPointV1 {k : ℕ} (s : H1PassivePointV1 k) : H1PassiveParameterV1 (k+4) :=
  (thm912UnpackPointV1 k).symm s

/-- One labelled transverse chart, one open product in the original
incidence and one pair of quantizations. The label, patch, coordinates
and contact multiplier are tied to the old family by the validity laws. -/
structure Thm912QuantizedWindowV1 (k : ℕ) (ι : Type) where
  s : H1PassivePointV1 k
  q : H3ModQ
  delta : ℝ
  i : ι
  patch : Bool × Bool
  e : Fin 4 ≃ Index
  Y : H1PassiveParameterV1 k → MPt × (ℂ × ℂ) → P9Pt
  S : H1PassiveParameterV1 (k+4) × P9Pt → MPt × (ℂ × ℂ)
  T : Bool → Bool → ι → H1PassivePointV1 k × (ℂ × ℂ) → ℂ
  phi : H1PassiveParameterV1 (k+4) → P9Pt → P9Pt
  psi : H1PassiveParameterV1 (k+4) → P9Pt → P9Pt
  m : H1PassiveParameterV1 (k+4) × P9Pt → ℂ
  parent : Set (H1PassiveParameterV1 (k+4))
  r : ℝ
  inner : Set (H1PassiveParameterV1 (k+4))
  rOld : ℝ
  rNew : ℝ
  src : Set F1PhasePt
  tgt : Set F1PhasePt
  rev : Set F1PhasePt
  inv : Set F1PhasePt
  kQ : H1PassiveParameterV1 (k+4) → F1ZSym → F1ZSym
  kInv : H1PassiveParameterV1 (k+4) → F1ZSym → F1ZSym

section
variable {k : ℕ} {ι : Type} (w : Thm912QuantizedWindowV1 k ι)

def thm912WindowDomainV1 : Set (H1PassivePointV1 k × H3ModQ) :=
  (Metric.ball w.s.1 w.delta ×ˢ Metric.ball w.s.2 w.delta) ×ˢ Metric.ball w.q w.delta

def thm912WindowRayV1 (s : H1PassivePointV1 k) (q : H3ModQ) : P9Pt :=
  w.Y s.1 (s.2,q 0,q 1)

def thm912WindowOldV1 : Set (H1PassiveParameterV1 (k+4) × P9Pt) :=
  w.parent ×ˢ Metric.ball (thm912WindowRayV1 w w.s w.q) w.r

def thm912WindowTargetV1 : Set (H1PassiveParameterV1 (k+4) × P9Pt) :=
  w.parent ×ˢ Metric.ball (w.phi (thm912PackPointV1 w.s) (thm912WindowRayV1 w w.s w.q)) w.r

def thm912WindowPhaseV1 (p : H1PassiveParameterV1 (k+4)) :=
  f1ContactSymplect (w.phi p) (fun y => w.m (p,y))

def thm912WindowPhaseInvV1 (p : H1PassiveParameterV1 (k+4)) :=
  f1ContactSymplect (w.psi p) (fun z => (w.m (p,w.psi p z))⁻¹)

end

/-- A moving incidence in the product. Both phase points and the three
actual J.6 germs are read using exactly the same slice level. The
choice of a re-marking, its admission and its root comes last. -/
structure Thm912QuantizedAtV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) {k : ℕ} {ι : Type}
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (w : Thm912QuantizedWindowV1 k ι) (s : H1PassivePointV1 k) (q : H3ModQ) : Prop where
  patch : (O s.1.1 s.1.2).modPatch w.i = w.patch
  analytic : AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × (MPt × (ℂ × ℂ)) => w.Y t.1 t.2)
    (s.1,s.2,q 0,q 1)
  inner : thm912PackPointV1 s ∈ w.inner
  old : (thm912PackPointV1 s,thm912WindowRayV1 w s q) ∈ (thm912WindowOldV1 w)
  target : (thm912PackPointV1 s,w.phi (thm912PackPointV1 s) (thm912WindowRayV1 w s q)) ∈ (thm912WindowTargetV1 w)
  sectionEq : w.S (thm912PackPointV1 s,thm912WindowRayV1 w s q) = (s.2,q 0,q 1)
  left : ∀ᶠ y in 𝓝 (thm912WindowRayV1 w s q), w.psi (thm912PackPointV1 s) (w.phi (thm912PackPointV1 s) y) = y
  right : ∀ᶠ z in 𝓝 (w.phi (thm912PackPointV1 s) (thm912WindowRayV1 w s q)), w.phi (thm912PackPointV1 s) (w.psi (thm912PackPointV1 s) z) = z
  scales : ∀ b : ℂ, b ≠ 0 →
    let p := thm912PackPointV1 s
    let y := thm912WindowRayV1 w s q
    let u := f1ContactToPhase y b
    let b' := (w.m (p,y))⁻¹ * b
    let v := f1ContactToPhase (w.phi p y) b'
    b' ≠ 0 ∧ u ∈ w.inv ∧ u ∈ (O s.1.1 s.1.2).UOp w.i ∧
      ((q 0,q 1),b) ∈ (O s.1.1 s.1.2).modDom s.2 w.i ∧
      thm912WindowPhaseV1 w p u = v ∧ v ∈ w.rev ∧ thm912WindowPhaseInvV1 w p v = u
  beta : ∀ (P R' : MPt → MPt), P 0 = s.2 → R' s.2 = 0 → AnalyticAt ℂ R' s.2 →
    (∀ᶠ x in 𝓝 s.2, P (R' x) = x) →
    let A := O s.1.1 s.1.2
    let Λ := L s.1.1 s.1.2
    let J := fun y => w.S (thm912PackPointV1 s,y)
    let τ := fun y => w.T w.patch.1 w.patch.2 w.i ((s.1,(J y).1),(J y).2)
    ∀ {δ : Type} [Fintype δ] (root : H4OriginalRootAtEndpointV1 (α := δ) (h4ReindexPointV1 A P) 0)
      (hA : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 A P)),
      Thm912BetaInWindowV1 Can β Λ A P R' root hA w.patch w.i w.e J
        (w.phi (thm912PackPointV1 s)) (fun y => w.m (thm912PackPointV1 s,y)) τ (thm912WindowRayV1 w s q)

section
variable {k : ℕ} {ι V E U C α γ : Type}
  [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
  {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
  {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
  {sites : Set (H1PassivePointV1 k)}

/-- H.1 and H.4. A single operator edge on the full inner parameter
set, and a single section on the full old contact parent. The phase
and operator directions are opposite. Both inverse laws are local.
The incident product may extend outside the retained compact set. -/
structure Thm912ValidQuantizedWindowV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (w : Thm912QuantizedWindowV1 k ι) : Prop where
  center : (w.s,w.q) ∈ F.base.rootCore c
  positive : 0 < w.delta
  isOpen : IsOpen (thm912WindowDomainV1 w)
  contains : (w.s,w.q) ∈ thm912WindowDomainV1 w
  label : w.i = F.base.rootAtlas.index c
  rayEq : ∀ (p : H1PassiveParameterV1 k) (n : MPt × (ℂ × ℂ)),
    let A := O p.1 p.2
    w.Y p n = atlasCoord A.phiY (A.Q n.1 w.patch.1 w.patch.2 n.2) w.i
  kodaira : ∀ u,
    let n := w.S u
    let p := (thm912UnpackPointV1 k u.1).1
    let A := O p.1 p.2
    let K := fun l => skyKod A.phiY A.alphaY A.Q n.1 (Pi.single l 1) w.patch.1 w.patch.2 n.2 w.i
    w.m u = (K (w.e 0))⁻¹ ∧ w.phi u.1 u.2 =
      (![n.1 (w.e 0), n.1 (w.e 1), K (w.e 1) / K (w.e 0),
         K (w.e 2) / K (w.e 0), n.1 (w.e 2)] : P9Pt)
  parentOpen : IsOpen w.parent
  parentMaps : MapsTo (fun p => (thm912UnpackPointV1 k p).1) w.parent F.param
  radius : 0 < w.r
  sectionAnalytic : AnalyticOnNhd ℂ w.S (thm912WindowOldV1 w)
  forwardAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt => w.phi u.1 u.2) (thm912WindowOldV1 w)
  inverseAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt => w.psi u.1 u.2) (thm912WindowTargetV1 w)
  multiplierAnalytic : AnalyticOnNhd ℂ w.m (thm912WindowOldV1 w)
  clockAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt =>
    w.T w.patch.1 w.patch.2 w.i (((thm912UnpackPointV1 k u.1).1,(w.S u).1),(w.S u).2)) (thm912WindowOldV1 w)
  contact : ∀ u ∈ (thm912WindowOldV1 w), w.m u ≠ 0 ∧ ∀ v,
    p81ContactForm (w.phi u.1 u.2) (fderiv ℂ (w.phi u.1) u.2 v) = w.m u * p81ContactForm u.2 v
  left : ∀ᶠ u in 𝓝 (thm912PackPointV1 w.s,thm912WindowRayV1 w w.s w.q), w.psi u.1 (w.phi u.1 u.2) = u.2
  right : ∀ᶠ u in 𝓝 (thm912PackPointV1 w.s,w.phi (thm912PackPointV1 w.s) (thm912WindowRayV1 w w.s w.q)),
    w.phi u.1 (w.psi u.1 u.2) = u.2
  original : ∀ u ∈ (thm912WindowOldV1 w),
    let n := w.S u
    let d := thm912UnpackPointV1 k u.1
    let t := (d.1,n.1)
    let v := (![n.2.1,n.2.2] : H3ModQ)
    let o := O d.1.1 d.1.2
    let den := opModPrincipal 0
      (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
    n.1 (w.e 3) = d.2 (w.e 3) ∧ w.Y d.1 n = u.2 ∧
    t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
    o.modPatch w.i = w.patch ∧ AtlasInChart o.OY (o.Q n.1 w.patch.1 w.patch.2 n.2) w.i ∧
    den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV1 F.base c l (t,v) / den = u.2 l) ∧
    (∀ b : ℂ, b ≠ 0 → (n.2,b) ∈ o.modDom n.1 w.i ∧ f1ContactToPhase u.2 b ∈ o.UOp w.i) ∧
    H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
      (fun a b z j => w.T a b j (t,z)) ∧
    (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
      w.T w.patch.1 w.patch.2 w.i (t,n.2) = o.tau n.1 w.patch.1 w.patch.2 n.2 w.i)
  innerCenter : thm912PackPointV1 w.s ∈ w.inner
  innerSub : w.inner ⊆ w.parent
  tubes :
    let y := thm912WindowRayV1 w w.s w.q
    let z := w.phi (thm912PackPointV1 w.s) y
    0 < w.rOld ∧ w.rOld ≤ w.r ∧ 0 < w.rNew ∧ w.rNew ≤ w.r ∧
    w.src ⊆ h2ConicTube (p9ToH2Pt z) w.r ∧ w.tgt ⊆ h2ConicTube (p9ToH2Pt y) w.r ∧
    h2ConicTube (p9ToH2Pt z) w.rNew ⊆ w.rev ∧ h2ConicTube (p9ToH2Pt y) w.rOld ⊆ w.inv
  edge : h912InverseEdgeV1 w.inner w.src w.tgt w.rev w.inv (thm912WindowPhaseV1 w) (thm912WindowPhaseInvV1 w) w.kQ w.kInv
  phaseRight : ∀ p ∈ w.inner, ∀ z ∈ w.rev, thm912WindowPhaseV1 w p (thm912WindowPhaseInvV1 w p z) = z
  phaseAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × F1PhasePt => thm912WindowPhaseV1 w u.1 u.2) (w.inner ×ˢ w.tgt)
  phaseInvAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × F1PhasePt => thm912WindowPhaseInvV1 w u.1 u.2) (w.inner ×ˢ w.rev)
  projection : ∀ p ∈ w.inner, ∀ u ∈ w.tgt,
    let y := f1PhaseToContact u
    let n := w.S (p,y)
    let b := (thm912UnpackPointV1 k p).1
    (p,y) ∈ (thm912WindowOldV1 w) ∧ u.2 0 ≠ 0 ∧ u ∈ (O b.1 b.2).UOp w.i ∧
      (n.2,u.2 0) ∈ (O b.1 b.2).modDom n.1 w.i
  centerScales : ∀ b : ℂ, b ≠ 0 →
    let y := thm912WindowRayV1 w w.s w.q
    f1ContactToPhase y b ∈ w.inv ∧ f1ContactToPhase (w.phi (thm912PackPointV1 w.s) y) b ∈ w.rev ∧
    ∀ p ∈ w.inner,
      let z := f1ContactToPhase (w.phi p y) ((w.m (p,y))⁻¹ * b)
      thm912WindowPhaseV1 w p (f1ContactToPhase y b) = z ∧ z ∈ w.rev ∧ thm912WindowPhaseInvV1 w p z = f1ContactToPhase y b
  atPoint : ∀ s q, (s,q) ∈ thm912WindowDomainV1 w → Thm912QuantizedAtV1 Can β L O w s q

/-- The families of windows are fixed before the incident point, angle,
marking and root are selected. Each retained labelled core is covered in
full. Only a suitable old label is required for each sky direction. -/
structure Thm912QuantizedBetaCoverV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ) a Tin R D L O sites)
    (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι) : Prop where
  valid : ∀ c j, Thm912ValidQuantizedWindowV1 Can β F c (W c j)
  covers : ∀ c s q, (s,q) ∈ F.base.rootCore c → ∃ j, (s,q) ∈ thm912WindowDomainV1 (W c j)
  sky : ∀ s ∈ F.base.pointCore, ∀ a b z, ∃ (i : ι) (c : α) (q : H3ModQ) (j : Fin (n c)),
    let w := W c j
    F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
    (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
    (O s.1.1 s.1.2).modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
    Thm912QuantizedAtV1 Can β L O w s q

end
end ProjectiveTwistorEinsteinGerms.Cards
end
