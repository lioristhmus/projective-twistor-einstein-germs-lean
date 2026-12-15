module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_optical_mark_family_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_framed_local_hom_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Read the same marked symbol in an actual calibration and in a local standardization.
The scalar relating the readings is a local coordinate choice. -/
structure H1GradedRootPointV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
    (p : (ℂ × ℂ) × ℂ) where
  standard : H1SymbolStdChart O x i U W p
  rootRead : H1SymbolFiber O x i U W p → ℂ
  standardToRoot : ℂ
  standardToRoot_ne : standardToRoot ≠ 0
  reads : ∀ v : H1SymbolSection W,
    rootRead (Quot.mk (H1SymbolFiberRel O x i U W p) v) =
      standardToRoot * opModPrincipal 0 (standard.iso v.val) p.1 p.2

/-- The point of the actual punctured cone written in the module chart. -/
def h1RootOpMarkV1 (I : F1ConeCoverIdx) (z : F1QuadricPt) : (ℂ × ℂ) × ℂ :=
  let p := h1FrameConePointV1 I z
  ((p.1 0, p.1 1), p.2)

/-- Relative angular Jacobian in the target chart. The passive-base factor is supplied
separately by the canonical-line comparison already retained by the object. -/
def h1RootRelJacV1 (σ τ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  let D := fderiv ℂ (p1p1Coord σ τ) q
  (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2

/-- Projective calibration of one object near its distinguished sky. The overlap formula
uses the actual descent action, including the cone local system in the direction j to i.
Restrictions read the same fibre class. No linear presentation is fixed for comparisons. -/
structure H1GradedRootCalibrationV1 {ι : Type} (O : IndependentOperatorTuple ι) where
  base : Set MPt
  base_open : IsOpen base
  base_zero : (0 : MPt) ∈ base
  chart : ∀ x ∈ base, ∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
    (p : (ℂ × ℂ) × ℂ), OpModDomLiftsInto O x i U W → p ∈ W →
      H1GradedRootPointV1 O x i U W p
  squareCoord : MPt → ι → (ℂ × ℂ) → ℂ
  squareCoord_local : ∀ x ∈ base, ∀ i, ∀ p ∈ O.modDom x i,
    squareCoord x i p.1 ≠ 0 ∧ AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => squareCoord y.1 i y.2) (x, p.1)
  square : ∀ x ∈ base, ∀ i j (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x i j →
    O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 q * squareCoord x i q =
      h1RootRelJacV1 (O.modPatch i) (O.modPatch j) q *
        squareCoord x j (p1p1Coord (O.modPatch i) (O.modPatch j) q)
  restrict_read :
    ∀ x (hx : x ∈ base) i U V W Z p
      (hU : OpModDomLiftsInto O x i U W) (hV : OpModDomLiftsInto O x i V Z)
      (hp : p ∈ W) (hp' : p ∈ Z), V ⊆ U → Z ⊆ W →
      ∀ (v : H1SymbolSection W) (w : H1SymbolSection Z), opModEqOn Z v.val w.val →
        (chart x hx i U W p hU hp).rootRead (Quot.mk _ v) =
          (chart x hx i V Z p hV hp').rootRead (Quot.mk _ w)
  overlap_read :
    ∀ x (hx : x ∈ base) (i j : ι) (I J : F1ConeCoverIdx) (z : F1QuadricPt)
      U_i U_j W_i W_j,
      I.1 = O.modPatch i → J.1 = O.modPatch j →
      z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J →
      OpModOvPair O x i j W_j W_i →
      ∀ (h_i : OpModDomLiftsInto O x i U_i W_i) (h_j : OpModDomLiftsInto O x j U_j W_j)
        (hp_i : h1RootOpMarkV1 I z ∈ W_i) (hp_j : h1RootOpMarkV1 J z ∈ W_j)
        (v : H1SymbolSection W_j) (hv : opModIsAnalytic 0 W_i (O.tauMod x i j v.val)),
        (chart x hx i U_i W_i _ h_i hp_i).rootRead (Quot.mk _ ⟨O.tauMod x i j v.val, hv⟩) =
          (O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (h1RootOpMarkV1 I z).1 *
            O.coneLocSys x I J z) *
          (chart x hx j U_j W_j _ h_j hp_j).rootRead (Quot.mk _ v)

/-- A retained actual cone mark and its nonzero vector, read in the same local symbol
calibration. The flat trivialization transports the retained mark to the V2 reference.
The section representing the mark is data of this object. -/
structure H1GradedRootMarkedPointV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (K : H1GradedRootCalibrationV1 O) (x : MPt) where
  base_mem : x ∈ K.base
  i : ι
  I : F1ConeCoverIdx
  z : F1QuadricPt
  index_chart : I.1 = O.modPatch i
  in_slit : z ∈ f1SkyConeSlitDom I
  U : Set F1PhasePt
  W : Set ((ℂ × ℂ) × ℂ)
  lift : OpModDomLiftsInto O x i U W
  mark_mem : h1RootOpMarkV1 I z ∈ W
  flat : F1ConeCoverIdx → F1QuadricPt → ℂ
  flat_iso : f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem flat
  localVector : ℂ
  localVector_ne : localVector ≠ 0
  reference : localVector * flat ((false, false), false) f1CalibratedConePt =
    O.coneFrame x * flat I z
  rootValue_ne : O.skyFrame x i (h1RootOpMarkV1 I z).1 ≠ 0
  representative : H1SymbolSection W
  marked_read :
    (K.chart x base_mem i U W _ lift mark_mem).rootRead (Quot.mk _ representative) =
      O.skyFrame x i (h1RootOpMarkV1 I z).1 * localVector

/-- A versioned admission with its projective calibration and actual frame. -/
structure H1GradedRootObjectV1 {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι) where
  old : IsIndependentOperatorObjectV2 Lam O
  calibration : H1GradedRootCalibrationV1 O
  marked : ∀ x ∈ calibration.base, H1GradedRootMarkedPointV1 O calibration x

/-- A common physical and standard-model parent over one open parameter chart.
Both the scalar coordinates and the actual marked representative in the standard
model are holomorphic on that parent. -/
structure H1GradedRootFamilyParentV1 {k : ℕ} {ι : Type}
    (Ω : Set (GenerationParam k × ℂ))
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) where
  parameters : Set (GenerationParam k × ℂ)
  parameters_open : IsOpen parameters
  parameters_subset : parameters ⊆ Ω
  i : ι
  coneIndex : F1ConeCoverIdx
  physical : Set MPt
  physical_open : IsOpen physical
  physical_zero : (0 : MPt) ∈ physical
  domain : Set (MPt × ((ℂ × ℂ) × ℂ))
  domain_open : IsOpen domain
  domain_nonempty : domain.Nonempty
  in_physical : ∀ y ∈ domain, y.1 ∈ physical
  actual : ∀ s ∈ parameters, ∀ y ∈ domain, y.2 ∈ (O s.1 s.2).modDom y.1 i
  standardWindow : Set H3ModQ
  standardWindow_open : IsOpen standardWindow
  standardWindow_nonempty : standardWindow.Nonempty
  skyFrame_an : AnalyticOnNhd ℂ
    (fun p : (GenerationParam k × ℂ) × (MPt × ((ℂ × ℂ) × ℂ)) =>
      (O p.1.1 p.1.2).skyFrame p.2.1 i p.2.2.1) (parameters ×ˢ domain)
  squareCoord : (GenerationParam k × ℂ) × (MPt × ((ℂ × ℂ) × ℂ)) → ℂ
  squareCoord_an : AnalyticOnNhd ℂ squareCoord (parameters ×ˢ domain)
  markPoint : (GenerationParam k × ℂ) × MPt → F1QuadricPt
  markVector : (GenerationParam k × ℂ) × MPt → ℂ
  markRead : (GenerationParam k × ℂ) × MPt → ℂ
  markUnit : (GenerationParam k × ℂ) × MPt → ℂ
  markModel : (GenerationParam k × ℂ) × MPt → G1ModForm
  markPoint_an : AnalyticOnNhd ℂ markPoint (parameters ×ˢ physical)
  markVector_an : AnalyticOnNhd ℂ markVector (parameters ×ˢ physical)
  markRead_an : AnalyticOnNhd ℂ markRead (parameters ×ˢ physical)
  markUnit_an : AnalyticOnNhd ℂ markUnit (parameters ×ˢ physical)
  markModel_an : ∀ r : ℕ,
    AnalyticOnNhd ℂ (fun z : ((GenerationParam k × ℂ) × MPt) × G1ModPt =>
      markModel z.1 r z.2.1 z.2.2) ((parameters ×ˢ physical) ×ˢ g1ConeDom standardWindow)

/-- A retained family may use several parameter charts. Its finite cover keeps every
required passive input and the whole closed amplitude disk. Each member retains a
common parent for its actual marked representatives. -/
structure H1GradedRootFamilyV1 {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) where
  old : IsOpBoundedFamilyV3 a Tin D O
  retained_radius_lower : 1 ≤ R
  retained_radius_upper : R < Tin
  active : Set (GenerationParam k × ℂ)
  active_open : IsOpen active
  active_subset : active ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin
  retains : a.retained ×ˢ Metric.closedBall (0 : ℂ) R ⊆ active
  Parent : Type
  finiteParent : Finite Parent
  parent : Parent → H1GradedRootFamilyParentV1 active O
  covers : ∀ s ∈ active, ∃ P : Parent, s ∈ (parent P).parameters
  calibration : ∀ s ∈ active, H1GradedRootCalibrationV1 (O s.1 s.2)
  in_physical : ∀ (P : Parent) s (hs : s ∈ (parent P).parameters),
    (parent P).physical ⊆ (calibration s ((parent P).parameters_subset hs)).base
  marked : ∀ (P : Parent) s (hs : s ∈ (parent P).parameters), ∀ x ∈ (parent P).physical,
    H1GradedRootMarkedPointV1 (O s.1 s.2) (calibration s ((parent P).parameters_subset hs)) x
  parents_square : ∀ (P : Parent) s (hs : s ∈ (parent P).parameters), ∀ y ∈ (parent P).domain,
    (parent P).squareCoord (s, y) =
      (calibration s ((parent P).parameters_subset hs)).squareCoord y.1 (parent P).i y.2.1
  mark_coordinates : ∀ (P : Parent) s (hs : s ∈ (parent P).parameters), ∀ x (hx : x ∈ (parent P).physical),
    let C := parent P
    let K := calibration s (C.parameters_subset hs)
    let M := marked P s hs x hx
    let p := h1RootOpMarkV1 M.I M.z
    let B := K.chart x M.base_mem M.i M.U M.W p M.lift M.mark_mem
    C.i = M.i ∧ C.coneIndex = M.I ∧ (x, p) ∈ C.domain ∧
    (![p.1.1, p.1.2] : H3ModQ) ∈ C.standardWindow ∧
    C.standardWindow ⊆ B.standard.V ∧
    C.markPoint (s, x) = M.z ∧ C.markVector (s, x) = M.localVector ∧
    C.markRead (s, x) = (O s.1 s.2).skyFrame x M.i p.1 * M.localVector ∧
    C.markUnit (s, x) = B.standardToRoot ∧
    g1ModEqOn (g1ConeDom C.standardWindow) (C.markModel (s, x))
      (opModToH3Form 0 (B.standard.iso M.representative.val))
  mark_margins : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    ∀ (P : Parent), ∀ s ∈ (a.retained ×ˢ Metric.closedBall (0 : ℂ) R) ∩ (parent P).parameters,
      lo ≤ ‖(parent P).markVector (s, 0)‖ ∧ ‖(parent P).markVector (s, 0)‖ ≤ hi ∧
      lo ≤ ‖(parent P).markRead (s, 0)‖ ∧ ‖(parent P).markRead (s, 0)‖ ≤ hi ∧
      lo ≤ ‖(parent P).markUnit (s, 0)‖ ∧ ‖(parent P).markUnit (s, 0)‖ ≤ hi
  overlap_mark : ∀ (P Q : Parent) s (hp : s ∈ (parent P).parameters)
    (hq : s ∈ (parent Q).parameters) x
    (hxp : x ∈ (parent P).physical) (hxq : x ∈ (parent Q).physical),
    let O' := O s.1 s.2
    let L := marked P s hp x hxp
    let R := marked Q s hq x hxq
    let p := h1RootOpMarkV1 L.I L.z
    let sky := O'.Q x (O'.modPatch L.i).1 (O'.modPatch L.i).2 p.1
    L.z = R.z ∧ p ∈ opModDomOv O' x L.i R.i ∧
    L.localVector = O'.coneLocSys x L.I R.I L.z * R.localVector ∧
    O'.cY L.i R.i (atlasCoord O'.phiY sky L.i) * (parent P).markRead (s, x) =
      (O'.rootTrans L.i R.i x (O'.modPatch L.i).1 (O'.modPatch L.i).2 p.1 *
        O'.coneLocSys x L.I R.I L.z) * (parent Q).markRead (s, x)
  root_overlap_an : ∀ (P Q : Parent) (W : Set (MPt × ((ℂ × ℂ) × ℂ))), IsOpen W →
    (∀ s ∈ (parent P).parameters ∩ (parent Q).parameters, ∀ y ∈ W,
      y.2 ∈ opModDomOv (O s.1 s.2) y.1 (parent P).i (parent Q).i) →
    let ΩW := ((parent P).parameters ∩ (parent Q).parameters) ×ˢ W
    let i := (parent P).i
    let j := (parent Q).i
    AnalyticOnNhd ℂ (fun z : (GenerationParam k × ℂ) × (MPt × ((ℂ × ℂ) × ℂ)) =>
      (O z.1.1 z.1.2).rootTrans i j z.2.1
        ((O z.1.1 z.1.2).modPatch i).1 ((O z.1.1 z.1.2).modPatch i).2 z.2.2.1) ΩW ∧
    AnalyticOnNhd ℂ (fun z : (GenerationParam k × ℂ) × (MPt × ((ℂ × ℂ) × ℂ)) =>
      (O z.1.1 z.1.2).rootSquareId i j z.2.1
        ((O z.1.1 z.1.2).modPatch i).1 ((O z.1.1 z.1.2).modPatch i).2 z.2.2.1) ΩW
  base_factor_an : ∀ (P Q : Parent), AnalyticOnNhd ℂ
    (fun z : (GenerationParam k × ℂ) × MPt => (O z.1.1 z.1.2).baseCanonFactor (parent P).i (parent Q).i z.2)
    (((parent P).parameters ∩ (parent Q).parameters) ×ˢ ((parent P).physical ∩ (parent Q).physical))
  cone_transition_an : ∀ (P : Parent) I J z, z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J →
    AnalyticOnNhd ℂ
      (fun y : (GenerationParam k × ℂ) × MPt => (O y.1.1 y.1.2).coneLocSys y.2 I J z)
      ((parent P).parameters ×ˢ (parent P).physical)

end ProjectiveTwistorEinsteinGerms.Cards

end
