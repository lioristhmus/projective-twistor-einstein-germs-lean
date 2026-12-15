module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix Topology

/-- Original labelled cores and buffered parents for an independent bounded
family on one parameter chart. Coverage of two labels applies to a common
projective sky point. In each ruling, a change of affine chart requires a
nonzero source coordinate. The original labels, phases, fibre, compact
parameter set and assigned frame are retained. -/
structure H1BoundedIndependentFamilyV2 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (sites : Set (H1PassivePointV1 k)) where
  parameter_open : IsOpen a.base
  parameter_compact : IsCompact a.retained
  parameter_nonempty : a.retained.Nonempty
  parameter_retained : a.retained ⊆ a.base
  amplitude_lower : 1 ≤ R
  amplitude_upper : R < Tin
  diagram : IsConditionedFiniteDiagram a Tin D
  label_an : AnalyticOnNhd ℂ (fun s : H1PassiveParameterV1 k => L s.1 s.2)
    (a.base ×ˢ Metric.ball (0 : ℂ) Tin)
  fibre : ∀ s : H1PassiveParameterV1 k, s ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin →
    IsIndependentOperatorObjectV2 (L s.1 s.2) (O s.1 s.2)
  optical_mark_an : AnalyticOnNhd ℂ (fun s : H1PassiveParameterV1 k => (O s.1 s.2).e0)
    (a.base ×ˢ Metric.ball (0 : ℂ) Tin)
  pointParent : Set (H1PassivePointV1 k)
  pointParent_open : IsOpen pointParent
  pointParent_subset : pointParent ⊆
    (a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ (univ : Set MPt)
  pointCore : Set (H1PassivePointV1 k)
  pointCore_compact : IsCompact pointCore
  pointCore_subset : pointCore ⊆ pointParent
  pointCore_sites : sites ⊆ pointCore
  pointCore_center : ∀ s ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R, (s,0) ∈ pointCore
  pointCore_params : Prod.fst '' pointCore = a.retained ×ˢ Metric.closedBall (0 : ℂ) R
  labelledCore : ι → Set (H1PassivePointV1 k × H3ModQ)
  labelledCore_compact : ∀ i, IsCompact (labelledCore i)
  labelledCore_actual : ∀ i, ∀ p ∈ labelledCore i,
    p.1 ∈ pointCore ∧ ((p.2 0,p.2 1),(1 : ℂ)) ∈ (O p.1.1.1 p.1.1.2).modDom p.1.2 i
  incidence_margin : ∃ m : ℝ, 0 < m ∧
    ∀ i p, p ∈ labelledCore i →
      let Q := O p.1.1.1 p.1.1.2
      let x := p.1.2
      let q := (p.2 0,p.2 1)
      let σ := Q.modPatch i
      ∀ v : MPt × (ℂ × ℂ), ‖v‖ = 1 →
        fderiv ℂ (fun z : MPt × (ℂ × ℂ) => atlasCoord Q.phiY (Q.Q z.1 σ.1 σ.2 z.2) i) (x,q) v = 0 →
        m ≤ ‖fderiv ℂ (fun z : MPt × (ℂ × ℂ) => Q.tau z.1 σ.1 σ.2 z.2 i) (x,q) v‖
  whole_sky : ∀ s ∈ pointCore, ∀ l m (q : ℂ × ℂ), ∃ (i : ι) (v : H3ModQ),
    P1P1Same l m q ((O s.1.1 s.1.2).modPatch i).1 ((O s.1.1 s.1.2).modPatch i).2 (v 0,v 1) ∧
      (s,v) ∈ labelledCore i
  rootAtlas : H1SlitProjectiveCalibrationAtlasV1 (α := α)
    (fun s : H1PassivePointV1 k => O s.1.1 s.1.2) Prod.snd
    (fun s i q => (s,q) ∈ labelledCore i)
  rootParent_inside : ∀ c, rootAtlas.X c ⊆ pointParent
  rootCore : α → Set (H1PassivePointV1 k × H3ModQ)
  rootCore_compact : ∀ c, IsCompact (rootCore c)
  rootCore_actual : ∀ c, rootCore c ⊆
    labelledCore (rootAtlas.index c) ∩ (rootAtlas.X c ×ˢ rootAtlas.V c)
  rootCore_covers : ∀ i p, p ∈ labelledCore i →
    ∃ c, rootAtlas.index c = i ∧ p ∈ rootCore c
  locally_standard : ∀ s ∈ pointParent, OpIsLocallyStandardModuleAtV2 (O s.1.1 s.1.2) s.2
  atlas_standard : ∀ c s, s ∈ rootAtlas.X c →
    ∃ q r z phase st inv, H1ChosenStraighteningV1 (O s.1.1 s.1.2) s.2 (rootAtlas.index c)
      q (rootAtlas.V c) r z phase st (rootAtlas.standard c s) inv
  localGenerator : α → H1PassivePointV1 k → OpModSec
  localGenerator_actual : ∀ c s, s ∈ rootAtlas.X c →
    opModIsAnalytic 0 (h1SymbolCone (rootAtlas.V c)) (localGenerator c s)
  localGenerator_joint : ∀ c,
    h4JointModuleFamilyV1 (rootAtlas.X c) (rootAtlas.V c) 0
      (fun s => rootAtlas.standard c s (localGenerator c s))
  localGenerator_nonzero : ∀ c s, s ∈ rootAtlas.X c → ∀ q ∈ rootAtlas.V c,
    opModPrincipal 0 (rootAtlas.standard c s (localGenerator c s)) (q 0,q 1) 1 ≠ 0
  flat_transition_joint : g4IsRelConeLocalSystem pointParent
    (fun s : H1PassivePointV1 k => (O s.1.1 s.1.2).coneLocSys s.2)
  coneVector_joint : AnalyticOnNhd ℂ
    (fun s : H1PassivePointV1 k => (O s.1.1 s.1.2).coneFrame s.2) pointParent
  coneVector_margins : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    ∀ s ∈ pointCore, lo ≤ ‖(O s.1.1 s.1.2).coneFrame s.2‖ ∧ ‖(O s.1.1 s.1.2).coneFrame s.2‖ ≤ hi
  skyFrame_joint : ∀ c, AnalyticOnNhd ℂ (fun p : H1PassivePointV1 k × H3ModQ =>
    (O p.1.1.1 p.1.1.2).skyFrame p.1.2 (rootAtlas.index c) (p.2 0,p.2 1))
    (rootAtlas.X c ×ˢ rootAtlas.V c)
  root_margins : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    ∀ c p, p ∈ rootCore c →
      let C := (rootAtlas.line c).frame
      lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧
      lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
      lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi
  opParent : β → H1BufferedOriginalOverlapV1 (a.base ×ˢ Metric.ball (0 : ℂ) Tin) D O
  overlap_cover : ∀ i j (s : H1PassivePointV1 k) (q : H3ModQ),
    (s,q) ∈ labelledCore i →
    let O' := O s.1.1 s.1.2
    let q' := p1p1Coord (O'.modPatch i) (O'.modPatch j) (q 0,q 1)
    (s,(![q'.1,q'.2] : H3ModQ)) ∈ labelledCore j →
    ((O'.modPatch i).1 ≠ (O'.modPatch j).1 → q 0 ≠ 0) →
    ((O'.modPatch i).2 ≠ (O'.modPatch j).2 → q 1 ≠ 0) →
    ∃ b : β, (opParent b).i = i ∧ (opParent b).j = j ∧ s.1 ∈ (opParent b).param ∧
      h1SymbolSkyLift O' s.2 i ((q 0,q 1),(1 : ℂ)) ∈ (opParent b).core_i ∧
      h1SymbolSkyLift O' s.2 j (q',(1 : ℂ)) ∈ (opParent b).core_j

/-- Action of the `j`-th pure order-zero contact-coordinate symbol `f1PhaseToContact · j`
on the retained local module generator, read in the selected root-atlas standard frame at
unit momentum scale `t = 1`. -/
def h1CoordSymbolActionReadV2 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (A : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (j : Fin 5) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  opModPrincipal 0
    (A.rootAtlas.standard c p.1
      ((O p.1.1.1 p.1.1.2).modAct p.1.2 (A.rootAtlas.index c)
        (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j))
        (A.localGenerator c p.1)))
    (p.2 0, p.2 1) 1

/-- Relative holomorphic-family extension of `H1BoundedIndependentFamilyV2` over an open
parameter neighborhood `param` of `a.retained ×ˢ Metric.closedBall 0 R`. No metric,
dual-twistor class, contact multiplier holomorphy, affine shift holomorphy, or lifted
sky clock holomorphy is assumed; those are derived from the operator/torsor data. -/
structure H1BoundedIndependentFamilyRelativeV2 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (sites : Set (H1PassivePointV1 k)) where
  base : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites
  param : Set (H1PassiveParameterV1 k)
  param_open : IsOpen param
  param_subset : param ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin
  param_retained : a.retained ×ˢ Metric.closedBall (0 : ℂ) R ⊆ param
  skyParent : Set (H1PassivePointV1 k)
  skyParent_open : IsOpen skyParent
  skyParent_core : base.pointCore ⊆ skyParent
  skyParent_subset : skyParent ⊆ base.pointParent ∩ (param ×ˢ univ)
  sky_at : ∀ p ∈ skyParent,
    IsSkyAt (O p.1.1 p.1.2).OY (O p.1.1 p.1.2).phiY (O p.1.1 p.1.2).alphaY
      (O p.1.1 p.1.2).cY (O p.1.1 p.1.2).Q p.2
  transition_an : ∀ i j,
    AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).phiY i j p.2)
      (h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j)
  torsorParent : ι → ι → Set (H1PassiveParameterV1 k × F1PhasePt)
  torsorParent_open : ∀ i j, IsOpen (torsorParent i j)
  torsorParent_actual : ∀ i j, ∀ u ∈ torsorParent i j,
    u.1 ∈ param ∧ u.2 ∈ (O u.1.1 u.1.2).OOp i j
  torsorParent_conic : ∀ i j s, f1IsConic {q | (s, q) ∈ torsorParent i j}
  torsorParent_covers : ∀ i j,
    ∀ p ∈ h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j,
      ∃ t : ℂ, t ≠ 0 ∧ (p.1, f1ContactToPhase p.2 t) ∈ torsorParent i j
  torsor_neg1_an : ∀ i j,
    AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt =>
      (O u.1.1 u.1.2).u1Torsor i j (-1) u.2.1 u.2.2) (torsorParent i j)
  coord_action_an : ∀ (c : α) (j : Fin 5),
    AnalyticOnNhd ℂ (h1CoordSymbolActionReadV2 base c j) (base.rootAtlas.X c ×ˢ base.rootAtlas.V c)
  modPatch_locally_constant : ∀ c, ∀ s ∈ base.rootAtlas.X c,
    ∀ᶠ s' in 𝓝 s,
      (O s'.1.1 s'.1.2).modPatch (base.rootAtlas.index c) =
        (O s.1.1 s.1.2).modPatch (base.rootAtlas.index c)

end ProjectiveTwistorEinsteinGerms.Cards

end
