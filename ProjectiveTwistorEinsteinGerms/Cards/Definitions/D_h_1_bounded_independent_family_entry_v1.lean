module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_optical_mark_family_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix Topology

abbrev H1PassiveParameterV1 (k : ℕ) := GenerationParam k × ℂ
abbrev H1PassivePointV1 (k : ℕ) := H1PassiveParameterV1 k × MPt

/-- The legacy single-parent diagram test with an explicit fibre label.
Neither the diagram nor the operator family is changed. -/
def IsOpBoundedDiagramFamilyWithLabelV1 {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) : Prop :=
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  IsConditionedFiniteDiagram a Tin D ∧
  (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
    IsIndependentOperatorObjectV2 (L p eps) (O p eps)) ∧
  (∃ (chartVert : ι → V) (overlapEdge : ι → ι → Option E)
      (multUnit : ι → ι → Option U) (frameUnit : U),
      (∀ i, (D.parent (chartVert i)).Nonempty ∧
        ∃ hdim : D.dim (chartVert i) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (chartVert i)) → ℂ, y ∈ D.parent (chartVert i) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).UY i) ∧
      (∀ i j,
        (∃ p ∈ a.base, ∃ eps ∈ Metric.ball (0 : ℂ) Tin, ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) i ∧
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) j) →
        (overlapEdge i j).isSome ∧ (multUnit i j).isSome) ∧
      (∀ i j e, overlapEdge i j = some e →
        (D.parent (D.src e)).Nonempty ∧ (D.parent (D.tgt e)).Nonempty ∧
        ∃ hsrc : D.dim (D.src e) = 5, ∃ htgt : D.dim (D.tgt e) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            (∀ y : Fin (D.dim (D.src e)) → ℂ, y ∈ D.parent (D.src e) →
              (fun r : Fin 5 => y (r.cast hsrc.symm)) ∈ (O p eps).OY i j ∧
              (fun r : Fin 5 => D.edgeMap e p eps y (r.cast htgt.symm)) =
                (O p eps).phiY i j (fun r : Fin 5 => y (r.cast hsrc.symm))) ∧
            (∀ w : Fin (D.dim (D.tgt e)) → ℂ, w ∈ D.parent (D.tgt e) →
              (fun r : Fin 5 => w (r.cast htgt.symm)) ∈ (O p eps).OY j i)) ∧
      (∀ i j u, multUnit i j = some u →
        D.unitKind u = .contactMultiplier ∧ (D.parent (D.unitVertex u)).Nonempty ∧
        ∃ hdim : D.dim (D.unitVertex u) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (D.unitVertex u)) → ℂ, y ∈ D.parent (D.unitVertex u) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).OY i j ∧
              D.unitVal u p eps y = (O p eps).cY i j (fun r : Fin 5 => y (r.cast hdim.symm))) ∧
      D.unitKind frameUnit = .frameCoefficient ∧
      (D.parent (D.unitVertex frameUnit)).Nonempty ∧
      (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
        ∀ z ∈ D.parent (D.unitVertex frameUnit), D.unitVal frameUnit p eps z = (O p eps).coneFrame 0)) ∧
  (∀ i j (U_com : Set F1PhasePt), IsOpen U_com → f1IsConic U_com →
    (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin, U_com ⊆ (O p eps).OOp i j) →
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 0 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordY c))) ∧
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 1 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordP c)))) ∧
  (∀ i j, ∀ K : Set F1PhasePt, IsCompact K →
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1, K ⊆ (O p eps).OOp i j) →
    ∃ M A : ℝ,
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 0 ((O z.1 z.2).phiOp i j (f1ZCoordY c))) M A) ∧
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 1 ((O z.1 z.2).phiOp i j (f1ZCoordP c))) M A)) ∧
  ∃ W ∈ 𝓝 (0 : MPt), ∃ rLo rHi fLo fHi mInc : ℝ,
    0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧ 0 < mInc ∧
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1,
      (∀ x ∈ W, fLo ≤ ‖(O p eps).coneFrame x‖ ∧ ‖(O p eps).coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) j →
        rLo ≤ ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ∧
        ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ≤ rHi) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        ∀ (v : MPt) (dw : ℂ × ℂ), ‖(v, dw)‖ = 1 →
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            atlasCoord (O p eps).phiY ((O p eps).Q y.1 ab1 ab2 y.2) i) (x, w) (v, dw) = 0 →
          mInc ≤ ‖fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            (O p eps).tau y.1 ab1 ab2 y.2 i) (x, w) (v, dw)‖))

/-- Coordinate-symbol families of the particular supplied map on its
actual operator parent. This includes the compact uniform estimates. -/
def h1CoordinateSymbolFamilyV1 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (X : Set B) (U : Set F1PhasePt) (φ : B → F1ZSym → F1ZSym) : Prop :=
  (∀ l : Fin 3, h2FamilyIsAnalytic 0 X U (fun s => φ s (f1ZCoordY l))) ∧
  (∀ l : Fin 3, h2FamilyIsAnalytic 1 X U (fun s => φ s (f1ZCoordP l)))

/-- Read the corrected opposite edge using both original mixed and
diagonal associators. Its use as an inverse requires the actual diagonal
identity up to inner conjugation on the corresponding triple parent. -/
def h1CorrectedOppositeSymbolV1 {ι : Type}
    (O : IndependentOperatorTuple ι) (i j : ι) (m : ℤ) (P : F1ZSym) : F1ZSym :=
  let C := f1ZProd 0 0 (O.COp j i j) (O.COp j j j)
  f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 C) (O.phiOp j i P)) C

/-- Buffered parents of the *original* two directed overlap maps.
The diagram is in contact coordinates. On symbols, the old opposite
arrow and its associator-corrected read have separate family estimates. -/
structure H1BufferedOriginalOverlapV1 {k : ℕ} {ι V E U C : Type}
    (Ω : Set (H1PassiveParameterV1 k)) (D : ConditionedDiagramData k V E U C)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) where
  i : ι
  j : ι
  diagramEdge : Option E
  param : Set (H1PassiveParameterV1 k)
  param_open : IsOpen param
  param_subset : param ⊆ Ω
  U_i : Set F1PhasePt
  U_j : Set F1PhasePt
  U_i_open : IsOpen U_i
  U_j_open : IsOpen U_j
  U_i_conic : f1IsConic U_i
  U_j_conic : f1IsConic U_j
  core_i : Set F1PhasePt
  core_j : Set F1PhasePt
  core_i_compact : IsCompact core_i
  core_j_compact : IsCompact core_j
  buffers : ∃ r : ℝ, 0 < r ∧
    (∀ z ∈ core_i, Metric.ball z r ⊆ U_i) ∧
    ∀ z ∈ core_j, Metric.ball z r ⊆ U_j
  actual : ∀ s ∈ param,
    let R := O s.1 s.2
    U_i ⊆ R.OOp i j ∧ U_i ⊆ R.O3Op i j i ∧ U_i ⊆ R.O3Op i i i ∧
    U_j ⊆ R.OOp j i ∧ U_j ⊆ R.O3Op j i j ∧ U_j ⊆ R.O3Op j j j
  forward_phase_an : AnalyticOnNhd ℂ
    (fun z : H1PassiveParameterV1 k × F1PhasePt =>
      let Q := O z.1.1 z.1.2
      f1ContactSymplect (Q.phiY i j) (Q.cY i j) z.2) (param ×ˢ U_i)
  opposite_phase_an : AnalyticOnNhd ℂ
    (fun z : H1PassiveParameterV1 k × F1PhasePt =>
      let Q := O z.1.1 z.1.2
      f1ContactSymplect (Q.phiY j i) (Q.cY j i) z.2) (param ×ˢ U_j)
  diagram_edge_coordinates : ∀ e, diagramEdge = some e →
    ∃ (dim_i : D.dim (D.src e) = 5) (dim_j : D.dim (D.tgt e) = 5),
      (∀ s ∈ param, ∀ p ∈ U_i,
        let z := f1PhaseToContact p
        let y := fun u : Fin (D.dim (D.src e)) => z (u.cast dim_i)
        y ∈ D.parent (D.src e) ∧
        (fun r : Fin 5 => D.edgeMap e s.1 s.2 y (r.cast dim_j.symm)) =
          (O s.1 s.2).phiY i j z) ∧
      (∀ s ∈ param, ∀ p ∈ U_j,
        let z := f1PhaseToContact p
        let y := fun u : Fin (D.dim (D.tgt e)) => z (u.cast dim_j)
        y ∈ D.parent (D.tgt e) ∧
        (fun r : Fin 5 => D.edgeInv e s.1 s.2 y (r.cast dim_i.symm)) =
          (O s.1 s.2).phiY j i z)
  forward_coordinates : h1CoordinateSymbolFamilyV1 param U_i (fun s => (O s.1 s.2).phiOp i j)
  opposite_coordinates : h1CoordinateSymbolFamilyV1 param U_j (fun s => (O s.1 s.2).phiOp j i)
  corrected_Y : ∀ l : Fin 3, h2FamilyIsAnalytic 0 param U_j
    (fun s => h1CorrectedOppositeSymbolV1 (O s.1 s.2) i j 0 (f1ZCoordY l))
  corrected_P : ∀ l : Fin 3, h2FamilyIsAnalytic 1 param U_j
    (fun s => h1CorrectedOppositeSymbolV1 (O s.1 s.2) i j 1 (f1ZCoordP l))

/-- The independent family data on one parameter chart with a fixed finite
diagram. The parameter-amplitude label is independent of the representative
input label. Each module/root chart belongs to the same original fibres. -/
structure H1BoundedIndependentFamilyV1 {k : ℕ} {ι V E U C α β : Type}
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
    ∃ b : β, (opParent b).i = i ∧ (opParent b).j = j ∧ s.1 ∈ (opParent b).param ∧
      h1SymbolSkyLift O' s.2 i ((q 0,q 1),(1 : ℂ)) ∈ (opParent b).core_i ∧
      h1SymbolSkyLift O' s.2 j (q',(1 : ℂ)) ∈ (opParent b).core_j

end ProjectiveTwistorEinsteinGerms.Cards

end
