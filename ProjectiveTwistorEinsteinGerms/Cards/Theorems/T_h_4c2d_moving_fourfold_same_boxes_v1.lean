module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter
open scoped Topology BigOperators Matrix

/-- The six centred boxes exist for the prescribed slots, repetitions allowed.
For every such choice, one open neighbourhood in the reference chart works for
all heights. At each parameter its four simultaneous conic windows contain all
the moving marks. The fixed translations and the same box operators give the
four Euler implementers and their product equation on these windows. -/
def T_h_4c2d_moving_fourfold_same_boxes_v1 : Prop :=
  ∀ {k : ℕ} {Z : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : (Fin 4 × Bool) → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : (Fin 4 × Bool) → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ u, H4S3OriginalReadOnRelativeOpenV1 G ref (V u) (native u))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (_hΩ : IsOpen Ω) (_hp : p ∈ Ω) (_hG : (p,z₀) ∈ G) (_hGo : IsOpen G)
    (_hV : ∀ u, IsOpen (V u)) (slot : Fin 4 → Fin 4 × Bool),
    let x := fun i => (Q (slot i)).fromRef p z₀
    let Boxes := ∀ i j : Fin 4, i < j → S3R4PickedEdgeWithCenteredCancellationV1
      (Q (slot i)) (Q (slot j)) Ω p (x i) (x j)
    Nonempty Boxes ∧ ∀ box : Boxes,
    ∃ U : Set (H1PassiveParameterV1 k × P9Pt), IsOpen U ∧ (p,z₀) ∈ U ∧ U ⊆ G ∧
    ∀ μ ∈ Prod.fst '' U, μ ∈ Ω ∧ (∀ i j hij, μ ∈ (box i j hij).par) ∧
    let H := fun (i j : Fin 4) (X : F1ZSym) =>
      if h : i < j then h2ContactTransOpLift (s3R4PickedCenterInverseV1 (x i)) ((box i j h).kF μ X)
      else if h' : j < i then (box j i h').kI μ (h2ContactTransOpLift (p9ToH2Pt (x j)) X)
      else X
    let F := fun (i j : Fin 4) (q : F1PhasePt) =>
      if i < j then s3R4PickedForwardPhaseV1 (Q (slot i)) (Q (slot j)) (x i) μ q
      else if j < i then s3R4PickedInversePhaseV1 (Q (slot j)) (Q (slot i)) (x j) μ q
      else q
    let P := s3LiteralQuadEulerAtFibre H
    ∃ N : Fin 4 → Set F1PhasePt,
      (∀ i, IsOpen (N i) ∧ f1IsConic (N i) ∧ N i ⊆ f1ConicSector ∧
        ∀ v ∈ N i, (μ,f1PhaseToContact v) ∈ V (slot i)) ∧
      (∀ z, (μ,z) ∈ U → ∀ t : ℂ, t ≠ 0 → ∀ i,
        let y := (Q (slot i)).fromRef μ z
        f1ContactToPhase y ((Q (slot i)).toFactor μ y * t) ∈ N i) ∧
      (∀ i j hij,
        N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).rt ∧
        N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).ri ∧
        N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rs ∧
        N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rr) ∧
      (∀ i j, MapsTo (F i j) (N i) (N j)) ∧
      (∀ i j, i ≠ j → f1IsSheafLocalOpMap (N j) (N i) (H i j) (F i j)) ∧
      (∀ i j, i < j →
        (∀ m X, f1ZIsAnalytic m (N j) X → f1ZEqOn (N j) (H j i (H i j X)) X) ∧
        (∀ m X, f1ZIsAnalytic m (N i) X → f1ZEqOn (N i) (H i j (H j i X)) X)) ∧
      S3FibreQuadOnLiteralWindows (N 0) (N 1) (N 2) (N 3) H F ∧
      f1ZEqOn (N 0) (f1ZProd 0 0 (P 0 1 2) (P 0 2 3))
        (f1ZProd 0 0 (H 0 1 (P 1 2 3)) (P 0 1 3))

end ProjectiveTwistorEinsteinGerms.Cards
end
