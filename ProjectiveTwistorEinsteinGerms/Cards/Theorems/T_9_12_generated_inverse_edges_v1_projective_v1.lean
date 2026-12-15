module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6. The generated operators in the two orientations really
are inverse on smaller mapped cones. Keep both prescribed phase points.
Use the parameter order of the standard tubes, with the amplitude last.
Both full parents retain the actual stored phase, its Liouville identity
and transport of arbitrary analytic symbol families. -/
def T_9_12_generated_inverse_edges_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let M := Ω ×ˢ ball (0 : ℂ) v.Re
    let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart i}
    let f := fun i j (ν : E) => f1ContactSymplect (storedPoint (B.Y ν.1 ν.2) i j)
      (B.Y ν.1 ν.2 (.multiplier i j false))
    let op := fun i j (ν : E) => D.op i j (ν.2,ν.1)
    ∀ i j,
      IsOpen (D.O i j) ∧ f1IsConic (D.O i j) ∧ D.O i j ⊆ D.O_par i j ∧
      D.O_par i j ⊆ U i ∧ h912ForwardEdgeV1 M (U j) (D.O_par i j) (f i j) (op i j) ∧
      AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f i j z.1 z.2) (M ×ˢ D.O_par i j) ∧
      (∀ ν ∈ M, h1ChosenStraighteningLiouvilleV1 (f i j ν) (D.O_par i j) ∧
        ∀ x ∈ D.O_par i j, f j i ν (f i j ν x) = x) ∧
      ∀ μ ∈ M, ∀ x ∈ D.O i j, f i j μ x ∈ D.O j i →
      ∃ (Δ : Set E) (V W : Set F1PhasePt),
        IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ M ∧ V ⊆ D.O j i ∧ W ⊆ D.O i j ∧
        f i j μ x ∈ V ∧ x ∈ W ∧
        h912InverseEdgeV1 Δ (U j) (D.O_par i j) V W (f i j) (f j i) (op i j) (op j i)

end ProjectiveTwistorEinsteinGerms.Cards
end
