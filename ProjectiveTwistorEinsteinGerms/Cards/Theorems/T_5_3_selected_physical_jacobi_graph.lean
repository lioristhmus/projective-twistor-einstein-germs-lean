module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The marked cut of an actual short metric null ray has a parallel
screen and a normalized Jacobi pair in primitive affine time. On a
positive subdisc, the graph of the pair's vanishing screen position
is regular and its potential is half the same metric's null Ricci
contraction. -/
def T_5_3_selected_physical_jacobi_graph : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    IsHitFlowData g F γ ρ R K T →
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
    let η := γ (hitBase c w) (canonDir F c w)
    ∃ (H : ℂ → Matrix Index Index ℂ)
      (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ),
      let Rκ := fun t => opticalScreenCurvature g (η t) (deriv η t) (fun j => (H t).col (1,j))
      let M := fun t => (Y t)⁻¹ * Z t
      (∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = deriv η t ∧ (H t).det ≠ 0 ∧
        (H t).transpose * g (η t) * H t =
          Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) ∧
        ∀ i : Index, HasDerivAt (fun s => (H s).col i)
          (-christoffelAction g (η t) (deriv η t) ((H t).col i)) t) ∧
      IsNormalizedScreenJacobiPair T Rκ Y V Z W ∧
      (∀ i j, DifferentiableOn ℂ (fun t => Rκ t i j) (Metric.ball (0 : ℂ) T)) ∧
      0 < δ ∧ δ ≤ T ∧ ∀ t : ℂ, ‖t‖ < δ →
        AnalyticAt ℂ (fun s i j => M s i j) t ∧ (matDeriv 1 M t).det ≠ 0 ∧
        (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((M t).mulVec b)) ∧
        opticalPotential M t = (1/2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (η t))) (deriv η t) (deriv η t)

#print axioms T_5_3_selected_physical_jacobi_graph

end ProjectiveTwistorEinsteinGerms.Cards
