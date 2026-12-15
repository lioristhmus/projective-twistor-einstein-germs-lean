module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- At each finite degree, the two actual marked normal coordinate germs
agree if their raw and normal metric jets agree and have the flat residue.
Both pullback laws and marking conditions are those of the selected lifts. -/
def T_9_7_adjacent_normal_coordinate_jets_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (C' : GenerationStage (N + 1))
    (D D' : GenerationDomains) (R R' : SourceStageReadout)
    (L L' : FiniteSourceMetricLift) (A A' : FinitePhysicalRayFlow) (r : ℝ),
    let U := ball (0 : MPt) r
    let V := ball (0 : ℂ) r ×ˢ U
    let χ := fun w : ℂ × MPt => L.toNormal w.1 w.2
    let χ' := fun w : ℂ × MPt => L'.toNormal w.1 w.2
    0 < r → r ≤ D.pointRadius → r ≤ D'.pointRadius →
    IsFinitePhysicalRayTransport P Λ C D L A R →
    IsFinitePhysicalRayTransport P Λ C' D' L' A' R' →
    AnalyticOnNhd ℂ χ V → AnalyticOnNhd ℂ χ' V →
    (∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => L.metric w.1 w.2 a b) V ∧
      AnalyticOnNhd ℂ (fun w : ℂ × MPt => L'.metric w.1 w.2 a b) V) →
    (∀ x ∈ U, L.rawMetric 0 x = FixedTangent.metric ∧ L'.rawMetric 0 x = FixedTangent.metric ∧
      L.metric 0 x = FixedTangent.metric ∧ L'.metric 0 x = FixedTangent.metric) →
    (∀ x ∈ U, ∀ a b : Index,
      jetTrunc N (fun ε => L.rawMetric ε x a b) = jetTrunc N (fun ε => L'.rawMetric ε x a b) ∧
      jetTrunc N (fun ε => L.metric ε x a b) = jetTrunc N (fun ε => L'.metric ε x a b)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ x ∈ ball (0 : MPt) ρ,
      χ (0,x) = x ∧ χ' (0,x) = x ∧
      jetTruncVec N (fun ε => χ (ε,x)) = jetTruncVec N (fun ε => χ' (ε,x))

end ProjectiveTwistorEinsteinGerms.Cards

end
