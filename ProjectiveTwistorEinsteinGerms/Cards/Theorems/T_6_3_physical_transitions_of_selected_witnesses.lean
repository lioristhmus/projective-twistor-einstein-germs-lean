module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- Physical transitions of the actual finite lift and the original Cartan
ray atlas. At the two compact model points the chart centers are identified
in physical coordinates. The overlaps are open jointly in amplitude and
source position. -/
def T_6_3_physical_transitions_of_selected_witnesses : Prop :=
  ∀ {N : ℕ}, ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ {W : CartanGenerationWitness k}, ∀ (p : GenerationParam k), (p ∈ a.base) → (IsGenerationPresentation P) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → (IsCartanGenerationWitness P a W) → (MaterialPositionComparison N P A W p) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → (let R := generationPhysicalRay P (a.label p) L A
    let S := W.ray p
    let w := generationFlatToPhysical z
    let v := generationFlatToPhysical (k5Transition i j z)
    let φ := fun u : ℂ × P9Pt => (R u.1).2.2.1 i j u.2
    let ψ := fun u : ℂ × P9Pt => (S u.1).2.2.1 i j u.2
    φ (0,w) = v ∧ ψ (0,w) = v ∧ AnalyticAt ℂ φ (0,w) ∧ AnalyticAt ℂ ψ (0,w) ∧
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,w), u.2 ∈ (R u.1).2.1 i j ∧ u.2 ∈ (S u.1).2.1 i j) ∧
    ∀ᶠ x in 𝓝 w, jetTruncVec N (fun e => φ (e,x)) = jetTruncVec N (fun e => ψ (e,x)))

end ProjectiveTwistorEinsteinGerms.Cards
