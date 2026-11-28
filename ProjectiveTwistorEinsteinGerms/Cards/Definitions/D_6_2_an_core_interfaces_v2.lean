module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_conjugate_graph_clause_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1

/-!
# Core Moser-field and graph-preimage interface definitions (Section 6.2, version 2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240–1264.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- AN-2 output used by AN-1: for every retained point and angle, the two Moser preimages
read by the graph clause (of the physical representative and of its chart-`i` coordinates)
lie in the chart sources `V`. -/
def AN2GraphPreimagesInCharts (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) : Prop :=
  ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
    storedMoser Y (launchOldPoint P Y Q₀ i x q).1 true (launchOldPoint P Y Q₀ i x q).2 ∈
      V (launchOldPoint P Y Q₀ i x q).1 ∧
    storedMoser Y i true (atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i) ∈ V i

/-- The Moser, multiplier and normalized-transition fields of the stored tuple at the
parameter `p`; all other components from `rest`. -/
def launchMoserFields {E : Type} (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E) :
    StoredRayTuple ℂ
  | .moser i false q => fun z => M i (p, z) q
  | .moser i true q => fun z => J i (p, z) q
  | .moserMultiplier i false => fun z => μ i (p, z)
  | .moserMultiplier i true => fun z => (μ i (p, z))⁻¹
  | .contact i j q => fun z => J j (p, φ₀ p i j (M i (p, z))) q
  | s => rest s

end ProjectiveTwistorEinsteinGerms.Cards
