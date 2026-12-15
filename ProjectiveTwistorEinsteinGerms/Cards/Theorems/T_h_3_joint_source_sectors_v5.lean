module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Metric
open scoped Topology

/-- Common source windows for the original operators. The parameter
domain of the sector is obtained from the old contact overlaps and the
one-sky sector conditions, without assuming moving module maps or
openness of a second independently prescribed family of phase domains. -/
def T_h_3_joint_source_sectors_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D)
    (S : D → RawCentralContactSeed ι) (A : ∀ b, H3InitialSimpleV4 (S b)),
    IsOpen Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).O = s.O b ∧ (S b).phi = s.phi b ∧ (A b).Valid) →
    ∀ b ∈ Ω, ∀ (p : ι × P9Pt) (i j k l : ι),
      AtlasInChart (s.O b) p i → AtlasInChart (s.O b) p j →
      AtlasInChart (s.O b) p k → AtlasInChart (s.O b) p l →
      ∃ (Δ : Set D) (X : Set F1PhasePt),
        IsOpen Δ ∧ b ∈ Δ ∧ Δ ⊆ Ω ∧ IsOpen X ∧ f1IsConic X ∧ X ⊆ f1ConicSector ∧
        (∀ t : ℂ, t ≠ 0 → f1ContactToPhase (atlasCoord (s.phi b) p i) t ∈ X) ∧
        ∀ u ∈ Δ, X ⊆ (A u).UOp i ∧ X ⊆ (A u).OOp i j ∧
          X ⊆ (A u).O3Op i j k ∧ X ⊆ (A u).O4Op i j k l

end ProjectiveTwistorEinsteinGerms.Cards
end
