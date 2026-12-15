module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

def T_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1 : Prop :=
  ∀ {k : ℕ} {Z : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : (Fin 4 × Bool) → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : (Fin 4 × Bool) → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ u, H4S3OriginalReadOnRelativeOpenV1 G ref (V u) (native u))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (_hΩ : IsOpen Ω) (_hp : p ∈ Ω) (_hG : (p,z₀) ∈ G)
    (_hV : ∀ u, IsOpen (V u))
    (slot : Fin 4 → Fin 4 × Bool),
    Nonempty (∀ i j : Fin 4, i < j → S3R4PickedEdgeWithCenteredCancellationV1 (Q (slot i)) (Q (slot j)) Ω p
      ((Q (slot i)).fromRef p z₀) ((Q (slot j)).fromRef p z₀))

end ProjectiveTwistorEinsteinGerms.Cards
end
