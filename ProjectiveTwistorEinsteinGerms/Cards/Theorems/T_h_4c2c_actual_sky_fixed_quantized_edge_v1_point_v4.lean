module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- Quantize the two specified central charts on matched open cones. The fixed
operator between them is the conjugate of the original overlap operator. The
reverse overlap operator keeps its original label and action on the opposite cone. -/
def T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ x₀ ∈ W_sky, ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i j : ι)
        (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
        (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j),
        ∃ (U V X Y : Set F1PhasePt)
          (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
          (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y),
          let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
          let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
          let g' := K.JInv ∘ g ∘ G.J
          let gInv' := G.JInv ∘ gInv ∘ K.J
          let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
          let cInv' := fun y => O.cY j i (h2ToP9Pt (K.J y)) * K.d y / G.d (gInv' y)
          let Φ := h4CentralContactLiftV1 g' c'
          let Ψ := h4CentralContactLiftV1 gInv' cInv'
          (∀ D ∈ ({U,V,X,Y} : Set (Set F1PhasePt)), IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector) ∧
          (∀ t : ℂ, t ≠ 0 → h4ReferenceSkyPhaseV1 0 t ∈ U ∩ V ∧
            f1ContactToPhase (h2ToP9Pt (G.J 0)) t ∈ X ∧
            f1ContactToPhase (h2ToP9Pt (K.J 0)) t ∈ Y) ∧
          X ⊆ O.OOp i j ∧ Y ⊆ O.OOp j i ∧
          MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) X Y ∧
          MapsTo (f1ContactSymplect (O.phiY j i) (O.cY j i)) Y X ∧
          MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧ LeftInvOn Φ Ψ V ∧
          EqOn Φ (h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹) ∘
            f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ h4CentralContactLiftV1 G.J G.d) U ∧
          EqOn Ψ (h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) ∘
            f1ContactSymplect (O.phiY j i) (O.cY j i) ∘ h4CentralContactLiftV1 K.J K.d) V ∧
          f1IsSheafLocalOpMap V U (Qi.k ∘ O.phiOp i j ∘ Qj.kInv) Φ ∧
          f1IsSheafLocalOpMap U V (Qj.k ∘ O.phiOp j i ∘ Qi.kInv) Ψ

end ProjectiveTwistorEinsteinGerms.Cards
