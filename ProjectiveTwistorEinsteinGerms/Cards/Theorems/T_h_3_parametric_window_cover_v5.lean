module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- Retain the full compact parameter set using finitely many ambient open
neighbourhoods. On each, fixed connected angular patches cover the complete
sky and stay in their assigned cores and supplied product windows. -/
def T_h_3_parametric_window_cover_v5 : Prop :=
  ∀ {D I K : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype I]
    (B : Set D) (a : I → P1P1Chart) (C : I → Set ((D × MPt) × H3ModQ))
    (η : ℝ) (slot : K → I) (W : K → Set D) (V : K → Set H3ModQ),
    let same := fun (γ : P1P1Chart) (w : ℂ × ℂ) i (u : H3ModQ) =>
      P1P1Same γ.1 γ.2 w (a i).1 (a i).2 (u 0,u 1)
    IsCompact B → (∀ i, IsCompact (C i)) → 0 < η →
    (∀ b ∈ B, ∀ γ w, ∃ i, ∃ u, same γ w i u ∧ closedBall ((b,0),u) η ⊆ C i) →
    (∀ k, IsOpen (W k) ∧ IsOpen (V k)) →
    (∀ b ∈ B, ∀ i u, closedBall ((b,0),u) η ⊆ C i →
      ∃ k, slot k = i ∧ b ∈ W k ∧ u ∈ V k) →
    ∃ L : Finset ↥B, ∃ S : ↥B → Set D, (B ⊆ ⋃ b ∈ L, S b) ∧
      ∀ b ∈ L, IsOpen (S b) ∧ b.val ∈ S b ∧
        ∃ (α : Type) (_ : Fintype α) (j : α → K) (U : α → Set H3ModQ),
          (∀ i, S b ⊆ W (j i) ∧ IsOpen (U i) ∧ IsPreconnected (U i) ∧
            (U i).Nonempty ∧ U i ⊆ V (j i) ∧
            ∀ s ∈ S b, ∀ u ∈ U i, ((s,0),u) ∈ C (slot (j i))) ∧
          ∀ γ w, ∃ i, ∃ q ∈ U i, same γ w (slot (j i)) q

end ProjectiveTwistorEinsteinGerms.Cards
end
