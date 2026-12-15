module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Invert the actual conjugated central operator without replacing the
specified quantizations or using the separately given reverse atlas edge. -/
def T_h_3_given_actual_central_operator_inverse_v1_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (U V X Y S T : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y),
    let g := K.JInv ∘ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) ∘ G.J
    let gi := G.JInv ∘ (fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))) ∘ K.J
    let c := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g y)
    let Φ := h4CentralContactLiftV1 g c
    let Ψ := h4CentralContactLiftV1 gi (fun y => (c (gi y))⁻¹)
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    IsH3PointAlgebroidV4 Lam O →
    AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) i →
    AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) j →
    IsOpen S → f1IsConic S → IsOpen T → f1IsConic T →
    p₀ ∈ T → Φ p₀ ∈ S → f1IsSheafLocalOpMap S T φ Φ →
    ∃ (S' T' : Set F1PhasePt) (φInv : F1ZSym → F1ZSym),
      IsOpen S' ∧ f1IsConic S' ∧ IsOpen T' ∧ f1IsConic T' ∧
      S' ⊆ S ∧ T' ⊆ T ∧ S' ⊆ f1ConicSector ∧ T' ⊆ f1ConicSector ∧
      Φ p₀ ∈ S' ∧ p₀ ∈ T' ∧
      MapsTo Φ T' S' ∧ MapsTo Ψ S' T' ∧ LeftInvOn Ψ Φ T' ∧ LeftInvOn Φ Ψ S' ∧
      AnalyticOnNhd ℂ Φ T' ∧ AnalyticOnNhd ℂ Ψ S' ∧
      (∀ p ∈ T', ∀ c₀ : ℂ, c₀ ≠ 0 → Φ (p.1,c₀ • p.2) = ((Φ p).1,c₀ • (Φ p).2)) ∧
      (∀ p ∈ S', ∀ c₀ : ℂ, c₀ ≠ 0 → Ψ (p.1,c₀ • p.2) = ((Ψ p).1,c₀ • (Ψ p).2)) ∧
      h1ChosenStraighteningLiouvilleV1 Φ T' ∧
      f1IsSheafLocalOpMap S' T' φ Φ ∧ f1IsSheafLocalOpMap T' S' φInv Ψ ∧
      (∀ A, IsOpen A → f1IsConic A → A ⊆ S' → ∀ m P, f1ZIsAnalytic m A P → f1ZEqOn A (φInv (φ P)) P) ∧
      (∀ B, IsOpen B → f1IsConic B → B ⊆ T' → ∀ m P, f1ZIsAnalytic m B P → f1ZEqOn B (φ (φInv P)) P) ∧
      (∀ A B, IsOpen A → f1IsConic A → A ⊆ S' →
        IsOpen B → f1IsConic B → B ⊆ T' → MapsTo Φ B A →
        ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D A P → h2FamilyIsAnalytic m D B (fun a => φ (P a))) ∧
      ∀ A B, IsOpen A → f1IsConic A → A ⊆ S' →
        IsOpen B → f1IsConic B → B ⊆ T' → MapsTo Ψ A B →
        ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D B P → h2FamilyIsAnalytic m D A (fun a => φInv (P a))

end ProjectiveTwistorEinsteinGerms.Cards
