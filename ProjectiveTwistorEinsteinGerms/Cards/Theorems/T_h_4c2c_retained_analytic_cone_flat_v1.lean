module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_analytic_cone_flat_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Normalize the actual relative cone local system on the open nonzero
locus of its specified vector. The normalization is unique on every slit
at each point, and its ratios along holomorphic maps are inverse and
compose on the actual common parents of the diagram. -/
def T_h_4c2c_retained_analytic_cone_flat_v1 : Prop :=
  (∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (P K : Set B)
    (g : B → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (e : B → ℂ),
    g4IsRelConeLocalSystem P g → AnalyticOnNhd ℂ e P →
    K ⊆ P → (∀ s ∈ K, e s ≠ 0) →
    let S := h4ConeFrameParentV1 P e
    IsOpen S ∧ K ⊆ S ∧
    ∃ f : B → F1ConeCoverIdx → F1QuadricPt → ℂ,
      h4HasNormalizedConeFlatV1 S g e f ∧
      ∀ s ∈ S, ∀ v : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso (g s) f1TrivialConeLocalSystem v →
        v ((false,false),false) f1CalibratedConePt = e s →
        ∀ I z, z ∈ f1SkyConeSlitDom I → v I z = f s I z) ∧
  (∀ {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (S : Set B) (T : Set C)
    (g₁ : B → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (g₂ : C → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (e₁ : B → ℂ) (e₂ : C → ℂ)
    (f₁ : B → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (f₂ : C → F1ConeCoverIdx → F1QuadricPt → ℂ),
    IsOpen S → IsOpen T →
    h4HasNormalizedConeFlatV1 S g₁ e₁ f₁ → h4HasNormalizedConeFlatV1 T g₂ e₂ f₂ →
    ∀ (D K : Set B) (u : B → C), IsOpen D → AnalyticOnNhd ℂ u D →
      K ⊆ D ∩ S → Set.MapsTo u K T →
      let W := D ∩ S ∩ u ⁻¹' T
      let ρ := h4ConeRatioAlongV1 f₁ f₂ u
      let ρInv := h4ConeRatioAlongV1 (f₂ ∘ u) f₁ id
      IsOpen W ∧ K ⊆ W ∧ W ⊆ D ∩ S ∧ Set.MapsTo u W T ∧
      g4IsRelConeLocalSystemIso W (g₂ ∘ u) g₁ ρ ∧
      g4PreservesWholeFrame W (fun _ => ((false,false),false)) (fun _ => f1CalibratedConePt)
        (e₂ ∘ u) e₁ ρ ∧
      g4IsRelConeLocalSystemIso W g₁ (g₂ ∘ u) ρInv ∧
      g4PreservesWholeFrame W (fun _ => ((false,false),false)) (fun _ => f1CalibratedConePt)
        e₁ (e₂ ∘ u) ρInv ∧
      ∀ s ∈ W, ∀ I z, z ∈ f1SkyConeSlitDom I → ρ s I z * ρInv s I z = 1) ∧
  (∀ {B C D : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (S₁ U K : Set B) (S₂ V : Set C) (S₃ : Set D)
    (g₁ : B → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (g₂ : C → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (g₃ : D → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (e₁ : B → ℂ) (e₂ : C → ℂ) (e₃ : D → ℂ)
    (f₁ : B → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (f₂ : C → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (f₃ : D → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (u : B → C) (v : C → D),
    IsOpen S₁ → IsOpen S₂ → IsOpen S₃ → IsOpen U → IsOpen V →
    h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ →
    h4HasNormalizedConeFlatV1 S₂ g₂ e₂ f₂ →
    h4HasNormalizedConeFlatV1 S₃ g₃ e₃ f₃ →
    AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v V →
    K ⊆ U ∩ S₁ → Set.MapsTo u K (V ∩ S₂) → Set.MapsTo (v ∘ u) K S₃ →
    let W := U ∩ S₁ ∩ u ⁻¹' (V ∩ S₂ ∩ v ⁻¹' S₃)
    let ρ₁₂ := h4ConeRatioAlongV1 f₁ f₂ u
    let ρ₂₃ := h4ConeRatioAlongV1 f₂ f₃ v
    let ρ₁₃ := h4ConeRatioAlongV1 f₁ f₃ (v ∘ u)
    IsOpen W ∧ K ⊆ W ∧ Set.MapsTo u W (V ∩ S₂) ∧ Set.MapsTo (v ∘ u) W S₃ ∧
    g4IsRelConeLocalSystemIso W (g₃ ∘ v ∘ u) g₁ ρ₁₃ ∧
    g4PreservesWholeFrame W (fun _ => ((false,false),false)) (fun _ => f1CalibratedConePt)
      (e₃ ∘ v ∘ u) e₁ ρ₁₃ ∧
    ∀ s ∈ W, ∀ I z, z ∈ f1SkyConeSlitDom I → ρ₂₃ (u s) I z * ρ₁₂ s I z = ρ₁₃ s I z)

end ProjectiveTwistorEinsteinGerms.Cards

end
