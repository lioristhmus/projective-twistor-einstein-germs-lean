module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- One linear frame recovers the Segre point from every actual
projected velocity for which the metric polar is the contact Kodaira
covector. Its choice precedes both sky and ambient charts. -/
def T_4_3_sky_projective_frame : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x : MPt) (m : Matrix Index Index ℂ), IsSkyAt O φ α c Q x →
    (∀ i j, m i j = m j i) → m.det ≠ 0 →
    ∃ A : MPt ≃ₗ[ℂ] MPt, ∀ a b z j, AtlasInChart O (Q x a b z) j → ∀ v : MPt,
      (∃ ν : ℂ, ν ≠ 0 ∧ ∀ t, metricPair m v t = ν * skyKod φ α Q x t a b z j) →
      ∃ d : ℂ, d ≠ 0 ∧ A v = d • nullDir (a,b) z

end ProjectiveTwistorEinsteinGerms.Cards
