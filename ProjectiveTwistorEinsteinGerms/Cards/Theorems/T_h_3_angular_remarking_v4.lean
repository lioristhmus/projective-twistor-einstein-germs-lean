module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- H.3 L4665, L4689. The product of two projective lines has six independent
analytic directions of change of parametrization. The local formula respects
representatives as a germ. For a varying change through the identity, equality
of the reparametrized germs gives equality of both images on one neighbourhood. -/
def T_h_3_angular_remarking_v4 : Prop :=
  let G := (Fin 3 → ℂ) × (Fin 3 → ℂ)
  ∃ A : G → Bool → Bool → ℂ × ℂ → ℂ × ℂ,
    (∀ a b z, A 0 a b z = z) ∧
    (∀ a b z, AnalyticAt ℂ (fun p : G × (ℂ × ℂ) => A p.1 a b p.2) (0,z)) ∧
    (∀ a b z c d w, P1P1Same a b z c d w →
      ∀ᶠ g in 𝓝 0, P1P1Same a b (A g a b z) c d (A g c d w)) ∧
    (∀ v, (∀ z, fderiv ℂ (fun g => A g false false z) 0 v = 0) → v = 0) ∧
    ∀ {R ι : Type} [TopologicalSpace R] [Zero R] (k : R → G)
      (U : R → ι → Set (Fin 5 → ℂ)) (O : R → ι → ι → Set (Fin 5 → ℂ))
      (φ : R → ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (F Q : R → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
      Tendsto k (𝓝 0) (𝓝 0) →
      (∀ᶠ r in 𝓝 0, IsHoloAtlas 5 (U r) (O r) (φ r) ∧
        IsSkyChartCompatible (O r) (φ r) (F r) ∧ IsSkyChartCompatible (O r) (φ r) (Q r)) →
      (∀ a b z, ∀ᶠ p in 𝓝 ((0 : R),z), AtlasSame (O p.1) (φ p.1)
        (F p.1 a b p.2) (Q p.1 a b (A (k p.1) a b p.2))) →
      ∀ᶠ r in 𝓝 0,
        (∀ a b z, ∃ c d w, AtlasSame (O r) (φ r) (F r a b z) (Q r c d w)) ∧
        (∀ a b z, ∃ c d w, AtlasSame (O r) (φ r) (Q r a b z) (F r c d w))

end ProjectiveTwistorEinsteinGerms.Cards
