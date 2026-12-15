module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- A finite system of compact cores covers the entire central sky.
Every point of each compact ray-label core is an actual central
incidence value of that same patch. On the surrounding open regions
the original map and contact data still apply. -/
def T_4_3_finite_comparison_cores : Prop :=
  ∀ (ι κ : Type) (g : MetricField) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool),
    (∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ P : RayIncidencePatch ι κ, P.sourceSpin = s ∧
      IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z) →
    ∃ (A : Type) (_hA : Fintype A) (P : A → RayIncidencePatch ι κ) (K D : A → Set (Fin 5 → ℂ)),
      (∀ a, IsCompact (K a) ∧ IsOpen (D a) ∧ K a ⊆ D a ∧ D a ⊆ U (P a).sourceChart ∧
        DifferentiableOn ℂ (P a).forward (D a) ∧ ∀ x ∈ D a,
          (P a).forward x ∈ U' (P a).targetChart ∧ (P a).backward ((P a).forward x) = x ∧
          DifferentiableAt ℂ (P a).backward ((P a).forward x) ∧
          (∀ᶠ w in 𝓝 ((P a).forward x), (P a).forward ((P a).backward w) = w) ∧
          ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' (P a).targetChart ((P a).forward x) (fderiv ℂ (P a).forward x v) =
            μ * α (P a).sourceChart x v) ∧
      (∀ a x, x ∈ K a → ∃ z : ℂ × ℂ, IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab (P a) z ∧
        atlasCoord φ (Q 0 (P a).sourceSpin.1 (P a).sourceSpin.2 z) (P a).sourceChart = x) ∧
      ∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ (a : A) (w : ℂ × ℂ),
        P1P1Same s.1 s.2 z (P a).sourceSpin.1 (P a).sourceSpin.2 w ∧
        IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab (P a) w ∧
        atlasCoord φ (Q 0 (P a).sourceSpin.1 (P a).sourceSpin.2 w) (P a).sourceChart ∈ K a

end ProjectiveTwistorEinsteinGerms.Cards
