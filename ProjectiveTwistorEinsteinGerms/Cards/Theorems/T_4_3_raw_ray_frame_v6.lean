module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The first stage of Definition 2.2 supplies the entire reconstruction
frame on the original incidence. The projection to one metric germ is
independent of the frame, before any regular-normal test. In the same
frame X and the connection are unique. At the second stage the actual
tested germ is Einstein, with its given marked value. -/
def T_4_3_raw_ray_frame_v6 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (S : RayTuple ι),
    IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) →
    let fr := IsRayFrameAt (r4O S) (r4Phi S) (r4Q S) (r4G S)
      (r4H S) (r4I S) (r4Y S) (r4T S)
    ∃ (E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V)
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (u ξ : MPt → R4V) (Hm : MPt → R4Mat),
      (∀ᶠ x in 𝓝 (0 : MPt), fr E A u ξ Hm x) ∧
      AnalyticAt ℂ ξ 0 ∧
      (∀ᶠ x in 𝓝 (0 : MPt),
        (Hm x).transpose = Hm x ∧ (Hm x).det ≠ 0 ∧
        bundleForm (Hm x) (u x) (u x) = -Λ / 3 ∧ bundleForm (Hm x) (ξ x) (ξ x) = 0 ∧
        bundleForm (Hm x) (u x) (ξ x) = 1 ∧ bundleForm (Hm x) (ξ x) (u x) = 1 ∧
        (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x) ∧ DifferentiableAt ℂ u x ∧
        (∀ v : MPt, (∀ k l, fderiv ℂ (fun y => Hm y k l) x v =
          ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) ∧
          (∀ l, fderiv ℂ u x v l + ∑ k, A x l k v * u x k = 0)) ∧
        (∀ A' u' ξ' H', fr E A' u' ξ' H' x → A' x = A x ∧ ξ' x = ξ x)) ∧
      (∀ E' A' u' ξ' H', (∀ᶠ x in 𝓝 (0 : MPt), fr E' A' u' ξ' H' x) →
        rayMetric A ξ Hm =ᶠ[𝓝 0] rayMetric A' ξ' H') ∧
      ((∀ᶠ x in 𝓝 (0 : MPt), IsRegularNormalAt Λ A u ξ Hm x) →
        rayMetric A ξ Hm 0 = FixedTangent.metric → IsMarkedEinsteinGerm Λ (rayMetric A ξ Hm))

end ProjectiveTwistorEinsteinGerms.Cards

end
