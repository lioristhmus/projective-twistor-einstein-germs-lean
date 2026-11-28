module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 4.3 (i), existence half (manuscript 609–640, R9–R22): for ray data
(`IsRayData`, first paragraph of Definition 2.2) and a reconstruction frame `(E, A, ιI, ξ, Hm)`
that satisfies the frame conditions and the regular-normal conditions at every point near the
mark, and whose recovered metric at the mark is `η`, the recovered metric `rayMetric A ξ Hm`
is a marked Einstein germ with constant `Λ`. The ruling conditions of `IsRayObject` and
finiteness of the chart index type are not assumed. -/
def T_4_3_frame_marked_einstein : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
        IsRegularNormalAt Λ A ιI ξ Hm x) →
      rayMetric A ξ Hm 0 = FixedTangent.metric →
      IsMarkedEinsteinGerm Λ (rayMetric A ξ Hm)

end ProjectiveTwistorEinsteinGerms.Cards
