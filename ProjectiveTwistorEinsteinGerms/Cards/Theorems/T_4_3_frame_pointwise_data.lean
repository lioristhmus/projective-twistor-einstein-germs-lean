module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Pointwise data of a reconstruction frame (manuscript 609–617, R16): for ray data and a frame
satisfying the frame conditions near the mark, at every `x` near the mark the Gram matrix
`Hm x` is symmetric and nondegenerate, the pair `(ιI x, ξ x)` has Gram matrix
`[[-Λ/3, 1], [1, 0]]` for `Hm x` (both orders), and `Hm` and `ιI` are complex differentiable at
`x` (read at a point of the sky `Q_x` in a chart, through `H`, `I` and the frame). -/
def T_4_3_frame_pointwise_data : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      ∀ᶠ x in nhds (0 : MPt),
        (Hm x).transpose = Hm x ∧ (Hm x).det ≠ 0 ∧
        bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 ∧ bundleForm (Hm x) (ξ x) (ξ x) = 0 ∧
        bundleForm (Hm x) (ιI x) (ξ x) = 1 ∧ bundleForm (Hm x) (ξ x) (ιI x) = 1 ∧
        (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x) ∧ DifferentiableAt ℂ ιI x

end ProjectiveTwistorEinsteinGerms.Cards
