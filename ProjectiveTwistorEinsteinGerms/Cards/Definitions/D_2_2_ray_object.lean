module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

/-!
# Definition 2.2: regular-normal affine ray objects of `𝔖_Λ`, and the recovered metric

An object of `𝔖_Λ` is ray data (`IsRayData`) admitting a reconstruction frame near the
mark (`IsRayFrameAt`) in which the regular-normal conditions hold (`IsRegularNormalAt`),
whose recovered metric at the mark is the fixed tangent form `η` (the marking is
isometric; the marked coordinates of `M` carry the full spin marking), and whose ordered
rulings of the central sky are `ℙ(S)` (first factor) and `ℙ(S')` (second factor) of the
marking.

`RayRecovers … g`: `g` is the recovered metric `H(θ, θ)` of some reconstruction frame,
as a germ at the mark. Independence of the frame is a theorem (Proposition 4.3).
`RayRecovers` must be used together with `IsRayObject` for the same data (which supplies the
atlas, the joint holomorphy of the sky family and the non-empty charts). On its own it is not
a meaningful condition: if the index type of the charts is empty, or no point of the sky lies
in a chart, the frame conditions hold vacuously and every `g` is "recovered"; and `fderiv` of
a non-differentiable `Q` is `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The marked Kodaira model `v ↦ η(λ ⊗ π, v)` of the null direction `k = λ ⊗ π`
(`λ ∈ S`, the first, unprimed index; `π ∈ S'`, the second, primed index). -/
def rayKodModel (lam π : Fin 2 → ℂ) (v : MPt) : ℂ :=
  ∑ p : FixedTangent.Index, ∑ q : FixedTangent.Index,
    FixedTangent.metric p q * (lam q.1 * π q.2) * v p

/-- The data is an object of `𝔖_Λ` (Definition 2.2). The last two conjuncts tie the ordered
rulings of the central sky to the marking: the central sky is `ℙ(S) × ℙ(S')` (lines 596, 598),
its point `(λ, π)` being the null direction `λ ⊗ π`, and the Kodaira map is
`v ↦ [k ↦ η(k, v)]` up to the frame of `𝓛` (lines 596, 598). Fixing the point of the second
factor fixes `π`; fixing the point of the first factor fixes `λ`. -/
def IsRayObject {ι : Type} (Λ : ℂ) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : Prop :=
  IsRayData Λ U O φ α c Q G H I Y T ∧
  (∃ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
    (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
      IsRegularNormalAt Λ A ιI ξ Hm x) ∧
    rayMetric A ξ Hm 0 = FixedTangent.metric) ∧
  (∀ (b : Bool) (z₂ : ℂ), ∃ π : Fin 2 → ℂ, π ≠ 0 ∧
    ∀ (a : Bool) (z₁ : ℂ) (j : ι), AtlasInChart O (Q 0 a b (z₁, z₂)) j →
      ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
        skyKod φ α Q 0 v a b (z₁, z₂) j = rayKodModel lam π v) ∧
  (∀ (a : Bool) (z₁ : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
    ∀ (b : Bool) (z₂ : ℂ) (j : ι), AtlasInChart O (Q 0 a b (z₁, z₂)) j →
      ∃ π : Fin 2 → ℂ, ∀ v : MPt,
        skyKod φ α Q 0 v a b (z₁, z₂) j = rayKodModel lam π v)

/-- `g` is the metric germ recovered from the ray data by a reconstruction frame. -/
def RayRecovers {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (g : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ) : Prop :=
  ∃ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
    (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) ∧
    g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm

end ProjectiveTwistorEinsteinGerms.Cards
