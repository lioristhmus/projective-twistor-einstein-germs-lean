module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

/-!
# The objects and comparisons of `𝔖_Λ` as one data tuple

`RayTuple ι` collects the data `(U, O, φ, α, c, Q, G, H, I, Y, T)` of a ray object with
chart index type `ι` (in statements, `ι` is quantified as `∃ (ι : Type) (_ : Fintype ι)` or
`∀ (ι : Type), Fintype ι → …`, so the atlas is finite; the canonical construction of
Proposition 4.2 uses `ι ≃ Bool × Bool`). `RayHom ι κ` collects the data
`(ψ, V, V', f, f', B)` of a comparison. The predicates are the ones of `D_2_2_ray_object` and
`D_2_2_ray_comparison`, read on the components.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The data of a ray object with chart index type `ι`. -/
abbrev RayTuple (ι : Type) :=
  (ι → Set (Fin 5 → ℂ)) × (ι → ι → Set (Fin 5 → ℂ)) × (ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) ×
  (ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) × (ι → ι → (Fin 5 → ℂ) → ℂ) ×
  (MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) ×
  (ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) ×
  (ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) ×
  (ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) × (ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) ×
  (ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))

/-- `S` is an object of `𝔖_Λ`. -/
def IsRayObjectT {ι : Type} (Λ : ℂ) (S : RayTuple ι) : Prop :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) => IsRayObject Λ U O φ α c Q G H I Y T

/-- `g` is a metric germ recovered from `S`. -/
def RayRecoversT {ι : Type} (S : RayTuple ι)
    (g : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ) : Prop :=
  match S with
  | (_, O, φ, _, _, Q, G, H, I, Y, T) => RayRecovers O φ Q G H I Y T g

/-- `S` and `S'` are comparable at the fixed mark (the "≃" of `𝔖_Λ`). -/
def RayComparableT {ι κ : Type} (S : RayTuple ι) (S' : RayTuple κ) : Prop :=
  match S, S' with
  | (U, O, φ, α, _, Q, G, H, I, Y, T), (U', O', φ', α', _, Q', G', H', I', Y', T') =>
    RayComparable U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T'

/-- The data `(ψ, V, V', f, f', B)` of a comparison from a ray object with chart index type `ι`
to one with chart index type `κ`. -/
abbrev RayHom (ι κ : Type) :=
  (MPt → MPt) × (ι → Set (Fin 5 → ℂ)) × (κ → Set (Fin 5 → ℂ)) ×
  (ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) × (κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)) ×
  (ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)

/-- The map germ `ψ` of `M` underlying a comparison. -/
def RayHom.base {ι κ : Type} (h : RayHom ι κ) : MPt → MPt := h.1

/-- `h` is a fixed-mark comparison from `S` to `S'` (a morphism of `𝔖_Λ`). -/
def IsRayComparisonT {ι κ : Type} (S : RayTuple ι) (S' : RayTuple κ) (h : RayHom ι κ) : Prop :=
  match S, S', h with
  | (U, O, φ, α, _, Q, G, H, I, Y, T), (U', O', φ', α', _, Q', G', H', I', Y', T'),
    (ψ, V, V', f, f', B) =>
    IsRayComparison U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T' ψ V V' f f' B

/-- The comparisons `h` and `h₂` from `S` to `S'` agree as germs. -/
def RayComparisonGermEqT {ι κ : Type} (S : RayTuple ι) (S' : RayTuple κ)
    (h h₂ : RayHom ι κ) : Prop :=
  match S, S', h, h₂ with
  | (U, O, φ, _, _, Q, G, _, _, _, _), (_, O', φ', _, _, _, _, _, _, _, _),
    (ψ, V, _, f, _, B), (ψ₂, V₂, _, f₂, _, B₂) =>
    RayComparisonGermEq U O φ Q G O' φ' ψ V f B ψ₂ V₂ f₂ B₂

end ProjectiveTwistorEinsteinGerms.Cards
