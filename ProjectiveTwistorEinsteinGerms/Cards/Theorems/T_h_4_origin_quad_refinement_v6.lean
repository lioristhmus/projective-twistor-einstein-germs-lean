module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, lines 4722–4756. Compare two choices over the same three
original arrows, with their own associators and parents. On every common
open product the normalized edge changes intertwine the actual two
associators. The second is uniquely determined there, also for equal
choices of operators on different parents. On four faces sharing the
chosen operators, the two products of the chosen associators agree.
The equations of families include every finite mixed jet. -/
def T_h_4_origin_quad_refinement_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Λ : D → ℂ) (Ω : Set D),
    (∀ p ∈ Ω, H3OriginAlgebraV4 (Λ p) (O p)) →
    let φ := fun i j p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
    let mul := f1ZProd 0 0
    let adj := f1ZAdjoint 0
    (∀ {i j k : ι} {B B' : Set D} {W I L W' I' L' : Set F1PhasePt}
        {a b c a' b' c' : D → F1ZSym → F1ZSym} {U V R C U' V' R' C' : D → F1ZSym},
      H4OriginTriangleV6 O i j k B W I L a b c U V R C →
      H4OriginTriangleV6 O i j k B' W' I' L' a' b' c' U' V' R' C' →
      ∀ (Δ : Set D) (X Y Z : Set F1PhasePt), IsOpen Δ → Δ ⊆ Ω → Δ ⊆ B ∩ B' →
      IsOpen X → f1IsConic X → X ⊆ W ∩ W' →
      IsOpen Y → f1IsConic Y → Y ⊆ I ∩ I' →
      IsOpen Z → f1IsConic Z → Z ⊆ L ∩ L' →
      (∀ p ∈ Δ, MapsTo (φ i j p) X Y) → (∀ p ∈ Δ, MapsTo (φ j k p) Y Z) →
      let r := fun p => mul (adj (U p)) (U' p)
      let s := fun p => mul (adj (V p)) (V' p)
      let t := fun p => mul (adj (R p)) (R' p)
      let M := fun p => mul (r p) (a' p (s p))
      let H := fun p => mul (C p) (t p)
      H4OriginGaugeV6 Δ Y X (φ i j) a a' r ∧
      H4OriginGaugeV6 Δ Z Y (φ j k) b b' s ∧
      H4OriginGaugeV6 Δ Z X (φ i k) c c' t ∧
      h912SymbolEquationV1 0 Δ X (fun p => mul (M p) (C' p)) H ∧
      h912SymbolEquationV1 0 Δ X C' (fun p => mul (adj (M p)) (H p)) ∧
      (∀ p ∈ Δ, ∀ Q, g5IsNormalizedUnitary X Q →
        (∀ A F, IsOpen A → f1IsConic A → A ⊆ Z →
          IsOpen F → f1IsConic F → F ⊆ X → MapsTo (φ i k p) F A →
          ∀ m P, f1ZIsAnalytic m A P → f1ZEqOn F (a' p (b' p P)) (g5Ad Q m (c' p P))) →
        f1ZEqOn X Q (C' p)) ∧
      (a = a' → b = b' → c = c' → h912SymbolEquationV1 0 Δ X C C')) ∧
    ∀ {i j k l : ι} {B₁ B₂ B₃ B₄ : Set D}
      {W₁ I₁ L₁ W₂ I₂ L₂ W₃ I₃ L₃ W₄ I₄ L₄ : Set F1PhasePt}
      {a b c d e f : D → F1ZSym → F1ZSym}
      {U₁ V₁ R₁ C₁ U₂ V₂ R₂ C₂ U₃ V₃ R₃ C₃ U₄ V₄ R₄ C₄ : D → F1ZSym},
      H4OriginTriangleV6 O i j k B₁ W₁ I₁ L₁ a b c U₁ V₁ R₁ C₁ →
      H4OriginTriangleV6 O i k l B₂ W₂ I₂ L₂ c d f U₂ V₂ R₂ C₂ →
      H4OriginTriangleV6 O i j l B₃ W₃ I₃ L₃ a e f U₃ V₃ R₃ C₃ →
      H4OriginTriangleV6 O j k l B₄ W₄ I₄ L₄ b d e U₄ V₄ R₄ C₄ →
      ∀ (Δ : Set D) (X Y : Set F1PhasePt), IsOpen Δ → Δ ⊆ Ω →
      Δ ⊆ B₁ ∩ B₂ ∩ B₃ ∩ B₄ →
      IsOpen X → f1IsConic X → X ⊆ W₁ ∩ W₂ ∩ W₃ →
      IsOpen Y → f1IsConic Y → Y ⊆ I₁ ∩ W₄ → (∀ p ∈ Δ, MapsTo (φ i j p) X Y) →
      let H := fun p => mul (C₁ p) (C₂ p)
      let K := fun p => mul (a p (C₄ p)) (C₃ p)
      (∀ p ∈ Δ, g5IsNormalizedUnitary X (H p) ∧ g5IsNormalizedUnitary X (K p)) ∧
      h912SymbolEquationV1 0 Δ X H K

end ProjectiveTwistorEinsteinGerms.Cards
end
