module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_source_affine_comparison

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 8.1, actual source comparison coherence (1557–1565).
For given contact-affine representatives, prove composition, identity and
inverse in their open charts, the induced conjugacy of both original transitions
on their common overlap, and compatibility with the direct incidence readout. -/
def T_8_1_source_comparison_coherence : Prop :=
  (∀ (A B : P81SourceComparison) (α β γ : P81ContactForm),
    A.IsContactAffine α β → B.IsContactAffine β γ →
    let C := A.comp B
    C.ray.source = A.ray.source ∩ A.ray ⁻¹' B.ray.source ∧
    C.ray.target = B.ray.target ∩ B.ray.symm ⁻¹' A.ray.target ∧
    C.IsContactAffine α γ ∧
    AnalyticOnNhd ℂ C.affine C.affineSource ∧
    Set.EqOn C.affine (B.affine ∘ A.affine) C.affineSource) ∧
  (∀ (A : P81SourceComparison) (α β : P81ContactForm),
    A.IsContactAffine α β →
    let I := A.inverse
    I.IsContactAffine β α ∧ AnalyticOnNhd ℂ I.affine I.affineSource ∧
    Set.MapsTo A.affine A.affineSource I.affineSource ∧
    Set.MapsTo I.affine I.affineSource A.affineSource ∧
    Set.EqOn (I.affine ∘ A.affine) id A.affineSource ∧
    Set.EqOn (A.affine ∘ I.affine) id I.affineSource) ∧
  (∀ (U : Set P81RayChart) (hU : IsOpen U) (α : P81ContactForm),
    let I := P81SourceComparison.identity U hU
    I.IsContactAffine α α ∧ AnalyticOnNhd ℂ I.affine I.affineSource ∧
    Set.EqOn I.affine id I.affineSource) ∧
  (∀ {X : Type} [TopologicalSpace X] (f₁₂ f₂₃ : OpenPartialHomeomorph X X)
    (A B : P81SourceComparison) (j₁ j₂ j₃ : OpenPartialHomeomorph X P81AffineChart),
    A.OnIncidence j₁ j₂ f₁₂ → B.OnIncidence j₂ j₃ f₂₃ →
    let C := A.comp B
    let f₁₃ := p81ChartComp f₁₂ f₂₃
    C.OnIncidence j₁ j₃ f₁₃ ∧
    ∀ x ∈ f₁₃.source,
      C.shift (j₁ x).1 = (j₃ (f₁₃ x)).2 - (C.unit (j₁ x).1)⁻¹ * (j₁ x).2) ∧
  (∀ {X : Type} [TopologicalSpace X] (f : OpenPartialHomeomorph X X)
    (A : P81SourceComparison) (α β : P81ContactForm) (j₁ j₂ : OpenPartialHomeomorph X P81AffineChart),
    A.IsContactAffine α β → A.OnIncidence j₁ j₂ f →
    A.inverse.OnIncidence j₂ j₁ f.symm) ∧
  (∀ (A B : P81SourceComparison) (α β : P81ContactForm)
    (U : Set P81RayChart) (j₁ j₂ : P81RayChart → P81AffineChart),
    A.IsContactAffine α β → B.IsContactAffine α β →
    IsOpen U → U ⊆ A.ray.source → U ⊆ B.ray.source →
    (∀ z ∈ U, α z ≠ 0) → Set.EqOn A.ray B.ray U →
    (∀ z ∈ U, (j₁ z).1 = z ∧ A.affine (j₁ z) = j₂ z ∧ B.affine (j₁ z) = j₂ z) →
    Set.EqOn A.unit B.unit U ∧ Set.EqOn A.shift B.shift U ∧
    Set.EqOn A.affine B.affine (U ×ˢ Set.univ)) ∧
  (∀ (A B P Q : P81SourceComparison)
    (Φ₁ Φ₂ Φ₃ : OpenPartialHomeomorph P81RayChart P81RayChart)
    (S₁₂ S₂₃ : Set P81RayChart),
    IsOpen S₁₂ → IsOpen S₂₃ →
    P81OverlapSquare Φ₁ Φ₂ A.ray P.ray A.ray.source P.ray.source S₁₂ →
    P81OverlapSquare Φ₂ Φ₃ B.ray Q.ray B.ray.source Q.ray.source S₂₃ →
    let C := A.comp B
    let R := P.comp Q
    let S := S₁₂ ∩ A.ray ⁻¹' S₂₃
    IsOpen S ∧ P81OverlapSquare Φ₁ Φ₃ C.ray R.ray C.ray.source R.ray.source S ∧
    ∀ w ∈ C.ray '' S, Φ₃ w = R.ray (Φ₁ (C.ray.symm w))) ∧
  (∀ (A B P Q : P81SourceComparison) (α β γ : P81ContactForm)
    (Φ₁ Φ₂ Φ₃ : OpenPartialHomeomorph P81AffineChart P81AffineChart)
    (S₁₂ S₂₃ : Set P81AffineChart),
    A.IsContactAffine α β → B.IsContactAffine β γ →
    IsOpen S₁₂ → IsOpen S₂₃ →
    P81OverlapSquare Φ₁ Φ₂ A.affine P.affine A.affineSource P.affineSource S₁₂ →
    P81OverlapSquare Φ₂ Φ₃ B.affine Q.affine B.affineSource Q.affineSource S₂₃ →
    let C := A.comp B
    let R := P.comp Q
    let S := S₁₂ ∩ A.affine ⁻¹' S₂₃
    IsOpen S ∧ P81OverlapSquare Φ₁ Φ₃ C.affine R.affine C.affineSource R.affineSource S ∧
    ∀ w ∈ C.affine '' S, Φ₃ w = R.affine (Φ₁ (C.inverse.affine w)))

end ProjectiveTwistorEinsteinGerms.Cards
