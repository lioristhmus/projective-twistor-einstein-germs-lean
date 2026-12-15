module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Compose two fixed parameter-dependent operator families on every
subwindow on which the composite classical phase maps. The intermediate
rectangle is chosen locally, not assumed uniform in the whole parameter
set. The output is the analytic family of the literal composite. -/
def T_h_4c2d_compose_fixed_joint_window_transports_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (Us Um Ut : Set F1PhasePt)
    (a b : E → F1PhasePt → F1PhasePt) (A B : E → F1ZSym → F1ZSym),
    IsOpen Ω → IsOpen Um → f1IsConic Um →
    ContinuousOn (fun x : E × F1PhasePt => a x.1 x.2) (Ω ×ˢ Um) →
    ContinuousOn (fun x : E × F1PhasePt => b x.1 x.2) (Ω ×ˢ Ut) →
    (∀ p ∈ Ω, ∀ q ∈ Um, ∀ c : ℂ, c ≠ 0 →
      a p (q.1,c • q.2) = ((a p q).1,c • (a p q).2)) →
    (∀ p ∈ Ω, ∀ q ∈ Ut, ∀ c : ℂ, c ≠ 0 →
      b p (q.1,c • q.2) = ((b p q).1,c • (b p q).2)) →
    (∀ p ∈ Ω, MapsTo (b p) Ut Um) →
    let Gives := fun (W₀ W₁ : Set F1PhasePt)
        (f : E → F1PhasePt → F1PhasePt) (L : E → F1ZSym → F1ZSym) =>
      ∀ (Ω' : Set E) (V₀ V₁ : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω' → Ω' ⊆ Ω →
        IsOpen V₀ → f1IsConic V₀ → V₀ ⊆ W₀ →
        IsOpen V₁ → f1IsConic V₁ → V₁ ⊆ W₁ →
        (∀ p ∈ Ω', MapsTo (f p) V₁ V₀) →
        h2FamilyIsAnalytic m Ω' V₀ P → h2FamilyIsAnalytic m Ω' V₁ (fun p => L p (P p))
    Gives Us Um a A → Gives Um Ut b B →
    Gives Us Ut (fun p q => a p (b p q)) (fun p Q => B p (A p Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
