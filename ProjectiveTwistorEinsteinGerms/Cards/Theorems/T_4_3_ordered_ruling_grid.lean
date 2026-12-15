module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For the actual two projective chart factors, preservation of point
equality and of unordered ruling incidence, with one ordered pair
distinguished, forces the same map to factor in the specified order. -/
def T_4_3_ordered_ruling_grid : Prop :=
  ∀ f : ((Bool × ℂ) × (Bool × ℂ)) → ((Bool × ℂ) × (Bool × ℂ)),
    let eq := fun x y : Bool × ℂ => P1Same x.1 x.2 y.1 y.2
    (∀ p q, (eq p.1 q.1 ∧ eq p.2 q.2) ↔ (eq (f p).1 (f q).1 ∧ eq (f p).2 (f q).2)) →
    (∀ p q, (eq p.1 q.1 ∨ eq p.2 q.2) ↔ (eq (f p).1 (f q).1 ∨ eq (f p).2 (f q).2)) →
    ∀ a₀ a₁ b₀ : Bool × ℂ, ¬ eq a₀ a₁ → ¬ eq (f (a₀,b₀)).1 (f (a₁,b₀)).1 →
      ∃ r₁ r₂ : Bool × ℂ → Bool × ℂ,
        ∀ a b, eq (f (a,b)).1 (r₁ a) ∧ eq (f (a,b)).2 (r₂ b)

end ProjectiveTwistorEinsteinGerms.Cards
