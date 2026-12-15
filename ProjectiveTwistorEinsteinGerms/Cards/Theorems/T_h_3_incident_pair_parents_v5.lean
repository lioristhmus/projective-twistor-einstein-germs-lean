module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

/-- On the moving sky simultaneous closed subcharts can be chosen
before the local edge parents are specified. Any collection of open
parents covering actual pairs, even with infinitely many windows, then
reduces to a finite collection with a common buffer on all intersections.
An edge shared by several triples keeps the same operator labels. -/
def T_h_3_incident_pair_parents_v5 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Set E) (X : ι → Set (E × H3ModQ)) (patch : ι → E → P1P1Chart),
    IsCompact S → (∀ i, IsOpen (X i)) →
    (∀ i p, ∀ u : H3ModQ, (p,u) ∈ X i → ∀ᶠ t in 𝓝 p, patch i t = patch i p) →
    (∀ p ∈ S, ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, (p,u) ∈ X i ∧
      P1P1Same β.1 β.2 w (patch i p).1 (patch i p).2 (u 0,u 1)) →
    ∃ (n : ℕ) (ref : Fin n → ι) (σ : Fin n → P1P1Chart)
      (K : Fin n → Set (E × H3ModQ)) (r : ℝ),
      let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
        P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
      0 < r ∧
      (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ X (ref i) ∧ patch (ref i) p.1 = σ i) ∧
      (∀ p ∈ S, ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
        closedBall (p,u) r ⊆ K i) ∧
      let pair := fun (a b : Fin n) => {p : E × H3ModQ | p ∈ K a ∧
        ∃ y : H3ModQ, (p.1,y) ∈ K b ∧ same (σ a) (p.2 0,p.2 1) b y}
      (∀ a b, IsCompact (pair a b)) ∧
      ∀ (I : Type) (i k : I → ι) (V : I → Set (E × H3ModQ)),
        (∀ e, IsOpen (V e)) →
        (∀ a b, ∀ p ∈ pair a b, ∃ e, i e = ref a ∧ k e = ref b ∧ p ∈ V e) →
        ∃ (J : Type) (_ : Fintype J) (l : J → I) (L : J → Set (E × H3ModQ)) (δ : ℝ),
          0 < δ ∧
          (∀ j, IsCompact (L j) ∧ L j ⊆ V (l j)) ∧
          ∀ a b, ∀ p ∈ pair a b, ∃ j,
            i (l j) = ref a ∧ k (l j) = ref b ∧ closedBall p δ ⊆ L j

end ProjectiveTwistorEinsteinGerms.Cards
end
