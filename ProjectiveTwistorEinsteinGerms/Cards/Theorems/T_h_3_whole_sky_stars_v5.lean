module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

/-- Use only open angular charts and local constancy of their labels.
The entire sky over the retained compactum admits a single finite cover
with a positive product buffer, shared even after changing point and base.
All multiple intersections, including mixed angular charts and repeated
indices, have compact cores in a fixed pair of projective disks. -/
def T_h_3_whole_sky_stars_v5 : Prop :=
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
      let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
        {t : E × H3ModQ | t.2 ∈ closedBall 0 2 ∧
          ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
      0 < r ∧
      (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ X (ref i) ∧ patch (ref i) p.1 = σ i) ∧
      (∀ p ∈ S, ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
        closedBall (p,u) r ⊆ K i) ∧
      (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
      (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
        (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
        ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1))

end ProjectiveTwistorEinsteinGerms.Cards
end
