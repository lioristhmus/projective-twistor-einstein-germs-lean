module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric

/-- H.3. Refine the compact vertices once for the full moving family.
Every point of every old core retains a relative closed neighbourhood,
and an old buffered point retains an ambient closed neighbourhood.
A single retained edge and tile are selected per nonempty ordered
incidence, including repeated indices. Their window contains the same
positive neighbourhood of the entire left subcore. Only the witnessing
incidence point is required to lie in the edge's compact set. -/
def T_h_3_uniform_subtiles_v5 : Prop :=
  ∀ {E β J : Type} [NormedAddCommGroup E] {M : ℕ}
    (index : Fin M → β) (angle : Fin M → P1P1Chart)
    (core : Fin M → Set (E × H3ModQ)) (η : ℝ)
    (left right : J → β) (L : J → Set (E × H3ModQ))
    (keep : ∀ e, Finset ↥(L e)) (window : ∀ e, ↥(L e) → Set (E × H3ModQ)) (t : ℝ),
    let meets := fun (γ : P1P1Chart) w (i : Fin M) (u : H3ModQ) =>
      P1P1Same γ.1 γ.2 w (angle i).1 (angle i).2 (u 0,u 1)
    let pair := fun (i j : Fin M) => {p : E × H3ModQ | p ∈ core i ∧
      ∃ y : H3ModQ, (p.1,y) ∈ core j ∧ meets (angle i) (p.2 0,p.2 1) j y}
    0 < η → (∀ i, IsCompact (core i)) → 0 < t →
    (∀ i j, ∀ p ∈ pair i j, ∃ e, left e = index i ∧ right e = index j ∧
      p ∈ L e ∧ ∃ v ∈ keep e, closedBall p t ⊆ window e v) →
    ∃ (n : ℕ) (ref : Fin n → Fin M) (K : Fin n → Set (E × H3ModQ)) (ρ : ℝ),
      let sub := fun (a b : Fin n) => {p : E × H3ModQ | p ∈ K a ∧
        ∃ y : H3ModQ, (p.1,y) ∈ K b ∧ meets (angle (ref a)) (p.2 0,p.2 1) (ref b) y}
      0 < ρ ∧ ρ ≤ η ∧
      (∀ a, IsCompact (K a) ∧ K a ⊆ core (ref a) ∧
        ∀ p ∈ K a, ∀ q ∈ K a, dist p q + ρ < t) ∧
      (∀ i, ∀ p ∈ core i, ∃ a, ref a = i ∧ p ∈ K a ∧
        closedBall p ρ ∩ core i ⊆ K a ∧ (closedBall p η ⊆ core i → closedBall p ρ ⊆ K a)) ∧
      (∀ a b, IsCompact (sub a b) ∧ sub a b ⊆ pair (ref a) (ref b)) ∧
      (∀ i j, ∀ p ∈ pair i j, ∃ a b, ref a = i ∧ ref b = j ∧ p ∈ sub a b) ∧
      ∃ pick : ∀ a b, (sub a b).Nonempty → Σ e, ↥(keep e),
        ∀ a b h,
          let z := pick a b h
          left z.1 = index (ref a) ∧ right z.1 = index (ref b) ∧
          (∃ p ∈ sub a b, p ∈ L z.1 ∧ closedBall p t ⊆ window z.1 z.2.val) ∧
          ∀ x ∈ K a, closedBall x ρ ⊆ window z.1 z.2.val

end ProjectiveTwistorEinsteinGerms.Cards
end
