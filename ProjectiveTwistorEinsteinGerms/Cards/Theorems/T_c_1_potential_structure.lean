module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The structural part of Lemma C.1 for the explicit potential `G = c1Potential ε`
(`ε = ±1`): there is `c > 0` such that
1. `G` is complex linear on `D_{cR}^4` for admissible sources on `D_R^4`;
2. an entire admissible source homogeneous of degree `d` goes to an entire potential
   homogeneous of degree `d + 2`;
3. a source family, jointly holomorphic in a parameter from an open `U ⊆ ℂ^k`, admissible
   and uniformly bounded, goes to a jointly holomorphic family on `U × D_{cR}^4`;
4. for `ε = -1`, a source real at real points goes to a potential real at real points of
   `D_{cR}^4`. -/
def T_c_1_potential_structure : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c : ℝ, 0 < c ∧
      (∀ (R : ℝ) (S S' : C1Field) (z z' : ℂ), 0 < R → IsC1Source ε R S →
          IsC1Source ε R S' →
            ∀ x ∈ c1Polydisc (c * R),
              c1Potential ε (z • S + z' • S') x =
                z • c1Potential ε S x + z' • c1Potential ε S' x) ∧
      (∀ (d : ℕ) (S : C1Field), Differentiable ℂ S → IsC1Symmetric S Set.univ →
          IsC1Conserved ε S Set.univ → (∀ (w : ℂ) (x : C1Pt), S (w • x) = w ^ d • S x) →
            Differentiable ℂ (c1Potential ε S) ∧
              ∀ (w : ℂ) (x : C1Pt), c1Potential ε S (w • x) = w ^ (d + 2) • c1Potential ε S x) ∧
      (∀ (k : ℕ) (U : Set (Fin k → ℂ)) (R M : ℝ) (S : (Fin k → ℂ) → C1Field),
          IsOpen U → 0 < R →
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => S q.1 q.2) (U ×ˢ c1Polydisc R) →
          (∀ p ∈ U, IsC1Source ε R (S p)) →
          (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖S p x‖ ≤ M) →
            DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1Potential ε (S q.1) q.2)
              (U ×ˢ c1Polydisc (c * R))) ∧
      (ε = -1 → ∀ (R : ℝ) (S : C1Field), 0 < R → IsC1Source ε R S →
          (∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc R → ∀ a b, (S (c1RealPt y) a b).im = 0) →
            ∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc (c * R) →
              ∀ a b, (c1Potential ε S (c1RealPt y) a b).im = 0)

end ProjectiveTwistorEinsteinGerms.Cards
