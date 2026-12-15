module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4 and J.6 on a nested square. The return starts on the larger
target and closes on the smaller one. Only the three position images
of the inverse target transition need estimates. Uniqueness tests a
second unit on the actual inverse-source window. This allows comparison
with a prescribed fibre unit whose totalization is unrelated to the
one produced here. -/
def T_9_12_joint_operator_square_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (S T V U M N : Set F1PhasePt)
    (φs φt ki kj kjInv φtInv : E → F1ZSym → F1ZSym)
    (Φ Ψ : E → F1PhasePt → F1PhasePt),
    let L := fun p X => ki p (φs p X)
    let B := fun p X => φt p (kj p X)
    let R := fun p X => kjInv p (φtInv p X)
    IsOpen Ω → IsOpen V → f1IsConic V → V ⊆ S →
    IsOpen U → f1IsConic U → U ⊆ T → U ⊆ f1ConicSector →
    (∀ p ∈ Ω,
      f1IsSheafLocalOpMap V U (L p) (Φ p) ∧
      f1IsSheafLocalOpMap T V (R p) (Ψ p) ∧
      MapsTo (Φ p) U V ∧ (∀ q ∈ U, Ψ p (Φ p q) = q) ∧
      ContinuousOn (Ψ p) V ∧
      ∀ q ∈ V, ∀ c : ℂ, c ≠ 0 → Ψ p (q.1, c • q.2) = ((Ψ p q).1, c • (Ψ p q).2)) →
    (∀ p ∈ Ω, ∀ m X, f1ZIsAnalytic m S X → f1ZIsAnalytic m U (B p X) ∧ f1ZEqOn V (R p (B p X)) X) →
    (∀ p ∈ Ω, ∀ i : Fin 3, f1ZEqOn U (B p (R p (f1ZCoordY i))) (f1ZCoordY i)) →
    (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω N (fun p => φtInv p (f1ZCoordY i))) →
    H4JointAnalyticOpTransportV1 Ω N V kjInv →
    H4JointAnalyticOpTransportV1 Ω V M φs →
    H4JointAnalyticOpTransportV1 Ω M U ki →
    ∃ P : E → F1ZSym,
      f4FamilyIsAnalytic 0 Ω U P ∧
      f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (P p)) ∧
      (∀ p ∈ Ω,
        f1FirstUnitClass U (P p) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P p)) (P p)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (P p) (f1ZAdjoint 0 (P p))) f1ZOne ∧
        (∀ m X, f1ZIsAnalytic m S X →
          f1ZEqOn U (L p X) (f1ZProd m 0 (f1ZProd 0 m (P p) (B p X)) (f1ZAdjoint 0 (P p)))) ∧
        ∀ J, f1ZIsAnalytic 0 U J → f1FirstUnitClass U J →
          f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 J) J) f1ZOne →
          (∀ X, f1ZIsAnalytic 0 V X →
            f1ZEqOn U (L p X) (f1ZProd 0 0 (f1ZProd 0 0 J (B p X)) (f1ZAdjoint 0 J))) →
          f1ZEqOn U J (P p)) ∧
      ∀ (m : ℤ) (X : E → F1ZSym), f4FamilyIsAnalytic m Ω S X →
        let Y := fun p => L p (X p)
        let Z := fun p => f1ZProd m 0 (f1ZProd 0 m (P p) (B p (X p))) (f1ZAdjoint 0 (P p))
        f4FamilyIsAnalytic m Ω U Y ∧ f4FamilyIsAnalytic m Ω U Z ∧
        ∀ (d : ℤ) (n : ℕ) (z : E × F1PhasePt), z ∈ Ω ×ˢ U →
          h5JetEq n z (fun x => Y x.1 d x.2.1 x.2.2) (fun x => Z x.1 d x.2.1 x.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
