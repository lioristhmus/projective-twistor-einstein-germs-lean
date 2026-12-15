module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

/-- Finite-amplitude symbols on an open cone form a local monoid after
forgetting the chosen integer order bounds. Equality of representatives,
products at their stated orders, and formal adjoints descend to it. -/
def T_9_7_finite_amplitude_local_symbol_monoid_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
    let Bound := fun (m : ℤ) (P : F1JetSym N) => ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n P)
    ∃ (hOne : Bound 0 (f1JetOne N))
      (hMul : ∀ m n P Q, Bound m P → Bound n Q → Bound (m+n) (f1JetProd N m n P Q))
      (hAdj : ∀ m P, Bound m P → Bound m (f1JetAdjoint N m P)),
      ∃ (G : Type) (inst : Monoid G),
      letI := inst
      ∃ (cls : ∀ m P, Bound m P → G) (star : G → G),
        cls 0 (f1JetOne N) hOne = 1 ∧
        (∀ m n P Q (hP : Bound m P) (hQ : Bound n Q),
          cls (m+n) (f1JetProd N m n P Q) (hMul m n P Q hP hQ) = cls m P hP * cls n Q hQ) ∧
        (∀ m n P Q (hP : Bound m P) (hQ : Bound n Q), cls m P hP = cls n Q hQ ↔ f1JetEqOn N U P Q) ∧
        (∀ m P (hP : Bound m P), star (cls m P hP) = cls m (f1JetAdjoint N m P) (hAdj m P hP)) ∧
        (∀ a b : G, star (a * b) = star b * star a) ∧
        (∀ a : G, star (star a) = a)

end ProjectiveTwistorEinsteinGerms.Cards

end
