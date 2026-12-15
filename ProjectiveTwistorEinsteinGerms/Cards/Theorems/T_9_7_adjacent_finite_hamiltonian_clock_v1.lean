module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

/-- The Liouville contractions of two actual phase representatives with
the same finite jet agree for the physical clock at every fixed target
phase point. Each contraction uses its own actual local inverse. -/
def T_9_7_adjacent_finite_hamiltonian_clock_v1 : Prop :=
  ∀ (N : ℕ) (F G I J : ℂ × F1PhasePt → F1PhasePt) (q : F1PhasePt),
    F (0,q) = q → G (0,q) = q →
    AnalyticAt ℂ F (0,q) → AnalyticAt ℂ G (0,q) →
    AnalyticAt ℂ I (0,q) → AnalyticAt ℂ J (0,q) →
    (∀ᶠ p in 𝓝 ((0 : ℂ),q), I (p.1,F p) = p.2) →
    (∀ᶠ p in 𝓝 ((0 : ℂ),q), J (p.1,G p) = p.2) →
    (∀ᶠ w in 𝓝 q,
      (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,w)).1 r) = jetTrunc N (fun ε => (G (ε,w)).1 r)) ∧
      (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,w)).2 r) = jetTrunc N (fun ε => (G (ε,w)).2 r))) →
    let H := fun (L K : ℂ × F1PhasePt → F1PhasePt) (t ε : ℂ) =>
      let a := t * ε
      let w := K (a,q)
      ∑ r : Fin 3, (L (a,w)).2 r * (ε * (fderiv ℂ L (a,w) (1,0)).1 r)
    ∀ t : ℂ, jetTrunc N (H F I t) = jetTrunc N (H G J t)

end ProjectiveTwistorEinsteinGerms.Cards

end
