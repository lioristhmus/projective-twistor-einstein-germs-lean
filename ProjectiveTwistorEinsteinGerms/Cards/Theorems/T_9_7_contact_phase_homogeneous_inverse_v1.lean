module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The exact homogeneous inverse of the finite contact-chart representative
is the lift of the same local base inverse with reciprocal multiplier.
The graph and both equations are read on the corresponding good sector. -/
def T_9_7_contact_phase_homogeneous_inverse_v1 : Prop :=
  ∀ (Z : ℂ → P9Pt → P9Pt) (c : ℂ → P9Pt → ℂ) (z : P9Pt),
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, z) →
    Z 0 =ᶠ[𝓝 z] id → (∀ᶠ w in 𝓝 z, c 0 w = 1) →
    ∃ I : ℂ × P9Pt → P9Pt,
      let Φ := fun ε => f1ContactSymplect (Z ε) (c ε)
      let Ψ := fun ε => f1ContactSymplect (fun y => I (ε, y)) (fun y => (c ε (I (ε, y)))⁻¹)
      I (0, z) = z ∧
      AnalyticAt ℂ I (0, z) ∧
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
        AnalyticAt ℂ (fun p : ℂ × F1PhasePt => Φ p.1 p.2) (0, q) ∧
        AnalyticAt ℂ (fun p : ℂ × F1PhasePt => Ψ p.1 p.2) (0, q) ∧
        Φ 0 =ᶠ[𝓝 q] id ∧
        (∀ᶠ p in 𝓝 ((0 : ℂ), q), Ψ p.1 (Φ p.1 p.2) = p.2) ∧
        (∀ᶠ p in 𝓝 ((0 : ℂ), q), Φ p.1 (Ψ p.1 p.2) = p.2) ∧
        (∀ᶠ ε in 𝓝 (0 : ℂ), Ψ ε ∘ Φ ε =ᶠ[𝓝 q] id) ∧
        (∀ᶠ ε in 𝓝 (0 : ℂ), Φ ε ∘ Ψ ε =ᶠ[𝓝 (Φ ε q)] id) ∧
        ∀ (ε a : ℂ) (u : F1PhasePt), a ≠ 0 →
          Ψ ε (u.1, a • u.2) = ((Ψ ε u).1, a • (Ψ ε u).2)

end ProjectiveTwistorEinsteinGerms.Cards

end
