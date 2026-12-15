module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_curved_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Prop. 7.3, one finite order. The rule sees just the ordered derivatives
strictly below r and the prescribed free projection at r. Any analytic
test germ of a symmetric spinor satisfying only the order r-1 part
of the linear Bianchi system gives the same output. At zero there is
no equation. No analytic solution of the system enters the rule. -/
def T_7_3_finite_bianchi_step_v6 : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    ∃ step : ∀ r : ℕ, (∀ k : ℕ, k < r → (Fin 4 → SpinIndex) →
          ContinuousMultilinearMap ℂ (fun _ : Fin k => Point) ℂ) →
        Spinor.FreeMinus ℂ r → (Fin 4 → SpinIndex) → ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ,
      (∀ (r : ℕ) (δ : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        (0 < δ ∧ (∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) δ)) ∧
            IsSymmSpin4 ψ (ball (0 : Point) δ) ∧
            ∀ m : ℕ, m + 1 = r → ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
              AnalyticAt ℂ (fun x => e1MasslessDiv g E ψ x A B) 0 ∧
              iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B) 0 = 0) →
        step r (fun k _ B => iteratedFDeriv ℂ k (fun x => ψ x B) 0)
          (negMasslessFreeRecord ψ r) = fun B => iteratedFDeriv ℂ r (fun x => ψ x B) 0) ∧
      (∀ (δ : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
        IsNegMasslessOn g E δ ψ →
        ∀ r : ℕ, step r (fun k _ B => iteratedFDeriv ℂ k (fun x => ψ x B) 0)
          (negMasslessFreeRecord ψ r) = fun B => iteratedFDeriv ℂ r (fun x => ψ x B) 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
