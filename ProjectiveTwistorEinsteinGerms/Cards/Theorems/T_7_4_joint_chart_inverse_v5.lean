module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 5300

/-- A single ordinary incidence chart. A holomorphic sixth power with
a prescribed central value determines the actual root on fibre germs.
The pullback identities extend to a product neighbourhood, and give
a joint inverse there, including inverse lift and transported cochain. -/
def T_7_4_joint_chart_inverse_v5 : Prop :=
  ∀ {k : ℕ} (p : GenerationParam k) (y : Fin 3 → ℂ)
    (F : GenerationParam k × (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (c : GenerationParam k → ℂ)
    (R d A B : GenerationParam k × (Fin 3 → ℂ) → ℂ)
    (T S : GenerationParam k × (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (N : GenerationParam k → (Fin 3 → ℂ) → ℂ),
    AnalyticAt ℂ F (p,y) → AnalyticAt ℂ c p →
    AnalyticAt ℂ R (p,y) → AnalyticAt ℂ d (p,y) →
    AnalyticAt ℂ A (p,y) → AnalyticAt ℂ B (p,y) → A (p,y) ≠ 0 →
    (∀ j : Fin 3, AnalyticAt ℂ (fun u => T u (Pi.single j 1)) (p,y)) →
    AnalyticAt ℂ S (p,y) →
    (∀ᶠ q in 𝓝 p, N q y = c q ∧
      ∀ᶠ v in 𝓝 y, let f := fun x => F (q,x)
        DifferentiableAt ℂ (N q) v ∧ N q v ≠ 0 ∧ R (q,v) = N q v ^ 6 ∧
        B (q,v) * (transJac f v).det = N q v ^ 4 * A (q,v) ∧
        ∀ j : Fin 3, S (q,v) (fderiv ℂ f v (Pi.single j 1)) = N q v ^ 2 * T (q,v) (Pi.single j 1)) →
    ∃ (L : GenerationParam k × (Fin 3 → ℂ) → ℂ)
      (I : GenerationParam k × (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (U V : Set (GenerationParam k × (Fin 3 → ℂ))),
      (∀ᶠ q in 𝓝 p, ∀ᶠ v in 𝓝 y, L (q,v) = N q v) ∧
      let f := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,F u)
      let g := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,I u)
      IsOpen U ∧ (p,y) ∈ U ∧ IsOpen V ∧ f (p,y) ∈ V ∧
      MapsTo f U V ∧ MapsTo g V U ∧ LeftInvOn g f U ∧ RightInvOn g f V ∧
      AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ L U ∧ AnalyticOnNhd ℂ d U ∧
      AnalyticOnNhd ℂ I V ∧ AnalyticOnNhd ℂ (fun u => (L (g u))⁻¹) V ∧
      AnalyticOnNhd ℂ (fun u => (L (g u))⁻¹ ^ 6 * d (g u)) V ∧
      ∀ u ∈ U, let h := fun v => F (u.1,v)
        L u ≠ 0 ∧ L u ^ 6 = R u ∧
        B u * (transJac h u.2).det = L u ^ 4 * A u ∧
        ∀ w, S u (fderiv ℂ h u.2 w) = L u ^ 2 * T u w

end ProjectiveTwistorEinsteinGerms.Cards
end
