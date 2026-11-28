module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualMetricCovariantSlotCommutator ActualFullRiemannJets Metric

/-- Componentwise bound for the actual trace-aware free records of a general
analytic trial metric. The label may vary in the amplitude variable. -/
def T_c_5_trial_raw_record_bound : Prop :=
  ∀ (g : MetricField) (label : ℂ) (R M G K : ℝ),
    (0 < R) →
    (0 ≤ M) →
    (0 ≤ G) →
    (‖label‖ ≤ K) →
    (∀ x ∈ ball (0 : Point) R, ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) →
    (∀ x ∈ ball (0 : Point) R, (g x).det ≠ 0) →
    (∀ x ∈ ball (0 : Point) R, ∀ v, ‖riemannJet g 0 x v‖ ≤ M) →
    (∀ x ∈ ball (0 : Point) R, ∀ a b c, ‖connection g (ordinaryMetricInverse g) x a b c‖ ≤ G) →
    ∀ (r i j : ℕ),
    (let B := 1+Real.exp 1*(R⁻¹+16*G)
    let Q := (r.factorial:ℝ)*(M*Real.exp 1+K)*B^r
    ‖residuePlusComp r (germPlusRecord label g r) i j‖ ≤ Q ∧
      ‖residueMinusComp r (germMinusRecord label g r) i j‖ ≤ Q)

end ProjectiveTwistorEinsteinGerms.Cards
