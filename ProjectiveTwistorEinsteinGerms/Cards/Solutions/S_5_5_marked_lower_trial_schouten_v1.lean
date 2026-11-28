module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_lower_trial_schouten
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

theorem S_5_5_marked_lower_trial_schouten_v1.metric_trace_four {N : ℕ} (g : MarkedTrial.Metric N)
    (hd : IsUnit g.det) : traceIn g g = 4 := by
  have h i : ∑ j, g⁻¹ i j * g j i = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : MarkedTrial.Metric N => M i i) (Matrix.nonsing_inv_mul g hd)
  simp [traceIn, h, Fintype.card_prod]

/-- Lower Einstein curvature already forces the entire lower trace-free
Schouten jet to vanish, including its spatial derivatives. -/
theorem S_5_5_marked_lower_trial_schouten_v1.lower_trialP {N : ℕ} (g : MarkedTrial.Metric N)
    (hd : IsUnit g.det)
    (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b)) (a b : Index) :
    red N (trialP g a b) = 0 := by
  have tr : red N (traceIn g (trialRicci g)) = L * red N (traceIn g g) := by
    simp only [traceIn, map_sum, map_mul, hE, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : red N (sc N (1/4)) * 4 = 1 := by
    have eq : sc N (1/4) * 4 = 1 := by
      let f : ℂ →+* MarkedTrial.Field N := C.comp (algebraMap ℂ _)
      change f (1/4) * 4 = 1
      simpa only [map_mul, map_ofNat, map_one] using congrArg f (show (1/4 : ℂ)*4=1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using congrArg (red N) eq
  rw [trialP, map_mul, map_sub, map_mul, map_mul, hE, tr, metric_trace_four g hd, map_ofNat]
  have hzero : L * red N (g a b) - red N (sc N (1/4)) * (L*4) * red N (g a b) = 0 := by
    linear_combination -(L * red N (g a b)) * hc
  rw [hzero, mul_zero]

/-- Proof: the lower trace is `L·tr(g) = 4L`, so `Ric − ¼ tr(Ric) g` vanishes at the lower stage. -/
theorem S_5_5_marked_lower_trial_schouten_v1 : T_5_5_marked_lower_trial_schouten := by
  unfold T_5_5_marked_lower_trial_schouten
  exact S_5_5_marked_lower_trial_schouten_v1.lower_trialP

end ProjectiveTwistorEinsteinGerms.Cards
