module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalFiniteDomains

/-!
The actual initialized normal flow survives a contracting SOURCE restriction.
A numerical output cap is therefore imposed before every original record,
without identifying differently weighted Record carriers or assuming a flow.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNormalDomainCap

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open ActualGroupedAnalyticRecordSpace FullSpinRecordCompatibility
open FullSpinRecordJointAnalytic OriginalRadiusLossBanachFlow
open OriginalJointRecordSeries OriginalFlowRadiusCoherence
open OriginalFiniteStepDomains OriginalNormalFiniteDomains OriginalStrictFiniteDomains

theorem normal_liftStepDomain {B A M S R : ℝ} (d : StepDomain B A M S)
    (hn : Normal d) (hR : 0 < R) (hSR : S ≤ R)
    (K : ℝ) (hK : 1 ≤ K)
    (hspin : ∀ g : Spin, EntriesBound g B → Admissible g R d.radius K)
    (s : ℝ) (hs : 0 < s) (hsd : s ≤ d.time) :
    Normal (liftStepDomain d hR hSR K hK hspin s hs hsd) := by
  obtain ⟨b, hb, hall⟩ := hn
  refine ⟨b, hb, ?_⟩
  intro p hX ha hz
  have hinput : ‖restriction S R d.source_pos hR hSR p.1.1‖ ≤ M :=
    (restrict_norm_le S R d.source_pos hR hSR p.1.1).trans hX
  have htime : ‖p.2‖ ≤ d.time := hz.trans hsd
  have hh := hall ((restriction S R d.source_pos hR hSR p.1.1, p.1.2), p.2)
    hinput ha htime
  have hterm (v : ℕ × ℕ) :
      jointTerm S d.radius v ((restriction S R d.source_pos hR hSR p.1.1, p.1.2), p.2) =
        jointTerm R d.radius v p :=
    jointTerm_source_restriction S R d.radius d.source_pos hR hSR p v
  simpa only [hterm, jointSum_source_restriction,
    restriction_toFamily] using! hh

/-- The original source, strict full-Spin reserve, initialized normal series
and an arbitrary positive output cap are retained simultaneously. -/
theorem exists_normal_strict_stepDomain_below (B A M R cap : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R)
    (hcap : 0 < cap) :
    ∃ d : StepDomain B A M R, d.radius * d.K^2 < R ∧ Normal d ∧ d.radius < cap := by
  obtain ⟨S, K, hS, hSR, hK, hstrict, hspin⟩ :=
    uniform_strict_spin_parent B R hB hR
  let P : ℝ := min S cap
  have hP : 0 < P := lt_min hS hcap
  have hPS : P ≤ S := min_le_left _ _
  have hPR : P < R := hPS.trans_lt hSR
  obtain ⟨d, _hd, hn⟩ := nonempty_normal_strict_stepDomain B A M P hB hA hM hP
  have had : ∀ g : Spin, EntriesBound g B → Admissible g R d.radius K := by
    intro g hg
    exact admissible_shrink_target g R S K d.radius (hspin g hg).1
      d.radius_pos (d.radius_lt.le.trans hPS)
  let D := liftStepDomain d hR hPR.le K hK had d.time d.time_pos le_rfl
  refine ⟨D, ?_, ?_, ?_⟩
  · change d.radius * K^2 < R
    exact (mul_le_mul_of_nonneg_right (d.radius_lt.le.trans hPS)
      (sq_nonneg K)).trans_lt hstrict
  · exact normal_liftStepDomain d hn hR hPR.le K hK had d.time d.time_pos le_rfl
  · change d.radius < cap
    exact d.radius_lt.trans_le (min_le_right S cap)

end ProjectiveTwistorEinsteinGerms.OriginalNormalDomainCap
