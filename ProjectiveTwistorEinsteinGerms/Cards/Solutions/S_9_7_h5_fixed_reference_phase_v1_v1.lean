module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem h5KappaRefOnContact (z : P9Pt) (t : ℂ) (h : z 2 ≠ 0) :
    h5KappaRefPhase (f1ContactToPhase z t) =
      f1ContactToPhase (k5FlipKappa z) (z 2 * t) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;>
      simp [h5KappaRefPhase, f1ContactToPhase, k5FlipKappa] <;>
      field_simp

private theorem h5PiRefOnContact (z : P9Pt) (t : ℂ) :
    h5PiRefPhase (f1ContactToPhase z t) =
      f1ContactToPhase (k5FlipPi z) (z 4 * t) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;>
      simp [h5PiRefPhase, f1ContactToPhase, k5FlipPi] <;> ring

private theorem h5FlatRefOnContact (i j : K5Chart) (z : P9Pt) (t : ℂ)
    (hz : z ∈ k5Overlap i j) :
    k5Multiplier i j z ≠ 0 ∧
      h5TrialRefPhase i j (f1ContactToPhase z t) =
        f1ContactToPhase (k5Transition i j z) ((k5Multiplier i j z)⁻¹ * t) := by
  have hp := hz.1
  have hk := hz.2
  by_cases ep : i.1 = j.1 <;> by_cases ek : i.2 = j.2
  · simp [h5TrialRefPhase, k5Transition, k5Multiplier, ep, ek]
  · have h := hk ek
    simp [h5TrialRefPhase, k5Transition, k5Multiplier, ep, ek, h,
      h5KappaRefOnContact z t h]
  · have h := hp ep
    simp [h5TrialRefPhase, k5Transition, k5Multiplier, ep, ek, h, h5PiRefOnContact]
  · have hκ := hk ek
    have hπ := hp ep
    refine ⟨by simp [k5Multiplier, ep, ek, hκ, hπ], ?_⟩
    simp only [h5TrialRefPhase, k5Transition, k5Multiplier, ep, ek, ite_false]
    rw [h5KappaRefOnContact z t hκ, h5PiRefOnContact]
    change f1ContactToPhase (k5FlipPi (k5FlipKappa z)) (z 4 * (z 2 * t)) = _
    rw [mul_inv_rev, inv_inv, inv_inv]
    congr 1
    ring

private theorem h5Fixed_lift_project {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by
    fin_cases i
    · rfl
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

theorem S_9_7_h5_fixed_reference_phase_v1_v1 : T_9_7_h5_fixed_reference_phase_v1 := by
  intro i j q hq hOverlap
  have h := (h5FlatRefOnContact i j (f1PhaseToContact q) (q.2 0) hOverlap).2
  rw [h5Fixed_lift_project hq] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards

end
