module

public import ProjectiveTwistorEinsteinGerms.Algebra.FiniteMoments
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.Linear

/-!
# Actual exponential profiles and their real derivatives

The functions are finite sums of the actual complex exponential with the
constructed moment-inverse coefficients. Real-variable differentiation and
complexification are both explicit. No analytic Einstein witness is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteProfiles

open FiniteMoments
open scoped BigOperators

def complexNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : ℂ :=
  ∑ l, coefficients N τ r l *
    ((Complex.I * (τ l : ℂ)) ^ n * Complex.exp ((Complex.I * (τ l : ℂ)) * z))

def realNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (n : ℕ) (t : ℝ) : ℂ :=
  complexNth N τ r n (t : ℂ)

def profile (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) : ℝ → ℂ :=
  realNth N τ r 0

def complexProfile (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) : ℂ → ℂ :=
  complexNth N τ r 0

theorem hasDerivAt_mode (k : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => k ^ n * Complex.exp (k * (u : ℂ)))
      (k ^ (n + 1) * Complex.exp (k * (t : ℂ))) t := by
  have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have he := ((hu.const_mul k).cexp).const_mul (k ^ n)
  convert he using 1
  simp only [pow_succ]
  ring

theorem hasDerivAt_realNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (t : ℝ) : HasDerivAt (realNth N τ r n) (realNth N τ r (n + 1) t) t := by
  unfold realNth complexNth
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_mode (Complex.I * (τ l : ℂ)) n t).const_mul (coefficients N τ r l))

theorem iteratedDeriv_profile (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (n : ℕ) :
    iteratedDeriv n (profile N τ r) = realNth N τ r n := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, profile]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      exact (hasDerivAt_realNth N τ r n t).deriv

theorem profile_derivative_zero (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : Function.Injective τ)
    (j r : Fin (N + 1)) :
    iteratedDeriv j.val (profile N τ r) 0 = if j = r then 1 else 0 := by
  rw [iteratedDeriv_profile]
  simp only [realNth, complexNth, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  simpa only [mul_comm] using moment_recovery N τ hτ j r

theorem analyticAt_complexNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : AnalyticAt ℂ (complexNth N τ r n) z := by
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_const.mul
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp'))

theorem analyticAt_realNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (t : ℝ) : AnalyticAt ℝ (realNth N τ r n) t := by
  have h : AnalyticAt ℝ (complexNth N τ r n) (t : ℂ) :=
    (analyticAt_complexNth N τ r n (t : ℂ)).restrictScalars
  exact h.comp (Complex.ofRealCLM.analyticAt t)

theorem analyticAt_profile (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (t : ℝ) :
    AnalyticAt ℝ (profile N τ r) t := analyticAt_realNth N τ r 0 t

theorem analyticAt_complexProfile (N : ℕ) (τ : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) (z : ℂ) : AnalyticAt ℂ (complexProfile N τ r) z :=
  analyticAt_complexNth N τ r 0 z

theorem complexProfile_restrict (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (t : ℝ) :
    complexProfile N τ r (t : ℂ) = profile N τ r t := rfl

def sourceProfile (N : ℕ) (r : Fin (N + 1)) : ℝ → ℂ :=
  profile N (sourceFrequency N) r

def sourceComplexProfile (N : ℕ) (r : Fin (N + 1)) : ℂ → ℂ :=
  complexProfile N (sourceFrequency N) r

theorem sourceProfile_derivative_zero (N : ℕ) (j r : Fin (N + 1)) :
    iteratedDeriv j.val (sourceProfile N r) 0 = if j = r then 1 else 0 :=
  profile_derivative_zero N (sourceFrequency N) (sourceFrequency_injective N) j r

theorem analyticAt_sourceProfile (N : ℕ) (r : Fin (N + 1)) (t : ℝ) :
    AnalyticAt ℝ (sourceProfile N r) t :=
  analyticAt_profile N (sourceFrequency N) r t

theorem analyticAt_sourceComplexProfile (N : ℕ) (r : Fin (N + 1)) (z : ℂ) :
    AnalyticAt ℂ (sourceComplexProfile N r) z :=
  analyticAt_complexProfile N (sourceFrequency N) r z

theorem sourceComplexProfile_restrict (N : ℕ) (r : Fin (N + 1)) (t : ℝ) :
    sourceComplexProfile N r (t : ℂ) = sourceProfile N r t := rfl

end ProjectiveTwistorEinsteinGerms.FiniteProfiles
