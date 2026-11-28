module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteProfiles

/-!
# Original signed amplitude division and actual analytic double primitives

The frequencies and inverse-moment coefficients are exactly the manuscript
ones. The second derivative has the minus sign forced by I squared = -1.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.NormalizedProfiles

open FiniteMoments FiniteProfiles
open scoped BigOperators

def signedFactor (τ : ℝ) (d : ℂ) : ℂ := (1 / 2 : ℂ) * (τ : ℂ) ^ 2 * d ^ 2

theorem signedFactor_ne_zero (τ : ℝ) (hτ : τ ≠ 0) (d : ℂ) (hd : d ≠ 0) :
    signedFactor τ d ≠ 0 := by
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) (pow_ne_zero 2 hd)

def modeAmplitude (c b : ℂ) (τ : ℝ) (d : ℂ) : ℂ :=
  2 * c * b / ((τ : ℂ) ^ 2 * d ^ 2)

theorem modeAmplitude_factor (c b : ℂ) (τ : ℝ) (hτ : τ ≠ 0) (d : ℂ) (hd : d ≠ 0) :
    (1 / 2 : ℂ) * modeAmplitude c b τ d * (τ : ℂ) ^ 2 * d ^ 2 = c * b := by
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  unfold modeAmplitude
  field_simp [ht, hd]

theorem frequency_square (τ : ℝ) : (Complex.I * (τ : ℂ)) ^ 2 = -(τ : ℂ) ^ 2 := by
  rw [mul_pow, Complex.I_sq]
  ring

theorem modeAmplitude_second (c b : ℂ) (τ : ℝ) (hτ : τ ≠ 0) (d : ℂ) (hd : d ≠ 0) :
    modeAmplitude c b τ d * (Complex.I * (τ : ℂ)) ^ 2 = -(2 * c / d ^ 2) * b := by
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  rw [frequency_square]
  unfold modeAmplitude
  field_simp [ht, hd]

def sourceAmplitude (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (l : Fin (N + 1)) : ℂ :=
  modeAmplitude c (sourceCoefficients N r l) (sourceFrequency N l) d

theorem sourceAmplitude_factor (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (l : Fin (N + 1)) :
    (1 / 2 : ℂ) * sourceAmplitude N r c d l * (sourceFrequency N l : ℂ) ^ 2 * d ^ 2 =
      c * sourceCoefficients N r l :=
  modeAmplitude_factor c _ _ (sourceFrequency_ne_zero N l) d hd

def complexMetricNth (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ l, sourceAmplitude N r c d l *
    ((Complex.I * (sourceFrequency N l : ℂ)) ^ n *
      Complex.exp ((Complex.I * (sourceFrequency N l : ℂ)) * z))

def realMetricNth (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  complexMetricNth N r c d n (t : ℂ)

def metricProfile (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) : ℝ → ℂ :=
  realMetricNth N r c d 0

theorem hasDerivAt_realMetricNth (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (realMetricNth N r c d n) (realMetricNth N r c d (n + 1) t) t := by
  unfold realMetricNth complexMetricNth
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_mode (Complex.I * (sourceFrequency N l : ℂ)) n t).const_mul
      (sourceAmplitude N r c d l))

theorem iteratedDeriv_metricProfile (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) :
    iteratedDeriv n (metricProfile N r c d) = realMetricNth N r c d n := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, metricProfile]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      exact (hasDerivAt_realMetricNth N r c d n t).deriv

theorem complexMetricNth_add_two (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (n : ℕ) (z : ℂ) :
    complexMetricNth N r c d (n + 2) z =
      -(2 * c / d ^ 2) * complexNth N (sourceFrequency N) r n z := by
  unfold complexMetricNth complexNth
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change modeAmplitude c (sourceCoefficients N r l) (sourceFrequency N l) d *
      ((Complex.I * (sourceFrequency N l : ℂ)) ^ (n + 2) *
        Complex.exp (Complex.I * (sourceFrequency N l : ℂ) * z)) = _
  calc
    _ = (modeAmplitude c (sourceCoefficients N r l) (sourceFrequency N l) d *
        (Complex.I * (sourceFrequency N l : ℂ)) ^ 2) *
        ((Complex.I * (sourceFrequency N l : ℂ)) ^ n *
          Complex.exp (Complex.I * (sourceFrequency N l : ℂ) * z)) := by rw [pow_add]; ring
    _ = _ := by
      rw [modeAmplitude_second c _ _ (sourceFrequency_ne_zero N l) d hd]
      simp only [sourceCoefficients, mul_assoc]

theorem iteratedDeriv_doublePrimitive (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 2) (metricProfile N r c d) t =
      -(2 * c / d ^ 2) * realNth N (sourceFrequency N) r n t := by
  rw [iteratedDeriv_metricProfile]
  exact complexMetricNth_add_two N r c d hd n (t : ℂ)

theorem metricProfile_second (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0) (t : ℝ) :
    iteratedDeriv 2 (metricProfile N r c d) t = -(2 * c / d ^ 2) * sourceProfile N r t :=
  iteratedDeriv_doublePrimitive N r c d hd 0 t

theorem metricProfile_derivative_zero (N : ℕ) (j r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0) :
    iteratedDeriv (j.val + 2) (metricProfile N r c d) 0 =
      -(2 * c / d ^ 2) * (if j = r then 1 else 0) := by
  rw [iteratedDeriv_doublePrimitive N r c d hd j.val 0]
  rw [← iteratedDeriv_profile N (sourceFrequency N) r j.val]
  rw [profile_derivative_zero N (sourceFrequency N) (sourceFrequency_injective N)]

theorem analyticAt_complexMetricNth (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (complexMetricNth N r c d n) z := by
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_const.mul
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp'))

theorem analyticAt_realMetricNth (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (t : ℝ) :
    AnalyticAt ℝ (realMetricNth N r c d n) t := by
  have h : AnalyticAt ℝ (complexMetricNth N r c d n) (t : ℂ) :=
    (analyticAt_complexMetricNth N r c d n (t : ℂ)).restrictScalars
  exact h.comp (Complex.ofRealCLM.analyticAt t)

theorem analyticAt_metricProfile (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (t : ℝ) :
    AnalyticAt ℝ (metricProfile N r c d) t := analyticAt_realMetricNth N r c d 0 t

theorem complexMetricNth_restrict (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (n : ℕ) (t : ℝ) :
    complexMetricNth N r c d n (t : ℂ) = realMetricNth N r c d n t := rfl

end ProjectiveTwistorEinsteinGerms.NormalizedProfiles
