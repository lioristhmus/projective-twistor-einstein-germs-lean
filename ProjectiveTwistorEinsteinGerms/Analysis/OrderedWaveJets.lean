module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedWaves

/-!
# Actual ordered coordinate jets of the original normalized wave variation

The operator recursively applies the original coordinate derivative, retaining
the given List order. The final statements differentiate the actual first
parameter variation of the same Weyl field. Interchanging these derivatives
with parameter differentiation, and the native covariant-jet bridge, remain
separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedWaveJets

open FixedTangent PlaneWaves FiniteMoments FiniteProfiles NormalizedWaves
open CoordinateCurvature OrderZeroCurvature FiniteWaveGeometry
open scoped BigOperators

def orderedPartial : List Index → (Point → ℂ) → Point → ℂ
  | [], f => f
  | i :: w, f => coordPartial i (orderedPartial w f)

theorem orderedPartial_nil (f : Point → ℂ) : orderedPartial [] f = f := rfl

theorem orderedPartial_cons (i : Index) (w : List Index) (f : Point → ℂ) :
    orderedPartial (i :: w) f = coordPartial i (orderedPartial w f) := rfl

theorem hasDerivAt_complex_mode (k : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => k ^ n * Complex.exp (k * u))
      (k ^ (n + 1) * Complex.exp (k * z)) z := by
  have h := (((hasDerivAt_id z).const_mul k).cexp).const_mul (k ^ n)
  apply h.congr_deriv
  change k ^ n * (Complex.exp (k * z) * (k * 1)) = k ^ (n + 1) * Complex.exp (k * z)
  rw [pow_succ]
  ring

theorem hasDerivAt_complexNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : HasDerivAt (complexNth N τ r n) (complexNth N τ r (n + 1) z) z := by
  unfold complexNth
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_complex_mode (Complex.I * (τ l : ℂ)) n z).const_mul (coefficients N τ r l))

theorem hasDerivAt_profile_line (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (k : Covector) (x : Point) (i : Index) :
    HasDerivAt (fun t : ℂ => complexNth N τ r n (phase k (shift x i t)))
      (k i * complexNth N τ r (n + 1) (phase k x)) 0 := by
  simp only [phase_shift]
  have hi := ((hasDerivAt_id (0 : ℂ)).const_mul (k i)).const_add (phase k x)
  have h := (hasDerivAt_complexNth N τ r n (phase k x + k i * 0)).comp 0 hi
  simpa only [Function.comp_apply, id_eq, mul_zero, add_zero, mul_one, mul_comm] using! h

theorem ordered_profile (w : List Index) (C : ℂ) (N : ℕ) (τ : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) (n : ℕ) (k : Covector) (x : Point) :
    orderedPartial w (fun y => C * complexNth N τ r n (phase k y)) x =
      C * (w.map k).prod * complexNth N τ r (n + w.length) (phase k x) := by
  induction w generalizing x with
  | nil => simp only [orderedPartial, List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero, mul_one]
  | cons i w ih =>
      have hf : orderedPartial w (fun y => C * complexNth N τ r n (phase k y)) =
          fun y => C * (w.map k).prod * complexNth N τ r (n + w.length) (phase k y) :=
        funext (fun y => ih y)
      rw [orderedPartial_cons, hf]
      unfold coordPartial
      rw [((hasDerivAt_profile_line N τ r (n + w.length) k x i).const_mul (C * (w.map k).prod)).deriv]
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_assoc]
      ring

theorem complexNth_zero (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : Function.Injective τ)
    (j r : Fin (N + 1)) : complexNth N τ r j.val 0 = if j = r then 1 else 0 := by
  simp only [complexNth, mul_zero, Complex.exp_zero, mul_one]
  simpa only [mul_comm] using moment_recovery N τ hτ j r

theorem ordered_sourceProfile_zero (N : ℕ) (r : Fin (N + 1)) (w : List Index)
    (hw : w.length ≤ N) (C : ℂ) (k : Covector) :
    orderedPartial w (fun x => C * sourceComplexProfile N r (phase k x)) 0 =
      C * (w.map k).prod * (if w.length = r.val then 1 else 0) := by
  have hj : w.length < N + 1 := by omega
  change orderedPartial w (fun x => C * complexNth N (sourceFrequency N) r 0 (phase k x)) 0 = _
  rw [ordered_profile]
  have hp : phase k (0 : Point) = 0 := by simp [phase]
  rw [hp, Nat.zero_add, complexNth_zero N (sourceFrequency N) (sourceFrequency_injective N)
    (⟨w.length, hj⟩ : Fin (N + 1)) r]
  simp only [Fin.ext_iff]

theorem ordered_readPlus_linear_zero (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => readPlus (linear
      (second (NormalizedProfiles.sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
        (fun _ => spinCovector κ lam) (fun _ => spinCovector κ μ) (fun _ => 1) x)) a b d e) 0 =
      (c * (κ a * κ b * κ d * κ e)) * (w.map (spinCovector κ lam)).prod *
        (if w.length = r.val then 1 else 0) := by
  have hf : (fun x => readPlus (linear
      (second (NormalizedProfiles.sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
        (fun _ => spinCovector κ lam) (fun _ => spinCovector κ μ) (fun _ => 1) x)) a b d e) =
      (fun x => (c * (κ a * κ b * κ d * κ e)) *
        sourceComplexProfile N r (phase (spinCovector κ lam) x)) :=
    funext (fun x => readPlus_linear_normalized N r c κ lam μ hd x a b d e)
  rw [hf]
  exact ordered_sourceProfile_zero N r w hw _ _

theorem ordered_Weyl_firstVariation_zero (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) 0 =
      (c * (κ a * κ b * κ d * κ e)) * (w.map (spinCovector κ lam)).prod *
        (if w.length = r.val then 1 else 0) := by
  have hf : (fun x => deriv (fun s : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) =
      (fun x => (c * (κ a * κ b * κ d * κ e)) * sourceComplexProfile N r (phase (spinCovector κ lam) x)) :=
    funext (fun x => (hasDerivAt_readPlus_normalized N r c κ lam μ hd x a b d e).deriv)
  rw [hf]
  exact ordered_sourceProfile_zero N r w hw _ _

theorem ordered_gauged_firstVariation_zero (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (TimeGauge.nullCovector z) (TimeGauge.gaugedPolarization z) s)
      (inverseFamily N r c 1 (TimeGauge.nullCovector z) (TimeGauge.gaugedPolarization z) s) x) a b d e) 0) 0 =
      (c * (TimeGauge.kappa z a * TimeGauge.kappa z b * TimeGauge.kappa z d * TimeGauge.kappa z e)) *
        (w.map (TimeGauge.nullCovector z)).prod * (if w.length = r.val then 1 else 0) := by
  have h := ordered_Weyl_firstVariation_zero N r c (TimeGauge.kappa z) (TimeGauge.lambda z)
    (TimeGauge.gaugedMu z) (by rw [TimeGauge.determinant_gaugedMu]; exact one_ne_zero) w hw a b d e
  simpa only [TimeGauge.determinant_gaugedMu, ← TimeGauge.gaugedPolarization_spin,
    TimeGauge.nullCovector] using h

end ProjectiveTwistorEinsteinGerms.OrderedWaveJets
