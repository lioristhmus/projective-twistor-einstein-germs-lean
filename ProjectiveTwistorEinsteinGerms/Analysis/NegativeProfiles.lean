module

public import ProjectiveTwistorEinsteinGerms.Analysis.OrderedWaveJets

/-!
# The actual holomorphic negative-frequency moment profiles

Conjugate coefficients and negative real frequencies are used explicitly.
The coordinate argument is an independent complex variable. No derivative
of a Hermitian-locus-only identity is taken.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.NegativeProfiles

open FixedTangent PlaneWaves FiniteMoments FiniteProfiles OrderedWaveJets NormalizedProfiles
open ComplexConjugate
open scoped BigOperators

def negativeNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : ℂ :=
  ∑ l, conj (coefficients N τ r l) *
    ((Complex.I * ((-τ l : ℝ) : ℂ)) ^ n *
      Complex.exp (Complex.I * ((-τ l : ℝ) : ℂ) * z))

theorem negativeNth_conj (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : negativeNth N τ r n z = conj (complexNth N τ r n (conj z)) := by
  have hf (l : Fin (N + 1)) : Complex.I * ((-τ l : ℝ) : ℂ) =
      conj (Complex.I * (τ l : ℂ)) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  simp only [negativeNth, complexNth, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hf]
  simp only [map_mul, map_pow, ← Complex.exp_conj, starRingEnd_self_apply]

theorem hasDerivAt_negativeNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : HasDerivAt (negativeNth N τ r n) (negativeNth N τ r (n + 1) z) z := by
  unfold negativeNth
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_complex_mode (Complex.I * ((-τ l : ℝ) : ℂ)) n z).const_mul
      (conj (coefficients N τ r l)))

theorem negativeNth_zero (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : Function.Injective τ)
    (j r : Fin (N + 1)) : negativeNth N τ r j.val 0 = if j = r then 1 else 0 := by
  rw [negativeNth_conj, map_zero, complexNth_zero N τ hτ j r]
  split_ifs <;> simp only [map_one, map_zero]

def negativeSourceProfile (N : ℕ) (r : Fin (N + 1)) : ℂ → ℂ :=
  negativeNth N (sourceFrequency N) r 0

theorem negativeSourceProfile_conj (N : ℕ) (r : Fin (N + 1)) (z : ℂ) :
    negativeSourceProfile N r z = conj (sourceComplexProfile N r (conj z)) :=
  negativeNth_conj N (sourceFrequency N) r 0 z

theorem hasDerivAt_negative_line (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (k : Covector) (x : Point) (i : Index) :
    HasDerivAt (fun t : ℂ => negativeNth N τ r n (phase k (shift x i t)))
      (k i * negativeNth N τ r (n + 1) (phase k x)) 0 := by
  simp only [phase_shift]
  have hi := ((hasDerivAt_id (0 : ℂ)).const_mul (k i)).const_add (phase k x)
  have h := (hasDerivAt_negativeNth N τ r n (phase k x + k i * 0)).comp 0 hi
  simpa only [Function.comp_apply, id_eq, mul_zero, add_zero, mul_one, mul_comm] using! h

theorem ordered_negative (w : List Index) (C : ℂ) (N : ℕ) (τ : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) (n : ℕ) (k : Covector) (x : Point) :
    orderedPartial w (fun y => C * negativeNth N τ r n (phase k y)) x =
      C * (w.map k).prod * negativeNth N τ r (n + w.length) (phase k x) := by
  induction w generalizing x with
  | nil => simp only [orderedPartial, List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero, mul_one]
  | cons i w ih =>
      have hf : orderedPartial w (fun y => C * negativeNth N τ r n (phase k y)) =
          fun y => C * (w.map k).prod * negativeNth N τ r (n + w.length) (phase k y) :=
        funext (fun y => ih y)
      rw [orderedPartial_cons, hf]
      unfold coordPartial
      rw [((hasDerivAt_negative_line N τ r (n + w.length) k x i).const_mul
        (C * (w.map k).prod)).deriv]
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_assoc]
      ring

theorem ordered_negativeSource_zero (N : ℕ) (r : Fin (N + 1)) (w : List Index)
    (hw : w.length ≤ N) (C : ℂ) (k : Covector) :
    orderedPartial w (fun x => C * negativeSourceProfile N r (phase k x)) 0 =
      C * (w.map k).prod * (if w.length = r.val then 1 else 0) := by
  have hj : w.length < N + 1 := by omega
  change orderedPartial w (fun x => C * negativeNth N (sourceFrequency N) r 0 (phase k x)) 0 = _
  rw [ordered_negative]
  have hp : phase k (0 : Point) = 0 := by simp [phase]
  rw [hp, Nat.zero_add, negativeNth_zero N (sourceFrequency N) (sourceFrequency_injective N)
    (⟨w.length, hj⟩ : Fin (N + 1)) r]
  simp only [Fin.ext_iff]

theorem conjugate_sourceAmplitude_factor (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (l : Fin (N + 1)) :
    (1 / 2 : ℂ) * conj (sourceAmplitude N r c d l) * ((-sourceFrequency N l : ℝ) : ℂ) ^ 2 *
        (conj d) ^ 2 = conj c * conj (sourceCoefficients N r l) := by
  have h := congrArg conj (sourceAmplitude_factor N r c d hd l)
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  simpa only [map_mul, map_pow, hc, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq] using h

theorem analyticAt_negativeNth (N : ℕ) (τ : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    (n : ℕ) (z : ℂ) : AnalyticAt ℂ (negativeNth N τ r n) z := by
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_const.mul
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp'))

end ProjectiveTwistorEinsteinGerms.NegativeProfiles
