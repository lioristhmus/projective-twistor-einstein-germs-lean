module

public import ProjectiveTwistorEinsteinGerms.Spinor.HighestProjection

/-!
# Differential Bianchi and the actual chiral zero traces

The derivative slot and the four lowered curvature slots keep their original
order. Metric contraction of differential Bianchi, with vanishing Ricci
derivatives, gives divergence zero. The source's two Weyl readouts then give
the two alternating spin traces. No inverse or existence field is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderZeroCurvature

open FixedTangent Spinor
open scoped BigOperators

abbrev Derivative := Index → Tensor

def DifferentialBianchi (D : Derivative) : Prop := ∀ a b c d e,
  D a b c d e + D b c a d e + D c a b d e = 0

def divergence (D : Derivative) (b c d : Index) : ℂ :=
  ∑ a, ∑ e, metricInverse a e * D a e b c d

theorem ricci_mixed_contraction {T : Tensor} (h : IsAlgebraic T) (c e : Index) :
    (∑ a, ∑ d, metricInverse a d * T c a d e) = ricci T c e := by
  unfold ricci
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [h.first_swap a c d e, h.last_swap a c e d, neg_neg]

theorem ricci_last_contraction {T : Tensor} (h : IsAlgebraic T) (b e : Index) :
    (∑ a, ∑ d, metricInverse a d * T a b d e) = - ricci T b e := by
  unfold ricci
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [h.last_swap a b e d, mul_neg]

theorem divergence_zero_of_bianchi (D : Derivative)
    (ha : ∀ v, IsAlgebraic (D v)) (hr : ∀ v b c, ricci (D v) b c = 0)
    (hb : DifferentialBianchi D) (e b c : Index) : divergence D e b c = 0 := by
  have hz : (∑ a, ∑ d, metricInverse a d *
      (D a b c d e + D b c a d e + D c a b d e)) = 0 := by
    calc
      _ = ∑ _a : Index, ∑ _d : Index, (0 : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro d _
        rw [hb a b c d e, mul_zero]
      _ = 0 := by simp only [Finset.sum_const_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at hz
  have hp : (∑ a, ∑ d, metricInverse a d * D a b c d e) = divergence D e b c := by
    unfold divergence
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    rw [(ha a).pair_swap b c d e]
  rw [hp, ricci_mixed_contraction (ha b), ricci_last_contraction (ha c), hr, hr] at hz
  simpa using hz

theorem plus_trace_eq_divergence (ψplus ψminus : Index → SymmetricFour ℂ)
    (p b c d : SpinIndex) :
    alternatingTrace (fun a e => component (ψplus (a, p)) e b c d) =
      (1 / 2 : ℂ) * ∑ c', ∑ d', epsilonUpper c' d' *
        divergence (fun v => weyl (ψplus v) (ψminus v)) (b, p) (c, c') (d, d') := by
  fin_cases p <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [alternatingTrace, divergence, weyl, Fintype.sum_prod_type,
      Fin.sum_univ_two, metricInverse, epsilonLower, epsilonUpper,
      component_eq_record, countIndex] <;> ring

theorem minus_trace_eq_divergence (ψplus ψminus : Index → SymmetricFour ℂ)
    (p b c d : SpinIndex) :
    alternatingTrace (fun a e => component (ψminus (p, a)) e b c d) =
      (1 / 2 : ℂ) * ∑ c', ∑ d', epsilonUpper c' d' *
        divergence (fun v => weyl (ψplus v) (ψminus v)) (p, b) (c', c) (d', d) := by
  fin_cases p <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [alternatingTrace, divergence, weyl, Fintype.sum_prod_type,
      Fin.sum_univ_two, metricInverse, epsilonLower, epsilonUpper,
      component_eq_record, countIndex] <;> ring

theorem readPlus_trace_zero (D : Derivative)
    (ha : ∀ v, IsAlgebraic (D v)) (hr : ∀ v b c, ricci (D v) b c = 0)
    (hb : DifferentialBianchi D) (p b c d : SpinIndex) :
    alternatingTrace (fun a e => readPlus (D (a, p)) e b c d) = 0 := by
  have hd : (fun v => weyl (decodedPlus (D v)) (decodedMinus (D v))) = D := by
    funext v
    exact weyl_reconstruction _ (ha v) (hr v)
  have h := plus_trace_eq_divergence (fun v => decodedPlus (D v))
    (fun v => decodedMinus (D v)) p b c d
  rw [hd] at h
  simp only [divergence_zero_of_bianchi D ha hr hb, mul_zero,
    Finset.sum_const_zero] at h
  simp_rw [readPlus_decoded _ (ha _) (hr _)]
  exact h

theorem readMinus_trace_zero (D : Derivative)
    (ha : ∀ v, IsAlgebraic (D v)) (hr : ∀ v b c, ricci (D v) b c = 0)
    (hb : DifferentialBianchi D) (p b c d : SpinIndex) :
    alternatingTrace (fun a e => readMinus (D (p, a)) e b c d) = 0 := by
  have hd : (fun v => weyl (decodedPlus (D v)) (decodedMinus (D v))) = D := by
    funext v
    exact weyl_reconstruction _ (ha v) (hr v)
  have h := minus_trace_eq_divergence (fun v => decodedPlus (D v))
    (fun v => decodedMinus (D v)) p b c d
  rw [hd] at h
  simp only [divergence_zero_of_bianchi D ha hr hb, mul_zero,
    Finset.sum_const_zero] at h
  simp_rw [readMinus_decoded _ (ha _) (hr _)]
  exact h

end ProjectiveTwistorEinsteinGerms.OrderZeroCurvature
