module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricSolder
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateCovariantJets

/-!
# Actual change of frame in all derivative and curvature slots

The contraction has ALL r derivative slots and all four curvature slots. Its
first variation at a zero background tensor has no frame-variation term.
Every derivative premise is ordinary analyticity or HasDerivAt of actual
component functions, and is supplied by the concrete specialization.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FrameContraction

open FixedTangent PlaneWaves CoordinateCovariantJets
open scoped BigOperators

def transform {r : ℕ} (A : Index → Point) (T : (Slots r → Index) → ℂ) (v : Slots r → Index) : ℂ :=
  ∑ w : Slots r → Index, (∏ s : Slots r, A (v s) (w s)) * T w

theorem prod_unit_delta {r : ℕ} (v w : Slots r → Index) :
    (∏ s : Slots r, (Pi.single (v s) (1 : ℂ) : Point) (w s)) = if w = v then 1 else 0 := by
  classical
  by_cases h : w = v
  · subst w
    simp only [Pi.single_eq_same, Finset.prod_const_one, ite_true]
  · have hn : ∃ s, w s ≠ v s := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨s, hs⟩ := hn
    simp only [h, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Pi.single_apply, hs, ite_false]

theorem transform_identity {r : ℕ} (T : (Slots r → Index) → ℂ) (v : Slots r → Index) :
    transform (fun i => Pi.single i 1) T v = T v := by
  unfold transform
  simp only [prod_unit_delta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem transform_zero {r : ℕ} (A : Index → Point) (v : Slots r → Index) :
    transform A (0 : (Slots r → Index) → ℂ) v = 0 := by
  simp only [transform, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem analyticAt_transform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} {A : E → Index → Point} {T : E → (Slots r → Index) → ℂ} {u : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) u)
    (hT : ∀ w, AnalyticAt ℂ (fun z => T z w) u) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z => transform (A z) (T z) v) u := by
  unfold transform
  apply Finset.analyticAt_fun_sum
  intro w _
  exact (Finset.analyticAt_fun_prod Finset.univ (fun s _ => hA (v s) (w s))).fun_mul (hT w)

theorem hasDerivAt_transform_zero {r : ℕ} (A : ℂ → Index → Point)
    (T : ℂ → (Slots r → Index) → ℂ) (T' : (Slots r → Index) → ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hT : ∀ w, HasDerivAt (fun t => T t w) (T' w) 0) (h0 : ∀ w, T 0 w = 0)
    (v : Slots r → Index) :
    HasDerivAt (fun t => transform (A t) (T t) v) (transform (A 0) T' v) 0 := by
  unfold transform
  have hp (w : Slots r → Index) : AnalyticAt ℂ (fun t : ℂ => ∏ s : Slots r, A t (v s) (w s)) 0 :=
    Finset.analyticAt_fun_prod Finset.univ (fun s _ => hA (v s) (w s))
  have hd (w : Slots r → Index) : HasDerivAt (fun t : ℂ =>
      (∏ s : Slots r, A t (v s) (w s)) * T t w)
        ((∏ s : Slots r, A 0 (v s) (w s)) * T' w) 0 := by
    simpa only [h0, mul_zero, zero_add] using (hp w).differentiableAt.hasDerivAt.fun_mul (hT w)
  exact HasDerivAt.fun_sum (fun w _ => hd w)

theorem hasDerivAt_transform_identity_zero {r : ℕ} (A : ℂ → Index → Point)
    (T : ℂ → (Slots r → Index) → ℂ) (T' : (Slots r → Index) → ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hT : ∀ w, HasDerivAt (fun t => T t w) (T' w) 0) (h0 : ∀ w, T 0 w = 0)
    (hI : A 0 = fun i => Pi.single i 1) (v : Slots r → Index) :
    HasDerivAt (fun t => transform (A t) (T t) v) (T' v) 0 := by
  apply (hasDerivAt_transform_zero A T T' hA hT h0 v).congr_deriv
  rw [hI, transform_identity]

end ProjectiveTwistorEinsteinGerms.FrameContraction
