module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteSeriesInputs
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalFiniteSeriesNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteSeriesRecurrence

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedPaperExpansion ActualGroupedAnalyticRecordSpace ActualGroupedCoefficientAnalytic
open ActualOriginalLeadingFamily OriginalTimeCoefficientInputAnalytic OriginalCoefficientOperatorNorms
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open ActualOriginalFiniteFieldAnalytic
open FiniteSeriesNormCalculus DirectionalFiniteSeriesNorm OriginalFiniteSeriesInputs
open scoped BigOperators

def leadingOneSlot (r : ℕ) : NormedOperator (EuclideanSpace ℂ Index)
    (ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Fiber (r+1)) (Fiber r)) :=
  (continuousMultilinearCurryFin1 ℂ (Fiber (r+1)) (Fiber r)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (normedLeadingDirection r)

theorem leadingOneSlot_apply (r : ℕ) (a : EuclideanSpace ℂ Index) (v : Fin 1 → Fiber (r+1)) :
    leadingOneSlot r a v = fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm (v 0))) := rfl

theorem leadingOneSlot_norm_le_one (r : ℕ) : ‖leadingOneSlot r‖ ≤ 1 := by
  refine (leadingOneSlot r).opNorm_le_bound zero_le_one ?_
  intro a
  change ‖(continuousMultilinearCurryFin1 ℂ (Fiber (r+1)) (Fiber r)).symm
    (normedLeadingDirection r a)‖ ≤ 1*‖a‖
  rw [(continuousMultilinearCurryFin1 ℂ (Fiber (r+1)) (Fiber r)).symm.norm_map]
  exact ((normedLeadingDirection r).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (leading_direction_norm_le_one r) (norm_nonneg a))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coefficient one is preserved;the factorial ratio is exactly r+1. -/
theorem leading_hasBound (r : ℕ) (a : E → EuclideanSpace ℂ Index)
    (V : E → GroupedInput (r+1)) (A B : ℝ)
    (ha : HasBound (𝕜 := ℂ) a A)
    (hV : HasBound (𝕜 := ℂ) (fun x => fiberEquiv (r+1) (V x)) ((r+1).factorial*B)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv r (leadingAt (a x) r (V x)))
      (r.factorial*(A*((r+1 : ℕ) : ℝ)*B)) := by
  have h := hasBound_directional_of_norm_le (leadingOneSlot r) a
    (fun _ : Fin 1 => fun x => fiberEquiv (r+1) (V x)) A
    (fun _ : Fin 1 => ((r+1).factorial : ℝ)*B) 1 (leadingOneSlot_norm_le_one r) ha (fun _ => hV)
  have he : (fun x => leadingOneSlot r (a x) (fun _ => fiberEquiv (r+1) (V x))) =
      fun x => fiberEquiv r (leadingAt (a x) r (V x)) := by
    funext x
    rw [leadingOneSlot_apply,LinearEquiv.symm_apply_apply]
  rw [he] at h
  have hf : ((r+1).factorial : ℝ) = ((r+1 : ℕ) : ℝ)*(r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ r
  have hb : 1*A*(∏ _ : Fin 1, ((r+1).factorial : ℝ)*B) =
      (r.factorial : ℝ)*(A*((r+1 : ℕ) : ℝ)*B) := by
    rw [Fin.prod_univ_one,hf]
    ring
  rw [hb] at h
  exact h

/-- Actual original coefficient values,with separate typed input budgets. -/
theorem coefficient_hasBound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : E → EuclideanSpace ℂ Index)
    (V : ∀ i, E → GroupedInput (j i)) (A : ℝ) (B : Fin d → ℝ)
    (ha : HasBound (𝕜 := ℂ) a A)
    (hV : ∀ i, HasBound (𝕜 := ℂ) (fun x => fiberEquiv (j i) (V i x)) (B i)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv (r+1)
      (groupedCoefficient j (r+1) (a x) (fun i => V i x))) (groupedBudget j r*A*∏ i, B i) := by
  have h := hasBound_directional_of_norm_le (normedOriginalCoefficientDirection j r hd hw) a
    (fun i x => fiberEquiv (j i) (V i x)) A B (groupedBudget j r)
    (original_coefficient_direction_norm_le j r hd hw) ha hV
  convert h using 1
  funext x
  change fiberEquiv (r+1) (groupedCoefficient j (r+1) (a x) (fun i => V i x)) =
    fiberCoefficient j r hd hw (a x) (fun i => fiberEquiv (j i) (V i x))
  rw [fiberCoefficient_apply]
  simp only [LinearEquiv.symm_apply_apply]

theorem coefficient_factorial_hasBound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : E → EuclideanSpace ℂ Index)
    (V : ∀ i, E → GroupedInput (j i)) (A : ℝ) (b : Fin d → ℝ)
    (ha : HasBound (𝕜 := ℂ) a A)
    (hV : ∀ i, HasBound (𝕜 := ℂ) (fun x => fiberEquiv (j i) (V i x)) ((j i).factorial*b i)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv (r+1)
      (groupedCoefficient j (r+1) (a x) (fun i => V i x)))
      ((r+1).factorial*(groupedA*groupedB^(d-2)*((r+1 : ℕ) : ℝ)*A*∏ i, b i)) := by
  have h := coefficient_hasBound j r hd hw a V A (fun i => (j i).factorial*b i) ha hV
  have hb : groupedBudget j r*A*(∏ i, ((j i).factorial : ℝ)*b i) =
      ((r+1).factorial : ℝ)*(groupedA*groupedB^(d-2)*((r+1 : ℕ) : ℝ)*A*∏ i, b i) := by
    rw [Finset.prod_mul_distrib]
    change groupedBudget j r*A*(orderFactorial j*∏ i, b i) = _
    unfold groupedBudget
    field_simp [(orderFactorial_pos j).ne']
  rw [hb] at h
  exact h

theorem time_coefficient_hasBound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : E → EuclideanSpace ℂ Index)
    (T : E → ℕ → Family) (A : ℝ) (f : ℕ → ℕ → ℝ) (k : ℕ)
    (ha : HasBound (𝕜 := ℂ) a A)
    (hT : ∀ n, n ≤ k → ∀ q,
      HasBound (𝕜 := ℂ) (fun x => fiberEquiv q (T x n q)) (q.factorial*f n q)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv (r+1) (timeCoefficient j (r+1) (a x) (T x) k))
      ((r+1).factorial*(groupedA*groupedB^(d-2)*((r+1 : ℕ) : ℝ)*A*scalarCoefficient j f k)) := by
  have h := hasBound_finset_sum (allocations d k)
    (fun ell x => fiberEquiv (r+1) (groupedCoefficient j (r+1) (a x) (fun i => T x (ell i) (j i))))
    (fun ell => ((r+1).factorial : ℝ)*(groupedA*groupedB^(d-2)*((r+1 : ℕ) : ℝ)*A*∏ i, f (ell i) (j i)))
    (fun ell hell => coefficient_factorial_hasBound j r hd hw a
      (fun i x => T x (ell i) (j i)) A (fun i => f (ell i) (j i)) ha
      (fun i => hT (ell i) (allocation_le ell hell i) (j i)))
  simpa only [timeCoefficient,map_sum,scalarCoefficient,Finset.mul_sum] using! h

/-- The original paperSupport is bounded by the SAME full ordered scalar support. -/
theorem nonlinear_hasBound (r k : ℕ) (a : E → EuclideanSpace ℂ Index)
    (T : E → ℕ → Family) (A : ℝ) (f : ℕ → ℕ → ℝ) (hA : 0 ≤ A)
    (hf : ∀ n q, 0 ≤ f n q) (ha : HasBound (𝕜 := ℂ) a A)
    (hT : ∀ n, n ≤ k → ∀ q,
      HasBound (𝕜 := ℂ) (fun x => fiberEquiv q (T x n q)) (q.factorial*f n q)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv r (nonlinearTimeCoefficient (a x) (T x) k r))
      (r.factorial*nonlinearScalarCoefficient A f k r) := by
  classical
  cases r with
  | zero =>
    simpa only [nonlinearTimeCoefficient,paperSupport_zero,Finset.sum_empty,map_zero,
      nonlinearScalarCoefficient,fullSupport_zero,Finset.sum_empty,mul_zero] using
      (hasBound_zero (𝕜 := ℂ) (E := E) (F := Fiber 0))
  | succ r =>
    let b : List ℕ → ℝ := fun v => ((r+1).factorial : ℝ)*
      (groupedA*groupedB^(v.length-2)*((r+1 : ℕ) : ℝ)*A*
        scalarCoefficient (fun i : Fin v.length => v.get i) f k)
    have h := hasBound_finset_sum (paperSupport (r+1))
      (fun v x => fiberEquiv (r+1) (timeCoefficient (fun i : Fin v.length => v.get i)
        (r+1) (a x) (T x) k)) b (fun v hv =>
          time_coefficient_hasBound (fun i : Fin v.length => v.get i) r
            (paperSupport_orders (r+1) v hv).1 (paperSupport_orders (r+1) v hv).2 a T A f k ha hT)
    have hb : (∑ v ∈ paperSupport (r+1), b v) ≤
        ((r+1).factorial : ℝ)*nonlinearScalarCoefficient A f k (r+1) := by
      rw [nonlinearScalarCoefficient,Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg (paperSupport_subset_fullSupport (r+1))
      intro v _ _
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg groupedA_pos.le (pow_nonneg groupedB_pos.le _))
          (Nat.cast_nonneg _)) hA) (scalarCoefficient_nonneg _ f k hf))
    have h' := hasBound_mono h hb
    simpa only [nonlinearTimeCoefficient,map_sum] using! h'

theorem horizontal_hasBound (r k : ℕ) (a : E → EuclideanSpace ℂ Index)
    (T : E → ℕ → Family) (A : ℝ) (f : ℕ → ℕ → ℝ) (hA : 0 ≤ A)
    (hf : ∀ n q, 0 ≤ f n q) (ha : HasBound (𝕜 := ℂ) a A)
    (hT : ∀ n, n ≤ k → ∀ q,
      HasBound (𝕜 := ℂ) (fun x => fiberEquiv q (T x n q)) (q.factorial*f n q)) :
    HasBound (𝕜 := ℂ) (fun x => fiberEquiv r (horizontalTimeCoefficient (a x) (T x) k r))
      (r.factorial*scalarRhs A f k r) := by
  have h := hasBound_add (leading_hasBound r a (fun x => T x k (r+1)) A (f k (r+1)) ha
    (hT k le_rfl (r+1))) (nonlinear_hasBound r k a T A f hA hf ha hT)
  simpa only [horizontalTimeCoefficient,map_add,scalarRhs,mul_add] using! h

/-- ALL time/rank orders of the SAME scaled original recurrence have constructive global witnesses. -/
theorem tensor_coefficient_hasBound (R A M : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (k r : ℕ) :
    HasBound (𝕜 := ℂ) (fun p : Parameter R => fiberEquiv r
      (tensorCoefficients ((A : ℂ) • p.1.2) (toFamily R ((M : ℂ) • p.1.1)) k r))
      (r.factorial*scalarCoefficients A M R k r) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    cases k with
    | zero =>
      have h := initial_hasBound R M hR hM r
      have hb : M*((r.factorial : ℝ)/R^r) = (r.factorial : ℝ)*(M/R^r) := by ring
      simpa only [tensorCoefficients_zero,scalarCoefficients_zero,hb] using! h
    | succ k =>
      have hh := horizontal_hasBound r k (fun p : Parameter R => (A : ℂ) • p.1.2)
        (fun p => tensorCoefficients ((A : ℂ) • p.1.2) (toFamily R ((M : ℂ) • p.1.1)))
        A (scalarCoefficients A M R) hA (scalarCoefficients_nonneg A M R hA hM hR.le)
        (direction_hasBound R A hA) (fun n hn q => ih n (by omega) q)
      have h := hasBound_smul hh (((k+1 : ℕ) : ℂ)⁻¹)
      have hb : ‖((k+1 : ℕ) : ℂ)⁻¹‖*((r.factorial : ℝ)*scalarRhs A (scalarCoefficients A M R) k r) =
          (r.factorial : ℝ)*scalarCoefficients A M R (k+1) r := by
        rw [norm_inv,Complex.norm_natCast,scalarCoefficients_succ]
        ring
      simpa only [tensorCoefficients_succ,map_smul,hb] using! h

end ProjectiveTwistorEinsteinGerms.OriginalFiniteSeriesRecurrence
