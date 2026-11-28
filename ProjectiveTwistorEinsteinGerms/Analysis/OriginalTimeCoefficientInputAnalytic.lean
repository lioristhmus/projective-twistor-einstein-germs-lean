module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalFlow
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedCoefficientAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalLeadingAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTimeCoefficientInputAnalytic

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedPaperExpansion ActualGroupedAnalyticRecordSpace ActualGroupedCoefficientAnalytic
open ActualOriginalLeadingFamily ActualOriginalLeadingAnalytic ActualOriginalFiniteFieldAnalytic
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open scoped BigOperators

def leadingFiberLinear (r : ℕ) (a : EuclideanSpace ℂ Index) : Fiber (r+1) →ₗ[ℂ] Fiber r where
  toFun V := fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm V))
  map_add' V W := by simp only [map_add,leadingAt_add_input]
  map_smul' c V := by simp only [map_smul,leadingAt_smul_input,RingHom.id_apply]

def leadingFiber (r : ℕ) (a : EuclideanSpace ℂ Index) : Fiber (r+1) →L[ℂ] Fiber r :=
  (leadingFiberLinear r a).toContinuousLinearMap

def leadingFiberDirectionLinear (r : ℕ) :
    EuclideanSpace ℂ Index →ₗ[ℂ] (Fiber (r+1) →L[ℂ] Fiber r) where
  toFun := leadingFiber r
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro V
    change fiberEquiv r (leadingAt (a+b) r ((fiberEquiv (r+1)).symm V)) =
      fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm V)) +
        fiberEquiv r (leadingAt b r ((fiberEquiv (r+1)).symm V))
    rw [leadingAt_add_direction,map_add]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro V
    change fiberEquiv r (leadingAt (c • a) r ((fiberEquiv (r+1)).symm V)) =
      c • fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm V))
    rw [leadingAt_smul_direction,map_smul]

def leadingFiberDirection (r : ℕ) :
    EuclideanSpace ℂ Index →L[ℂ] (Fiber (r+1) →L[ℂ] Fiber r) :=
  (leadingFiberDirectionLinear r).toContinuousLinearMap

theorem leadingFiberDirection_apply (r : ℕ) (a : EuclideanSpace ℂ Index) (V : Fiber (r+1)) :
    leadingFiberDirection r a V = fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm V)) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem leading_composition_analyticAt (r : ℕ) (a : E → EuclideanSpace ℂ Index)
    (V : E → GroupedInput (r+1)) (x : E) (ha : AnalyticAt ℂ a x)
    (hV : AnalyticAt ℂ (fun q => fiberEquiv (r+1) (V q)) x) :
    AnalyticAt ℂ (fun q => fiberEquiv r (leadingAt (a q) r (V q))) x := by
  have h := AnalyticAt.comp
    (f := fun q : E => (a q,fiberEquiv (r+1) (V q)))
    (g := fun w : EuclideanSpace ℂ Index × Fiber (r+1) => leadingFiberDirection r w.1 w.2)
    ((leadingFiberDirection r).analyticAt_bilinear (a x,fiberEquiv (r+1) (V x))) (ha.prod hV)
  convert h using 1
  funext q
  simp only [Function.comp_def,leadingFiberDirection_apply,LinearEquiv.symm_apply_apply]

theorem coefficient_composition_analyticAt {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : E → EuclideanSpace ℂ Index)
    (V : ∀ i, E → GroupedInput (j i)) (x : E) (ha : AnalyticAt ℂ a x)
    (hV : ∀ i, AnalyticAt ℂ (fun q => fiberEquiv (j i) (V i q)) x) :
    AnalyticAt ℂ (fun q => fiberEquiv (r+1) (groupedCoefficient j (r+1) (a q) (fun i => V i q))) x := by
  have h := (fiberCoefficientDirection j r hd hw).analyticAt_uncurry_of_multilinear.comp
    (ha.prod (AnalyticAt.pi hV))
  convert h using 1
  funext q
  change fiberEquiv (r+1) (groupedCoefficient j (r+1) (a q) (fun i => V i q)) =
    fiberCoefficient j r hd hw (a q) (fun i => fiberEquiv (j i) (V i q))
  rw [fiberCoefficient_apply]
  simp only [LinearEquiv.symm_apply_apply]

/-- The SAME finite ordered nonlinear recurrence preserves joint analytic coefficients. -/
theorem nonlinear_time_analyticAt (r k : ℕ) (a : E → EuclideanSpace ℂ Index)
    (T : E → ℕ → Family) (x : E) (ha : AnalyticAt ℂ a x)
    (hT : ∀ n, n ≤ k → ∀ j, AnalyticAt ℂ (fun q => fiberEquiv j (T q n j)) x) :
    AnalyticAt ℂ (fun q => fiberEquiv r (nonlinearTimeCoefficient (a q) (T q) k r)) x := by
  classical
  cases r with
  | zero =>
    have he : (fun q => fiberEquiv 0 (nonlinearTimeCoefficient (a q) (T q) k 0)) = fun _ => 0 := by
      funext q
      simp only [nonlinearTimeCoefficient,paperSupport_zero,Finset.sum_empty,map_zero]
    rw [he]
    exact analyticAt_const
  | succ r =>
    have he : (fun q => fiberEquiv (r+1) (nonlinearTimeCoefficient (a q) (T q) k (r+1))) =
        fun q => ∑ v ∈ paperSupport (r+1), ∑ ell ∈ allocations v.length k,
          fiberEquiv (r+1) (groupedCoefficient (fun i : Fin v.length => v.get i) (r+1)
            (a q) (fun i => T q (ell i) (v.get i))) := by
      funext q
      simp only [nonlinearTimeCoefficient,timeCoefficient,map_sum]
    rw [he]
    apply Finset.analyticAt_fun_sum
    intro v hv
    apply Finset.analyticAt_fun_sum
    intro ell hell
    have hvw := paperSupport_orders (r+1) v hv
    exact coefficient_composition_analyticAt (fun i : Fin v.length => v.get i) r hvw.1 hvw.2
      a (fun i q => T q (ell i) (v.get i)) x ha
      (fun i => hT (ell i) (allocation_le ell hell i) (v.get i))

/-- ALL time coefficients,ALL native ranks,actual Banach initial records and direction. -/
theorem tensor_coefficient_input_analyticAt (R : ℝ) (k r : ℕ)
    (p : Record R × EuclideanSpace ℂ Index) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
      fiberEquiv r (tensorCoefficients q.2 (toFamily R q.1) k r)) p := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    cases k with
    | zero =>
      have he : (fun q : Record R × EuclideanSpace ℂ Index =>
          fiberEquiv r (tensorCoefficients q.2 (toFamily R q.1) 0 r)) =
          fun q => fiberCoordinate R r q.1 := by
        funext q
        rw [tensorCoefficients_zero,← fiberCoordinate_decode R r q.1,LinearEquiv.apply_symm_apply]
      rw [he]
      exact ((fiberCoordinate R r).analyticAt p.1).comp analyticAt_fst
    | succ k =>
      have hlead := leading_composition_analyticAt r (fun q : Record R × EuclideanSpace ℂ Index => q.2)
        (fun q => tensorCoefficients q.2 (toFamily R q.1) k (r+1)) p analyticAt_snd
        (ih k (by omega) (r+1))
      have hnon := nonlinear_time_analyticAt r k (fun q : Record R × EuclideanSpace ℂ Index => q.2)
        (fun q => tensorCoefficients q.2 (toFamily R q.1)) p analyticAt_snd
        (fun n hn j => ih n (by omega) j)
      have h := (hlead.add hnon).const_smul (c := (((k+1 : ℕ) : ℂ)⁻¹))
      convert h using 1
      funext q
      simp only [tensorCoefficients_succ,horizontalTimeCoefficient,map_smul,map_add,
        Pi.smul_apply,Pi.add_apply]

theorem tensor_coefficient_input_analyticOnNhd (R : ℝ) (k r : ℕ) :
    AnalyticOnNhd ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
      fiberEquiv r (tensorCoefficients q.2 (toFamily R q.1) k r)) Set.univ :=
  fun p _ => tensor_coefficient_input_analyticAt R k r p

end ProjectiveTwistorEinsteinGerms.OriginalTimeCoefficientInputAnalytic
