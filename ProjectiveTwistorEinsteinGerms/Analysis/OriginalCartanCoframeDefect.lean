module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanColumnExtension
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPolynomialSectionBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeDefect

open FiniteCurvature OriginalCartanTransport OriginalCartanJointAnchor
open OriginalCartanColumnExtension DirectionalDerivatives
open OriginalActualCoefficientJacobiR1 OriginalPolynomialSectionBracket Filter
open scoped Topology BigOperators

/-- The SAME original structure coefficients, evaluated at the actual record. -/
def coefficientBracket (e : RecordPolynomial →ₐ[ℂ] ℂ) (u v : Column) : Column :=
  fun k => ∑ l : Fin 10, ∑ m : Fin 10, e (actualCoefficient l m k)*u l*v m

theorem coefficientBracket_basis_left (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (n : Fin 10) (v : Column) :
    coefficientBracket e (Pi.single n (1 : ℂ)) v = coefficientOperator n e v := by
  funext k
  simp [coefficientBracket,coefficientOperator_apply,Pi.single_apply]

theorem coefficientBracket_skew (e : RecordPolynomial →ₐ[ℂ] ℂ) (u v : Column) :
    coefficientBracket e v u = -coefficientBracket e u v := by
  funext k
  change (∑ l : Fin 10, ∑ m : Fin 10, e (actualCoefficient l m k)*v l*u m) =
    -(∑ l : Fin 10, ∑ m : Fin 10, e (actualCoefficient l m k)*u l*v m)
  calc
    _ = ∑ l : Fin 10, ∑ m : Fin 10, -(e (actualCoefficient l m k)*u l*v m) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      rw [coefficient_swap l m k,map_neg]
      ring
    _ = _ := by simp only [Finset.sum_neg_distrib]

/-- The evaluated original coefficient Jacobi, in the exact sign and index
order appearing in the old-old defect time derivative. -/
theorem evaluated_coefficient_Jacobi (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (n l m k : Fin 10) :
    e (direction n (actualCoefficient l m k)) -
      e (direction l (actualCoefficient n m k)) +
      e (direction m (actualCoefficient n l k)) +
      ∑ q : Fin 10, (e (actualCoefficient n q k)*e (actualCoefficient l m q) -
        e (actualCoefficient q m k)*e (actualCoefficient n l q) -
        e (actualCoefficient l q k)*e (actualCoefficient n m q)) = 0 := by
  have h : e (direction n (actualCoefficient l m k)) +
      e (direction l (actualCoefficient m n k)) +
      e (direction m (actualCoefficient n l k)) +
      ∑ q : Fin 10, (e (actualCoefficient l m q)*e (actualCoefficient n q k) +
        e (actualCoefficient m n q)*e (actualCoefficient l q k) +
        e (actualCoefficient n l q)*e (actualCoefficient m q k)) = 0 := by
    simpa only [direction,map_add,map_sum,map_mul,map_zero] using
      congrArg (fun p : RecordPolynomial => e p) (paper_coefficient_Jacobi n l m k)
  have hd : e (direction l (actualCoefficient m n k)) =
      -e (direction l (actualCoefficient n m k)) := by
    rw [coefficient_swap n m k,map_neg,map_neg]
  rw [hd] at h
  have hs : (∑ q : Fin 10, (e (actualCoefficient l m q)*e (actualCoefficient n q k) +
      e (actualCoefficient m n q)*e (actualCoefficient l q k) +
      e (actualCoefficient n l q)*e (actualCoefficient m q k))) =
      ∑ q : Fin 10, (e (actualCoefficient n q k)*e (actualCoefficient l m q) -
        e (actualCoefficient q m k)*e (actualCoefficient n l q) -
        e (actualCoefficient l q k)*e (actualCoefficient n m q)) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [coefficient_swap n m q,coefficient_swap q m k,map_neg,map_neg]
    ring
  rw [hs] at h
  simpa only [sub_eq_add_neg] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Actual coframe defect: genuine Frechet partials and original evaluated
structure coefficients, with the original PLUS bracket convention. -/
def defect {N : ℕ} (e : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E → Fin N → Column) (v : Fin N → E) (i j : Fin N) (y : E) : Column :=
  fun k => directional (v i) (fun w => a w j k) y -
    directional (v j) (fun w => a w i k) y + coefficientBracket (e y) (a y i) (a y j) k

theorem defect_skew {N : ℕ} (e : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E → Fin N → Column) (v : Fin N → E) (i j : Fin N) (y : E) :
    defect e a v j i y = -defect e a v i j y := by
  funext k
  change directional (v j) (fun w => a w i k) y -
    directional (v i) (fun w => a w j k) y + coefficientBracket (e y) (a y j) (a y i) k =
    -(directional (v i) (fun w => a w j k) y -
      directional (v j) (fun w => a w i k) y + coefficientBracket (e y) (a y i) (a y j) k)
  rw [coefficientBracket_skew]
  simp only [Pi.neg_apply]
  ring

theorem analyticAt_defect {N : ℕ} (e : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E → Fin N → Column) (v : Fin N → E) (i j : Fin N) (y : E)
    (he : ∀ p, AnalyticAt ℂ (fun w => e w p) y) (ha : AnalyticAt ℂ a y) :
    AnalyticAt ℂ (defect e a v i j) y := by
  have hc (s : Fin N) (k : Fin 10) : AnalyticAt ℂ (fun w => a w s k) y :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha s) k
  apply analyticAt_pi_iff.mpr
  intro k
  change AnalyticAt ℂ (fun w => directional (v i) (fun u => a u j k) w -
    directional (v j) (fun u => a u i k) w +
    ∑ l : Fin 10, ∑ m : Fin 10, e w (actualCoefficient l m k)*a w i l*a w j m) y
  apply ((analyticAt_directional (hc j k) (v i)).sub
    (analyticAt_directional (hc i k) (v j))).add
  apply Finset.univ.analyticAt_fun_sum
  intro l _
  apply Finset.univ.analyticAt_fun_sum
  intro m _
  exact ((he (actualCoefficient l m k)).mul (hc i l)).mul (hc j m)

/-- The actual initialized extension already forces every new-time/old
mixed defect to vanish. No coframe equation or faithful anchor is assumed. -/
theorem extension_mixed_defect_zero {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (h : ExtensionLaw n e b v q₀ a r) (i : Fin m) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    defect e a (extendedDirections v) (Fin.last m) i.castSucc y = 0 := by
  have hnew := h.2.2.1 y hy
  have hconst (k : Fin 10) : (fun w : E × ℂ => a w (Fin.last m) k) =ᶠ[𝓝 y]
      (fun _ => (Pi.single n (1 : ℂ) : Column) k) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy)
      (fun w hw => congrFun (h.2.2.1 w hw) k)
  funext k
  have ha : AnalyticAt ℂ (fun w => a w i.castSucc k) y :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.1 y hy) i.castSucc) k
  have htime := time_slice_hasDerivAt (fun w => a w i.castSucc k) y ha
  have hode := (ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt y.2
    (h.2.2.2.1 i y hy)
  have ht : directional ((0 : E), (1 : ℂ)) (fun w => a w i.castSucc k) y =
      -(coefficientOperator n (e y) (a y i.castSucc)) k := by
    have hh := htime.unique hode
    simpa only [coefficientOperator_apply,ContinuousLinearMap.proj_apply] using hh
  have hp : directional (v i, (0 : ℂ)) (fun w => a w (Fin.last m) k) y = 0 := by
    unfold directional
    rw [(hconst k).fderiv_eq (𝕜 := ℂ)]
    simp
  simp only [defect,extendedDirections,Fin.snoc_last,Fin.snoc_castSucc,Pi.zero_apply]
  rw [ht,hp,hnew,coefficientBracket_basis_left]
  simp

theorem extension_old_new_defect_zero {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (h : ExtensionLaw n e b v q₀ a r) (i : Fin m) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    defect e a (extendedDirections v) i.castSucc (Fin.last m) y = 0 := by
  rw [defect_skew,extension_mixed_defect_zero n e b v q₀ a r h i y hy,neg_zero]

end ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeDefect
