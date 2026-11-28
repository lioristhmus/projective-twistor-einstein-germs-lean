module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanDefectJacobiContraction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeODE

open FiniteCurvature OriginalCartanTransport OriginalCartanJointAnchor
open OriginalCartanColumnExtension OriginalCartanCoframeDefect
open OriginalCartanDefectJacobiContraction OriginalActualCoefficientJacobiR1
open DirectionalDerivatives Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem directional_sum {N : ℕ} (f : Fin N → E → ℂ) (x v : E)
    (hf : ∀ i, DifferentiableAt ℂ (f i) x) :
    directional v (fun y => ∑ i, f i y) x = ∑ i, directional v (f i) x := by
  unfold directional
  rw [fderiv_fun_sum (fun i _ => hf i)]
  simp only [sum_apply]

private theorem directional_mul (f g : E → ℂ) (x v : E)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    directional v (fun y => f y*g y) x =
      directional v f x*g x+f x*directional v g x := by
  unfold directional
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

/-- The last actual anchor and literal new basis column supply the original
polynomial time ODE; no independent flow derivative is assumed. -/
theorem extension_time_hasDerivAt {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r) (p : RecordPolynomial) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    HasDerivAt (fun z : ℂ => e (y.1, z) p) (e y (direction n p)) y.2 := by
  apply (time_slice_hasDerivAt (fun w => e w p) y (he p y hy)).congr_deriv
  have hc := h.2.2.2.2 y hy (Fin.last m) p
  rw [h.2.2.1 y hy] at hc
  simpa [extendedDirections,Pi.single_apply] using hc

theorem old_column_hasDerivAt {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (h : ExtensionLaw n e b v q₀ a r) (i : Fin m) (k : Fin 10) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    HasDerivAt (fun z => a (y.1, z) i.castSucc k)
      (-(coefficientOperator n (e y) (a y i.castSucc)) k) y.2 := by
  have hd := (ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt y.2
    (h.2.2.2.1 i y hy)
  simpa only [Function.comp_def,ContinuousLinearMap.proj_apply,coefficientOperator_apply] using! hd

/-- Actual old-direction derivative of C_n a_j. Every coefficient partial
comes from the SAME all-polynomial anchor. -/
theorem operator_column_directional {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r) (i j : Fin m) (k : Fin 10) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    directional (v i, (0 : ℂ))
      (fun w => coefficientOperator n (e w) (a w j.castSucc) k) y =
      operatorVariation n (e y) (a y i.castSucc) (a y j.castSucc) k+
      coefficientOperator n (e y)
        (fun l => directional (v i, (0 : ℂ)) (fun w => a w j.castSucc l) y) k := by
  have ha (l : Fin 10) : AnalyticAt ℂ (fun w => a w j.castSucc l) y :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.1 y hy) j.castSucc) l
  have hc (l : Fin 10) : directional (v i, (0 : ℂ))
      (fun w => e w (actualCoefficient n l k)) y =
      ∑ p : Fin 10, a y i.castSucc p*e y (direction p (actualCoefficient n l k)) := by
    simpa only [extendedDirections,Fin.snoc_castSucc] using
      h.2.2.2.2 y hy i.castSucc (actualCoefficient n l k)
  simp only [coefficientOperator_apply]
  rw [directional_sum (fun l w => e w (actualCoefficient n l k)*a w j.castSucc l) y
    (v i, (0 : ℂ)) (fun l => (he _ y hy).differentiableAt.mul (ha l).differentiableAt)]
  calc
    _ = ∑ l : Fin 10, ((∑ p : Fin 10, a y i.castSucc p*
        e y (direction p (actualCoefficient n l k)))*a y j.castSucc l+
        e y (actualCoefficient n l k)*
          directional (v i, (0 : ℂ)) (fun w => a w j.castSucc l) y) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [directional_mul _ _ y (v i, (0 : ℂ))
        (he _ y hy).differentiableAt (ha l).differentiableAt,hc l]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      rfl

/-- Genuine mixed Frechet commutation differentiates each old partial;
the right side is computed from actual anchors and the initialized ODE. -/
theorem old_partial_hasDerivAt {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r) (i j : Fin m) (k : Fin 10) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    HasDerivAt (fun z => directional (v i, (0 : ℂ))
        (fun w => a w j.castSucc k) (y.1, z))
      (-(operatorVariation n (e y) (a y i.castSucc) (a y j.castSucc) k+
        coefficientOperator n (e y)
          (fun l => directional (v i, (0 : ℂ)) (fun w => a w j.castSucc l) y) k)) y.2 := by
  have ha : AnalyticAt ℂ (fun w => a w j.castSucc k) y :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.1 y hy) j.castSucc) k
  have ht : ∀ᶠ w in 𝓝 y, HasDerivAt (fun z => a (w.1, z) j.castSucc k)
      (-(coefficientOperator n (e w) (a w j.castSucc)) k) w.2 :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy)
      (fun w hw => old_column_hasDerivAt n e b v q₀ a r h j k w hw)
  have hd := parameter_time_interchange (fun w => a w j.castSucc k)
    (fun w => -(coefficientOperator n (e w) (a w j.castSucc)) k) y (v i) ha ht
  apply hd.congr_deriv
  unfold directional
  rw [fderiv_fun_neg]
  simp only [neg_apply]
  exact congrArg Neg.neg (operator_column_directional n e b v q₀ a r he h i j k y hy)

/-- Actual product/sum differentiation of the quadratic original bracket. -/
theorem bracket_hasDerivAt {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r) (i j : Fin m) (k : Fin 10) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    HasDerivAt (fun z => coefficientBracket (e (y.1, z))
        (a (y.1, z) i.castSucc) (a (y.1, z) j.castSucc) k)
      (bracketVariation n (e y) (a y i.castSucc) (a y j.castSucc) k-
        coefficientBracket (e y) (coefficientOperator n (e y) (a y i.castSucc))
          (a y j.castSucc) k-
        coefficientBracket (e y) (a y i.castSucc)
          (coefficientOperator n (e y) (a y j.castSucc)) k) y.2 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
      ((extension_time_hasDerivAt n e b v q₀ a r he h (actualCoefficient l s k) y hy).mul
        (old_column_hasDerivAt n e b v q₀ a r h i l y hy)).mul
          (old_column_hasDerivAt n e b v q₀ a r h j s y hy)))
  simp only [Pi.mul_apply,Prod.eta] at hd
  apply hd.congr_deriv
  calc
    _ = ∑ l : Fin 10, ∑ s : Fin 10,
        (e y (direction n (actualCoefficient l s k))*a y i.castSucc l*a y j.castSucc s-
          e y (actualCoefficient l s k)*
            coefficientOperator n (e y) (a y i.castSucc) l*a y j.castSucc s-
          e y (actualCoefficient l s k)*a y i.castSucc l*
            coefficientOperator n (e y) (a y j.castSucc) s) := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by simp only [bracketVariation,coefficientBracket,Finset.sum_sub_distrib]

/-- The actual old-old coframe defect obeys the paper's initialized
homogeneous time ODE. Analyticity, mixed-partial exchange and Jacobi are
derived from the original data, not supplied as defect-ODE premises. -/
theorem old_defect_hasDerivAt {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r) (i j : Fin m) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) :
    HasDerivAt (fun z => defect e a (extendedDirections v) i.castSucc j.castSucc (y.1, z))
      (-(coefficientOperator n (e y)
        (defect e a (extendedDirections v) i.castSucc j.castSucc y))) y.2 := by
  have hscalar (k : Fin 10) :
      HasDerivAt (fun z => defect e a (extendedDirections v) i.castSucc j.castSucc (y.1, z) k)
        (-(coefficientOperator n (e y)
          (defect e a (extendedDirections v) i.castSucc j.castSucc y)) k) y.2 := by
    let p : Column := fun l => directional (v i, (0 : ℂ)) (fun w => a w j.castSucc l) y
    let q : Column := fun l => directional (v j, (0 : ℂ)) (fun w => a w i.castSucc l) y
    have hlin : coefficientOperator n (e y)
        (defect e a (extendedDirections v) i.castSucc j.castSucc y) =
        coefficientOperator n (e y) p-coefficientOperator n (e y) q+
          coefficientOperator n (e y) (coefficientBracket (e y) (a y i.castSucc) (a y j.castSucc)) := by
      have hdef : defect e a (extendedDirections v) i.castSucc j.castSucc y =
          p-q+coefficientBracket (e y) (a y i.castSucc) (a y j.castSucc) := by
        funext l
        simp only [defect,extendedDirections,Fin.snoc_castSucc,Pi.add_apply,Pi.sub_apply,p,q]
      rw [hdef,map_add,map_sub]
    have hJ := congrFun (original_Jacobi_contraction n (e y) (a y i.castSucc) (a y j.castSucc)) k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at hJ
    have hd := ((old_partial_hasDerivAt n e b v q₀ a r he h i j k y hy).sub
      (old_partial_hasDerivAt n e b v q₀ a r he h j i k y hy)).add
        (bracket_hasDerivAt n e b v q₀ a r he h i j k y hy)
    have hvalue :
        -(operatorVariation n (e y) (a y i.castSucc) (a y j.castSucc) k+
          coefficientOperator n (e y) p k)-
        (-(operatorVariation n (e y) (a y j.castSucc) (a y i.castSucc) k+
          coefficientOperator n (e y) q k))+
        (bracketVariation n (e y) (a y i.castSucc) (a y j.castSucc) k-
          coefficientBracket (e y) (coefficientOperator n (e y) (a y i.castSucc))
            (a y j.castSucc) k-
          coefficientBracket (e y) (a y i.castSucc)
            (coefficientOperator n (e y) (a y j.castSucc)) k) =
        -(coefficientOperator n (e y)
        (defect e a (extendedDirections v) i.castSucc j.castSucc y)) k := by
      rw [hlin]
      simp only [Pi.add_apply,Pi.sub_apply]
      linear_combination hJ
    simpa only [defect,extendedDirections,Fin.snoc_castSucc,Pi.add_apply,Pi.sub_apply]
      using! hd.congr_deriv hvalue
  have hF := analyticAt_defect e a (extendedDirections v) i.castSucc j.castSucc y
    (fun p => he p y hy) (h.1 y hy)
  have hl : HasDerivAt (fun z : ℂ => (y.1, z)) ((0 : E), (1 : ℂ)) y.2 := by
    simpa using ((hasDerivAt_const y.2 y.1).hasFDerivAt.prodMk
      (hasDerivAt_id y.2).hasFDerivAt).hasDerivAt
  have hd := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y.2 hl (Prod.eta y)
  apply hd.congr_deriv
  funext k
  have hk := (ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt y.2 hd
  simpa only [ContinuousLinearMap.proj_apply,neg_apply] using! hk.unique (hscalar k)

end ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeODE
