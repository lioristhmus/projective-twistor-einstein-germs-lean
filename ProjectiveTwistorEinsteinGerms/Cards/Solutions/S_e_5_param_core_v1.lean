module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_param_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_complete_fiber_splitting
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Proof of Theorem E.1 (Stage 4b): §E.5 Holomorphic Parameter Families Core,
# Generalized Uniform Coboundary Core, and `JetCongruent N` Compatibility
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open ActualCoordinateCalculus
open scoped BigOperators Matrix Topology

private theorem e5p_two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem e5p_clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ L₂ : E →L[ℂ] F) (v : E) :
    (L₁ + L₂) v = L₁ v + L₂ v := rfl

private theorem e5p_clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (L : E →L[ℂ] F) (v : E) :
    (c • L) v = c • L v := rfl

private theorem e5p_frameVec_apply (E : Point → Matrix Index Index ℂ) (x : Point)
    (A A' : SpinIndex) (m : Index) :
    e1FrameVec E x A A' m = E x m (A, A') := by
  unfold e1FrameVec
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (A, A')]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem e5p_ci_add {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z => f z + g z) c R := hf.add hg

private theorem e5p_hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
  have h := Complex.ofRealCLM.hasDerivAt (x := s)
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun t : ℝ => (t : ℂ) := funext Complex.ofRealCLM_apply
  rw [heq] at h
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h

private theorem e5p_alphaFree_norm_le (a : Bool) (x : Point) : ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem e5p_alphaFree_section_opp (z : Fin 3 → ℂ) :
    e1AlphaFree true (e1AlphaSection false z).1 = ![z 0, z 1] := by
  funext A
  fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]

private theorem e5p_alphaFree_section_self (a : Bool) (z : Fin 3 → ℂ) :
    e1AlphaFree a (e1AlphaSection a z).1 = 0 := by
  funext A
  cases a <;> fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaV, e1AlphaSection, e1AlphaMkPoint]

private theorem e5p_smul_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {R : ℝ} (hx : x ∈ ball (0 : E) R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • x ∈ ball (0 : E) R := by
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < R := hx'

private theorem e5p_contAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {x : X} (hg : ContinuousAt g x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousAt (fun y => f (g y)) x := by
  have h : ContinuousAt (f ∘ g) x := hf.comp hg
  exact h

private theorem e5p_diffAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : DifferentiableAt ℂ g x)
    {f : F → G} (hf : DifferentiableAt ℂ f (g x)) :
    DifferentiableAt ℂ (fun y => f (g y)) x := by
  have h : DifferentiableAt ℂ (f ∘ g) x := hf.comp x hg
  exact h

private theorem e5p_hasFDerivAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {g' : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g g' x)
    {f : F → G} {f' : F →L[ℂ] G} (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (fun y => f (g y)) (f'.comp g') x := by
  have h : HasFDerivAt (f ∘ g) (f'.comp g') x := hf.comp x hg
  exact h

private theorem e5p_analyticAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    {f : F → G} (hf : AnalyticAt ℂ f (g x)) :
    AnalyticAt ℂ (fun y => f (g y)) x := by
  have h : AnalyticAt ℂ (f ∘ g) x := hf.comp hg
  exact h

private theorem e5p_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have h1 : AnalyticAt ℂ ((ContinuousLinearMap.inl ℂ F G) ∘ f) a :=
    ((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf
  have h2 : AnalyticAt ℂ ((ContinuousLinearMap.inr ℂ F G) ∘ g) a :=
    ((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg
  have heq : (fun x => (f x, g x)) =
      ((ContinuousLinearMap.inl ℂ F G ∘ f) + (ContinuousLinearMap.inr ℂ F G ∘ g)) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact h1.add h2

private theorem e5p_analyticAt_left {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun u => f (u, y)) x := by
  have hg : AnalyticAt ℂ (fun u : E₁ => (u, y)) x :=
    e5p_analyticAt_prodMk (analyticAt_id (𝕜 := ℂ)) analyticAt_const
  exact e5p_analyticAt_comp hg hf

private theorem e5p_analyticAt_right {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun v => f (x, v)) y := by
  have hg : AnalyticAt ℂ (fun v : E₂ => (x, v)) y :=
    e5p_analyticAt_prodMk analyticAt_const (analyticAt_id (𝕜 := ℂ))
  exact e5p_analyticAt_comp hg hf

private theorem e5p_diffAt_right {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℂ f (x, y)) :
    DifferentiableAt ℂ (fun v => f (x, v)) y := by
  have hg : DifferentiableAt ℂ (fun v : E₂ => (x, v)) y :=
    (differentiableAt_const x).prodMk (differentiableAt_id (x := y))
  exact e5p_diffAt_comp hg hf

private theorem e5p_alphaPiUp_eq (a : Bool) (ζ : ℂ) :
    e1AlphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    e1AlphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;> simp [e1AlphaPiUp, e1AlphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem e5p_analyticAt_alphaPiUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (a : Bool) (B' : SpinIndex) :
    AnalyticAt ℂ (fun r => e1AlphaPiUp a (f r) B') x := by
  have h0 : (fun r => e1AlphaPiUp a (f r) B') =
      if a then (if B' = 0 then fun _ => (-1 : ℂ) else f)
      else (if B' = 0 then fun r => -f r else fun _ => (1 : ℂ)) := by
    funext r
    cases a <;> fin_cases B'
    · simpa using (e5p_alphaPiUp_eq false (f r)).1
    · simpa using (e5p_alphaPiUp_eq false (f r)).2
    · simpa using (e5p_alphaPiUp_eq true (f r)).1
    · simpa using (e5p_alphaPiUp_eq true (f r)).2
  rw [h0]
  split_ifs <;> first | exact analyticAt_const | exact hf | exact hf.fun_neg

/-! ### Part 1: Joint holomorphy of parallel frame, `lam_Z`, `e1SplitNorm`, `u_a`, and `K_Z` -/

private theorem e5p_param_fderiv_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} {U : Set Point} (hW : IsOpen W) (hU : IsOpen U)
    {F : P × Point → ℂ} (hF : AnalyticOnNhd ℂ F (W ×ˢ U)) (v : Point) :
    AnalyticOnNhd ℂ (fun q : P × Point => fderiv ℂ (fun y => F (q.1, y)) q.2 v) (W ×ˢ U) := by
  intro q hq
  have hdir : AnalyticAt ℂ (DirectionalDerivatives.directional ((0 : P), v) F) q :=
    DirectionalDerivatives.analyticAt_directional (hF q hq) ((0 : P), v)
  refine hdir.congr ?_
  filter_upwards [(hW.prod hU).mem_nhds hq] with r hr
  have hinr : HasFDerivAt (fun y : Point => (r.1, y)) (ContinuousLinearMap.inr ℂ P Point) r.2 :=
    (hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id r.2)
  have hcomp := e5p_hasFDerivAt_comp hinr (hF r hr).differentiableAt.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private theorem e5p_param_coordPartial_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} {U : Set Point} (hW : IsOpen W) (hU : IsOpen U)
    {F : P × Point → ℂ} (hF : AnalyticOnNhd ℂ F (W ×ˢ U)) (m : Index) :
    AnalyticOnNhd ℂ (fun q : P × Point => coordPartial m (fun y => F (q.1, y)) q.2) (W ×ˢ U) := by
  intro q hq
  have hfd := e5p_param_fderiv_analytic hW hU hF (Pi.single m (1 : ℂ)) q hq
  refine hfd.congr ?_
  filter_upwards [(hW.prod hU).mem_nhds hq] with r hr
  have hsh : (fun t : ℂ => F (r.1, shift r.2 m t)) =
      fun t : ℂ => F (r.1, r.2 + t • Pi.single m (1 : ℂ)) :=
    funext (fun t => congrArg (fun y => F (r.1, y)) (by
      funext j
      by_cases hj : j = m
      · subst hj; simp [shift]
      · simp [shift, hj]))
  unfold coordPartial
  rw [hsh]
  exact (DirectionalDerivatives.line_deriv_eq_directional
    (e5p_analyticAt_right (hF r hr)) (Pi.single m (1 : ℂ))).symm

private theorem e5p_param_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * g x * E x = FixedTangent.metric) : (E x).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz] at h
  simp only [zero_mul, mul_zero] at h
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm

private theorem e5p_param_primedSpinConn_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ) :
    (∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point => e1FrameConnMatrix (g q.1) (E q.1) q.2 m i j)
      (W ×ˢ ball (0 : Point) ρ)) ∧
    (∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point => e1PrimedSpinConn (g q.1) (E q.1) q.2 m i j)
      (W ×ˢ ball (0 : Point) ρ)) := by
  have hW := hFam.1
  have hg_an := hFam.2.2.2.2.2.2.2.2.1
  have hE_an := hFam.2.2.2.2.2.2.2.2.2.1
  have hFC_an : ∀ m i j, AnalyticOnNhd ℂ
      (fun q : P × Point => e1FrameConnMatrix (g q.1) (E q.1) q.2 m i j) (W ×ˢ ball (0 : Point) ρ) := by
    intro m i j q hq
    have hme := (hFam.2.2.2.2.2.1 q.1 hq.1).1
    have hrf := (hFam.2.2.2.2.2.1 q.1 hq.1).2.1
    have hg_det : (g q.1 q.2).det ≠ 0 := (hme.2.2 q.2 hq.2).2.1
    have hE_det : (E q.1 q.2).det ≠ 0 := e5p_param_frame_det_ne_zero (g q.1) (E q.1) q.2 (hrf.2 q.2 hq.2).2.1
    have hg_inv : ∀ a b, AnalyticAt ℂ (fun r : P × Point => (g r.1 r.2)⁻¹ a b) q := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun r : P × Point => g r.1 r.2)
        (fun r' c' => hg_an r' c' q hq) hg_det a b
    have hE_inv : ∀ a b, AnalyticAt ℂ (fun r : P × Point => (E r.1 r.2)⁻¹ a b) q := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun r : P × Point => E r.1 r.2)
        (fun r' c' => hE_an r' c' q hq) hE_det a b
    have hmf : ∀ a b c, AnalyticAt ℂ (fun r : P × Point => metricFirst (g r.1) r.2 a b c) q :=
      fun a b c => e5p_param_coordPartial_analytic hW isOpen_ball (hg_an b c) a q hq
    have hlow : ∀ a b c, AnalyticAt ℂ (fun r : P × Point =>
        CoordinateCurvature.lowerConnection (metricFirst (g r.1) r.2) a b c) q := fun a b c => by
      unfold CoordinateCurvature.lowerConnection
      simp_rw [div_eq_mul_inv]
      exact (((hmf a b c).fun_add (hmf b a c)).fun_sub (hmf c a b)).fun_mul analyticAt_const
    have hconn : ∀ a b c, AnalyticAt ℂ (fun r : P × Point =>
        e1CoordConnMatrix (g r.1) r.2 a b c) q := fun a b c => by
      unfold e1CoordConnMatrix connection
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun d _ => ?_)
      exact (hg_inv b d).fun_mul (hlow a c d)
    have hmp : ∀ a b, AnalyticAt ℂ (fun r : P × Point =>
        ActualMatrixGaugeCurvature.matrixPartial m (E r.1) r.2 a b) q :=
      fun a b => e5p_param_coordPartial_analytic hW isOpen_ball (hE_an a b) m q hq
    unfold e1FrameConnMatrix
    simp only [Matrix.mul_apply, Matrix.add_apply]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun k _ => ?_)
    have hsum_k : AnalyticAt ℂ (fun r : P × Point =>
        ∑ l : Index, e1CoordConnMatrix (g r.1) r.2 m k l * E r.1 r.2 l j) q := by
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun l _ => ?_)
      exact (hconn m k l).fun_mul (hE_an l j q hq)
    exact (hE_inv i k).fun_mul ((hmp k j).fun_add hsum_k)
  refine ⟨hFC_an, fun m i j q hq => ?_⟩
  unfold e1PrimedSpinConn SpinConnectionAlgebra.beta
  refine analyticAt_const.fun_mul ?_
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun c _ => ?_)
  exact hFC_an m (c, i) (c, j) q hq

private theorem e5p_param_alphaFreeMinor_inv_analytic {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ) (a : Bool) :
    (∀ (C : SpinIndex) (idx : Index), AnalyticOnNhd ℂ
      (fun r : P × (Point × ℂ) => e1AlphaSpaceVec (E r.1) a C r.2 idx)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4))) ∧
    (∀ i j, AnalyticOnNhd ℂ
      (fun r : P × (Point × ℂ) => (e1AlphaFreeMinor (E r.1) a r.2)⁻¹ i j)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4))) := by
  have hE_an := hFam.2.2.2.2.2.2.2.2.2.1
  have hvec_an : ∀ (C : SpinIndex) (idx : Index), AnalyticOnNhd ℂ
      (fun r : P × (Point × ℂ) => e1AlphaSpaceVec (E r.1) a C r.2 idx)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)) := by
    intro C idx q hq
    have hpx_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => (r.1, r.2.1)) q :=
      e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
        (e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_fst (𝕜 := ℂ) (p := q.2)))
    have hζ_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => r.2.2) q :=
      e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_snd (𝕜 := ℂ) (p := q.2))
    have hq_ρ : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ := ⟨hq.1, ball_subset_ball hFam.2.2.1 hq.2.1⟩
    unfold e1AlphaSpaceVec
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B _ => ?_)
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B' _ => ?_)
    have h1 := e5p_analyticAt_comp hpx_an (hE_an idx (B, B') (q.1, q.2.1) hq_ρ)
    by_cases hBC : B = C
    · subst hBC; simp only [↓reduceIte]; exact h1.fun_mul (e5p_analyticAt_alphaPiUp hζ_an a B')
    · simp only [hBC, ↓reduceIte]; exact h1.fun_mul analyticAt_const
  refine ⟨hvec_an, fun i j q hq => ?_⟩
  have hmin_an : ∀ u v, AnalyticAt ℂ (fun r : P × (Point × ℂ) => e1AlphaFreeMinor (E r.1) a r.2 u v) q := by
    intro u v
    unfold e1AlphaFreeMinor e1AlphaFree e1AlphaU e1AlphaV
    cases a
    · exact hvec_an v (u, 1) q hq
    · exact hvec_an v (u, 0) q hq
  have hdet : (e1AlphaFreeMinor (E q.1) a q.2).det ≠ 0 :=
    ((hFam.2.2.2.2.2.1 q.1 hq.1).2.2.1.1.2 a q.2 hq.2.1 hq.2.2).1
  exact AnalyticMatrixInverse.analyticAt_inverse_component
    (fun r : P × (Point × ℂ) => e1AlphaFreeMinor (E r.1) a r.2) hmin_an hdet i j

private theorem e5p_param_alphaRelConn_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ) (a : Bool) (A : SpinIndex) :
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => e1AlphaRelConn (g q.1) (E q.1) a A q.2)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)) := by
  have hB_an := (e5p_param_primedSpinConn_analytic hFam).2
  have hVM := e5p_param_alphaFreeMinor_inv_analytic hFam a
  intro q hq
  have hpx_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => (r.1, r.2.1)) q :=
    e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
      (e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_fst (𝕜 := ℂ) (p := q.2)))
  have hζ_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => r.2.2) q :=
    e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_snd (𝕜 := ℂ) (p := q.2))
  have hq_ρ : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ := ⟨hq.1, ball_subset_ball hFam.2.2.1 hq.2.1⟩
  have hEnorm1_an : ∀ idx : Index,
      AnalyticAt ℂ (fun r : P × (Point × ℂ) => (e1AlphaFieldNorm (g r.1) (E r.1) a A r.2).1 idx) q := by
    intro idx
    unfold e1AlphaFieldNorm
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun C _ => ?_)
    exact (hVM.2 C A q hq).fun_mul (hVM.1 C idx q hq)
  have hBdir_an : ∀ i j, AnalyticAt ℂ (fun r : P × (Point × ℂ) =>
      e1PrimedSpinConnDir (g r.1) (E r.1) r.2.1 (e1AlphaFieldNorm (g r.1) (E r.1) a A r.2).1 i j) q := by
    intro i j
    unfold e1PrimedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
    have hBm := e5p_analyticAt_comp hpx_an (hB_an m i j (q.1, q.2.1) hq_ρ)
    exact (hEnorm1_an m).fun_mul hBm
  unfold e1AlphaRelConn e1AlphaLineAlpha
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hBdir_an 1 1).fun_sub ((hBdir_an 1 0).fun_mul hζ_an)
  · simp only [↓reduceIte]
    exact (hBdir_an 0 0).fun_sub ((hBdir_an 0 1).fun_mul hζ_an)

private theorem e5p_param_radial_integral_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {R : ℝ} {U_a : Set (Fin 3 → ℂ)}
    (hW : IsOpen W) (hU : IsOpen U_a)
    {ω : SpinIndex → P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) → ℂ}
    (hω : ∀ A : SpinIndex, AnalyticOnNhd ℂ (ω A) (W ×ˢ (ball (0 : Fin 2 → ℂ) R ×ˢ U_a))) :
    AnalyticOnNhd ℂ
      (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        ∫ s in (0 : ℝ)..1,
          (q.2.1 0 * ω 0 (q.1, ((s : ℂ) • q.2.1, q.2.2)) +
           q.2.1 1 * ω 1 (q.1, ((s : ℂ) • q.2.1, q.2.2))))
      (W ×ˢ (ball (0 : Fin 2 → ℂ) R ×ˢ U_a)) := by
  set Ω : Set (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) := W ×ˢ (ball (0 : Fin 2 → ℂ) R ×ˢ U_a)
  have hΩ : IsOpen Ω := hW.prod (isOpen_ball.prod hU)
  set Φ : (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) → ℝ → ℂ := fun q s =>
    q.2.1 0 * ω 0 (q.1, ((s : ℂ) • q.2.1, q.2.2)) +
    q.2.1 1 * ω 1 (q.1, ((s : ℂ) • q.2.1, q.2.2))
  have hmap_mem : ∀ q ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (q.1, ((s : ℂ) • q.2.1, q.2.2)) ∈ Ω :=
    fun q hq s hs => ⟨hq.1, e5p_smul_mem_ball hq.2.1 hs, hq.2.2⟩
  have hΦ_cont : ContinuousOn (fun p : (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) × ℝ => Φ p.1 p.2)
      (Ω ×ˢ Icc (0 : ℝ) 1) := by
    have hmap_c : Continuous (fun p : (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) × ℝ =>
        (p.1.1, ((p.2 : ℂ) • p.1.2.1, p.1.2.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hω_c : ∀ A : SpinIndex, ContinuousOn
        (fun p : (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) × ℝ =>
          ω A (p.1.1, ((p.2 : ℂ) • p.1.2.1, p.1.2.2))) (Ω ×ˢ Icc (0 : ℝ) 1) := fun A =>
      (hω A).continuousOn.comp hmap_c.continuousOn (fun p hp => hmap_mem p.1 hp.1 p.2 hp.2)
    have hc : ∀ A : SpinIndex, Continuous (fun p : (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) × ℝ => p.1.2.1 A) :=
      fun A => (continuous_apply A).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    exact ((hc 0).continuousOn.mul (hω_c 0)).add ((hc 1).continuousOn.mul (hω_c 1))
  have hΦ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun q => Φ q s) Ω := by
    intro s hs
    have hmap_d : Differentiable ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        (q.1, ((s : ℂ) • q.2.1, q.2.2))) :=
      differentiable_fst.prodMk
        (((differentiable_fst.comp differentiable_snd).const_smul (s : ℂ)).prodMk
          (differentiable_snd.comp differentiable_snd))
    have hω_d : ∀ A : SpinIndex, DifferentiableOn ℂ
        (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
          ω A (q.1, ((s : ℂ) • q.2.1, q.2.2))) Ω := fun A =>
      (hω A).differentiableOn.comp hmap_d.differentiableOn (fun q hq => hmap_mem q hq s hs)
    have hc : ∀ A : SpinIndex, DifferentiableOn ℂ
        (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => q.2.1 A) Ω :=
      fun A => (((ContinuousLinearMap.proj A : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).comp
        (ContinuousLinearMap.snd ℂ P ((Fin 2 → ℂ) × (Fin 3 → ℂ)))).differentiable.differentiableOn
    exact ((hc 0).fun_mul (hω_d 0)).fun_add ((hc 1).fun_mul (hω_d 1))
  exact hOsgood _ Ω _ hΩ (hIntFDeriv _ Ω Φ 0 1 hΩ zero_le_one hΦ_cont hΦ_diff).1

private theorem e5p_param_parallel_and_lineTrans_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ) :
    (∀ a : Bool,
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) ∧
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
      e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2) (W ×ˢ O_in) := by
  have hPF_an : ∀ a : Bool,
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) ∧
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) := by
    intro a
    have hα_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
        e1AlphaRelConn (g q.1) (E q.1) a A q.2) (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)) :=
      fun A => e5p_param_alphaRelConn_analytic hFam a A
    have hΓ_an := hFam.2.2.2.2.2.2.2.2.2.2.2.2 a
    have hω_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1AlphaRelConn (g q.1) (E q.1) a A (Γ q.1 a q.2.1 q.2.2))
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) := by
      intro A q hq
      have hbp := hFam.2.2.2.2.2.1 q.1 hq.1
      have hmem := (hbp.2.2.1.2.2.2.2.2.1 a).2.2.2.1 q.2.2 (hbp.2.2.2.1 a hq.2.2) q.2.1 hq.2.1
      have hpair := e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (hΓ_an q hq)
      exact e5p_analyticAt_comp hpair
        (hα_an A (q.1, Γ q.1 a q.2.1 q.2.2) ⟨hq.1, hmem.1, ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1⟩)
    have hI_an := e5p_param_radial_integral_analytic hIntFDeriv hOsgood hFam.1 (hFam.2.2.2.1 a) hω_an
    have ht1_an : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) :=
      fun q hq => (hI_an q hq).fun_neg.cexp
    exact ⟨ht1_an, fun q hq => (ht1_an q hq).pow 6⟩
  refine ⟨hPF_an, ?_⟩
  intro q hq
  have hbp := hFam.2.2.2.2.2.1 q.1 hq.1
  have hDatap := hbp.2.2.1
  have hqO : q.2 ∈ O q.1 false true := hbp.2.2.2.2.1 hq.2
  have hz2_ne : q.2 2 ≠ 0 := (hDatap.2.2.2.2.2.2.1 false q.2 hqO).1
  have hzU : q.2 ∈ U q.1 false := (hDatap.2.2.2.2.1.2.1 false true).2 hqO
  have hlam_mem : (![q.2 0, q.2 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    have hsec := (hDatap.2.2.2.2.2.1 false).2.2.1 q.2 hzU
    rw [mem_ball_zero_iff]
    calc ‖(![q.2 0, q.2 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false q.2).1‖ := by
          rw [e5p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false q.2).1‖ := e5p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hDatap.2.1, hDatap.2.2.1]
  have hφ_mem : φ q.1 false true q.2 ∈ U_in true := hbp.2.2.2.2.2.1 q.2 hq.2
  have h1 : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (r.2 2)⁻¹) q :=
    (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q).fun_inv hz2_ne
  have hlam_an : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (![r.2 0, r.2 1] : Fin 2 → ℂ)) q :=
    AnalyticAt.pi (fun i => by
      fin_cases i
      · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 0) q
        exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
      · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 1) q
        exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q)
  have hφ_an : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => φ r.1 false true r.2) q :=
    hFam.2.2.2.2.2.2.2.2.2.2.1 q hq
  have harg := e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
    (e5p_analyticAt_prodMk hlam_an hφ_an)
  have h2 := e5p_analyticAt_comp harg
    ((hPF_an true).1 (q.1, (![q.2 0, q.2 1], φ q.1 false true q.2)) ⟨hq.1, hlam_mem, hφ_mem⟩)
  exact h1.fun_mul h2

private theorem e5p_param_split_analytic
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {R_dom ρ' : ℝ} {ψ : P → Point → (Fin 4 → SpinIndex) → ℂ}
    (hRdom_R₀ : R_dom ≤ R₀) (hRdom_ρ' : R_dom ≤ ρ') (hρ' : ρ' ≤ ρ)
    (hψ_an : ∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) :
    ∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
      (W ×ˢ (ball (0 : Point) R_dom ×ˢ ball (0 : ℂ) 4)) := by
  have hE_an := hFam.2.2.2.2.2.2.2.2.2.1
  have hB_an := (e5p_param_primedSpinConn_analytic hFam).2
  have hcov_an : ∀ (A A' : SpinIndex) (B : Fin 4 → SpinIndex),
      AnalyticOnNhd ℂ (fun q : P × Point => e1FrameCovDeriv (g q.1) (E q.1) (ψ q.1) q.2 A A' B)
        (W ×ˢ ball (0 : Point) ρ') := by
    intro A A' B q hq
    have hq_ρ : (q.1, q.2) ∈ W ×ˢ ball (0 : Point) ρ := ⟨hq.1, ball_subset_ball hρ' hq.2⟩
    have hdir_an : AnalyticAt ℂ (fun r : P × Point =>
        fderiv ℂ (fun y => ψ r.1 y B) r.2 (e1FrameVec (E r.1) r.2 A A')) q := by
      have heq : (fun r : P × Point => fderiv ℂ (fun y => ψ r.1 y B) r.2 (e1FrameVec (E r.1) r.2 A A')) =
          fun r => ∑ m : Index, fderiv ℂ (fun y => ψ r.1 y B) r.2 (Pi.single m 1) * E r.1 r.2 m (A, A') :=
        funext (fun r => by
          rw [clm_apply_coordinate_sum]
          apply Finset.sum_congr rfl; intro m _; rw [e5p_frameVec_apply])
      rw [heq]
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
      exact (e5p_param_fderiv_analytic hFam.1 isOpen_ball (hψ_an B) (Pi.single m 1) q hq).fun_mul
        (hE_an m (A, A') q hq_ρ)
    have hBdir_an : ∀ i j, AnalyticAt ℂ (fun r : P × Point =>
        e1PrimedSpinConnDir (g r.1) (E r.1) r.2 (e1FrameVec (E r.1) r.2 A A') i j) q := by
      intro i j
      unfold e1PrimedSpinConnDir
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e5p_frameVec_apply]
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
      exact (hE_an m (A, A') q hq_ρ).fun_mul (hB_an m i j q hq_ρ)
    unfold e1FrameCovDeriv
    refine hdir_an.fun_sub ?_
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 4)) (fun k _ => ?_)
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun C' _ => ?_)
    exact (hBdir_an C' (B k)).fun_mul (hψ_an (Function.update B k C') q hq)
  intro a A
  have hmin_inv := (e5p_param_alphaFreeMinor_inv_analytic hFam a).2
  intro q hq
  have hpx_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => (r.1, r.2.1)) q :=
    e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
      (e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_fst (𝕜 := ℂ) (p := q.2)))
  have hζ_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => r.2.2) q :=
    e5p_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_snd (𝕜 := ℂ) (p := q.2))
  have hq_R0 : q ∈ W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) :=
    ⟨hq.1, ball_subset_ball hRdom_R₀ hq.2.1, hq.2.2⟩
  have hq_ρ' : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ' := ⟨hq.1, ball_subset_ball hRdom_ρ' hq.2.1⟩
  have hq_ρ : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ :=
    ⟨hq.1, ball_subset_ball (hRdom_R₀.trans hFam.2.2.1) hq.2.1⟩
  have hBdir_an : ∀ (C A' i j : SpinIndex), AnalyticAt ℂ (fun r : P × (Point × ℂ) =>
      e1PrimedSpinConnDir (g r.1) (E r.1) r.2.1 (e1FrameVec (E r.1) r.2.1 C A') i j) q := by
    intro C A' i j
    unfold e1PrimedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e5p_frameVec_apply]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
    exact (e5p_analyticAt_comp hpx_an (hE_an m (C, A') (q.1, q.2.1) hq_ρ)).fun_mul
      (e5p_analyticAt_comp hpx_an (hB_an m i j (q.1, q.2.1) hq_ρ))
  unfold e1SplitNorm
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun C _ => ?_)
  refine (hmin_inv C A q hq_R0).fun_mul ?_
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, e1SplitNorthL]
    have hc := e5p_analyticAt_comp hpx_an (hcov_an C 0 (fun _ => 0) (q.1, q.2.1) hq_ρ')
    have hψ0 : AnalyticAt ℂ (fun r : P × (Point × ℂ) => e1FieldComp (ψ r.1) 0 r.2.1) q :=
      e5p_analyticAt_comp hpx_an
        (hψ_an (fun i : Fin 4 => if (i : ℕ) < ((0 : Fin 5) : ℕ) then 1 else 0) (q.1, q.2.1) hq_ρ')
    exact (hc.fun_add ((analyticAt_const.fun_mul (hBdir_an C 1 1 0)).fun_mul hψ0)).fun_sub
      (((analyticAt_const.fun_mul (hBdir_an C 0 1 0)).fun_mul hψ0).fun_mul hζ_an)
  · simp only [↓reduceIte, e1SplitSouthL]
    have hc := e5p_analyticAt_comp hpx_an (hcov_an C 1 (fun _ => 1) (q.1, q.2.1) hq_ρ')
    have hψ4 : AnalyticAt ℂ (fun r : P × (Point × ℂ) => e1FieldComp (ψ r.1) 4 r.2.1) q :=
      e5p_analyticAt_comp hpx_an
        (hψ_an (fun i : Fin 4 => if (i : ℕ) < ((4 : Fin 5) : ℕ) then 1 else 0) (q.1, q.2.1) hq_ρ')
    exact (hc.fun_add ((analyticAt_const.fun_mul (hBdir_an C 0 0 1)).fun_mul hψ4)).fun_sub
      (((analyticAt_const.fun_mul (hBdir_an C 1 0 1)).fun_mul hψ4).fun_mul hζ_an)

private theorem e5p_param_u_KZ_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {ρ' : ℝ} {ψ : P → Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ)
    (hψ_an : ∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ')) :
    (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a))) ∧
    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
      e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
      (W ×ˢ O_in) := by
  have hPF := (e5p_param_parallel_and_lineTrans_analytic hIntFDeriv hOsgood hFam).1
  have hsplit_an := e5p_param_split_analytic hFam le_rfl hR₀ρ' hρ' hψ_an
  have hu_an : ∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
      e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) := by
    intro a
    have hΓ_an := hFam.2.2.2.2.2.2.2.2.2.2.2.2 a
    have hω_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        (e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)⁻¹ *
          e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A (Γ q.1 a q.2.1 q.2.2))
        (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) := by
      intro A q hq
      have hbp := hFam.2.2.2.2.2.1 q.1 hq.1
      have hmem := (hbp.2.2.1.2.2.2.2.2.1 a).2.2.2.1 q.2.2 (hbp.2.2.2.1 a hq.2.2) q.2.1 hq.2.1
      have ht_ne : e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2 ≠ 0 :=
        pow_ne_zero 6 (Complex.exp_ne_zero _)
      have hinv := ((hPF a).2 q hq).fun_inv ht_ne
      have hpair := e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (hΓ_an q hq)
      have hk := e5p_analyticAt_comp hpair
        (hsplit_an a A (q.1, Γ q.1 a q.2.1 q.2.2)
          ⟨hq.1, hmem.1, ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1⟩)
      exact hinv.fun_mul hk
    have hI0 := e5p_param_radial_integral_analytic hIntFDeriv hOsgood hFam.1 (hFam.2.2.2.1 a) hω_an
    have hI_eq : (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        ∫ s in (0 : ℝ)..1,
          (e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a ((s : ℂ) • q.2.1) q.2.2)⁻¹ *
            (q.2.1 0 * e1SplitNorm (g q.1) (E q.1) (ψ q.1) a 0 (Γ q.1 a ((s : ℂ) • q.2.1) q.2.2) +
              q.2.1 1 * e1SplitNorm (g q.1) (E q.1) (ψ q.1) a 1 (Γ q.1 a ((s : ℂ) • q.2.1) q.2.2))) =
        fun q => ∫ s in (0 : ℝ)..1,
          (q.2.1 0 * ((e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a ((s : ℂ) • q.2.1) q.2.2)⁻¹ *
              e1SplitNorm (g q.1) (E q.1) (ψ q.1) a 0 (Γ q.1 a ((s : ℂ) • q.2.1) q.2.2)) +
            q.2.1 1 * ((e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a ((s : ℂ) • q.2.1) q.2.2)⁻¹ *
              e1SplitNorm (g q.1) (E q.1) (ψ q.1) a 1 (Γ q.1 a ((s : ℂ) • q.2.1) q.2.2))) :=
      funext (fun q => intervalIntegral.integral_congr (fun s _ => by ring))
    intro q hq
    have hI_at : AnalyticAt ℂ (fun r : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
        ∫ s in (0 : ℝ)..1,
          (e1ParallelFactor6 (g r.1) (E r.1) (Γ r.1) a ((s : ℂ) • r.2.1) r.2.2)⁻¹ *
            (r.2.1 0 * e1SplitNorm (g r.1) (E r.1) (ψ r.1) a 0 (Γ r.1 a ((s : ℂ) • r.2.1) r.2.2) +
              r.2.1 1 * e1SplitNorm (g r.1) (E r.1) (ψ r.1) a 1 (Γ r.1 a ((s : ℂ) • r.2.1) r.2.2))) q := by
      rw [hI_eq]; exact hI0 q hq
    exact ((hPF a).2 q hq).fun_mul hI_at
  refine ⟨hu_an, ?_⟩
  intro q hq
  have hbp := hFam.2.2.2.2.2.1 q.1 hq.1
  have hDatap := hbp.2.2.1
  have hqO : q.2 ∈ O q.1 false true := hbp.2.2.2.2.1 hq.2
  have hzU : q.2 ∈ U q.1 false := (hDatap.2.2.2.2.1.2.1 false true).2 hqO
  have hsec := (hDatap.2.2.2.2.2.1 false).2.2.1 q.2 hzU
  have hz2_ne : q.2 2 ≠ 0 := (hDatap.2.2.2.2.2.2.1 false q.2 hqO).1
  have hlam_mem : (![q.2 0, q.2 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    calc ‖(![q.2 0, q.2 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false q.2).1‖ := by
          rw [e5p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false q.2).1‖ := e5p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hDatap.2.1, hDatap.2.2.1]
  have hφ_mem : φ q.1 false true q.2 ∈ U_in true := hbp.2.2.2.2.2.1 q.2 hq.2
  have hterm1 : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => e1FiveTermLift (ψ r.1) (e1AlphaSection false r.2)) q := by
    unfold e1FiveTermLift
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 5)) (fun j _ => ?_)
    have hsec1 : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (r.1, (e1AlphaSection false r.2).1)) q :=
      e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (AnalyticAt.pi (fun idx => by
        rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A'
        · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 0) q
          exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const
        · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 1) q
          exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const))
    have hψj := e5p_analyticAt_comp hsec1
      (hψ_an (fun i : Fin 4 => if (i : ℕ) < (j : ℕ) then 1 else 0) (q.1, (e1AlphaSection false q.2).1)
        ⟨hq.1, ball_subset_ball (by linarith [hDatap.2.1, hDatap.2.2.1, hDatap.2.2.2.1, hR₀ρ']) hsec.2.1⟩)
    have hpow_eq : (fun r : P × (Fin 3 → ℂ) => (e1AlphaSection false r.2).2 ^ (-((j : ℕ) : ℤ) - 1)) =
        fun r => (r.2 2 ^ ((j : ℕ) + 1))⁻¹ := funext (fun r => by
      change (r.2 2) ^ (-((j : ℕ) : ℤ) - 1) = _
      rw [show (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast])
    have hpow : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (e1AlphaSection false r.2).2 ^ (-((j : ℕ) : ℤ) - 1)) q := by
      rw [hpow_eq]
      exact ((((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q).pow ((j : ℕ) + 1)).fun_inv
        (pow_ne_zero ((j : ℕ) + 1) hz2_ne)
    exact hψj.fun_mul hpow
  have hpow6 : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (r.2 2) ^ (-6 : ℤ)) q := by
    have heq : (fun r : P × (Fin 3 → ℂ) => (r.2 2) ^ (-6 : ℤ)) = fun r => (r.2 2 ^ (6 : ℕ))⁻¹ :=
      funext (fun r => by rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast])
    rw [heq]
    exact ((((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q).pow 6).fun_inv (pow_ne_zero 6 hz2_ne)
  have hlam_an : AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => (![r.2 0, r.2 1] : Fin 2 → ℂ)) q :=
    AnalyticAt.pi (fun i => by
      fin_cases i
      · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 0) q
        exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
      · change AnalyticAt ℂ (fun r : P × (Fin 3 → ℂ) => r.2 1) q
        exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q)
  have harg := e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
    (e5p_analyticAt_prodMk hlam_an (hFam.2.2.2.2.2.2.2.2.2.2.1 q hq))
  have hu_c := e5p_analyticAt_comp harg
    (hu_an true (q.1, (![q.2 0, q.2 1], φ q.1 false true q.2)) ⟨hq.1, hlam_mem, hφ_mem⟩)
  exact hterm1.fun_sub (hpow6.fun_mul hu_c)


/-! ### Part 2: Single-fiber coboundary identity on any tube (generalized annulus `(r_lo, r_hi)`) -/

private theorem e5p_fin2_basis (lam : Fin 2 → ℂ) :
    lam = lam 0 • Pi.single (0 : Fin 2) (1 : ℂ) + lam 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
  funext i; fin_cases i <;> simp

private theorem e5p_fin2_single_comb {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : SpinIndex → E) (A : SpinIndex) :
    (Pi.single A (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 + (Pi.single A (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v A := by
  fin_cases A
  · change (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 +
      (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v 0
    simp
  · change (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 +
      (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v 1
    simp

private theorem e5p_radial_const_of_deriv_zero {f : (Fin 2 → ℂ) → ℂ} {lam : Fin 2 → ℂ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f ((s : ℂ) • lam))
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      fderiv ℂ f ((s : ℂ) • lam) (Pi.single A 1) = 0) :
    f lam = f 0 := by
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f ((t : ℂ) • lam)) (0 : ℂ) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • lam) lam s := by
      simpa only [one_smul] using (e5p_hasDerivAt_ofReal s).smul_const lam
    have h3' := ((hdiff s hs').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
    have h3 : HasDerivAt (fun t : ℝ => f ((t : ℂ) • lam)) (fderiv ℂ f ((s : ℂ) • lam) lam) s := h3'
    have hval : fderiv ℂ f ((s : ℂ) • lam) lam = 0 := by
      conv_lhs => arg 2; rw [e5p_fin2_basis lam]
      rw [map_add, map_smul, map_smul, hzero s hs' 0, hzero s hs' 1]; simp
    rwa [hval] at h3
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_smul,
    Complex.ofReal_zero, zero_smul] at hint
  exact sub_eq_zero.mp hint.symm

private theorem e5p_horiz_leaf_const {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) (a : Bool)
    (hPF : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 g E Γ a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
      (∀ z ∈ U a, e1ParallelFactor6 g E Γ a 0 z = 1) ∧
      (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
        e1ParallelFactor6 g E Γ a lam z ≠ 0 ∧
        ∀ A : SpinIndex,
          fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu z) lam (Pi.single A 1) +
            6 * e1AlphaRelConn g E a A (Γ a lam z) * e1ParallelFactor6 g E Γ a lam z = 0))
    {F : Point × ℂ → ℂ} {z : Fin 3 → ℂ} {lam : Fin 2 → ℂ}
    (hz : z ∈ U a) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ F (Γ a ((s : ℂ) • lam) z))
    (hF_horiz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      e1RelDerivE g E a A (-6) F (Γ a ((s : ℂ) • lam) z) = 0) :
    F (Γ a lam z) = e1ParallelFactor6 g E Γ a lam z * F (Γ a 0 z) := by
  have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
  set ψ : (Fin 2 → ℂ) → ℂ := fun mu => (e1ParallelFactor6 g E Γ a mu z)⁻¹ * F (Γ a mu z)
  have hdiff_s : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ ψ ((s : ℂ) • lam) := by
    intro s hs
    have hsm : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := e5p_smul_mem_ball hlam hs
    have ht_d := (e5p_analyticAt_left (hPF.1 ((s : ℂ) • lam, z) ⟨hsm, hz⟩)).differentiableAt
    have ht_ne := (hPF.2.2 _ hsm z hz).1
    have hinv_d := e5p_diffAt_comp ht_d (hasDerivAt_inv ht_ne).differentiableAt
    have hF_c := e5p_diffAt_comp (hΓ_prop z hz _ hsm).2.2.2.differentiableAt (hF_diff s hs)
    exact hinv_d.fun_mul hF_c
  have hzero_s : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      fderiv ℂ ψ ((s : ℂ) • lam) (Pi.single A 1) = 0 := by
    intro s hs A
    have hsm : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := e5p_smul_mem_ball hlam hs
    have ht_d := (e5p_analyticAt_left (hPF.1 ((s : ℂ) • lam, z) ⟨hsm, hz⟩)).differentiableAt
    have ht_ne := (hPF.2.2 _ hsm z hz).1
    have hinv_hd := (hasDerivAt_inv ht_ne).comp_hasFDerivAt ((s : ℂ) • lam) ht_d.hasFDerivAt
    have hF_hd := e5p_hasFDerivAt_comp (hΓ_prop z hz _ hsm).2.2.2 (hF_diff s hs).hasFDerivAt
    have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) (hinv_hd.fun_mul hF_hd).fderiv
    change fderiv ℂ ψ ((s : ℂ) • lam) (Pi.single A 1) = _ at hval
    rw [hval]
    simp only [e5p_clm_add_apply, e5p_clm_smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    dsimp only [Function.comp_apply]
    rw [e5p_fin2_single_comb (fun B => e1AlphaFieldNorm g E a B (Γ a ((s : ℂ) • lam) z))]
    have ht_eq := (hPF.2.2 _ hsm z hz).2 A
    have hF_eq : fderiv ℂ F (Γ a ((s : ℂ) • lam) z) (e1AlphaFieldNorm g E a A (Γ a ((s : ℂ) • lam) z)) +
        6 * e1AlphaRelConn g E a A (Γ a ((s : ℂ) • lam) z) * F (Γ a ((s : ℂ) • lam) z) = 0 := by
      have h := hF_horiz s hs A; unfold e1RelDerivE at h
      simpa only [Int.cast_neg, Int.cast_ofNat, neg_mul, sub_neg_eq_add] using h
    have hinv_sq : (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ^ 2)⁻¹ *
        e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z =
        (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z)⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
    linear_combination (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z)⁻¹ * hF_eq -
      F (Γ a ((s : ℂ) • lam) z) * (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ^ 2)⁻¹ * ht_eq +
      6 * e1AlphaRelConn g E a A (Γ a ((s : ℂ) • lam) z) * F (Γ a ((s : ℂ) • lam) z) * hinv_sq
  have hconst := e5p_radial_const_of_deriv_zero hdiff_s hzero_s
  have ht0 := hPF.2.1 z hz
  have ht_ne := (hPF.2.2 lam hlam z hz).1
  change (e1ParallelFactor6 g E Γ a lam z)⁻¹ * F (Γ a lam z) =
    (e1ParallelFactor6 g E Γ a 0 z)⁻¹ * F (Γ a 0 z) at hconst
  rw [ht0, inv_one, one_mul] at hconst
  have hmul := congrArg (fun c => e1ParallelFactor6 g E Γ a lam z * c) hconst
  rwa [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hmul

private theorem e5p_relDerivE_eq_sum_relDerivL (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (w : ℤ)
    (f : Point × ℂ → ℂ) (p : Point × ℂ) :
    e1RelDerivE g E a A w f p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) * e1RelDerivL g E a C w f p := by
  have h1 : fderiv ℂ f p (e1AlphaFieldNorm g E a A p) =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        fderiv ℂ f p (e1AlphaField g E a C p) := by
    unfold e1AlphaFieldNorm; rw [map_sum]
    apply Finset.sum_congr rfl; intro C _; rw [map_smul, smul_eq_mul]
  have h2 : e1AlphaRelConn g E a A p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        e1AlphaLineAlpha (e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a C p)) a p.2 := by
    unfold e1AlphaRelConn e1AlphaFieldNorm
    have hfst : (∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaField g E a C p).1 =
        ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaSpaceVec E a C p := by
      simp only [Prod.fst_sum, Prod.smul_fst]; rfl
    rw [hfst]
    have hB_sum : e1PrimedSpinConnDir g E p.1
        (∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaSpaceVec E a C p) =
        ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) •
          e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a C p) := by
      ext i j
      simp only [e1PrimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro C _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hB_sum]
    cases a <;> simp only [e1AlphaLineAlpha, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two] <;> ring
  unfold e1RelDerivE e1RelDerivL
  rw [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro C _; ring

private theorem e5p_relDerivL_zero_of_relDerivE_zero (g : MetricField)
    (E : Point → Matrix Index Index ℂ) {R₀ : ℝ}
    (hα : HasFlatCommutingAlpha g E R₀) (a : Bool) (w : ℤ)
    {f : Point × ℂ → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)
    (hE0 : ∀ A : SpinIndex, e1RelDerivE g E a A w f p = 0) (C : SpinIndex) :
    e1RelDerivL g E a C w f p = 0 := by
  have hdet : (e1AlphaFreeMinor E a p).det ≠ 0 := (hα.2 a p hp.1 hp.2).1
  have hinv : (e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hsum : ∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1RelDerivE g E a A w f p = 0 :=
    Finset.sum_eq_zero (fun A _ => by rw [hE0 A, mul_zero])
  simp_rw [e5p_relDerivE_eq_sum_relDerivL, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hcoll : ∀ D : SpinIndex,
      (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
        ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
      (if D = C then (1 : ℂ) else 0) * e1RelDerivL g E a D w f p := by
    intro D
    have h1 : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
        ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
        (((e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p) D C) *
          e1RelDerivL g E a D w f p := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro A _; ring
    rw [h1, hinv, Matrix.one_apply]
  simp_rw [hcoll] at hsum; simpa using hsum

private theorem e5p_quotient_pullback_horiz {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) (a : Bool)
    (hPF : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 g E Γ a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
      (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
        ∀ A : SpinIndex,
          fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu z) lam (Pi.single A 1) +
            6 * e1AlphaRelConn g E a A (Γ a lam z) * e1ParallelFactor6 g E Γ a lam z = 0))
    {b : (Fin 3 → ℂ) → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) (hHp : H a p ∈ U a)
    (hb : DifferentiableAt ℂ b (H a p)) (A : SpinIndex) :
    e1RelDerivE g E a A (-6)
      (fun q => e1ParallelFactor6 g E Γ a (e1AlphaFree a q.1) (H a q) * b (H a q)) p = 0 := by
  have hfree_lt : e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
    ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).1
  have hΓ_eq : Γ a (e1AlphaFree a p.1) (H a p) = p :=
    ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).2
  have hb_snd := e5p_diffAt_comp (differentiableAt_snd (p := (e1AlphaFree a p.1, H a p))) hb
  have hf_diff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
      e1ParallelFactor6 g E Γ a q.1 q.2 * b q.2) (e1AlphaFree a p.1, H a p) :=
    (hPF.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).differentiableAt.fun_mul hb_snd
  set Lfree : (Point × ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi (fun B =>
    (ContinuousLinearMap.proj (B, if a then (0 : SpinIndex) else 1)).comp
      (ContinuousLinearMap.fst ℂ Point ℂ))
  have hLfree : ∀ q, Lfree q = e1AlphaFree a q.1 := fun q => by funext B; cases a <;> rfl
  have hH_d : DifferentiableAt ℂ (H a) p := ((hData.2.2.2.2.2.1 a).2.1 p hp).differentiableAt
  have hpair_hd : HasFDerivAt (fun q : Point × ℂ => (e1AlphaFree a q.1, H a q))
      (Lfree.prod (fderiv ℂ (H a) p)) p := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => e1AlphaFree a q.1) Lfree p := by
      have heq : (fun q : Point × ℂ => e1AlphaFree a q.1) = ⇑Lfree := funext (fun q => (hLfree q).symm)
      rw [heq]; exact Lfree.hasFDerivAt
    exact h1.prodMk hH_d.hasFDerivAt
  have hcomp := e5p_hasFDerivAt_comp hpair_hd hf_diff.hasFDerivAt
  have hp_R0 : p.1 ∈ ball (0 : Point) R₀ :=
    ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hp.1
  have hp_4 : p.2 ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hp.2
  have hfree_E : Lfree (e1AlphaFieldNorm g E a A p) = Pi.single A 1 := by
    rw [hLfree]; exact ((hData.1.2 a p hp_R0 hp_4).2.1 A).2
  have hH_E : fderiv ℂ (H a) p (e1AlphaFieldNorm g E a A p) = 0 :=
    (hData.2.2.2.2.2.1 a).2.2.2.2.1 p hp A
  have hinl : HasFDerivAt (fun mu : Fin 2 → ℂ => (mu, H a p))
      (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) (e1AlphaFree a p.1) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hcomp2 := e5p_hasFDerivAt_comp hinl hf_diff.hasFDerivAt
  have hfd : fderiv ℂ (fun q => e1ParallelFactor6 g E Γ a (e1AlphaFree a q.1) (H a q) * b (H a q)) p
      (e1AlphaFieldNorm g E a A p) =
      fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * b (H a p)) (e1AlphaFree a p.1)
        (Pi.single A 1) := by
    rw [hcomp.fderiv, hcomp2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hfree_E, hH_E]; rfl
  have ht_d := (e5p_analyticAt_left (hPF.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩)).differentiableAt
  have hmul_d : HasFDerivAt (fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * b (H a p))
      (b (H a p) • fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu (H a p)) (e1AlphaFree a p.1))
      (e1AlphaFree a p.1) := by
    have h := ht_d.hasFDerivAt.const_mul (b (H a p))
    have heq : (fun mu => b (H a p) * e1ParallelFactor6 g E Γ a mu (H a p)) =
        fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * b (H a p) := funext (fun mu => by ring)
    rwa [heq] at h
  rw [hmul_d.fderiv] at hfd
  have ht_eq := hPF.2 (e1AlphaFree a p.1) hfree_lt (H a p) hHp A
  rw [hΓ_eq] at ht_eq
  unfold e1RelDerivE
  rw [hfd]
  simp only [e5p_clm_smul_apply, smul_eq_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination b (H a p) * ht_eq

private theorem e5p_alphaSpinQuad_eq (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;> simp [e1AlphaSpinQuad, e1AlphaPiLow, e5p_alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem e5p_alphaSpaceVec_apply (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (x : Point) (w : ℂ) (r : Index) :
    e1AlphaSpaceVec E a A (x, w) r =
      E x r (A, 0) * e1AlphaPiUp a w 0 + E x r (A, 1) * e1AlphaPiUp a w 1 := by
  unfold e1AlphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single A]
  · simp [Fin.sum_univ_two]
  · intro B _ hBA; simp [hBA]
  · intro h; exact (h (Finset.mem_univ A)).elim

private theorem e5p_alphaSpaceVec_chart (E : Point → Matrix Index Index ℂ) (A : SpinIndex)
    (x : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    e1AlphaSpaceVec E false A (x, ζ) = ζ • e1AlphaSpaceVec E true A (x, ζ⁻¹) := by
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e5p_alphaSpaceVec_apply, e5p_alphaSpaceVec_apply,
    (e5p_alphaPiUp_eq false ζ).1, (e5p_alphaPiUp_eq false ζ).2,
    (e5p_alphaPiUp_eq true ζ⁻¹).1, (e5p_alphaPiUp_eq true ζ⁻¹).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  linear_combination -E x r (A, 1) * h1

private theorem e5p_toSpan_comp_snd (c : ℂ) :
    (ContinuousLinearMap.toSpanSingleton ℂ c).comp (ContinuousLinearMap.snd ℂ Point ℂ) =
      c • ContinuousLinearMap.snd ℂ Point ℂ := by
  apply ContinuousLinearMap.ext; intro w; change w.2 • c = c • w.2; simp only [smul_eq_mul, mul_comm]

private theorem e5p_relDerivL_chart_change_at (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {w : ℤ} {fS : Point × ℂ → ℂ} {p : Point × ℂ} (hp : p.2 ≠ 0)
    (hfS : DifferentiableAt ℂ fS (p.1, p.2⁻¹)) (A : SpinIndex) :
    e1RelDerivL g E false A w (fun q : Point × ℂ => q.2 ^ w * fS (q.1, q.2⁻¹)) p =
      p.2 ^ (w + 1) * e1RelDerivL g E true A w fS (p.1, p.2⁻¹) := by
  rcases p with ⟨x, ζ⟩
  dsimp only at hp hfS ⊢
  set invMap : Point × ℂ → Point × ℂ := fun q => (q.1, q.2⁻¹)
  have hinv_hd : HasFDerivAt invMap
      ((ContinuousLinearMap.fst ℂ Point ℂ).prod
        ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ)) (x, ζ) := by
    have h2 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ⁻¹ ^ 2)) ζ := by simpa only [inv_pow] using hasDerivAt_inv hp
    have h2f : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
        ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
      have hc := e5p_hasFDerivAt_comp
        ((ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt (x := (x, ζ))) h2.hasFDerivAt
      rwa [e5p_toSpan_comp_snd] at hc
    exact (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.prodMk h2f
  have hBsmul : ∀ (c : ℂ) (v : Point),
      e1PrimedSpinConnDir g E x (c • v) = c • e1PrimedSpinConnDir g E x v := fun c v => by
    simp only [e1PrimedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hQsmul : ∀ (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (z : ℂ),
      e1AlphaSpinQuad (c • B) a z = c * e1AlphaSpinQuad B a z := fun c B a z => by
    simp only [e1AlphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro A' _; apply Finset.sum_congr rfl; intro B' _; ring
  have hAsmul : ∀ (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (z : ℂ),
      e1AlphaLineAlpha (c • B) a z = c * e1AlphaLineAlpha B a z := fun c B a z => by
    cases a <;> simp only [e1AlphaLineAlpha, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hinv_alpha : fderiv ℂ invMap (x, ζ) (e1AlphaField g E false A (x, ζ)) =
      ζ • e1AlphaField g E true A (x, ζ⁻¹) := by
    rw [hinv_hd.fderiv]
    apply Prod.ext
    · exact e5p_alphaSpaceVec_chart E A x ζ hp
    · change (-(ζ⁻¹ ^ 2)) * (1 * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
          (e1AlphaSpaceVec E false A (x, ζ))) false ζ) =
        ζ * ((-1 : ℂ) * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
          (e1AlphaSpaceVec E true A (x, ζ⁻¹))) true ζ⁻¹)
      rw [e5p_alphaSpaceVec_chart E A x ζ hp, hBsmul, hQsmul]
      set B := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
      rw [e5p_alphaSpinQuad_eq, e5p_alphaSpinQuad_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hp
      linear_combination (-(B 1 1 - B 0 0) * ζ⁻¹ + B 1 0 * (ζ * ζ⁻¹ + 1)) * ζ * h1
  have hcomp := e5p_hasFDerivAt_comp hinv_hd.differentiableAt.hasFDerivAt hfS.hasFDerivAt
  have hpow : HasFDerivAt (fun q : Point × ℂ => q.2 ^ w)
      (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
    have hd := hasDerivAt_zpow w ζ (Or.inl hp)
    have hc := e5p_hasFDerivAt_comp
      ((ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt (x := (x, ζ))) hd.hasFDerivAt
    rwa [e5p_toSpan_comp_snd] at hc
  have hprod := hpow.fun_mul hcomp
  have hfderiv_eq : fderiv ℂ (fun q : Point × ℂ => q.2 ^ w * fS (q.1, q.2⁻¹)) (x, ζ) =
      ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ invMap (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) :=
    hprod.fderiv
  set LN := e1AlphaField g E false A (x, ζ)
  set LS := e1AlphaField g E true A (x, ζ⁻¹)
  set BN := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ))
  set BS := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
  have hBN : BN = ζ • BS := by
    show e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)) = _
    rw [e5p_alphaSpaceVec_chart E A x ζ hp, hBsmul]
  have hdζ : LN.2 = ζ * e1AlphaSpinQuad BS false ζ := by
    change 1 * e1AlphaSpinQuad BN false ζ = _; rw [one_mul, hBN, hQsmul]
  have hαN : e1AlphaLineAlpha BN false ζ = ζ * e1AlphaLineAlpha BS false ζ := by rw [hBN, hAsmul]
  have hsub : e1AlphaSpinQuad BS false ζ - ζ * e1AlphaLineAlpha BS false ζ =
      -(ζ * e1AlphaLineAlpha BS true ζ⁻¹) := by
    rw [e5p_alphaSpinQuad_eq]; simp only [e1AlphaLineAlpha, Bool.false_eq_true, ↓reduceIte]
    have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hp
    linear_combination -BS 0 1 * h1
  have hzp1 : ζ ^ (w - 1) * ζ = ζ ^ w := by rw [zpow_sub_one₀ hp, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have hzp2 : ζ ^ w * ζ = ζ ^ (w + 1) := (zpow_add_one₀ hp w).symm
  unfold e1RelDerivL
  change fderiv ℂ (fun q : Point × ℂ => q.2 ^ w * fS (q.1, q.2⁻¹)) (x, ζ) LN -
      (w : ℂ) * e1AlphaLineAlpha BN false ζ * (ζ ^ w * fS (x, ζ⁻¹)) =
    ζ ^ (w + 1) * (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹))
  rw [hfderiv_eq]
  have happ : (ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ invMap (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ)) LN =
      ζ ^ w * (fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ invMap (x, ζ) LN)) +
        fS (x, ζ⁻¹) * ((w : ℂ) * ζ ^ (w - 1) * LN.2) := by
    change ζ ^ w * fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ invMap (x, ζ) LN) +
      fS (x, ζ⁻¹) * (((w : ℂ) * ζ ^ (w - 1)) * LN.2) = _
    ring
  rw [happ, hinv_alpha, map_smul, smul_eq_mul, hdζ, hαN]
  linear_combination (w : ℂ) * fS (x, ζ⁻¹) * ζ ^ w * hsub +
    (w : ℂ) * fS (x, ζ⁻¹) * e1AlphaSpinQuad BS false ζ * hzp1 +
    (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹)) * hzp2

private theorem e5p_laurent_split_at (hAnnCauchy : T_holo_annulus_cauchy_integral)
    {r_lo r_hi : ℝ} (hr_lo : r_lo < 5 / 6) (hr_hi : 6 / 5 < r_hi)
    {F : Point × ℂ → ℂ} {x : Point}
    (hFx : DifferentiableOn ℂ (fun z : ℂ => F (x, z))
      {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi})
    (hzero : ∀ j : Fin 5, circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 1 = 0)
    {ζ : ℂ} (hζ1 : (5 / 6 : ℝ) < ‖ζ‖) (hζ2 : ‖ζ‖ < 6 / 5) :
    F (x, ζ) = ζ ^ (-6 : ℤ) * e1LaurentSouth F (x, ζ⁻¹) - e1LaurentNorth F (x, ζ) := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
  have hsub_ann : {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 6 / 5} ⊆
      {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub_inner : {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆
      {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzero56 : ∀ j : Fin 5, circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 (5 / 6 : ℝ) = 0 := by
    intro j
    set c : ℂ := (11 / 12 : ℂ)
    have hc_norm : ‖c‖ = (11 / 12 : ℝ) := by
      rw [show c = ((11 / 12 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
    set g : ℂ → ℂ := fun z => (z - c) * z ^ (j : ℕ) * F (x, z)
    have hg_diff : DifferentiableOn ℂ g {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (((differentiable_id.fun_sub (differentiable_const c)).fun_mul
        (differentiable_pow (j : ℕ))).differentiableOn).fun_mul (hFx.mono hsub_inner)
    have hca := hAnnCauchy g (5 / 6 : ℝ) 1 c (by norm_num) (by rw [hc_norm]; norm_num)
      (by rw [hc_norm]; norm_num) hg_diff
    have hgc : g c = 0 := by simp [g]
    rw [hgc, mul_zero] at hca
    have hcongr : ∀ R : ℝ, R ≠ 11 / 12 → Set.EqOn (fun z : ℂ => (z - c)⁻¹ * g z)
        (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) (sphere (0 : ℂ) R) := by
      intro R hR z hz
      have hne : z - c ≠ 0 := by
        intro h0; have hzc := sub_eq_zero.mp h0
        have h1 : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        rw [hzc, hc_norm] at h1; exact hR h1.symm
      dsimp only [g]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [circleIntegral.integral_congr zero_le_one (hcongr 1 (by norm_num)),
      circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 5 / 6) (hcongr (5 / 6) (by norm_num)),
      hzero j] at hca
    linear_combination -hca
  have hmain := hAnnCauchy (fun z => F (x, z)) (5 / 6 : ℝ) (6 / 5 : ℝ) ζ
    (by norm_num) hζ1 hζ2 (hFx.mono hsub_ann)
  have hci_j : ∀ j : Fin 5, CircleIntegrable
      (fun z : ℂ => ζ ^ (-((j : ℕ) : ℤ) - 1) * (z ^ (j : ℕ) * F (x, z))) 0 (5 / 6 : ℝ) := by
    intro j
    refine ContinuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 5 / 6) ?_
    have hsph : sphere (0 : ℂ) (5 / 6 : ℝ) ⊆ {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := fun z hz => by
      have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
      exact ⟨by linarith, by linarith⟩
    exact continuousOn_const.mul ((continuous_pow (j : ℕ)).continuousOn.mul (hFx.continuousOn.mono hsph))
  have hci_tail : CircleIntegrable (fun z : ℂ =>
      ζ ^ (-6 : ℤ) * (z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z))) 0 (5 / 6 : ℝ) := by
    refine ContinuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 5 / 6) (fun z hz => ?_)
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    have hmem : z ∈ {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi} := ⟨by linarith, by linarith⟩
    have hU : IsOpen {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hden_ne : 1 - ζ⁻¹ * z ≠ 0 := by
      intro h0; have h1' := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1'; rw [norm_mul, norm_inv, h1, norm_one] at hn
      have hlt : ‖ζ‖⁻¹ * (5 / 6 : ℝ) < 1 := by
        rw [inv_mul_lt_iff₀ (by linarith), mul_one]; exact hζ1
      linarith
    have hc1 : ContinuousAt (fun w : ℂ => (1 - ζ⁻¹ * w)⁻¹) z :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ hden_ne
    have hcF : ContinuousAt (fun w : ℂ => F (x, w)) z := (hFx.differentiableAt (hU.mem_nhds hmem)).continuousAt
    exact (continuousAt_const.mul (((continuous_pow 5).continuousAt.mul hc1).mul hcF)).continuousWithinAt
  have hinner_congr : Set.EqOn (fun z : ℂ => -((z - ζ)⁻¹ * F (x, z)))
      (fun z : ℂ =>
        ζ ^ (-6 : ℤ) * (z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z)) +
        (ζ ^ (-(((0 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((0 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((1 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((1 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((2 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((2 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((3 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((3 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((4 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((4 : Fin 5) : ℕ) * F (x, z))))
      (sphere (0 : ℂ) (5 / 6 : ℝ)) := by
    intro z hz
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    have hden_ne : 1 - ζ⁻¹ * z ≠ 0 := by
      intro h0; have h1' := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1'; rw [norm_mul, norm_inv, h1, norm_one] at hn
      have hlt : ‖ζ‖⁻¹ * (5 / 6 : ℝ) < 1 := by
        rw [inv_mul_lt_iff₀ (by linarith), mul_one]; exact hζ1
      linarith
    set u := ζ⁻¹
    have hzu : ζ * u = 1 := mul_inv_cancel₀ hζ0
    have hfrac : -(z - ζ)⁻¹ = u * (1 - u * z)⁻¹ := by
      have hprod : (z - ζ) * (-(u * (1 - u * z)⁻¹)) = 1 := by
        have hmul : (z - ζ) = -ζ * (1 - u * z) := by linear_combination -z * hzu
        rw [hmul]; have hcancel1 := mul_inv_cancel₀ hden_ne
        linear_combination (1 - u * z) * (1 - u * z)⁻¹ * hzu + hcancel1
      linear_combination eq_inv_of_mul_eq_one_right hprod
    have hgeom : u * (1 - u * z)⁻¹ =
        u ^ 6 * (z ^ 5 * (1 - u * z)⁻¹) +
        (u + u ^ 2 * z + u ^ 3 * z ^ 2 + u ^ 4 * z ^ 3 + u ^ 5 * z ^ 4) := by
      have hmul : (1 - u * z) * (u ^ 6 * (z ^ 5 * (1 - u * z)⁻¹) +
          (u + u ^ 2 * z + u ^ 3 * z ^ 2 + u ^ 4 * z ^ 3 + u ^ 5 * z ^ 4)) = u := by
        linear_combination u ^ 6 * z ^ 5 * mul_inv_cancel₀ hden_ne
      have := congrArg (fun c => (1 - u * z)⁻¹ * c) hmul
      rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul] at this
      linear_combination -this
    have hz1 : ζ ^ (-(((0 : Fin 5) : ℕ) : ℤ) - 1) = u := by change ζ ^ (-1 : ℤ) = u; exact zpow_neg_one ζ
    have hz2 : ζ ^ (-(((1 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 2 := by change ζ ^ (-((2 : ℕ) : ℤ)) = u ^ 2; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz3 : ζ ^ (-(((2 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 3 := by change ζ ^ (-((3 : ℕ) : ℤ)) = u ^ 3; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz4 : ζ ^ (-(((3 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 4 := by change ζ ^ (-((4 : ℕ) : ℤ)) = u ^ 4; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz5 : ζ ^ (-(((4 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 5 := by change ζ ^ (-((5 : ℕ) : ℤ)) = u ^ 5; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz6 : ζ ^ (-6 : ℤ) = u ^ 6 := by change ζ ^ (-((6 : ℕ) : ℤ)) = u ^ 6; rw [zpow_neg, zpow_natCast, inv_pow]
    dsimp only; rw [hz1, hz2, hz3, hz4, hz5, hz6]
    have hf0 : ((0 : Fin 5) : ℕ) = 0 := rfl; have hf1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have hf2 : ((2 : Fin 5) : ℕ) = 2 := rfl; have hf3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hf4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [hf0, hf1, hf2, hf3, hf4]
    linear_combination F (x, z) * (hfrac.trans hgeom)
  have hneg_ci : -(∮ z in C(0, (5 / 6 : ℝ)), (z - ζ)⁻¹ * F (x, z)) =
      ∮ z in C(0, (5 / 6 : ℝ)), -((z - ζ)⁻¹ * F (x, z)) := by
    unfold circleIntegral; simp only [smul_neg, intervalIntegral.integral_neg]
  have hinner_eq : -(∮ z in C(0, (5 / 6 : ℝ)), (z - ζ)⁻¹ * F (x, z)) =
      ζ ^ (-6 : ℤ) * ∮ z in C(0, (5 / 6 : ℝ)), z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z) := by
    rw [hneg_ci, circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 5 / 6) hinner_congr]
    have hci_s01 := e5p_ci_add (hci_j 0) (hci_j 1)
    have hci_s02 := e5p_ci_add hci_s01 (hci_j 2)
    have hci_s03 := e5p_ci_add hci_s02 (hci_j 3)
    have hci_s04 := e5p_ci_add hci_s03 (hci_j 4)
    rw [circleIntegral.integral_add hci_tail hci_s04,
      circleIntegral.integral_add hci_s03 (hci_j 4),
      circleIntegral.integral_add hci_s02 (hci_j 3),
      circleIntegral.integral_add hci_s01 (hci_j 2),
      circleIntegral.integral_add (hci_j 0) (hci_j 1),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      hzero56 0, hzero56 1, hzero56 2, hzero56 3, hzero56 4]
    ring
  unfold e1LaurentNorth e1LaurentSouth
  have hdiv := congrArg (fun c => (2 * (Real.pi : ℂ) * I)⁻¹ * c) hmain
  rw [← mul_assoc, inv_mul_cancel₀ e5p_two_pi_I_ne_zero, one_mul] at hdiv
  linear_combination -hdiv + (2 * (Real.pi : ℂ) * I)⁻¹ * hinner_eq

private theorem e5p_laurent_horiz (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hNegZero : T_holo_entire_negative_growth_zero)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {ε_sub r_lo r_hi : ℝ}
    (hr_lo : r_lo < 5 / 6) (hr_hi : 6 / 5 < r_hi) {F : Point × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : Point) ε_sub ×ˢ {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi}))
    (hL : AnalyticOnNhd ℂ (e1LaurentNorth F) (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) ∧
      AnalyticOnNhd ℂ (e1LaurentSouth F) (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)))
    (hF_horiz : ∀ p ∈ ball (0 : Point) ε_sub ×ˢ {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi},
      ∀ C : SpinIndex, e1RelDerivL g E false C (-6) F p = 0)
    (hzero : ∀ x ∈ ball (0 : Point) ε_sub, ∀ j : Fin 5,
      circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 1 = 0) :
    (∀ p ∈ ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ), ∀ A : SpinIndex,
      e1RelDerivE g E false A (-6) (e1LaurentNorth F) p = 0) ∧
    (∀ p ∈ ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ), ∀ A : SpinIndex,
      e1RelDerivE g E true A (-6) (e1LaurentSouth F) p = 0) := by
  set VN := e1LaurentNorth F
  set VS := e1LaurentSouth F
  have hrelL_zero : ∀ x ∈ ball (0 : Point) ε_sub, ∀ C : SpinIndex,
      (∀ ζ ∈ ball (0 : ℂ) (6 / 5 : ℝ), e1RelDerivL g E false C (-6) VN (x, ζ) = 0) ∧
      (∀ ξ ∈ ball (0 : ℂ) (6 / 5 : ℝ), e1RelDerivL g E true C (-6) VS (x, ξ) = 0) := by
    intro x hx C
    set gN : ℂ → ℂ := fun ζ => e1RelDerivL g E false C (-6) VN (x, ζ)
    set gS : ℂ → ℂ := fun ξ => e1RelDerivL g E true C (-6) VS (x, ξ)
    have hvec_diff : ∀ a : Bool, Differentiable ℂ (fun w : ℂ => e1AlphaField g E a C (x, w)) := by
      intro a
      have h1 : Differentiable ℂ (fun w : ℂ => e1AlphaSpaceVec E a C (x, w)) := by
        refine differentiable_pi.mpr (fun r => ?_)
        have heq : (fun w : ℂ => e1AlphaSpaceVec E a C (x, w) r) =
            if a then fun w => (-1 : ℂ) * E x r (C, 0) + w * E x r (C, 1)
            else fun w => (-w) * E x r (C, 0) + E x r (C, 1) := by
          cases a <;> funext w <;>
            (rw [e5p_alphaSpaceVec_apply, (e5p_alphaPiUp_eq _ w).1, (e5p_alphaPiUp_eq _ w).2]
             simp only [Bool.false_eq_true, ↓reduceIte]; ring)
        rw [heq]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ((differentiable_id.neg).fun_mul (differentiable_const _)).fun_add (differentiable_const _)
        · simp only [↓reduceIte]
          exact (differentiable_const _).fun_add (differentiable_id.fun_mul (differentiable_const _))
      have h2 : Differentiable ℂ (fun w : ℂ => (e1AlphaField g E a C (x, w)).2) := by
        have hB : ∀ i j : SpinIndex, Differentiable ℂ
            (fun w : ℂ => e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) i j) := fun i j => by
          unfold e1PrimedSpinConnDir; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Differentiable.fun_sum (fun m _ => (differentiable_pi.mp h1 m).fun_mul (differentiable_const _))
        change Differentiable ℂ (fun w : ℂ => (if a then (-1 : ℂ) else 1) *
          e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w)
        refine (differentiable_const _).fun_mul ?_
        have heq : (fun w : ℂ => e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w) =
            fun w => if a then
              -(e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 0) +
                (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 1 -
                  e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 0) * w +
                e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 1 * w ^ 2
            else
              e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 1 +
                (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 1 -
                  e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 0) * w -
                e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 0 * w ^ 2 :=
          funext (fun w => e5p_alphaSpinQuad_eq _ a w)
        rw [heq]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ((hB 0 1).fun_add (((hB 1 1).fun_sub (hB 0 0)).fun_mul differentiable_id)).fun_sub
            ((hB 1 0).fun_mul (differentiable_pow 2))
        · simp only [↓reduceIte]
          exact (((hB 1 0).neg).fun_add (((hB 1 1).fun_sub (hB 0 0)).fun_mul differentiable_id)).fun_add
            ((hB 0 1).fun_mul (differentiable_pow 2))
      exact h1.prodMk h2
    have hα_diff : ∀ a : Bool, Differentiable ℂ (fun w : ℂ =>
        e1AlphaLineAlpha (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w) := by
      intro a
      have h1 : Differentiable ℂ (fun w : ℂ => e1AlphaSpaceVec E a C (x, w)) := fun w => (hvec_diff a w).fst
      have hB : ∀ i j : SpinIndex, Differentiable ℂ
          (fun w : ℂ => e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) i j) := fun i j => by
        unfold e1PrimedSpinConnDir; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Differentiable.fun_sum (fun m _ => (differentiable_pi.mp h1 m).fun_mul (differentiable_const _))
      unfold e1AlphaLineAlpha
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hB 1 1).fun_sub ((hB 1 0).fun_mul differentiable_id)
      · simp only [↓reduceIte]; exact (hB 0 0).fun_sub ((hB 0 1).fun_mul differentiable_id)
    have hgN_diff : DifferentiableOn ℂ gN (ball (0 : ℂ) (6 / 5 : ℝ)) := fun ζ hζ => by
      have hfd := e5p_diffAt_right (hL.1 (x, ζ) ⟨hx, hζ⟩).fderiv.differentiableAt
      have hV := e5p_diffAt_right (hL.1 (x, ζ) ⟨hx, hζ⟩).differentiableAt
      exact ((hfd.clm_apply (hvec_diff false ζ)).fun_sub
        (((differentiableAt_const ((-6 : ℤ) : ℂ)).fun_mul (hα_diff false ζ)).fun_mul hV)).differentiableWithinAt
    have hgS_diff : DifferentiableOn ℂ gS (ball (0 : ℂ) (6 / 5 : ℝ)) := fun ξ hξ => by
      have hfd := e5p_diffAt_right (hL.2 (x, ξ) ⟨hx, hξ⟩).fderiv.differentiableAt
      have hV := e5p_diffAt_right (hL.2 (x, ξ) ⟨hx, hξ⟩).differentiableAt
      exact ((hfd.clm_apply (hvec_diff true ξ)).fun_sub
        (((differentiableAt_const ((-6 : ℤ) : ℂ)).fun_mul (hα_diff true ξ)).fun_mul hV)).differentiableWithinAt
    have hrelNS : ∀ ζ : ℂ, (5 / 6 : ℝ) < ‖ζ‖ → ‖ζ‖ < 6 / 5 → gN ζ = ζ ^ (-5 : ℤ) * gS ζ⁻¹ := by
      intro ζ hζ1 hζ2
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
      have hζinv65 : ζ⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
        rw [mem_ball_zero_iff, norm_inv]
        have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 6) hζ1
        have hinv : ((5 / 6 : ℝ))⁻¹ = (6 / 5 : ℝ) := by norm_num
        rwa [hinv] at hlt
      set Ω_mid : Set (Point × ℂ) := ball (0 : Point) ε_sub ×ˢ {w : ℂ | (5 / 6 : ℝ) < ‖w‖ ∧ ‖w‖ < 6 / 5}
      have hΩ_mid : IsOpen Ω_mid := isOpen_ball.prod
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      have hev : F =ᶠ[𝓝 (x, ζ)] (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹) - VN q) := by
        refine Filter.Eventually.mono (hΩ_mid.mem_nhds ⟨hx, hζ1, hζ2⟩) (fun q hq => ?_)
        have hFq : DifferentiableOn ℂ (fun z => F (q.1, z))
            {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} :=
          hF.comp ((differentiable_const q.1).prodMk differentiable_id).differentiableOn (fun z hz => ⟨hq.1, hz⟩)
        exact e5p_laurent_split_at hAnnCauchy hr_lo hr_hi hFq (hzero q.1 hq.1) hq.2.1 hq.2.2
      have hVS_at : DifferentiableAt ℂ VS (x, ζ⁻¹) := (hL.2 (x, ζ⁻¹) ⟨hx, hζinv65⟩).differentiableAt
      have hVN_at : DifferentiableAt ℂ VN (x, ζ) := (hL.1 (x, ζ) ⟨hx, mem_ball_zero_iff.mpr hζ2⟩).differentiableAt
      have hVS_rot_at : DifferentiableAt ℂ (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) := by
        have hpow := e5p_diffAt_comp (differentiableAt_snd (p := (x, ζ)))
          (hasDerivAt_zpow (-6) ζ (Or.inl hζ0)).differentiableAt
        have hinv_s := e5p_diffAt_comp (differentiableAt_snd (p := (x, ζ)))
          (hasDerivAt_inv hζ0).differentiableAt
        have hVS_c : DifferentiableAt ℂ (fun q : Point × ℂ => VS (q.1, q.2⁻¹)) (x, ζ) :=
          e5p_diffAt_comp ((differentiableAt_fst (p := (x, ζ))).prodMk hinv_s) hVS_at
        exact hpow.fun_mul hVS_c
      have hF0 : e1RelDerivL g E false C (-6) F (x, ζ) = 0 :=
        hF_horiz (x, ζ) ⟨hx, by linarith, by linarith⟩ C
      have hsub : e1RelDerivL g E false C (-6) F (x, ζ) =
          e1RelDerivL g E false C (-6) (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) - gN ζ := by
        unfold gN; unfold e1RelDerivL
        rw [hev.fderiv_eq, hev.self_of_nhds]
        have hfd := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaField g E false C (x, ζ)))
          (fderiv_fun_sub hVS_rot_at hVN_at)
        change fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹) - VN q) (x, ζ)
            (e1AlphaField g E false C (x, ζ)) =
          fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) (e1AlphaField g E false C (x, ζ)) -
            fderiv ℂ VN (x, ζ) (e1AlphaField g E false C (x, ζ)) at hfd
        rw [hfd]; ring
      have hcc := e5p_relDerivL_chart_change_at g E (p := (x, ζ)) (w := -6) hζ0 hVS_at C
      rw [hsub, hcc] at hF0
      change ζ ^ (-5 : ℤ) * gS ζ⁻¹ - gN ζ = 0 at hF0
      linear_combination -hF0
    have hrelSN : ∀ ξ : ℂ, (5 / 6 : ℝ) < ‖ξ‖ → ‖ξ‖ < 6 / 5 → gS ξ = ξ ^ (-5 : ℤ) * gN ξ⁻¹ := by
      intro ξ h1 h2
      have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
      have hi1 : (5 / 6 : ℝ) < ‖ξ⁻¹‖ := by
        rw [norm_inv]
        have hlt := inv_strictAnti₀ (by linarith) h2
        have hinv : ((6 / 5 : ℝ))⁻¹ = (5 / 6 : ℝ) := by norm_num
        rwa [hinv] at hlt
      have hi2 : ‖ξ⁻¹‖ < 6 / 5 := by
        rw [norm_inv]
        have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
        have hinv : ((5 / 6 : ℝ))⁻¹ = (6 / 5 : ℝ) := by norm_num
        rwa [hinv] at hlt
      have hcc := hrelNS ξ⁻¹ hi1 hi2; rw [inv_inv] at hcc
      rw [hcc, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hξ0]; simp
    set hN : ℂ → ℂ := fun w => if ‖w‖ < 11 / 10 then gN w else w ^ (-5 : ℤ) * gS w⁻¹
    set hS : ℂ → ℂ := fun w => if ‖w‖ < 11 / 10 then gS w else w ^ (-5 : ℤ) * gN w⁻¹
    have hhN_diff : Differentiable ℂ hN := by
      intro w
      by_cases hw : ‖w‖ < 11 / 10
      · have hev : hN =ᶠ[𝓝 w] gN := Filter.Eventually.mono
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
          (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
        exact (hgN_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).congr_of_eventuallyEq hev
      · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
        have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
        have hev : hN =ᶠ[𝓝 w] (fun t => t ^ (-5 : ℤ) * gS t⁻¹) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
            (fun t ht => by
              by_cases ht2 : ‖t‖ < 11 / 10
              · rw [show hN t = gN t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
                exact hrelNS t (by linarith) (by linarith)
              · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
        have hwi : w⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
          rw [mem_ball_zero_iff, norm_inv]; have := inv_lt_one_of_one_lt₀ hw1; linarith
        have hcomp := e5p_diffAt_comp (hasDerivAt_inv hw0).differentiableAt
          (hgS_diff.differentiableAt (isOpen_ball.mem_nhds hwi))
        exact ((hasDerivAt_zpow (-5) w (Or.inl hw0)).differentiableAt.fun_mul hcomp).congr_of_eventuallyEq hev
    have hhS_diff : Differentiable ℂ hS := by
      intro w
      by_cases hw : ‖w‖ < 11 / 10
      · have hev : hS =ᶠ[𝓝 w] gS := Filter.Eventually.mono
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
          (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
        exact (hgS_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).congr_of_eventuallyEq hev
      · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
        have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
        have hev : hS =ᶠ[𝓝 w] (fun t => t ^ (-5 : ℤ) * gN t⁻¹) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
            (fun t ht => by
              by_cases ht2 : ‖t‖ < 11 / 10
              · rw [show hS t = gS t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
                exact hrelSN t (by linarith) (by linarith)
              · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
        have hwi : w⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
          rw [mem_ball_zero_iff, norm_inv]; have := inv_lt_one_of_one_lt₀ hw1; linarith
        have hcomp := e5p_diffAt_comp (hasDerivAt_inv hw0).differentiableAt
          (hgN_diff.differentiableAt (isOpen_ball.mem_nhds hwi))
        exact ((hasDerivAt_zpow (-5) w (Or.inl hw0)).differentiableAt.fun_mul hcomp).congr_of_eventuallyEq hev
    have hhNS : ∀ w : ℂ, w ≠ 0 → hN w = w ^ (-5 : ℤ) * hS w⁻¹ := by
      intro w hw0
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      by_cases hw2 : ‖w‖ < 11 / 10
      · rw [show hN w = gN w from ite_eq_left_iff.mpr (fun h => (h hw2).elim)]
        by_cases hwi2 : ‖w⁻¹‖ < 11 / 10
        · rw [show hS w⁻¹ = gS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
          have hgt : (10 / 11 : ℝ) < ‖w‖ := by
            rw [norm_inv] at hwi2
            have hlt := inv_strictAnti₀ (by positivity : (0 : ℝ) < ‖w‖⁻¹) hwi2
            have hinv : ((11 / 10 : ℝ))⁻¹ = (10 / 11 : ℝ) := by norm_num
            simpa only [inv_inv, hinv] using hlt
          exact hrelNS w (by linarith) (by linarith)
        · rw [show hS w⁻¹ = (w⁻¹) ^ (-5 : ℤ) * gN (w⁻¹)⁻¹ from ite_eq_right_iff.mpr (fun h => (hwi2 h).elim)]
          rw [inv_inv, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]; simp
      · rw [show hN w = w ^ (-5 : ℤ) * gS w⁻¹ from ite_eq_right_iff.mpr (fun h => (hw2 h).elim)]
        have hwi2 : ‖w⁻¹‖ < 11 / 10 := by
          rw [norm_inv]; have := inv_anti₀ (by norm_num) (not_lt.mp hw2); linarith
        rw [show hS w⁻¹ = gS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
    have hhSN : ∀ w : ℂ, w ≠ 0 → hS w = w ^ (-5 : ℤ) * hN w⁻¹ := by
      intro w hw0
      have h1 := hhNS w⁻¹ (inv_ne_zero hw0); rw [inv_inv] at h1
      rw [h1, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]; simp
    have hN0 := hNegZero (-5) hN hS (by norm_num) hhN_diff hhS_diff.continuous hhNS
    have hS0 := hNegZero (-5) hS hN (by norm_num) hhS_diff hhN_diff.continuous hhSN
    refine ⟨fun ζ hζ => ?_, fun ξ hξ => ?_⟩
    · have hζ65 : ‖ζ‖ < 6 / 5 := mem_ball_zero_iff.mp hζ
      by_cases hz2 : ‖ζ‖ < 11 / 10
      · have h1 := hN0 ζ; rwa [show hN ζ = gN ζ from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
      · have h1 := hN0 ζ
        rw [show hN ζ = ζ ^ (-5 : ℤ) * gS ζ⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
        change gN ζ = 0; rw [hrelNS ζ (by linarith [not_lt.mp hz2]) hζ65]; exact h1
    · have hξ65 : ‖ξ‖ < 6 / 5 := mem_ball_zero_iff.mp hξ
      by_cases hz2 : ‖ξ‖ < 11 / 10
      · have h1 := hS0 ξ; rwa [show hS ξ = gS ξ from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
      · have h1 := hS0 ξ
        rw [show hS ξ = ξ ^ (-5 : ℤ) * gN ξ⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
        change gS ξ = 0; rw [hrelSN ξ (by linarith [not_lt.mp hz2]) hξ65]; exact h1
  refine ⟨fun p hp A => ?_, fun p hp A => ?_⟩
  · rw [e5p_relDerivE_eq_sum_relDerivL]; apply Finset.sum_eq_zero; intro C _
    rw [(hrelL_zero p.1 hp.1 C).1 p.2 hp.2, mul_zero]
  · rw [e5p_relDerivE_eq_sum_relDerivL]; apply Finset.sum_eq_zero; intro C _
    rw [(hrelL_zero p.1 hp.1 C).2 p.2 hp.2, mul_zero]


/-! ### Part 3: Joint analyticity of pullback, `P_Z` (with masslessness), Laurent splitting, and `e1CoboundaryCochain` -/

private def e5p_param_spinCount4 (B : Fin 4 → SpinIndex) : ℕ := ∑ i : Fin 4, (B i : ℕ)

private theorem e5p_param_prod_piLow4_eq_pow (B : Fin 4 → SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ e5p_param_spinCount4 B := by
  have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i; generalize B i = bi; fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e5p_param_spinCount4
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private theorem e5p_param_pullback_analytic_gen
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W_sub : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε ε_sub r_lo r_hi : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in O_sub : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hWsub : W_sub ⊆ W) (hε_le : ε_sub ≤ ε) (hr_hi_2 : r_hi ≤ 2)
    (hH_sub : ∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ ζ : ℂ, r_lo < ‖ζ‖ → ‖ζ‖ < r_hi →
      H p false (x, ζ) ∈ O_sub ∧ H p false (x, ζ) ∈ U_in false)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W_sub ×ˢ O_sub)) :
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2)
      (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi})) := by
  have hPF := (e5p_param_parallel_and_lineTrans_analytic hIntFDeriv hOsgood hFam).1
  intro q hq
  have hqW : q.1 ∈ W := hWsub hq.1
  have hbp := hFam.2.2.2.2.2.1 q.1 hqW
  have hDatap := hbp.2.2.1
  have hHmem := hH_sub q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2.1 hq.2.2.2
  have hpr : q.2.1 ∈ ball (0 : Point) r := ball_subset_ball (hε_le.trans (le_of_lt hDatap.2.2.1)) hq.2.1
  have hp2 : q.2.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hq.2.2.2])
  have hpU_in : H q.1 false q.2 ∈ U_in false := hHmem.2
  have hpU : H q.1 false q.2 ∈ U q.1 false := hbp.2.2.2.1 false hpU_in
  have hfree : e1AlphaFree false q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
    ((hDatap.2.2.2.2.2.1 false).2.2.2.2.2 q.2 ⟨hpr, hp2⟩ hpU).1
  have hH_an : AnalyticAt ℂ (fun s : P × (Point × ℂ) => H s.1 false s.2) q :=
    hFam.2.2.2.2.2.2.2.2.2.2.2.1 false q ⟨hqW, hpr, hp2⟩
  have hfree_an : AnalyticAt ℂ (fun s : P × (Point × ℂ) => e1AlphaFree false s.2.1) q :=
    AnalyticAt.pi (fun B =>
      (((ContinuousLinearMap.proj (B, (1 : SpinIndex)) : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ Point ℂ)).comp
        (ContinuousLinearMap.snd ℂ P (Point × ℂ))).analyticAt q)
  have ht_an := e5p_analyticAt_comp
    (e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (e5p_analyticAt_prodMk hfree_an hH_an))
    ((hPF false).2 (q.1, (e1AlphaFree false q.2.1, H q.1 false q.2)) ⟨hqW, hfree, hpU_in⟩)
  have hb_an := e5p_analyticAt_comp
    (e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) hH_an)
    (hb (q.1, H q.1 false q.2) ⟨hq.1, hHmem.1⟩)
  exact ht_an.fun_mul hb_an

private theorem e5p_param_pullback_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in)) :
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2)
      (W ×ˢ (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4})) :=
  e5p_param_pullback_analytic_gen hIntFDeriv hOsgood hFam Subset.rfl le_rfl (by norm_num)
    (fun p hp => (hFam.2.2.2.2.2.1 p hp).2.2.2.2.2.2) hb

private theorem e5p_param_PZ_analytic
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in)) :
    ∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
      e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
      (W ×ˢ ball (0 : Point) ε) := by
  set F : P × (Point × ℂ) → ℂ := fun q =>
    e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2
  have hF_an : AnalyticOnNhd ℂ F
      (W ×ˢ (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4})) :=
    e5p_param_pullback_analytic hIntFDeriv hOsgood hFam hb
  have hsph1 : sphere (0 : ℂ) |(1 : ℝ)| ⊆ {z : ℂ | (5 / 4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5 / 4} := fun z hz => by
    rw [abs_one] at hz; have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  intro B
  set Ω₁ : Set (P × Point) := W ×ˢ ball (0 : Point) ε
  have hΩ₁ : IsOpen Ω₁ := hFam.1.prod isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun q : P × Point =>
      e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B) Ω₁ := by
    unfold e1CurvedContour2Chart e1Spin4Contour
    refine (differentiableOn_const ((2 * (Real.pi : ℂ) * I)⁻¹)).fun_mul
      (hCircDiff (P × Point) Ω₁
        (fun q z => (∏ i : Fin 4, e1AlphaPiLow false z (B i)) * F (q.1, (q.2, z)))
        0 1 hΩ₁ ?_ ?_)
    · intro q hq
      have hmem : (q.1.1, (q.1.2, q.2)) ∈
          W ×ˢ (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4}) :=
        ⟨hq.1.1, hq.1.2, hsph1 hq.2⟩
      have hpow_c : ContinuousAt (fun s : (P × Point) × ℂ =>
          ∏ i : Fin 4, e1AlphaPiLow false s.2 (B i)) q := by
        have heq : (fun s : (P × Point) × ℂ => ∏ i : Fin 4, e1AlphaPiLow false s.2 (B i)) =
            fun s => s.2 ^ e5p_param_spinCount4 B := funext (fun s => e5p_param_prod_piLow4_eq_pow B s.2)
        rw [heq]
        exact ((continuous_pow _).comp continuous_snd).continuousAt
      have hmap_c : ContinuousAt (fun s : (P × Point) × ℂ => (s.1.1, (s.1.2, s.2))) q :=
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousAt
      have hF_c := e5p_contAt_comp hmap_c (hF_an (q.1.1, (q.1.2, q.2)) hmem).continuousAt
      exact (hpow_c.mul hF_c).continuousWithinAt
    · intro z hz q hq
      have hmem : (q.1, (q.2, z)) ∈
          W ×ˢ (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4}) :=
        ⟨hq.1, hq.2, hsph1 hz⟩
      have hmap_d : DifferentiableAt ℂ (fun s : P × Point => (s.1, (s.2, z))) q :=
        (differentiableAt_fst (p := q)).prodMk
          ((differentiableAt_snd (p := q)).prodMk (differentiableAt_const (x := q) z))
      have hF_d := e5p_diffAt_comp hmap_d (hF_an (q.1, (q.2, z)) hmem).differentiableAt
      exact ((differentiableAt_const _).fun_mul hF_d).differentiableWithinAt
  exact hOsgood (P × Point) Ω₁ _ hΩ₁ hdiff

private theorem e5p_param_PZ_massless
    (hStage2 : T_e_1_complete_fiber_splitting)
    (hStage3 : T_e_1_penrose_inverse)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in)) :
    ∀ p ∈ W, IsNegMasslessOn (g p) (E p) ε
      (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)) := by
  have hF_b_an := e5p_param_pullback_analytic hIntFDeriv hOsgood hFam hb
  intro p hpW
  have hbp := hFam.2.2.2.2.2.1 p hpW
  have hDatap := hbp.2.2.1
  have hε_pos : 0 < ε := hDatap.2.1
  have hεr : ε < r := hDatap.2.2.1
  have h2rR0 : 2 * r < R₀ := hDatap.2.2.2.1
  have hS3 := hStage3 (Λ p) (g p) ρ (E p) R₀ r ε (U p) (O p) (φ p) (H p) (Γ p)
    hbp.1 hbp.2.1 hFam.2.2.1 hDatap
  set Fp := e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)
  have hFp_diff : DifferentiableOn ℂ Fp
      (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4}) :=
    fun q hq => (e5p_analyticAt_right (hF_b_an (p, q) ⟨hpW, hq⟩)).differentiableAt.differentiableWithinAt
  have hPFN := hS3.1.1 false
  have hFp_horiz : ∀ q ∈ ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4},
      ∀ A : SpinIndex, e1RelDerivL (g p) (E p) false A (-6) Fp q = 0 := by
    intro q hq A
    have hHmem := hbp.2.2.2.2.2.2 q.1 hq.1 q.2 hq.2.1 hq.2.2
    have hqr : q.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hεr) hq.1
    have hq2 : q.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hq.2.2])
    have hqU : H p false q ∈ U p false := hbp.2.2.2.1 false hHmem.2
    have hb_at : DifferentiableAt ℂ (b p) (H p false q) :=
      (e5p_analyticAt_right (hb (p, H p false q) ⟨hpW, hHmem.1⟩)).differentiableAt
    have hqR0 : q.1 ∈ ball (0 : Point) R₀ := ball_subset_ball (by linarith) hq.1
    have hq4 : q.2 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith [hq.2.2])
    exact e5p_relDerivL_zero_of_relDerivE_zero (g p) (E p) hDatap.1 false (-6) ⟨hqR0, hq4⟩
      (fun C => e5p_quotient_pullback_horiz hDatap false
        ⟨hPFN.2.1, fun lam hlam w hw C' => (hPFN.2.2.2 lam hlam w hw).2.2 C'⟩
        ⟨hqr, hq2⟩ hqU hb_at C) A
  exact (hStage2 (Λ p) (g p) ρ (E p) hbp.1 hbp.2.1).2.2.2.1 ε (5 / 4 : ℝ) Fp
    (fun _ _ => 0) (fun _ _ => 0) hε_pos (by linarith [hFam.2.2.1]) (by norm_num)
    hFp_diff (fun _ => differentiableOn_const 0) (fun _ => differentiableOn_const 0)
    (fun A x hx ζ hζ1 hζ2 => by simp [hFp_horiz (x, ζ) ⟨hx, hζ1, hζ2⟩ A])

private theorem e5p_param_laurentNorth_analytic
    (hCircDiff : T_holo_circle_integral_differentiable) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W_sub : Set P} {ε_sub r_lo r_hi : ℝ} (hW : IsOpen W_sub)
    (hr_lo : r_lo < 5 / 6) (hr_hi : 6 / 5 < r_hi)
    {F : P → Point × ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => F q.1 q.2)
      (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}))) :
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => e1LaurentNorth (F q.1) q.2)
      (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ))) := by
  have hsph65 : sphere (0 : ℂ) |(6 / 5 : ℝ)| ⊆ {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := fun z hz => by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at hz
    have h1 : ‖z‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨by linarith, by linarith⟩
  set Ω₂ : Set (P × (Point × ℂ)) := W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ))
  have hΩ₂ : IsOpen Ω₂ := hW.prod (isOpen_ball.prod isOpen_ball)
  have hdiff : DifferentiableOn ℂ (fun q : P × (Point × ℂ) => e1LaurentNorth (F q.1) q.2) Ω₂ := by
    unfold e1LaurentNorth
    refine (differentiableOn_const (-(2 * (Real.pi : ℂ) * I)⁻¹)).fun_mul
      (hCircDiff (P × (Point × ℂ)) Ω₂
        (fun q z => (z - q.2.2)⁻¹ * F q.1 (q.2.1, z)) 0 (6 / 5 : ℝ) hΩ₂ ?_ ?_)
    · intro q hq
      have hz1 : ‖q.2‖ = 6 / 5 := by
        have h := hq.2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at h
        exact mem_sphere_zero_iff_norm.mp h
      have hp2 : ‖q.1.2.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.1.2.2
      have hne : q.2 - q.1.2.2 ≠ 0 := by
        intro h0; have h := sub_eq_zero.mp h0; rw [h] at hz1; linarith
      have h1 : ContinuousAt (fun s : (P × (Point × ℂ)) × ℂ => (s.2 - s.1.2.2)⁻¹) q :=
        ((continuous_snd.sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt).inv₀ hne
      have hmap_c : ContinuousAt (fun s : (P × (Point × ℂ)) × ℂ => (s.1.1, (s.1.2.1, s.2))) q :=
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).continuousAt
      have hmem : (q.1.1, (q.1.2.1, q.2)) ∈
          W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}) :=
        ⟨hq.1.1, hq.1.2.1, hsph65 hq.2⟩
      have h2 := e5p_contAt_comp hmap_c (hF_an (q.1.1, (q.1.2.1, q.2)) hmem).continuousAt
      exact (h1.mul h2).continuousWithinAt
    · intro z hz q hq
      have hz1 : ‖z‖ = 6 / 5 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at hz
        exact mem_sphere_zero_iff_norm.mp hz
      have hp2 : ‖q.2.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.2.2
      have hne : z - q.2.2 ≠ 0 := by
        intro h0; have h := sub_eq_zero.mp h0; rw [h] at hz1; linarith
      have hsnd2 : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => s.2.2) q :=
        e5p_diffAt_comp (differentiableAt_snd (p := q)) (differentiableAt_snd (p := q.2))
      have hfst2 : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => s.2.1) q :=
        e5p_diffAt_comp (differentiableAt_snd (p := q)) (differentiableAt_fst (p := q.2))
      have h1 := e5p_diffAt_comp ((differentiableAt_const (x := q) z).fun_sub hsnd2)
        (hasDerivAt_inv hne).differentiableAt
      have hmem : (q.1, (q.2.1, z)) ∈
          W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}) :=
        ⟨hq.1, hq.2.1, hsph65 hz⟩
      have hmap_d : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => (s.1, (s.2.1, z))) q :=
        (differentiableAt_fst (p := q)).prodMk (hfst2.prodMk (differentiableAt_const (x := q) z))
      have h2 := e5p_diffAt_comp hmap_d (hF_an (q.1, (q.2.1, z)) hmem).differentiableAt
      exact (h1.fun_mul h2).differentiableWithinAt
  exact hOsgood (P × (Point × ℂ)) Ω₂ _ hΩ₂ hdiff

private theorem e5p_param_laurentSouth_analytic
    (hCircDiff : T_holo_circle_integral_differentiable) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W_sub : Set P} {ε_sub r_lo r_hi : ℝ} (hW : IsOpen W_sub)
    (hr_lo : r_lo < 5 / 6) (hr_hi : 6 / 5 < r_hi)
    {F : P → Point × ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => F q.1 q.2)
      (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}))) :
    AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => e1LaurentSouth (F q.1) q.2)
      (W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ))) := by
  have hsph56 : sphere (0 : ℂ) |(5 / 6 : ℝ)| ⊆ {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := fun z hz => by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at hz
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨by linarith, by linarith⟩
  set Ω₂ : Set (P × (Point × ℂ)) := W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ))
  have hΩ₂ : IsOpen Ω₂ := hW.prod (isOpen_ball.prod isOpen_ball)
  have hdiff : DifferentiableOn ℂ (fun q : P × (Point × ℂ) => e1LaurentSouth (F q.1) q.2) Ω₂ := by
    unfold e1LaurentSouth
    refine (differentiableOn_const ((2 * (Real.pi : ℂ) * I)⁻¹)).fun_mul
      (hCircDiff (P × (Point × ℂ)) Ω₂
        (fun q z => z ^ (5 : ℕ) * (1 - q.2.2 * z)⁻¹ * F q.1 (q.2.1, z)) 0 (5 / 6 : ℝ) hΩ₂ ?_ ?_)
    · intro q hq
      have hz1 : ‖q.2‖ = 5 / 6 := by
        have h := hq.2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at h
        exact mem_sphere_zero_iff_norm.mp h
      have hp2 : ‖q.1.2.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.1.2.2
      have hne : 1 - q.1.2.2 * q.2 ≠ 0 := by
        intro h0; have he := (sub_eq_zero.mp h0).symm
        have hn := congrArg norm he; rw [norm_mul, hz1, norm_one] at hn; linarith
      have hpow_c : ContinuousAt (fun s : (P × (Point × ℂ)) × ℂ => s.2 ^ (5 : ℕ)) q :=
        ((continuous_pow 5).comp continuous_snd).continuousAt
      have hinv_c : ContinuousAt (fun s : (P × (Point × ℂ)) × ℂ => (1 - s.1.2.2 * s.2)⁻¹) q :=
        ((continuous_const.sub ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd)).continuousAt).inv₀ hne
      have hmap_c : ContinuousAt (fun s : (P × (Point × ℂ)) × ℂ => (s.1.1, (s.1.2.1, s.2))) q :=
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).continuousAt
      have hmem : (q.1.1, (q.1.2.1, q.2)) ∈
          W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}) :=
        ⟨hq.1.1, hq.1.2.1, hsph56 hq.2⟩
      have h2 := e5p_contAt_comp hmap_c (hF_an (q.1.1, (q.1.2.1, q.2)) hmem).continuousAt
      exact ((hpow_c.mul hinv_c).mul h2).continuousWithinAt
    · intro z hz q hq
      have hz1 : ‖z‖ = 5 / 6 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at hz
        exact mem_sphere_zero_iff_norm.mp hz
      have hp2 : ‖q.2.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.2.2
      have hne : 1 - q.2.2 * z ≠ 0 := by
        intro h0; have he := (sub_eq_zero.mp h0).symm
        have hn := congrArg norm he; rw [norm_mul, hz1, norm_one] at hn; linarith
      have hsnd2 : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => s.2.2) q :=
        e5p_diffAt_comp (differentiableAt_snd (p := q)) (differentiableAt_snd (p := q.2))
      have hfst2 : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => s.2.1) q :=
        e5p_diffAt_comp (differentiableAt_snd (p := q)) (differentiableAt_fst (p := q.2))
      have hinv_d := e5p_diffAt_comp
        ((differentiableAt_const (x := q) (1 : ℂ)).fun_sub (hsnd2.fun_mul (differentiableAt_const (x := q) z)))
        (hasDerivAt_inv hne).differentiableAt
      have h1 := (differentiableAt_const (x := q) (z ^ (5 : ℕ))).fun_mul hinv_d
      have hmem : (q.1, (q.2.1, z)) ∈
          W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ {ζ : ℂ | r_lo < ‖ζ‖ ∧ ‖ζ‖ < r_hi}) :=
        ⟨hq.1, hq.2.1, hsph56 hz⟩
      have hmap_d : DifferentiableAt ℂ (fun s : P × (Point × ℂ) => (s.1, (s.2.1, z))) q :=
        (differentiableAt_fst (p := q)).prodMk (hfst2.prodMk (differentiableAt_const (x := q) z))
      have h2 := e5p_diffAt_comp hmap_d (hF_an (q.1, (q.2.1, z)) hmem).differentiableAt
      exact (h1.fun_mul h2).differentiableWithinAt
  exact hOsgood (P × (Point × ℂ)) Ω₂ _ hΩ₂ hdiff

private theorem e5p_param_coboundaryCochain_analytic_gen
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W_sub : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε ε_sub r_lo r_hi : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in O_sub : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hWsub_open : IsOpen W_sub) (hWsub : W_sub ⊆ W)
    (hε_pos : 0 < ε_sub) (hε_le : ε_sub ≤ ε)
    (hr_lo : r_lo < 5 / 6) (hr_hi : 6 / 5 < r_hi) (hr_hi_2 : r_hi ≤ 2)
    (hH_sub : ∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ ζ : ℂ, r_lo < ‖ζ‖ → ‖ζ‖ < r_hi →
      H p false (x, ζ) ∈ O_sub ∧ H p false (x, ζ) ∈ U_in false)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W_sub ×ˢ O_sub)) :
    ∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
      e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
      (W_sub ×ˢ e1QuotientBox (ε_sub / 2) (11 / 10 : ℝ)) := by
  have hε2 : (0 : ℝ) < ε_sub / 2 := by positivity
  have hF_an := e5p_param_pullback_analytic_gen hIntFDeriv hOsgood hFam hWsub hε_le hr_hi_2 hH_sub hb
  have hLN_an := e5p_param_laurentNorth_analytic hCircDiff hOsgood hWsub_open hr_lo hr_hi
    (F := fun p => e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)) hF_an
  have hLS_an := e5p_param_laurentSouth_analytic hCircDiff hOsgood hWsub_open hr_lo hr_hi
    (F := fun p => e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)) hF_an
  intro a q hq
  have hsec_an : AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => (s.1, e1AlphaSection a s.2)) q := by
    have h1 : AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => (e1AlphaSection a s.2).1) q :=
      AnalyticAt.pi (fun idx => by
        rcases idx with ⟨A, A'⟩
        cases a <;> fin_cases A <;> fin_cases A'
        · change AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => s.2 0) q
          exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const
        · change AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => s.2 1) q
          exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const
        · change AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => s.2 0) q
          exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · change AnalyticAt ℂ (fun _ : P × (Fin 3 → ℂ) => (0 : ℂ)) q
          exact analyticAt_const
        · change AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => s.2 1) q
          exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q)
    have h2 : AnalyticAt ℂ (fun s : P × (Fin 3 → ℂ) => (e1AlphaSection a s.2).2) q := by
      have heq : (fun s : P × (Fin 3 → ℂ) => (e1AlphaSection a s.2).2) = fun s => s.2 2 :=
        funext (fun s => by cases a <;> rfl)
      rw [heq]
      exact ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
    exact e5p_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (e5p_analyticAt_prodMk h1 h2)
  have hnorm : ‖(e1AlphaSection a q.2).1‖ < ε_sub / 2 := by
    rw [pi_norm_lt_iff hε2]
    intro idx; rcases idx with ⟨A, A'⟩
    cases a <;> fin_cases A <;> fin_cases A' <;>
      simp [e1AlphaSection, e1AlphaMkPoint, hq.2.1, hq.2.2.1, hε2]
  have h2eq : (e1AlphaSection a q.2).2 = q.2 2 := by cases a <;> rfl
  have hmem : (q.1, e1AlphaSection a q.2) ∈ W_sub ×ˢ (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) :=
    ⟨hq.1, mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by rw [h2eq]; linarith [hq.2.2.2])⟩
  unfold e1CoboundaryCochain
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact e5p_analyticAt_comp hsec_an (hLN_an (q.1, e1AlphaSection false q.2) hmem)
  · simp only [↓reduceIte]
    exact e5p_analyticAt_comp hsec_an (hLS_an (q.1, e1AlphaSection true q.2) hmem)


/-! ### Part 4: Uniform compact tube and generalized uniform §E.4 holomorphic coboundary core -/

private theorem e5p_param_uniform_tube
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W_sub : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε ε_sub : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hWsub_open : IsOpen W_sub) (hWsub_W : W_sub ⊆ W) (hWsub_ne : W_sub.Nonempty)
    (hε_sub_pos : 0 < ε_sub) (hε_sub_le : ε_sub ≤ ε)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W_sub) :
    ∃ (W₀ : Set P) (δ_tube δ' Ct : ℝ),
      IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W_sub ∧
      0 < δ_tube ∧ 0 < δ' ∧ δ' < ε_sub ∧ δ' ≤ δ_tube ∧ 0 < Ct ∧
      (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
      (∀ p ∈ W₀, ∀ (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ),
        ‖lam‖ ≤ δ_tube → ‖z 0‖ ≤ δ_tube → ‖z 1‖ ≤ δ_tube → ‖z 2‖ ≤ 11 / 10 →
        lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
        (Γ p true lam z).1 ∈ ball (0 : Point) ε_sub ∧
        (Γ p true lam z).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ)) ∧
      (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ',
        ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
        ‖e1ParallelFactor6 (g p) (E p) (Γ p) false (e1AlphaFree false x) (H p false (x, w))‖ ≤ Ct) := by
  obtain ⟨p₀, hp₀⟩ := hWsub_ne
  have hPF_fam := (e5p_param_parallel_and_lineTrans_analytic hIntFDeriv hOsgood hFam).1
  set K_P' : Set P := K_P ∪ {p₀}
  have hKP'_comp : IsCompact K_P' := hKP.union isCompact_singleton
  have hKP'_sub : K_P' ⊆ W_sub := Set.union_subset hKPsub (Set.singleton_subset_iff.mpr hp₀)
  set S_good : Set (P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) :=
    {q | q.1 ∈ W_sub ∧ q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧ q.2.2 ∈ U_in false ∧ q.2.2 ∈ U_in true ∧
      (Γ q.1 false q.2.1 q.2.2).1 ∈ ball (0 : Point) ε_sub ∧
      (Γ q.1 false q.2.1 q.2.2).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ) ∧
      (Γ q.1 true q.2.1 q.2.2).1 ∈ ball (0 : Point) ε_sub ∧
      (Γ q.1 true q.2.1 q.2.2).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ)}
  have hS_open : IsOpen S_good := by
    have hΩ : ∀ a : Bool, IsOpen (W_sub ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a)) := fun a =>
      hWsub_open.prod (isOpen_ball.prod (hFam.2.2.2.1 a))
    have hpre : ∀ a : Bool, IsOpen
        {q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) | q ∈ W_sub ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in a) ∧
          Γ q.1 a q.2.1 q.2.2 ∈ ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} := fun a =>
      ((hFam.2.2.2.2.2.2.2.2.2.2.2.2 a).continuousOn.mono
        (Set.prod_mono hWsub_W Subset.rfl)).isOpen_inter_preimage (hΩ a)
        (isOpen_ball.prod isOpen_ball)
    have heq : S_good =
        {q | q ∈ W_sub ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in false) ∧
          Γ q.1 false q.2.1 q.2.2 ∈ ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} ∩
        {q | q ∈ W_sub ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in true) ∧
          Γ q.1 true q.2.1 q.2.2 ∈ ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} := by
      ext q; simp only [S_good, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]; tauto
    rw [heq]; exact (hpre false).inter (hpre true)
  have haxis : ∀ p ∈ W_sub, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ),
      (p, ((0 : Fin 2 → ℂ), (![0, 0, ζ] : Fin 3 → ℂ))) ∈ S_good := by
    intro p hp ζ hζ
    have hbp := hFam.2.2.2.2.2.1 p (hWsub_W hp)
    have hDatap := hbp.2.2.1
    have hU0_in : (![0, 0, ζ] : Fin 3 → ℂ) ∈ U_in false := hFam.2.2.2.2.2.2.1 false ζ hζ
    have hU1_in : (![0, 0, ζ] : Fin 3 → ℂ) ∈ U_in true := hFam.2.2.2.2.2.2.1 true ζ hζ
    have hΓ0 := ((hDatap.2.2.2.2.2.1 false).2.2.1 ![0, 0, ζ] (hbp.2.2.2.1 false hU0_in)).1
    have hΓ1 := ((hDatap.2.2.2.2.2.1 true).2.2.1 ![0, 0, ζ] (hbp.2.2.2.1 true hU1_in)).1
    have h0_2r : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith [hDatap.2.1, hDatap.2.2.1])
    have h0_ε : (0 : Point) ∈ ball (0 : Point) ε_sub :=
      mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hε_sub_pos)
    have hζ65 : ζ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hζ; linarith)
    have hsec0 : (e1AlphaSection false ![0, 0, ζ]).1 = 0 ∧ (e1AlphaSection false ![0, 0, ζ]).2 = ζ :=
      ⟨by funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl, rfl⟩
    have hsec1 : (e1AlphaSection true ![0, 0, ζ]).1 = 0 ∧ (e1AlphaSection true ![0, 0, ζ]).2 = ζ :=
      ⟨by funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl, rfl⟩
    refine ⟨hp, h0_2r, hU0_in, hU1_in, ?_, ?_, ?_, ?_⟩
    · rw [hΓ0, hsec0.1]; exact h0_ε
    · rw [hΓ0, hsec0.2]; exact hζ65
    · rw [hΓ1, hsec1.1]; exact h0_ε
    · rw [hΓ1, hsec1.2]; exact hζ65
  set K_ann : Set ℂ := closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖}
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : ℂ) (6 / 5 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  set K_xw : Set (Point × ℂ) := closedBall (0 : Point) (ε_sub / 2) ×ˢ K_ann
  have hK_xw_comp : IsCompact K_xw := (isCompact_closedBall (0 : Point) (ε_sub / 2)).prod hK_ann_comp
  set K_pb0 : Set (P × (Point × ℂ)) := K_P' ×ˢ K_xw
  have hK_pb0_comp : IsCompact K_pb0 := hKP'_comp.prod hK_xw_comp
  set tN : P × (Point × ℂ) → ℂ := fun q =>
    e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) false (e1AlphaFree false q.2.1) (H q.1 false q.2)
  have htN_contAt : ∀ q ∈ K_pb0, ContinuousAt tN q := by
    intro q hq
    have hqW : q.1 ∈ W := hWsub_W (hKP'_sub hq.1)
    have hbp := hFam.2.2.2.2.2.1 q.1 hqW
    have hDatap := hbp.2.2.1
    have hqx : q.2.1 ∈ ball (0 : Point) ε :=
      ball_subset_ball hε_sub_le (closedBall_subset_ball (by linarith) hq.2.1)
    have hqr : q.2.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hDatap.2.2.1) hqx
    have hq2 : q.2.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hq.2.2.1; linarith)
    have hq54_lo : (5 / 4 : ℝ)⁻¹ < ‖q.2.2‖ := by
      have h56 : (5 / 6 : ℝ) ≤ ‖q.2.2‖ := hq.2.2.2; linarith
    have hq54_hi : ‖q.2.2‖ < 5 / 4 := by
      have := mem_closedBall_zero_iff.mp hq.2.2.1; linarith
    have hHU_in : H q.1 false q.2 ∈ U_in false := (hbp.2.2.2.2.2.2 q.2.1 hqx q.2.2 hq54_lo hq54_hi).2
    have hHU : H q.1 false q.2 ∈ U q.1 false := hbp.2.2.2.1 false hHU_in
    have hfree : e1AlphaFree false q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hDatap.2.2.2.2.2.1 false).2.2.2.2.2 q.2 ⟨hqr, hq2⟩ hHU).1
    have hfree_c : ContinuousAt (fun s : P × (Point × ℂ) => e1AlphaFree false s.2.1) q :=
      continuousAt_pi.mpr (fun B =>
        ((continuous_apply (B, (1 : SpinIndex))).comp (continuous_fst.comp continuous_snd)).continuousAt)
    have hH_c : ContinuousAt (fun s : P × (Point × ℂ) => H s.1 false s.2) q :=
      (hFam.2.2.2.2.2.2.2.2.2.2.2.1 false q ⟨hqW, hqr, hq2⟩).continuousAt
    exact e5p_contAt_comp (continuousAt_fst.prodMk (hfree_c.prodMk hH_c))
      ((hPF_fam false).2 (q.1, (e1AlphaFree false q.2.1, H q.1 false q.2)) ⟨hqW, hfree, hHU_in⟩).continuousAt
  obtain ⟨Ct0, hCt0⟩ := hK_pb0_comp.exists_bound_of_continuousOn (fun q hq => (htN_contAt q hq).continuousWithinAt)
  set Ct := max 1 (Ct0 + 1)
  have hCt_pos : 0 < Ct := lt_of_lt_of_le one_pos (le_max_left 1 (Ct0 + 1))
  have hloc : ∀ p : K_P', ∃ rp : ℝ, 0 < rp ∧ ball p.1 rp ⊆ W_sub ∧
      (∀ p' ∈ ball p.1 rp, ∀ (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ),
        ‖lam‖ ≤ rp → ‖z 0‖ ≤ rp → ‖z 1‖ ≤ rp → ‖z 2‖ ≤ 11 / 10 → (p', (lam, z)) ∈ S_good) ∧
      (∀ p' ∈ ball p.1 rp, ∀ v ∈ K_xw, ‖tN (p', v)‖ ≤ Ct) := by
    intro p
    obtain ⟨ηW, hηW_pos, hηW_sub⟩ := Metric.isOpen_iff.mp hWsub_open p.1 (hKP'_sub p.2)
    have hη : ∀ ζ : closedBall (0 : ℂ) (11 / 10 : ℝ),
        ∃ η : ℝ, 0 < η ∧ ball (p.1, ((0 : Fin 2 → ℂ), (![0, 0, ζ.1] : Fin 3 → ℂ))) η ⊆ S_good :=
      fun ζ => Metric.isOpen_iff.mp hS_open _ (haxis p.1 (hKP'_sub p.2) ζ.1 ζ.2)
    choose η hη_pos hη_sub using hη
    have hcov : closedBall (0 : ℂ) (11 / 10 : ℝ) ⊆
        ⋃ ζ : closedBall (0 : ℂ) (11 / 10 : ℝ), ball ζ.1 (η ζ) := fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩
    obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) (11 / 10 : ℝ)).elim_finite_subcover
      (fun ζ : closedBall (0 : ℂ) (11 / 10 : ℝ) => ball ζ.1 (η ζ)) (fun _ => isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 10 : ℝ) := mem_closedBall_zero_iff.mpr (by norm_num)
      obtain ⟨ζ, hζt, _⟩ := Set.mem_iUnion₂.mp (ht_cov h0)
      exact ⟨ζ, hζt⟩
    set m := t.inf' ht_ne η
    have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun ζ _ => hη_pos ζ)
    have hν : ∀ u : K_xw, ∃ ν : ℝ, 0 < ν ∧
        ∀ q ∈ ball (p.1, u.1) ν, ‖tN q‖ ≤ Ct := by
      intro u
      obtain ⟨ν, hν_pos, hν_lt⟩ := Metric.continuousAt_iff.mp (htN_contAt (p.1, u.1) ⟨p.2, u.2⟩).norm 1 one_pos
      refine ⟨ν, hν_pos, fun q hq => ?_⟩
      have hd : |‖tN q‖ - ‖tN (p.1, u.1)‖| < 1 := by
        simpa only [Real.dist_eq] using hν_lt (mem_ball.mp hq)
      have hlt : ‖tN q‖ - ‖tN (p.1, u.1)‖ < 1 := (abs_lt.mp hd).2
      have h0 : ‖tN (p.1, u.1)‖ ≤ Ct0 := hCt0 (p.1, u.1) ⟨p.2, u.2⟩
      have hle : Ct0 + 1 ≤ Ct := le_max_right 1 (Ct0 + 1)
      linarith
    choose ν hν_pos hν_bd using hν
    have hcov_u : K_xw ⊆ ⋃ u : K_xw, ball u.1 (ν u) := fun v hv =>
      Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hν_pos ⟨v, hv⟩)⟩
    obtain ⟨tu, htu_cov⟩ := hK_xw_comp.elim_finite_subcover
      (fun u : K_xw => ball u.1 (ν u)) (fun _ => isOpen_ball) hcov_u
    have htu_ne : tu.Nonempty := by
      have h01 : ((0 : Point), (1 : ℂ)) ∈ K_xw :=
        ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith),
         mem_closedBall_zero_iff.mpr (by rw [norm_one]; norm_num),
         show (5 / 6 : ℝ) ≤ ‖(1 : ℂ)‖ by rw [norm_one]; norm_num⟩
      obtain ⟨u, hut, _⟩ := Set.mem_iUnion₂.mp (htu_cov h01)
      exact ⟨u, hut⟩
    set m_bd := tu.inf' htu_ne ν
    have hmbd_pos : 0 < m_bd := (Finset.lt_inf'_iff htu_ne).mpr (fun u _ => hν_pos u)
    set rp := min ηW (min (m / 2) m_bd)
    refine ⟨rp, lt_min hηW_pos (lt_min (by linarith) hmbd_pos),
      (ball_subset_ball (min_le_left _ _)).trans hηW_sub, ?_, ?_⟩
    · intro p' hp' lam z hlam hz0 hz1 hz2
      have hle_m : rp ≤ m / 2 := (min_le_right _ _).trans (min_le_left _ _)
      obtain ⟨ζ, hζt, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov (mem_closedBall_zero_iff.mpr hz2))
      have hm_le : m ≤ η ζ := Finset.inf'_le η hζt
      have hdp : dist p' p.1 < η ζ := (mem_ball.mp hp').trans_le (by linarith)
      have hdl : dist lam 0 < η ζ := by rw [dist_zero_right]; linarith
      have hdz : dist z (![0, 0, ζ.1] : Fin 3 → ℂ) < η ζ := by
        rw [dist_pi_lt_iff (hη_pos ζ)]; intro i; fin_cases i
        · change dist (z 0) 0 < η ζ; rw [dist_zero_right]; linarith
        · change dist (z 1) 0 < η ζ; rw [dist_zero_right]; linarith
        · exact hz_ball
      have hmem : (p', (lam, z)) ∈ ball (p.1, ((0 : Fin 2 → ℂ), (![0, 0, ζ.1] : Fin 3 → ℂ))) (η ζ) := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt hdp (max_lt hdl hdz)
      exact hη_sub ζ hmem
    · intro p' hp' v hv
      have hle_bd : rp ≤ m_bd := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨u, hut, hv_ball⟩ := Set.mem_iUnion₂.mp (htu_cov hv)
      have hmbd_le : m_bd ≤ ν u := Finset.inf'_le ν hut
      have hmem : (p', v) ∈ ball (p.1, u.1) (ν u) := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt ((mem_ball.mp hp').trans_le (hle_bd.trans hmbd_le)) hv_ball
      exact hν_bd u (p', v) hmem
  choose rp hrp_pos hrp_W hrp_S hrp_bd using hloc
  have hcovP : K_P' ⊆ ⋃ p : K_P', ball p.1 (rp p) := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrp_pos ⟨q, hq⟩)⟩
  obtain ⟨tP, htP_cov⟩ := hKP'_comp.elim_finite_subcover
    (fun p : K_P' => ball p.1 (rp p)) (fun _ => isOpen_ball) hcovP
  have htP_ne : tP.Nonempty := by
    obtain ⟨p, hpt, _⟩ := Set.mem_iUnion₂.mp (htP_cov (Or.inr rfl))
    exact ⟨p, hpt⟩
  set W₀ : Set P := ⋃ p ∈ tP, ball p.1 (rp p)
  have hW₀_open : IsOpen W₀ := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hKP_W₀ : K_P ⊆ W₀ := Set.subset_union_left.trans htP_cov
  have hW₀_Wsub : W₀ ⊆ W_sub := Set.iUnion₂_subset (fun p _ => hrp_W p)
  set δ_tube := tP.inf' htP_ne rp
  have hδ_tube_pos : 0 < δ_tube := (Finset.lt_inf'_iff htP_ne).mpr (fun p _ => hrp_pos p)
  have hδ_tube_S : ∀ p' ∈ W₀, ∀ (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ),
      ‖lam‖ ≤ δ_tube → ‖z 0‖ ≤ δ_tube → ‖z 1‖ ≤ δ_tube → ‖z 2‖ ≤ 11 / 10 →
      (p', (lam, z)) ∈ S_good := by
    intro p' hp' lam z hlam hz0 hz1 hz2
    obtain ⟨p, hpt, hp'_ball⟩ := Set.mem_iUnion₂.mp hp'
    have hle : δ_tube ≤ rp p := Finset.inf'_le rp hpt
    exact hrp_S p p' hp'_ball lam z (by linarith) (by linarith) (by linarith) hz2
  set δ' := min (ε_sub / 2) δ_tube
  have hδ'_pos : 0 < δ' := lt_min (by linarith) hδ_tube_pos
  have hδ'_lt : δ' < ε_sub := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'_le : δ' ≤ δ_tube := min_le_right _ _
  have hbox_U : ∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a := by
    intro a z hz
    obtain ⟨p₁, hp₁t⟩ := htP_ne
    have hp₁W₀ : p₁.1 ∈ W₀ := Set.mem_iUnion₂.mpr ⟨p₁, hp₁t, Metric.mem_ball_self (hrp_pos p₁)⟩
    have hS := hδ_tube_S p₁.1 hp₁W₀ 0 z (by rw [norm_zero]; exact le_of_lt hδ_tube_pos)
      (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    cases a
    · exact hS.2.2.1
    · exact hS.2.2.2.1
  refine ⟨W₀, δ_tube, δ', Ct, hW₀_open, hKP_W₀, hW₀_Wsub, hδ_tube_pos, hδ'_pos, hδ'_lt, hδ'_le,
    hCt_pos, hbox_U, ?_, ?_⟩
  · intro p hp lam z hlam hz0 hz1 hz2
    have hS := hδ_tube_S p hp lam z hlam hz0 hz1 hz2
    exact ⟨hS.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2⟩
  · intro p hp x hx w hw1 hw2
    obtain ⟨p₁, hp₁t, hp_ball⟩ := Set.mem_iUnion₂.mp hp
    have hx_half : x ∈ closedBall (0 : Point) (ε_sub / 2) := closedBall_subset_closedBall (min_le_left _ _) hx
    have hxw : (x, w) ∈ K_xw := ⟨hx_half, mem_closedBall_zero_iff.mpr hw2, hw1⟩
    exact hrp_bd p₁ p hp_ball (x, w) hxw

private theorem e5p_param_coboundary_core
    (hStage3 : T_e_1_penrose_inverse)
    (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W_sub : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε ε_sub r_lo r_hi : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in O_sub : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hWsub_open : IsOpen W_sub) (hWsub_W : W_sub ⊆ W) (hWsub_ne : W_sub.Nonempty)
    (hε_sub_pos : 0 < ε_sub) (hε_sub_le : ε_sub ≤ ε)
    (hr_lo_ge : (5 / 4 : ℝ)⁻¹ ≤ r_lo) (hr_lo : r_lo < 5 / 6)
    (hr_hi : 6 / 5 < r_hi) (hr_hi_le : r_hi ≤ 5 / 4)
    (hH_sub : ∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ ζ : ℂ, r_lo < ‖ζ‖ → ‖ζ‖ < r_hi →
      H p false (x, ζ) ∈ O_sub ∧ H p false (x, ζ) ∈ U_in false)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W_sub) :
    ∃ (W₀ : Set P) (δ_e C_cob : ℝ),
      IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W_sub ∧ 0 < δ_e ∧ δ_e < ε_sub ∧ 0 < C_cob ∧
      (∀ a : Bool, e1QuotientBox δ_e (11 / 10 : ℝ) ⊆ U_in a) ∧
      (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
        φ p false true z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) → (5 / 6 : ℝ) < ‖z 2‖) ∧
      ∀ (b : P → (Fin 3 → ℂ) → ℂ),
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W_sub ×ˢ O_sub) →
        (∀ p ∈ W_sub, ∀ x ∈ ball (0 : Point) ε_sub, ∀ B,
          e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
        (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
          e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
          (W₀ ×ˢ e1QuotientBox δ_e (11 / 10 : ℝ))) ∧
        (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
          φ p false true z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
          b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
            e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
        (∀ r_sub : ℝ, 0 < r_sub → r_sub ≤ δ_e → ∀ M : ℝ, 0 ≤ M →
          ∀ p ∈ W₀,
          (∀ x ∈ closedBall (0 : Point) r_sub,
            ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
            ‖b p (H p false (x, w))‖ ≤ M) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox r_sub (11 / 10 : ℝ),
            ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M) := by
  obtain ⟨W₀, δ_tube, δ', Ct, hW₀_open, hKP_W₀, hW₀_Wsub, hδ_tube_pos, hδ'_pos, hδ'_lt, hδ'_le,
    hCt_pos, hbox_U, hδ_tube_S, hCt_le⟩ :=
    e5p_param_uniform_tube hIntFDeriv hOsgood hFam hWsub_open hWsub_W hWsub_ne hε_sub_pos hε_sub_le hKP hKPsub
  set δ_e : ℝ := min (ε_sub / 2) δ'
  have hδe_pos : 0 < δ_e := lt_min (by linarith) hδ'_pos
  have hδe_lt : δ_e < ε_sub := (min_le_right _ _).trans_lt hδ'_lt
  have hδe_le' : δ_e ≤ δ' := min_le_right _ _
  have hδe_tube : δ_e ≤ δ_tube := hδe_le'.trans hδ'_le
  have hbox_U' : ∀ a : Bool, e1QuotientBox δ_e (11 / 10 : ℝ) ⊆ U_in a := fun a z hz =>
    hbox_U a ⟨lt_of_lt_of_le hz.1 hδe_le', lt_of_lt_of_le hz.2.1 hδe_le', hz.2.2⟩
  have hsec_in_ball : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
      (e1AlphaSection a z).1 ∈ closedBall (0 : Point) δ_e ∧
      (e1AlphaSection a z).1 ∈ ball (0 : Point) ε_sub ∧
      (e1AlphaSection a z).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
    intro a z hz
    have hnorm : ‖(e1AlphaSection a z).1‖ < δ_e := by
      rw [pi_norm_lt_iff hδe_pos]; intro idx; rcases idx with ⟨A, A'⟩
      cases a <;> fin_cases A <;> fin_cases A' <;>
        simp [e1AlphaSection, e1AlphaMkPoint, hz.1, hz.2.1, hδe_pos]
    have h2 : (e1AlphaSection a z).2 = z 2 := by cases a <;> rfl
    exact ⟨mem_closedBall_zero_iff.mpr (le_of_lt hnorm),
      mem_ball_zero_iff.mpr (hnorm.trans hδe_lt),
      mem_ball_zero_iff.mpr (by rw [h2]; linarith [hz.2.2])⟩
  have hseg_S : ∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
      φ p false true z ∈ e1QuotientBox δ_e (11 / 10 : ℝ) →
      let x := (e1AlphaSection false z).1
      let w := φ p false true z
      Γ p true ![z 0, z 1] w = (x, (z 2)⁻¹) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
        (Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) w).1 ∈ ball (0 : Point) ε_sub ∧
        (Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) w).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ)) ∧
      (5 / 6 : ℝ) < ‖z 2‖ := by
    intro p hpW₀ z hzO hzV hφV
    have hbp := hFam.2.2.2.2.2.1 p (hWsub_W (hW₀_Wsub hpW₀))
    have hDatap := hbp.2.2.1
    set x := (e1AlphaSection false z).1
    set ζ := z 2
    set w := φ p false true z
    have hxm := hsec_in_ball false z hzV
    have hxε : x ∈ ball (0 : Point) ε_sub := hxm.2.1
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (hε_sub_le.trans (le_of_lt hDatap.2.2.1)) hxε
    have hov_z := hDatap.2.2.2.2.2.2.1 false z hzO
    have hζ0 : ζ ≠ 0 := hov_z.1
    have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hζinv2 : ζ⁻¹ ∈ ball (0 : ℂ) 2 := hov_z.2.1
    have hHS_eq : H p true (x, ζ⁻¹) = w := hov_z.2.2
    have hwU : w ∈ U p true := hbp.2.2.2.1 true (hbox_U' true hφV)
    have hΓS_eq : Γ p true ![z 0, z 1] w = (x, ζ⁻¹) := by
      have h := ((hDatap.2.2.2.2.2.1 true).2.2.2.2.2 (x, ζ⁻¹) ⟨hxr, hζinv2⟩
        (by rw [hHS_eq]; exact hwU)).2
      rwa [e5p_alphaFree_section_opp, hHS_eq] at h
    have hlam_le : ‖(![z 0, z 1] : Fin 2 → ℂ)‖ ≤ δ_tube := by
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hδ_tube_pos)]
      intro i; fin_cases i
      · change ‖z 0‖ ≤ δ_tube; exact (le_of_lt hzV.1).trans hδe_tube
      · change ‖z 1‖ ≤ δ_tube; exact (le_of_lt hzV.2.1).trans hδe_tube
    have hS_seg : ∀ s ∈ Icc (0 : ℝ) 1,
        (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
        (Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) w).1 ∈ ball (0 : Point) ε_sub ∧
        (Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) w).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ) := fun s hs => by
      have hsn : ‖(s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)‖ ≤ δ_tube := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans (by linarith)
      exact hδ_tube_S p hpW₀ _ w hsn ((le_of_lt hφV.1).trans hδe_tube)
        ((le_of_lt hφV.2.1).trans hδe_tube) (le_of_lt hφV.2.2)
    have hζinv65 : ζ⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
      have h1 := (hS_seg 1 (right_mem_Icc.mpr zero_le_one)).2.2
      simp only [Complex.ofReal_one, one_smul] at h1
      rwa [hΓS_eq] at h1
    have hζ1 : (5 / 6 : ℝ) < ‖ζ‖ := by
      have h1 : ‖ζ⁻¹‖ < 6 / 5 := mem_ball_zero_iff.mp hζinv65
      rw [norm_inv] at h1
      have hlt := inv_strictAnti₀ (by positivity : (0 : ℝ) < ‖ζ‖⁻¹) h1
      have hinv : ((6 / 5 : ℝ))⁻¹ = (5 / 6 : ℝ) := by norm_num
      simpa only [inv_inv, hinv] using hlt
    exact ⟨hΓS_eq, hS_seg, hζ1⟩
  refine ⟨W₀, δ_e, 12 * Ct, hW₀_open, hKP_W₀, hW₀_Wsub, hδe_pos, hδe_lt, by positivity, hbox_U',
    fun p hp z hzO hzV hφV => (hseg_S p hp z hzO hzV hφV).2.2, ?_⟩
  intro b hb hPzero
  have hr_hi_2 : r_hi ≤ 2 := by linarith
  have hF_an := e5p_param_pullback_analytic_gen hIntFDeriv hOsgood hFam hWsub_W hε_sub_le hr_hi_2 hH_sub hb
  have hLN_an := e5p_param_laurentNorth_analytic hCircDiff hOsgood hWsub_open hr_lo hr_hi
    (F := fun p => e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)) hF_an
  have hLS_an := e5p_param_laurentSouth_analytic hCircDiff hOsgood hWsub_open hr_lo hr_hi
    (F := fun p => e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)) hF_an
  have hCob_an := e5p_param_coboundaryCochain_analytic_gen hCircDiff hIntFDeriv hOsgood hFam
    hWsub_open hWsub_W hε_sub_pos hε_sub_le hr_lo hr_hi hr_hi_2 hH_sub hb
  have hbox_sub : e1QuotientBox δ_e (11 / 10 : ℝ) ⊆ e1QuotientBox (ε_sub / 2) (11 / 10 : ℝ) :=
    fun z hz => ⟨lt_of_lt_of_le hz.1 (min_le_left _ _), lt_of_lt_of_le hz.2.1 (min_le_left _ _), hz.2.2⟩
  refine ⟨fun a => (hCob_an a).mono (Set.prod_mono hW₀_Wsub hbox_sub), ?_, ?_⟩
  · intro p hpW₀ z hzO hzV hφV
    have hpWsub : p ∈ W_sub := hW₀_Wsub hpW₀
    have hpW : p ∈ W := hWsub_W hpWsub
    have hbp := hFam.2.2.2.2.2.1 p hpW
    have hDatap := hbp.2.2.1
    have hS3 := hStage3 (Λ p) (g p) ρ (E p) R₀ r ε (U p) (O p) (φ p) (H p) (Γ p)
      hbp.1 hbp.2.1 hFam.2.2.1 hDatap
    have hPFN := hS3.1.1 false
    have hPFS := hS3.1.1 true
    set Fp := e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)
    have hFp_diff : DifferentiableOn ℂ Fp
        (ball (0 : Point) ε_sub ×ˢ {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi}) :=
      fun q hq => (e5p_analyticAt_right (hF_an (p, q) ⟨hpWsub, hq⟩)).differentiableAt.differentiableWithinAt
    have hLp_an : AnalyticOnNhd ℂ (e1LaurentNorth Fp) (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) ∧
        AnalyticOnNhd ℂ (e1LaurentSouth Fp) (ball (0 : Point) ε_sub ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) :=
      ⟨fun q hq => e5p_analyticAt_right (hLN_an (p, q) ⟨hpWsub, hq⟩),
       fun q hq => e5p_analyticAt_right (hLS_an (p, q) ⟨hpWsub, hq⟩)⟩
    have hFp_horiz : ∀ q ∈ ball (0 : Point) ε_sub ×ˢ {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi},
        ∀ C : SpinIndex, e1RelDerivL (g p) (E p) false C (-6) Fp q = 0 := by
      intro q hq C
      have hHmem := hH_sub p hpWsub q.1 hq.1 q.2 hq.2.1 hq.2.2
      have hqr : q.1 ∈ ball (0 : Point) r := ball_subset_ball (hε_sub_le.trans (le_of_lt hDatap.2.2.1)) hq.1
      have hq2 : q.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hq.2.2])
      have hqU : H p false q ∈ U p false := hbp.2.2.2.1 false hHmem.2
      have hb_at : DifferentiableAt ℂ (b p) (H p false q) :=
        (e5p_analyticAt_right (hb (p, H p false q) ⟨hpWsub, hHmem.1⟩)).differentiableAt
      have hqR0 : q.1 ∈ ball (0 : Point) R₀ :=
        ball_subset_ball (by linarith [hDatap.2.1, hDatap.2.2.1, hDatap.2.2.2.1]) hq.1
      have hq4 : q.2 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith [hq.2.2])
      exact e5p_relDerivL_zero_of_relDerivE_zero (g p) (E p) hDatap.1 false (-6) ⟨hqR0, hq4⟩
        (fun A => e5p_quotient_pullback_horiz hDatap false
          ⟨hPFN.2.1, fun lam hlam w hw A' => (hPFN.2.2.2 lam hlam w hw).2.2 A'⟩
          ⟨hqr, hq2⟩ hqU hb_at A) C
    have hzero_m : ∀ x ∈ ball (0 : Point) ε_sub, ∀ j : Fin 5,
        circleIntegral (fun w : ℂ => w ^ (j : ℕ) * Fp (x, w)) 0 1 = 0 := by
      intro x hx j
      set Bj : Fin 4 → SpinIndex := fun i => if (i : ℕ) < (j : ℕ) then 1 else 0
      have hcnt : e5p_param_spinCount4 Bj = (j : ℕ) := by
        fin_cases j <;> (dsimp only [e5p_param_spinCount4, Bj]; rw [Fin.sum_univ_four]; rfl)
      have h0 := hPzero p hpWsub x hx Bj
      unfold e1CurvedContour2Chart e1Spin4Contour at h0
      have hcongr : Set.EqOn (fun w : ℂ => (∏ i : Fin 4, e1AlphaPiLow false w (Bj i)) * Fp (x, w))
          (fun w : ℂ => w ^ (j : ℕ) * Fp (x, w)) (sphere (0 : ℂ) 1) := fun w _ => by
        change (∏ i : Fin 4, e1AlphaPiLow false w (Bj i)) * Fp (x, w) = w ^ (j : ℕ) * Fp (x, w)
        rw [e5p_param_prod_piLow4_eq_pow Bj w, hcnt]
      rw [circleIntegral.integral_congr zero_le_one hcongr] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero e5p_two_pi_I_ne_zero)
    have hLp_horiz := e5p_laurent_horiz hAnnCauchy hNegZero hr_lo hr_hi hFp_diff hLp_an hFp_horiz hzero_m
    set x := (e1AlphaSection false z).1
    set ζ := z 2
    set w := φ p false true z
    have hxm := hsec_in_ball false z hzV
    have hxε : x ∈ ball (0 : Point) ε_sub := hxm.2.1
    have hseg := hseg_S p hpW₀ z hzO hzV hφV
    have hΓS_eq : Γ p true ![z 0, z 1] w = (x, ζ⁻¹) := hseg.1
    have hS_seg := hseg.2.1
    have hζ1 : (5 / 6 : ℝ) < ‖ζ‖ := hseg.2.2
    have hζ2 : ‖ζ‖ < 6 / 5 := mem_ball_zero_iff.mp hxm.2.2
    have hwU : w ∈ U p true := hbp.2.2.2.1 true (hbox_U' true hφV)
    have hzU : z ∈ U p false := hbp.2.2.2.1 false (hbox_U' false hzV)
    have hFx : DifferentiableOn ℂ (fun t => Fp (x, t))
        {t : ℂ | r_lo < ‖t‖ ∧ ‖t‖ < r_hi} :=
      hFp_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
        (fun t ht => ⟨hxε, ht⟩)
    have hsplit := e5p_laurent_split_at hAnnCauchy hr_lo hr_hi hFx (hzero_m x hxε) hζ1 hζ2
    have hlam2r : (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      have h := (hS_seg 1 (right_mem_Icc.mpr zero_le_one)).1
      simpa only [Complex.ofReal_one, one_smul] using h
    have hconstS := e5p_horiz_leaf_const hDatap true
      ⟨hPFS.2.1, fun z' hz' => (hPFS.2.2.1 z' hz').2,
       fun lam hlam z' hz' => ⟨(hPFS.2.2.2 lam hlam z' hz').2.1, (hPFS.2.2.2 lam hlam z' hz').2.2⟩⟩
      hwU hlam2r (F := e1LaurentSouth Fp)
      (fun s hs => (hLp_an.2 (Γ p true ((s : ℂ) • ![z 0, z 1]) w)
        ⟨(hS_seg s hs).2.1, (hS_seg s hs).2.2⟩).differentiableAt)
      (fun s hs A => hLp_horiz.2 (Γ p true ((s : ℂ) • ![z 0, z 1]) w)
        ⟨(hS_seg s hs).2.1, (hS_seg s hs).2.2⟩ A)
    rw [hΓS_eq, ((hDatap.2.2.2.2.2.1 true).2.2.1 w hwU).1] at hconstS
    have hF_val : Fp (x, ζ) = b p z := by
      unfold Fp e1QuotientPullback
      have hx_eq : e1AlphaFree false x = 0 := e5p_alphaFree_section_self false z
      have hH_eq : H p false (x, ζ) = z := ((hDatap.2.2.2.2.2.1 false).2.2.1 z hzU).2.2.2
      rw [hx_eq, hH_eq, (hPFN.2.2.1 z hzU).2, one_mul]
    have hlam6 : ζ ^ (-6 : ℤ) * e1ParallelFactor6 (g p) (E p) (Γ p) true ![z 0, z 1] w =
        e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 := by
      unfold e1QuotientLineTrans e1ParallelFactor6
      change ζ ^ (-6 : ℤ) * (e1ParallelFactor1 (g p) (E p) (Γ p) true ![z 0, z 1] w) ^ (6 : ℕ) =
        (ζ⁻¹ * e1ParallelFactor1 (g p) (E p) (Γ p) true ![z 0, z 1] w) ^ (6 : ℕ)
      rw [mul_pow, inv_pow, show ζ ^ (-6 : ℤ) = (ζ ^ (6 : ℕ))⁻¹ by
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
    rw [hF_val, hconstS] at hsplit
    unfold e1CoboundaryCochain
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hlam6]
    change b p z = ζ ^ (-6 : ℤ) * e1ParallelFactor6 (g p) (E p) (Γ p) true ![z 0, z 1] w *
        e1LaurentSouth Fp (e1AlphaSection true w) - e1LaurentNorth Fp (x, ζ)
    linear_combination hsplit
  · intro r_sub hrsub_pos hrsub_le M hM p hpW₀ hb_le a z hzV
    set x := (e1AlphaSection a z).1
    have hx_norm : ‖x‖ < r_sub := by
      rw [pi_norm_lt_iff hrsub_pos]; intro idx; rcases idx with ⟨A, A'⟩
      cases a <;> fin_cases A <;> fin_cases A' <;>
        simp [x, e1AlphaSection, e1AlphaMkPoint, hzV.1, hzV.2.1, hrsub_pos]
    have hx_cl : x ∈ closedBall (0 : Point) r_sub := mem_closedBall_zero_iff.mpr (le_of_lt hx_norm)
    have hx_δ' : x ∈ closedBall (0 : Point) δ' :=
      closedBall_subset_closedBall (hrsub_le.trans hδe_le') hx_cl
    set Fp := e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p)
    have hF_le : ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 → ‖Fp (x, w)‖ ≤ Ct * M := by
      intro w hw1 hw2
      have ht := hCt_le p hpW₀ x hx_δ' w hw1 hw2
      have hb_w : ‖b p (H p false (x, w))‖ ≤ M := hb_le x hx_cl w hw1 hw2
      unfold Fp e1QuotientPullback; rw [norm_mul]
      exact mul_le_mul ht hb_w (norm_nonneg _) (le_of_lt hCt_pos)
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    unfold e1CoboundaryCochain
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, e1LaurentNorth]
      rw [norm_mul, norm_neg, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (6 / 5 : ℝ),
          ‖(w - z 2)⁻¹ * Fp (x, w)‖ ≤ 10 * (Ct * M) := by
        intro w hw
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        have hsub_ge : (1 / 10 : ℝ) ≤ ‖w - z 2‖ := by have := norm_sub_norm_le w (z 2); linarith [hzV.2.2]
        have hinv_le : ‖(w - z 2)⁻¹‖ ≤ 10 := by
          rw [norm_inv]; have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 10) hsub_ge; linarith
        rw [norm_mul]; exact mul_le_mul hinv_le (hF_le w (by linarith) (by linarith)) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 6 / 5) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * Fp (x, w)‖ ≤ 12 * Ct * M
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * Fp (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (6 / 5 : ℝ) * (10 * (Ct * M))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 12 * Ct * M := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (6 / 5 * 10 * Ct * M) * hpi_cancel
    · simp only [↓reduceIte, e1LaurentSouth]
      rw [norm_mul, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (5 / 6 : ℝ),
          ‖w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fp (x, w)‖ ≤ 12 * (Ct * M) := by
        intro w hw
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        have hsub_ge : (1 / 12 : ℝ) ≤ ‖1 - z 2 * w‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (z 2 * w); rw [norm_one, norm_mul, hw1] at htri; linarith [hzV.2.2]
        have hinv_le : ‖(1 - z 2 * w)⁻¹‖ ≤ 12 := by
          rw [norm_inv]; have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 12) hsub_ge; linarith
        have hpow_le : ‖w ^ (5 : ℕ)‖ ≤ 1 := by rw [norm_pow, hw1]; norm_num
        rw [norm_mul, norm_mul]
        have h1 : ‖w ^ (5 : ℕ)‖ * ‖(1 - z 2 * w)⁻¹‖ ≤ 1 * 12 :=
          mul_le_mul hpow_le hinv_le (norm_nonneg _) zero_le_one
        exact mul_le_mul (by linarith) (hF_le w (by linarith) (by linarith)) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 5 / 6) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fp (x, w)‖ ≤ 12 * Ct * M
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fp (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (5 / 6 : ℝ) * (12 * (Ct * M))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 10 * (Ct * M) := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (5 / 6 * 12 * Ct * M) * hpi_cancel
        _ ≤ 12 * Ct * M := by nlinarith [mul_nonneg (le_of_lt hCt_pos) hM]


/-! ### Part 5: Finite-jet Taylor reduction compatibility (`JetCongruent N`) -/

private theorem e5p_clause3_jet_congruent_cocycle
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    (N : ℕ) (W : Set ℂ) (Λ : ℂ → ℂ) (g : ℂ → MetricField) (ρ : ℝ)
    (E : ℂ → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : ℂ → Bool → Set (Fin 3 → ℂ)) (O : ℂ → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : ℂ → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : ℂ → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : ℂ → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (h0W : (0 : ℂ) ∈ W) (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (b₁ b₂ h : ℂ → (Fin 3 → ℂ) → ℂ)
    (hb₂ : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => b₂ q.1 q.2) (W ×ˢ O_in))
    (hh : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 3 → ℂ) => h q.1 q.2) (W ×ˢ O_in))
    (hsub : ∀ t ∈ W, ∀ z ∈ O_in, b₁ t z - b₂ t z = t ^ (N + 1) * h t z) :
    (∀ x ∈ ball (0 : Point) ε, ∀ B,
      JetCongruent N
        (fun t => e1CurvedContour2Chart (g t) (E t) (H t) (Γ t) (b₁ t) x B)
        (fun t => e1CurvedContour2Chart (g t) (E t) (H t) (Γ t) (b₂ t) x B)) ∧
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < ε ∧
      ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
        JetCongruent N
          (fun t => e1CoboundaryCochain (g t) (E t) (H t) (Γ t) (b₁ t) a z)
          (fun t => e1CoboundaryCochain (g t) (E t) (H t) (Γ t) (b₂ t) a z) := by
  have hε_pos : 0 < ε := (hFam.2.2.2.2.2.1 0 h0W).2.2.1.2.1
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  have hPZ_h := e5p_param_PZ_analytic hCircDiff hIntFDeriv hOsgood hFam hh
  have hCob_h := e5p_param_coboundaryCochain_analytic_gen hCircDiff hIntFDeriv hOsgood hFam
    hFam.1 Subset.rfl hε_pos le_rfl (by norm_num : (5 / 4 : ℝ)⁻¹ < 5 / 6)
    (by norm_num : (6 / 5 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) ≤ 2)
    (fun p hp => (hFam.2.2.2.2.2.1 p hp).2.2.2.2.2.2) hh
  have hF2_an := e5p_param_pullback_analytic hIntFDeriv hOsgood hFam hb₂
  have hFh_an := e5p_param_pullback_analytic hIntFDeriv hOsgood hFam hh
  refine ⟨?_, ε / 2, hε2, by linarith, ?_⟩
  · intro x hx B
    refine ⟨fun t => e1CurvedContour2Chart (g t) (E t) (H t) (Γ t) (h t) x B,
      e5p_analyticAt_left (hPZ_h B (0, x) ⟨h0W, hx⟩), ?_⟩
    refine Filter.Eventually.mono (hFam.1.mem_nhds h0W) (fun t ht => ?_)
    have hbt := hFam.2.2.2.2.2.1 t ht
    set F₁ := e1QuotientPullback (g t) (E t) (H t) (Γ t) (b₁ t)
    set F₂ := e1QuotientPullback (g t) (E t) (H t) (Γ t) (b₂ t)
    set Fh := e1QuotientPullback (g t) (E t) (H t) (Γ t) (h t)
    have hpow_c : Continuous (fun ζ : ℂ => ∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) := by
      have heq : (fun ζ : ℂ => ∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) =
          fun ζ => ζ ^ e5p_param_spinCount4 B := funext (fun ζ => e5p_param_prod_piLow4_eq_pow B ζ)
      rw [heq]; exact continuous_pow _
    have hcongr : Set.EqOn
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F₁ (x, ζ))
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F₂ (x, ζ) +
          t ^ (N + 1) * ((∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * Fh (x, ζ)))
        (sphere (0 : ℂ) 1) := by
      intro ζ hζ
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hOin := (hbt.2.2.2.2.2.2 x hx ζ (by rw [h1]; norm_num) (by rw [h1]; norm_num)).1
      have heq : b₁ t (H t false (x, ζ)) = b₂ t (H t false (x, ζ)) + t ^ (N + 1) * h t (H t false (x, ζ)) := by
        linear_combination hsub t ht (H t false (x, ζ)) hOin
      dsimp only [F₁, F₂, Fh, e1QuotientPullback]; rw [heq]; ring
    have hci2 : CircleIntegrable (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F₂ (x, ζ)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hc := (e5p_analyticAt_right (e5p_analyticAt_right
        (hF2_an (t, (x, ζ)) ⟨ht, hx, by rw [h1]; norm_num, by rw [h1]; norm_num⟩))).continuousAt
      exact (hpow_c.continuousAt.mul hc).continuousWithinAt
    have hcih : CircleIntegrable
        (fun ζ : ℂ => t ^ (N + 1) * ((∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * Fh (x, ζ))) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hc := (e5p_analyticAt_right (e5p_analyticAt_right
        (hFh_an (t, (x, ζ)) ⟨ht, hx, by rw [h1]; norm_num, by rw [h1]; norm_num⟩))).continuousAt
      exact (continuousAt_const.mul (hpow_c.continuousAt.mul hc)).continuousWithinAt
    unfold e1CurvedContour2Chart e1Spin4Contour
    change (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ ζ in C(0, 1), (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F₁ (x, ζ)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ ζ in C(0, 1), (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F₂ (x, ζ)) =
      t ^ (N + 1) • ((2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ ζ in C(0, 1), (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * Fh (x, ζ)))
    rw [circleIntegral.integral_congr zero_le_one hcongr,
      circleIntegral.integral_add hci2 hcih, circleIntegral.integral_const_mul]
    simp only [smul_eq_mul]; ring
  · intro a z hz
    refine ⟨fun t => e1CoboundaryCochain (g t) (E t) (H t) (Γ t) (h t) a z,
      e5p_analyticAt_left (hCob_h a (0, z) ⟨h0W, hz⟩), ?_⟩
    refine Filter.Eventually.mono (hFam.1.mem_nhds h0W) (fun t ht => ?_)
    have hbt := hFam.2.2.2.2.2.1 t ht
    set x := (e1AlphaSection a z).1
    have hxε : x ∈ ball (0 : Point) ε := by
      have hnorm : ‖x‖ < ε / 2 := by
        rw [pi_norm_lt_iff hε2]
        intro idx; rcases idx with ⟨A, A'⟩
        cases a <;> fin_cases A <;> fin_cases A' <;>
          simp [x, e1AlphaSection, e1AlphaMkPoint, hz.1, hz.2.1, hε2]
      exact mem_ball_zero_iff.mpr (by linarith)
    set F₁ := e1QuotientPullback (g t) (E t) (H t) (Γ t) (b₁ t)
    set F₂ := e1QuotientPullback (g t) (E t) (H t) (Γ t) (b₂ t)
    set Fh := e1QuotientPullback (g t) (E t) (H t) (Γ t) (h t)
    have hF2_c : ∀ w : ℂ, (5 / 4 : ℝ)⁻¹ < ‖w‖ → ‖w‖ < 5 / 4 → ContinuousAt (fun ζ => F₂ (x, ζ)) w :=
      fun w hw1 hw2 => (e5p_analyticAt_right (e5p_analyticAt_right (hF2_an (t, (x, w)) ⟨ht, hxε, hw1, hw2⟩))).continuousAt
    have hFh_c : ∀ w : ℂ, (5 / 4 : ℝ)⁻¹ < ‖w‖ → ‖w‖ < 5 / 4 → ContinuousAt (fun ζ => Fh (x, ζ)) w :=
      fun w hw1 hw2 => (e5p_analyticAt_right (e5p_analyticAt_right (hFh_an (t, (x, w)) ⟨ht, hxε, hw1, hw2⟩))).continuousAt
    have hF_lin : ∀ w : ℂ, (5 / 4 : ℝ)⁻¹ < ‖w‖ → ‖w‖ < 5 / 4 →
        F₁ (x, w) = F₂ (x, w) + t ^ (N + 1) * Fh (x, w) := by
      intro w hw1 hw2
      have hOin := (hbt.2.2.2.2.2.2 x hxε w hw1 hw2).1
      have heq : b₁ t (H t false (x, w)) = b₂ t (H t false (x, w)) + t ^ (N + 1) * h t (H t false (x, w)) := by
        linear_combination hsub t ht (H t false (x, w)) hOin
      unfold F₁ F₂ Fh e1QuotientPullback; rw [heq]; ring
    unfold e1CoboundaryCochain
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, e1LaurentNorth]
      have hcongr : Set.EqOn (fun w : ℂ => (w - z 2)⁻¹ * F₁ (x, w))
          (fun w : ℂ => (w - z 2)⁻¹ * F₂ (x, w) + t ^ (N + 1) * ((w - z 2)⁻¹ * Fh (x, w)))
          (sphere (0 : ℂ) (6 / 5 : ℝ)) := fun w hw => by
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        dsimp only
        rw [hF_lin w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)]; ring
      have hci2 : CircleIntegrable (fun w : ℂ => (w - z 2)⁻¹ * F₂ (x, w)) 0 (6 / 5 : ℝ) := by
        refine ContinuousOn.circleIntegrable (by norm_num) (fun w hw => ?_)
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        have hne : w - z 2 ≠ 0 := by intro h0; have := sub_eq_zero.mp h0; rw [this] at hw1; linarith [hz.2.2]
        exact (((continuousAt_id.sub continuousAt_const).inv₀ hne).mul
          (hF2_c w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num))).continuousWithinAt
      have hcih : CircleIntegrable (fun w : ℂ => t ^ (N + 1) * ((w - z 2)⁻¹ * Fh (x, w))) 0 (6 / 5 : ℝ) := by
        refine ContinuousOn.circleIntegrable (by norm_num) (fun w hw => ?_)
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        have hne : w - z 2 ≠ 0 := by intro h0; have := sub_eq_zero.mp h0; rw [this] at hw1; linarith [hz.2.2]
        exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).inv₀ hne).mul
          (hFh_c w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)))).continuousWithinAt
      change -(2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * F₁ (x, w)) -
          -(2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * F₂ (x, w)) =
        t ^ (N + 1) • (-(2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * Fh (x, w)))
      rw [circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 6 / 5) hcongr,
        circleIntegral.integral_add hci2 hcih, circleIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring
    · simp only [↓reduceIte, e1LaurentSouth]
      have hcongr : Set.EqOn (fun w : ℂ => w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F₁ (x, w))
          (fun w : ℂ => w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F₂ (x, w) +
            t ^ (N + 1) * (w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fh (x, w)))
          (sphere (0 : ℂ) (5 / 6 : ℝ)) := fun w hw => by
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        dsimp only
        rw [hF_lin w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)]; ring
      have hci2 : CircleIntegrable (fun w : ℂ => w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F₂ (x, w)) 0 (5 / 6 : ℝ) := by
        refine ContinuousOn.circleIntegrable (by norm_num) (fun w hw => ?_)
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        have hne : 1 - z 2 * w ≠ 0 := by
          intro h0; have hn := congrArg norm (sub_eq_zero.mp h0).symm
          rw [norm_mul, hw1, norm_one] at hn; linarith [hz.2.2]
        exact ((((continuous_pow 5).continuousAt.mul
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ hne)).mul
          (hF2_c w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)))).continuousWithinAt
      have hcih : CircleIntegrable (fun w : ℂ => t ^ (N + 1) * (w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fh (x, w)))
          0 (5 / 6 : ℝ) := by
        refine ContinuousOn.circleIntegrable (by norm_num) (fun w hw => ?_)
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        have hne : 1 - z 2 * w ≠ 0 := by
          intro h0; have hn := congrArg norm (sub_eq_zero.mp h0).symm
          rw [norm_mul, hw1, norm_one] at hn; linarith [hz.2.2]
        exact (continuousAt_const.mul (((continuous_pow 5).continuousAt.mul
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ hne)).mul
          (hFh_c w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)))).continuousWithinAt
      change (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F₁ (x, w)) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F₂ (x, w)) =
        t ^ (N + 1) • ((2 * (Real.pi : ℂ) * I)⁻¹ *
          (∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * Fh (x, w)))
      rw [circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 5 / 6) hcongr,
        circleIntegral.integral_add hci2 hcih, circleIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring

private theorem e5p_clause3_jet_congruent_field
    (hStage3 : T_e_1_penrose_inverse)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    (N : ℕ) (W : Set ℂ) (Λ : ℂ → ℂ) (g : ℂ → MetricField) (ρ : ℝ)
    (E : ℂ → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : ℂ → Bool → Set (Fin 3 → ℂ)) (O : ℂ → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : ℂ → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : ℂ → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : ℂ → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (h0W : (0 : ℂ) ∈ W) (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (ρ' : ℝ) (ψ₁ ψ₂ χ : ℂ → Point → (Fin 4 → SpinIndex) → ℂ)
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ)
    (hψ : ∀ t ∈ W, IsNegMasslessOn (g t) (E t) ρ' (ψ₁ t) ∧
      IsNegMasslessOn (g t) (E t) ρ' (ψ₂ t) ∧ IsNegMasslessOn (g t) (E t) ρ' (χ t))
    (hχ_an : ∀ B, AnalyticOnNhd ℂ (fun q : ℂ × Point => χ q.1 q.2 B) (W ×ˢ ball (0 : Point) ρ'))
    (hψ_sub : ∀ t ∈ W, ∀ x ∈ ball (0 : Point) ρ', ∀ B, ψ₁ t x B - ψ₂ t x B = t ^ (N + 1) * χ t x B)
    (z : Fin 3 → ℂ) (hz : z ∈ O_in) :
    JetCongruent N
      (fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₁ t) z)
      (fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₂ t) z) := by
  have hKZ_χ := (e5p_param_u_KZ_analytic hIntFDeriv hOsgood hFam hR₀ρ' hρ' hχ_an).2
  refine ⟨fun t => e1PenroseInverse (g t) (E t) (φ t) (Γ t) (χ t) z,
    e5p_analyticAt_left (hKZ_χ (0, z) ⟨h0W, hz⟩), ?_⟩
  refine Filter.Eventually.mono (hFam.1.mem_nhds h0W) (fun t ht => ?_)
  have hbt := hFam.2.2.2.2.2.1 t ht
  have hDatat := hbt.2.2.1
  have hAtlas := hDatat.2.2.2.2.1
  have hzO : z ∈ O t false true := hbt.2.2.2.2.1 hz
  have hS3 := hStage3 (Λ t) (g t) ρ (E t) R₀ r ε (U t) (O t) (φ t) (H t) (Γ t)
    hbt.1 hbt.2.1 hFam.2.2.1 hDatat
  set ψ₁' : Point → (Fin 4 → SpinIndex) → ℂ := fun x B => 1 * ψ₂ t x B + t ^ (N + 1) * χ t x B
  have hval_eq : ∀ x ∈ ball (0 : Point) ρ', ∀ B, ψ₁ t x B = ψ₁' x B := fun x hx B => by
    dsimp only [ψ₁']; linear_combination hψ_sub t ht x hx B
  have hcov_eq : ∀ x ∈ ball (0 : Point) ρ', ∀ A A' B,
      e1FrameCovDeriv (g t) (E t) (ψ₁ t) x A A' B = e1FrameCovDeriv (g t) (E t) ψ₁' x A A' B := by
    intro x hx A A' B
    have hev : (fun y => ψ₁ t y B) =ᶠ[𝓝 x] (fun y => ψ₁' y B) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => hval_eq y hy B)
    dsimp only [e1FrameCovDeriv]
    rw [hev.fderiv_eq]
    congr 1; apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro C' _
    rw [hval_eq x hx (Function.update B k C')]
  have hsplit_eq : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) ρ' → ∀ A,
      e1SplitNorm (g t) (E t) (ψ₁ t) true A p = e1SplitNorm (g t) (E t) ψ₁' true A p := by
    intro p hp A
    unfold e1SplitNorm
    simp only [↓reduceIte, e1SplitSouthL]
    apply Finset.sum_congr rfl; intro C _
    rw [hcov_eq p.1 hp C 1 (fun _ => 1), show e1FieldComp (ψ₁ t) 4 p.1 = e1FieldComp ψ₁' 4 p.1 from
      hval_eq p.1 hp _]
  have hzU : z ∈ U t false := (hAtlas.2.1 false true).2 hzO
  have hsec := (hDatat.2.2.2.2.2.1 false).2.2.1 z hzU
  have hφU : φ t false true z ∈ U t true := (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hzO)
  have hlam : (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by
          rw [e5p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e5p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hDatat.2.1, hDatat.2.2.1]
  have hfive_eq : e1FiveTermLift (ψ₁ t) (e1AlphaSection false z) =
      e1FiveTermLift ψ₁' (e1AlphaSection false z) := by
    unfold e1FiveTermLift; apply Finset.sum_congr rfl; intro j _
    have hsec_ρ' : (e1AlphaSection false z).1 ∈ ball (0 : Point) ρ' :=
      ball_subset_ball (by linarith [hDatat.2.1, hDatat.2.2.1, hDatat.2.2.2.1, hR₀ρ']) hsec.2.1
    rw [show e1FieldComp (ψ₁ t) j (e1AlphaSection false z).1 = e1FieldComp ψ₁' j (e1AlphaSection false z).1 from
      hval_eq _ hsec_ρ' _]
  have hu_eq : e1RadialPrimitive (g t) (E t) (Γ t) (ψ₁ t) true ![z 0, z 1] (φ t false true z) =
      e1RadialPrimitive (g t) (E t) (Γ t) ψ₁' true ![z 0, z 1] (φ t false true z) := by
    unfold e1RadialPrimitive; congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hp1 : (Γ t true ((s : ℂ) • ![z 0, z 1]) (φ t false true z)).1 ∈ ball (0 : Point) ρ' :=
      ball_subset_ball hR₀ρ' ((hDatat.2.2.2.2.2.1 true).2.2.2.1 _ hφU _ (e5p_smul_mem_ball hlam hs)).1
    rw [hsplit_eq _ hp1 0, hsplit_eq _ hp1 1]
  have hKZ_eq : e1PenroseInverse (g t) (E t) (φ t) (Γ t) (ψ₁ t) z =
      e1PenroseInverse (g t) (E t) (φ t) (Γ t) ψ₁' z := by
    unfold e1PenroseInverse; rw [hfive_eq, hu_eq]
  dsimp only
  rw [hKZ_eq, hS3.2.2.1.1 ρ' 1 (t ^ (N + 1)) (ψ₂ t) (χ t) hR₀ρ' hρ' (hψ t ht).2.1 (hψ t ht).2.2 z hzO]
  simp only [smul_eq_mul]; ring


/-! ### Part 6: Final Stage 4b theorem -/

theorem S_e_5_param_core_v1
    (hStage2 : T_e_1_complete_fiber_splitting)
    (hStage3 : T_e_1_penrose_inverse)
    (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood) :
    T_e_5_param_core := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
    refine ⟨⟨e5p_param_parallel_and_lineTrans_analytic hIntFDeriv hOsgood hFam,
        (e5p_param_primedSpinConn_analytic hFam).2,
        fun a => (e5p_param_alphaFreeMinor_inv_analytic hFam a).2⟩,
      fun R_dom ρ' ψ hRdom_R₀ hRdom_ρ' hρ' hψ_an =>
        e5p_param_split_analytic hFam hRdom_R₀ hRdom_ρ' hρ' hψ_an,
      fun ρ' ψ hR₀ρ' hρ' hψ_an =>
        e5p_param_u_KZ_analytic hIntFDeriv hOsgood hFam hR₀ρ' hρ' hψ_an,
      fun W_sub O_sub ε_sub r_lo r_hi hWsub hε_le hr_hi_2 hH_sub b hb =>
        e5p_param_pullback_analytic_gen hIntFDeriv hOsgood hFam hWsub hε_le hr_hi_2 hH_sub hb,
      fun b hb =>
        ⟨e5p_param_PZ_analytic hCircDiff hIntFDeriv hOsgood hFam hb,
         e5p_param_PZ_massless hStage2 hStage3 hIntFDeriv hOsgood hFam hb⟩,
      fun W_sub O_sub ε_sub r_lo r_hi hW_o hW_s hW_ne hε_p hε_l hr_lo_ge hr_lo hr_hi hr_hi_le
          hH_s K_P hKP hKPsub =>
        e5p_param_coboundary_core hStage3 hAnnCauchy hCircDiff hIntFDeriv hNegZero hOsgood hFam
          hW_o hW_s hW_ne hε_p hε_l hr_lo_ge hr_lo hr_hi hr_hi_le hH_s hKP hKPsub⟩
  · intro N W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h0W hFam
    refine ⟨fun b₁ b₂ h _ hb₂ hh hsub =>
        e5p_clause3_jet_congruent_cocycle hCircDiff hIntFDeriv hOsgood N W Λ g ρ E R₀ r ε
          U O U_in O_in φ H Γ h0W hFam b₁ b₂ h hb₂ hh hsub,
      fun ρ' ψ₁ ψ₂ χ hR₀ρ' hρ' hψ hψ_an hψ_sub z hz =>
        e5p_clause3_jet_congruent_field hStage3 hIntFDeriv hOsgood N W Λ g ρ E R₀ r ε
          U O U_in O_in φ H Γ h0W hFam ρ' ψ₁ ψ₂ χ hR₀ρ' hρ' hψ (fun B => (hψ_an B).2.2) hψ_sub z hz⟩

end ProjectiveTwistorEinsteinGerms.Cards
