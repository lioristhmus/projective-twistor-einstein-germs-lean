module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathDerivative
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraSolutionDomain
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift AnalyticVolterraPath Set Filter
open scoped Topology

/-- Norm of the existing Volterra operator (as in `ActualVolterraUniformBounds`). -/
theorem S_holo_linear_ode_family_v1.operator_norm_le {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (B : C(Segment, F →L[ℂ] F)) (z : ℂ) :
    ‖operator B z‖ ≤ ‖z‖ * ‖B‖ := by
  unfold operator
  apply (ContinuousLinearMap.opNorm_smul_le z _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  have hc : ‖ContinuousPathOperator.coefficientCLM B‖ ≤ ‖B‖ := by
    rw [ContinuousPathOperator.coefficientCLM_apply]
    exact ContinuousPathOperator.norm_pathOperator_le B
  calc
    _ ≤ ‖(VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F)‖ *
        ‖ContinuousPathOperator.coefficientCLM B‖ := norm_mul_le _ _
    _ ≤ 1 * ‖B‖ := mul_le_mul VolterraPrimitive.norm_primitiveCLM_le hc
      (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Analyticity of the actual Volterra inverse at a small operator. -/
theorem S_holo_linear_ode_family_v1.analyticAt_inverse {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (B : E → C(Segment, F →L[ℂ] F)) (x : E) (hB : AnalyticAt ℂ B x)
    (hk : ‖operator (B x) 1‖ < 1) :
    AnalyticAt ℂ (fun y => Ring.inverse (1 + operator (B y) 1)) x := by
  exact UniformVolterraSolutionDomain.analyticAt_inverse_operator B (fun _ => (1 : ℂ)) x hB
    analyticAt_const hk

/-- The coefficient path, when it is continuous. -/
def S_holo_linear_ode_family_v1.lift {E F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E × ℂ → F →L[ℂ] F) (p : E) : C(Segment, F →L[ℂ] F) := by
  classical
  exact if hc : Continuous (fun s : Segment => A (p, ((s : ℝ) : ℂ))) then ⟨_, hc⟩ else 0

theorem S_holo_linear_ode_family_v1.lift_eq {E F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (A : E × ℂ → F →L[ℂ] F) (p : E)
    (hc : Continuous (fun s : Segment => A (p, ((s : ℝ) : ℂ)))) :
    S_holo_linear_ode_family_v1.lift A p = ⟨_, hc⟩ := by
  unfold S_holo_linear_ode_family_v1.lift
  split_ifs with h
  · rfl
  · exact absurd hc h

/-- Uniqueness for the linear equation with a coefficient of norm at most `1/2`. -/
theorem S_holo_linear_ode_family_v1.unique {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F]
    (B : ℝ → F →L[ℂ] F) (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖B s‖ ≤ 1 / 2) (Y Z : ℝ → F)
    (hY0 : Y 0 = Z 0)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y (-(B s (Y s))) (Icc (0 : ℝ) 1) s)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (-(B s (Z s))) (Icc (0 : ℝ) 1) s) :
    ∀ s ∈ Icc (0 : ℝ) 1, Z s = Y s := by
  have hD : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Z t - Y t)
      (-(B s (Z s - Y s))) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have h := (hZ s hs).sub (hY s hs)
    have he : -(B s (Z s)) - -(B s (Y s)) = -(B s (Z s - Y s)) := by
      rw [map_sub]
      abel
    rw [he] at h
    exact h
  have hcont : ContinuousOn (fun t => ‖Z t - Y t‖) (Icc (0 : ℝ) 1) :=
    fun s hs => (hD s hs).continuousWithinAt.norm
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖Z t - Y t‖ ≤ ‖Z s₀ - Y s₀‖ :=
    fun t ht => isMaxOn_iff.mp hmax t ht
  have hbound : ∀ x ∈ Ico (0 : ℝ) 1, ‖-(B x (Z x - Y x))‖ ≤ ‖Z s₀ - Y s₀‖ / 2 := by
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    rw [norm_neg]
    calc ‖B x (Z x - Y x)‖ ≤ ‖B x‖ * ‖Z x - Y x‖ := (B x).le_opNorm _
      _ ≤ (1 / 2) * ‖Z s₀ - Y s₀‖ :=
        mul_le_mul (hB x hx') (hle x hx') (norm_nonneg _) (by norm_num)
      _ = ‖Z s₀ - Y s₀‖ / 2 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hD hbound
  have h1 : ‖(Z s₀ - Y s₀) - (Z 0 - Y 0)‖ ≤ ‖Z s₀ - Y s₀‖ / 2 * (s₀ - 0) := hmv s₀ hs₀
  have h0 : Z 0 - Y 0 = 0 := by rw [hY0, sub_self]
  rw [h0, sub_zero, sub_zero] at h1
  have hM : ‖Z s₀ - Y s₀‖ ≤ 0 := by
    nlinarith [mul_nonneg (norm_nonneg (Z s₀ - Y s₀)) (sub_nonneg.mpr hs₀.2)]
  intro s hs
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hle s hs).trans hM))

theorem S_holo_linear_ode_family_v1 (hlift : T_holo_segment_lift) :
    T_holo_linear_ode_family := by
  unfold T_holo_segment_lift at hlift
  unfold T_holo_linear_ode_family
  intro E _ _ F _ _ _ _ _ W A v hA
  have hcontW : ∀ p ∈ W, Continuous (fun s : Segment => A (p, ((s : ℝ) : ℂ))) := by
    intro p hp
    refine continuous_iff_continuousAt.mpr (fun s => ?_)
    exact ContinuousAt.comp (f := fun s : Segment => (p, ((s : ℝ) : ℂ))) (x := s)
      ((hA p hp s s.2).1.continuousAt)
      (continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_subtype_val)).continuousAt
  have hval : ∀ p ∈ W, ∀ s : Segment,
      S_holo_linear_ode_family_v1.lift A p s = A (p, ((s : ℝ) : ℂ)) := by
    intro p hp s
    calc S_holo_linear_ode_family_v1.lift A p s =
        (⟨_, hcontW p hp⟩ : C(Segment, F →L[ℂ] F)) s := by
          rw [S_holo_linear_ode_family_v1.lift_eq A p (hcontW p hp)]
      _ = A (p, ((s : ℝ) : ℂ)) := rfl
  have hlan : ∀ p₀ ∈ W, AnalyticAt ℂ (S_holo_linear_ode_family_v1.lift A) p₀ := by
    intro p₀ hp₀
    obtain ⟨L, hL, hev⟩ := hlift E (F →L[ℂ] F) A p₀ (fun s hs => (hA p₀ hp₀ s hs).1)
    refine hL.congr ?_
    filter_upwards [hev] with p hp
    have he : (fun s : Segment => A (p, ((s : ℝ) : ℂ))) = ⇑(L p) :=
      funext (fun s => (hp s).symm)
    have hc : Continuous (fun s : Segment => A (p, ((s : ℝ) : ℂ))) := by
      rw [he]
      exact (L p).continuous
    rw [S_holo_linear_ode_family_v1.lift_eq A p hc]
    exact ContinuousMap.ext (fun s => hp s)
  have hnorm : ∀ p ∈ W, ‖operator (S_holo_linear_ode_family_v1.lift A p) 1‖ ≤ 1 / 2 := by
    intro p hp
    refine (S_holo_linear_ode_family_v1.operator_norm_le _ 1).trans ?_
    rw [norm_one, one_mul]
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr (fun s => ?_)
    rw [hval p hp s]
    exact (hA p hp s s.2).2
  have hlt : ∀ p ∈ W, ‖operator (S_holo_linear_ode_family_v1.lift A p) 1‖ < 1 :=
    fun p hp => (hnorm p hp).trans_lt (by norm_num)
  refine ⟨fun p t => solution (S_holo_linear_ode_family_v1.lift A p) 1 v
    (projIcc (0 : ℝ) 1 zero_le_one t), ?_, ?_⟩
  · intro p₀ hp₀
    have hinv := S_holo_linear_ode_family_v1.analyticAt_inverse
      (S_holo_linear_ode_family_v1.lift A) p₀ (hlan p₀ hp₀) (hlt p₀ hp₀)
    let ev : (Path F →L[ℂ] Path F) →L[ℂ] F :=
      (ContinuousMap.evalCLM ℂ (projIcc (0 : ℝ) 1 zero_le_one 1)).comp
        (ContinuousLinearMap.apply ℂ (Path F) (ContinuousMap.const Segment v))
    exact (ev.analyticAt _).comp hinv
  · intro p hp
    have hk := hlt p hp
    have hinit : solution (S_holo_linear_ode_family_v1.lift A p) 1 v
        (projIcc (0 : ℝ) 1 zero_le_one 0) = v := by
      rw [projIcc_left]
      exact solution_initial (S_holo_linear_ode_family_v1.lift A p) 1 v hk
    have hode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t => solution (S_holo_linear_ode_family_v1.lift A p) 1 v
          (projIcc (0 : ℝ) 1 zero_le_one t))
        (-(A (p, (s : ℂ)) (solution (S_holo_linear_ode_family_v1.lift A p) 1 v
          (projIcc (0 : ℝ) 1 zero_le_one s)))) (Icc (0 : ℝ) 1) s := by
      intro s hs
      have h := VolterraPathDerivative.solution_hasDerivWithinAt
        (S_holo_linear_ode_family_v1.lift A p) 1 v hk ⟨s, hs⟩
      have hY : solution (S_holo_linear_ode_family_v1.lift A p) 1 v ⟨s, hs⟩ =
          solution (S_holo_linear_ode_family_v1.lift A p) 1 v
            (projIcc (0 : ℝ) 1 zero_le_one s) := by
        rw [projIcc_of_mem zero_le_one hs]
      rw [neg_one_smul, hval p hp ⟨s, hs⟩, hY] at h
      exact h
    refine ⟨hinit, hode, ?_⟩
    intro Z hZ0 hZ
    exact S_holo_linear_ode_family_v1.unique (fun s => A (p, (s : ℂ)))
      (fun s hs => (hA p hp s hs).2)
      (fun t => solution (S_holo_linear_ode_family_v1.lift A p) 1 v
        (projIcc (0 : ℝ) 1 zero_le_one t)) Z (hinit.trans hZ0.symm) hode hZ

end ProjectiveTwistorEinsteinGerms.Cards
