module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_flat
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_complete_fiber_splitting
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem E.1 (Stage 4a): §E.5 Ideal Filtration Preservation, Flat Minkowski Non-Vacuity,
# Analytic Ball Identity Theorem, and Cauchy Derivative Bound
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open ActualCoordinateCalculus
open scoped BigOperators Matrix Topology

private theorem e5f_two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem e5f_clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ L₂ : E →L[ℂ] F) (v : E) :
    (L₁ + L₂) v = L₁ v + L₂ v := rfl

private theorem e5f_clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (L : E →L[ℂ] F) (v : E) :
    (c • L) v = c • L v := rfl

private theorem e5f_clm_snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : E × F) :
    ContinuousLinearMap.snd ℂ E F p = p.2 := rfl

private theorem e5f_frameVec_apply (E : Point → Matrix Index Index ℂ) (x : Point)
    (A A' : SpinIndex) (m : Index) :
    e1FrameVec E x A A' m = E x m (A, A') := by
  unfold e1FrameVec
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (A, A')]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem e5f_hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
  have h := Complex.ofRealCLM.hasDerivAt (x := s)
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun t : ℝ => (t : ℂ) := funext Complex.ofRealCLM_apply
  rw [heq] at h
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h

private theorem e5f_alphaFree_norm_le (a : Bool) (x : Point) : ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem e5f_alphaFree_section_opp (z : Fin 3 → ℂ) :
    e1AlphaFree true (e1AlphaSection false z).1 = ![z 0, z 1] := by
  funext A
  fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]

private theorem e5f_smul_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {R : ℝ} (hx : x ∈ ball (0 : E) R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • x ∈ ball (0 : E) R := by
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < R := hx'

private theorem e5f_contAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {x : X} (hg : ContinuousAt g x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousAt (fun y => f (g y)) x := by
  have h : ContinuousAt (f ∘ g) x := hf.comp hg
  exact h

private theorem e5f_hasFDerivAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {g' : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g g' x)
    {f : F → G} {f' : F →L[ℂ] G} (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (fun y => f (g y)) (f'.comp g') x := by
  have h : HasFDerivAt (f ∘ g) (f'.comp g') x := hf.comp x hg
  exact h

private theorem e5f_analyticAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    {f : F → G} (hf : AnalyticAt ℂ f (g x)) :
    AnalyticAt ℂ (fun y => f (g y)) x := by
  have h : AnalyticAt ℂ (f ∘ g) x := hf.comp hg
  exact h

private theorem e5f_analyticAt_prodMk {E F G : Type*}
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

/-! ### Part 1: Flat Minkowski non-vacuity and exact coincidence with `residueFlatContourMinus` -/

private theorem e5f_flat_metricFirst (x : Point) (m a b : Index) :
    metricFirst e1FlatMetric x m a b = 0 := by
  change coordPartial m (fun _ => FixedTangent.metric a b) x = 0
  simp [coordPartial]

private theorem e5f_flat_connection (x : Point) (a b m : Index) :
    connection e1FlatMetric (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse e1FlatMetric)
      x a b m = 0 := by
  unfold connection CoordinateCurvature.lowerConnection
  simp [e5f_flat_metricFirst, Matrix.mulVec, dotProduct]

private theorem e5f_flat_ricci (x : Point) (b c : Index) :
    WaveMetricGeometry.ricci e1FlatMetric
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse e1FlatMetric) x b c = 0 := by
  unfold WaveMetricGeometry.ricci CoordinateFields.curvature CoordinateFields.raisedCurvature
  simp [e5f_flat_connection, coordPartial]

private theorem e5f_flat_markedNormalEinstein :
    IsMarkedNormalEinsteinOn 0 e1FlatMetric 6 := by
  refine ⟨by norm_num, rfl, fun x _ => ?_⟩
  refine ⟨fun i j => analyticAt_const, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  · intro i j; exact FixedTangent.metric_symmetric i j
  · intro b c; rw [e5f_flat_ricci, zero_mul]
  · intro m; simp [e5f_flat_connection]

private theorem e5f_flat_radialFrame :
    IsRadialFrameOn e1FlatMetric 6 e1FlatFrame := by
  refine ⟨rfl, fun x _ => ⟨fun i k => analyticAt_const, ?_, ?_⟩⟩
  · change (1 : Matrix Index Index ℂ)ᵀ * FixedTangent.metric * 1 = FixedTangent.metric
    simp
  · intro m k
    have hfd : fderiv ℂ (fun y => e1FlatFrame y m k) x = 0 := by
      change fderiv ℂ (fun _ : Point => (1 : Matrix Index Index ℂ) m k) x = 0
      exact fderiv_const_apply _
    rw [hfd]
    simp [e5f_flat_connection]

private theorem e5f_flat_frameConn (x : Point) (m : Index) :
    e1FrameConnMatrix e1FlatMetric e1FlatFrame x m = 0 := by
  ext i j
  unfold e1FrameConnMatrix e1CoordConnMatrix
  have hpart : ActualMatrixGaugeCurvature.matrixPartial m e1FlatFrame x = 0 := by
    ext r c
    change coordPartial m (fun _ => (1 : Matrix Index Index ℂ) r c) x = 0
    simp [coordPartial]
  have hzero : (Matrix.of (fun _ _ : Index => (0 : ℂ))) = 0 := rfl
  rw [hpart]
  simp [e5f_flat_connection, hzero]

private theorem e5f_flat_primedSpinConnDir (x v : Point) :
    e1PrimedSpinConnDir e1FlatMetric e1FlatFrame x v = 0 := by
  ext p q
  unfold e1PrimedSpinConnDir e1PrimedSpinConn SpinConnectionAlgebra.beta
  simp only [Matrix.sum_apply, e5f_flat_frameConn]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  change v c * ((1 / 2 : ℂ) * ∑ a : SpinIndex, (0 : Matrix Index Index ℂ) (a, p) (a, q)) = 0
  simp

private theorem e5f_flat_alphaPiUp (a : Bool) (ζ : ℂ) :
    e1AlphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    e1AlphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;> simp [e1AlphaPiUp, e1AlphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem e5f_analyticAt_alphaPiUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (a : Bool) (B' : SpinIndex) :
    AnalyticAt ℂ (fun r => e1AlphaPiUp a (f r) B') x := by
  have h0 : (fun r => e1AlphaPiUp a (f r) B') =
      if a then (if B' = 0 then fun _ => (-1 : ℂ) else f)
      else (if B' = 0 then fun r => -f r else fun _ => (1 : ℂ)) := by
    funext r
    cases a <;> fin_cases B'
    · simpa using (e5f_flat_alphaPiUp false (f r)).1
    · simpa using (e5f_flat_alphaPiUp false (f r)).2
    · simpa using (e5f_flat_alphaPiUp true (f r)).1
    · simpa using (e5f_flat_alphaPiUp true (f r)).2
  rw [h0]
  split_ifs <;> first | exact analyticAt_const | exact hf | exact hf.fun_neg

private theorem e5f_flat_alphaSpaceVec (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    e1AlphaSpaceVec e1FlatFrame a A p =
      fun idx : Index => if idx.1 = A then e1AlphaPiUp a p.2 idx.2 else 0 := by
  funext idx
  rcases idx with ⟨B, B'⟩
  unfold e1AlphaSpaceVec e1FlatFrame
  simp only [Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases A <;> fin_cases B <;> fin_cases B' <;> simp

private theorem e5f_flat_alphaFreeMinor (a : Bool) (p : Point × ℂ) :
    e1AlphaFreeMinor e1FlatFrame a p = if a then (-1 : Matrix SpinIndex SpinIndex ℂ) else 1 := by
  ext B A
  unfold e1AlphaFreeMinor e1AlphaFree e1AlphaU e1AlphaV
  rw [e5f_flat_alphaSpaceVec]
  cases a <;> fin_cases B <;> fin_cases A <;> simp [e5f_flat_alphaPiUp]

private theorem e5f_flat_alphaFieldNorm (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A p =
      (fun idx : Index =>
        if idx.1 = A then
          if a then (if idx.2 = 0 then (1 : ℂ) else -p.2)
          else (if idx.2 = 1 then (1 : ℂ) else -p.2)
        else 0, 0) := by
  unfold e1AlphaFieldNorm e1AlphaField e1AlphaHorizLift
  rw [e5f_flat_alphaFreeMinor]
  have hquad : e1AlphaSpinQuad 0 a p.2 = 0 := by simp [e1AlphaSpinQuad]
  simp_rw [e5f_flat_primedSpinConnDir, hquad, mul_zero]
  have h1_inv : (1 : Matrix SpinIndex SpinIndex ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (mul_one 1)
  have hneg_inv : (-1 : Matrix SpinIndex SpinIndex ℂ)⁻¹ = -1 :=
    Matrix.inv_eq_right_inv (by simp)
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, h1_inv]
    apply Prod.ext
    · funext idx
      rcases idx with ⟨B, B'⟩
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        e5f_flat_alphaSpaceVec]
      rw [Finset.sum_eq_single A]
      · simp only [Matrix.one_apply_eq, one_mul]
        by_cases hBA : B = A
        · subst hBA; simp only [↓reduceIte]
          fin_cases B'
          · simp [(e5f_flat_alphaPiUp false p.2).1]
          · simp [(e5f_flat_alphaPiUp false p.2).2]
        · simp [hBA]
      · intro C _ hCA; rw [Matrix.one_apply_ne hCA, zero_mul]
      · intro h; exact (h (Finset.mem_univ A)).elim
    · simp
  · simp only [↓reduceIte, hneg_inv]
    apply Prod.ext
    · funext idx
      rcases idx with ⟨B, B'⟩
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        e5f_flat_alphaSpaceVec]
      rw [Finset.sum_eq_single A]
      · simp only [Matrix.neg_apply, Matrix.one_apply_eq, neg_one_mul]
        by_cases hBA : B = A
        · subst hBA; simp only [↓reduceIte]
          fin_cases B'
          · simp [(e5f_flat_alphaPiUp true p.2).1]
          · simp [(e5f_flat_alphaPiUp true p.2).2]
        · simp [hBA]
      · intro C _ hCA; simp [Matrix.neg_apply, Matrix.one_apply_ne hCA]
      · intro h; exact (h (Finset.mem_univ A)).elim
    · simp

private theorem e5f_flat_alphaRelConn (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    e1AlphaRelConn e1FlatMetric e1FlatFrame a A p = 0 := by
  unfold e1AlphaRelConn
  rw [e5f_flat_primedSpinConnDir]
  cases a <;> simp [e1AlphaLineAlpha]

private theorem e5f_flat_parallel (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) :
    e1ParallelFactor1 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1 ∧
    e1ParallelFactor6 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1 := by
  have hlog : e1ParallelLog e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 0 := by
    unfold e1ParallelLog
    simp [e5f_flat_alphaRelConn]
  simp [e1ParallelFactor1, e1ParallelFactor6, hlog]

private theorem e5f_flat_quotientLineTrans (z : Fin 3 → ℂ) :
    e1QuotientLineTrans e1FlatMetric e1FlatFrame e1FlatPhi e1FlatGamma z = (z 2)⁻¹ := by
  unfold e1QuotientLineTrans
  rw [(e5f_flat_parallel true _ _).1, mul_one]

private theorem e5f_flat_contour_eq_residue (b : (Fin 3 → ℂ) → ℂ) (x : Point) (B : Fin 4 → SpinIndex) :
    e1CurvedContour2Chart e1FlatMetric e1FlatFrame e1FlatH e1FlatGamma b x B =
      residueFlatContourMinus (fun q => b ![q.1 0, q.1 1, q.2]) (fun A A' => x (A, A')) B := by
  unfold e1CurvedContour2Chart e1Spin4Contour e1QuotientPullback residueFlatContourMinus
  congr 1
  refine circleIntegral.integral_congr zero_le_one (fun ζ _ => ?_)
  rw [(e5f_flat_parallel false _ _).2, one_mul]
  have hpi : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = residueNorthSpinor ζ (B i) := by
    intro i; generalize B i = bi; fin_cases bi <;> rfl
  have hH : e1FlatH false (x, ζ) =
      ![residueFlatIncidence (fun A A' => x (A, A')) ζ 0,
        residueFlatIncidence (fun A A' => x (A, A')) ζ 1, ζ] := by
    funext i
    fin_cases i
    · change x (0, 0) + ζ * x (0, 1) = x (0, 0) + x (0, 1) * ζ; ring
    · change x (1, 0) + ζ * x (1, 1) = x (1, 0) + x (1, 1) * ζ; ring
    · rfl
  simp_rw [hpi, hH]

private theorem e5f_flat_hasFlatCommutingAlpha :
    HasFlatCommutingAlpha e1FlatMetric e1FlatFrame 6 := by
  refine ⟨by norm_num, fun a p _ _ => ?_⟩
  have hEntry : ∀ (A : SpinIndex) (idx : Index),
      (fun q : Point × ℂ => (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A q).1 idx) =
        if idx.1 = A then
          if a then (if idx.2 = 0 then fun _ => (1 : ℂ) else fun q => -q.2)
          else (if idx.2 = 1 then fun _ => (1 : ℂ) else fun q => -q.2)
        else fun _ => 0 := fun A idx => funext (fun q => by
    rw [e5f_flat_alphaFieldNorm]; dsimp only; split_ifs <;> rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e5f_flat_alphaFreeMinor]
    cases a
    · simp
    · simp [Matrix.det_fin_two]
  · intro A
    refine ⟨?_, ?_⟩
    · have heq : e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A =
          fun q : Point × ℂ => ((e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A q).1, (0 : ℂ)) :=
        funext (fun q => by rw [e5f_flat_alphaFieldNorm])
      rw [heq]
      refine e5f_analyticAt_prodMk (AnalyticAt.pi (fun idx => ?_)) analyticAt_const
      rw [hEntry A idx]
      split_ifs <;> first | exact analyticAt_const | exact (analyticAt_snd (𝕜 := ℂ) (p := p)).fun_neg
    · rw [e5f_flat_alphaFieldNorm]
      funext B
      cases a <;> fin_cases A <;> fin_cases B <;>
        simp [e1AlphaFree, e1AlphaU, e1AlphaV]
  · have hfd : ∀ A : SpinIndex, fderiv ℂ (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A) p
        (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a (1 - A) p) = 0 := by
      intro A
      have hheq : e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A =
          fun q : Point × ℂ => ((e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A q).1, (0 : ℂ)) :=
        funext (fun q => by rw [e5f_flat_alphaFieldNorm])
      have hsnd0 : (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a (1 - A) p).2 = 0 := by
        rw [e5f_flat_alphaFieldNorm]
      have hlin : HasFDerivAt (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A)
          ((ContinuousLinearMap.pi (fun idx : Index =>
            if idx.1 = A then
              if a then (if idx.2 = 0 then 0 else -(ContinuousLinearMap.snd ℂ Point ℂ))
              else (if idx.2 = 1 then 0 else -(ContinuousLinearMap.snd ℂ Point ℂ))
            else 0)).prod 0) p := by
        rw [hheq]
        refine (hasFDerivAt_pi.mpr (fun idx => ?_)).prodMk (hasFDerivAt_const _ _)
        rw [hEntry A idx]
        split_ifs <;> first | exact hasFDerivAt_const _ _ | exact (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.neg
      rw [hlin.fderiv]
      apply Prod.ext
      · funext idx
        rw [ContinuousLinearMap.prod_apply]
        dsimp only
        rw [ContinuousLinearMap.pi_apply]
        split_ifs <;> simp [e5f_clm_snd_apply, hsnd0]
      · rfl
    have h0 := hfd 0
    have h1 := hfd 1
    change fderiv ℂ (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a 1) p
        (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a 0 p) -
      fderiv ℂ (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a 0) p
        (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a 1 p) = 0
    rw [show (1 - 1 : SpinIndex) = 0 from rfl] at h1
    rw [show (1 - 0 : SpinIndex) = 1 from rfl] at h0
    rw [h1, h0, sub_self]
  · intro A
    rw [show e1AlphaRelConn e1FlatMetric e1FlatFrame a A = fun _ => 0 from
      funext (e5f_flat_alphaRelConn a A)]
    exact analyticAt_const
  · rw [show e1AlphaRelConn e1FlatMetric e1FlatFrame a 1 = fun _ => 0 from
        funext (e5f_flat_alphaRelConn a 1),
      show e1AlphaRelConn e1FlatMetric e1FlatFrame a 0 = fun _ => 0 from
        funext (e5f_flat_alphaRelConn a 0),
      fderiv_const_apply]
    simp

private theorem e5f_flat_shortLeafData :
    IsE2ShortLeafData e1FlatMetric e1FlatFrame 6 1 (1 / 8 : ℝ)
      e1FlatU e1FlatO e1FlatPhi e1FlatH e1FlatGamma := by
  have hU_open : ∀ a : Bool, IsOpen (e1FlatU a) := fun _ =>
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const))
  have hPhi_diff : ∀ a b, DifferentiableOn ℂ (e1FlatPhi a b) (e1FlatO a b) := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab
      have heq : e1FlatPhi a a = id := funext (fun w => by simp [e1FlatPhi])
      rw [heq]; exact differentiableAt_id.differentiableWithinAt
    · simp only [e1FlatO, hab, ↓reduceIte] at hz
      have hz2 : z 2 ≠ 0 := hz.2.1
      have heq : e1FlatPhi a b = fun w : Fin 3 → ℂ => ![w 0 / w 2, w 1 / w 2, (w 2)⁻¹] :=
        funext (fun w => by simp [e1FlatPhi, hab])
      rw [heq]
      refine (differentiableAt_pi.mpr (fun i => ?_)).differentiableWithinAt
      have hp : ∀ k : Fin 3, DifferentiableAt ℂ (fun w : Fin 3 → ℂ => w k) z := fun k =>
        (ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt
      fin_cases i
      · change DifferentiableAt ℂ (fun w : Fin 3 → ℂ => w 0 / w 2) z
        simpa only [div_eq_mul_inv] using (hp 0).fun_mul ((hp 2).fun_inv hz2)
      · change DifferentiableAt ℂ (fun w : Fin 3 → ℂ => w 1 / w 2) z
        simpa only [div_eq_mul_inv] using (hp 1).fun_mul ((hp 2).fun_inv hz2)
      · change DifferentiableAt ℂ (fun w : Fin 3 → ℂ => (w 2)⁻¹) z
        exact (hp 2).fun_inv hz2
  have hO_open : ∀ a b, IsOpen (e1FlatO a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simpa [e1FlatO] using hU_open a
    · simp only [e1FlatO, hab, ↓reduceIte]
      have hne_open : IsOpen {z : Fin 3 → ℂ | z 2 ≠ 0} := isOpen_ne.preimage (continuous_apply 2)
      have hphi_cont : ContinuousOn (e1FlatPhi a b) {z : Fin 3 → ℂ | z 2 ≠ 0} := by
        intro z hz
        have heq : e1FlatPhi a b = fun w : Fin 3 → ℂ => ![w 0 / w 2, w 1 / w 2, (w 2)⁻¹] :=
          funext (fun w => by simp [e1FlatPhi, hab])
        rw [heq]
        refine (continuousAt_pi.mpr (fun i => ?_)).continuousWithinAt
        fin_cases i
        · exact (continuous_apply 0).continuousAt.div (continuous_apply 2).continuousAt hz
        · exact (continuous_apply 1).continuousAt.div (continuous_apply 2).continuousAt hz
        · exact (continuous_apply 2).continuousAt.inv₀ hz
      have hpre := hphi_cont.isOpen_inter_preimage hne_open (hU_open b)
      have heq : {z ∈ e1FlatU a | z 2 ≠ 0 ∧ e1FlatPhi a b z ∈ e1FlatU b} =
          e1FlatU a ∩ {z | z 2 ≠ 0 ∧ e1FlatPhi a b z ∈ e1FlatU b} := rfl
      rw [heq]
      exact (hU_open a).inter hpre
  have hPhi_inv : ∀ a b, ∀ z ∈ e1FlatO a b, e1FlatPhi b a (e1FlatPhi a b z) = z := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab; simp [e1FlatPhi]
    · have hba : b ≠ a := Ne.symm hab
      simp only [e1FlatO, hab, ↓reduceIte] at hz
      have hz2 : z 2 ≠ 0 := hz.2.1
      funext i
      simp only [e1FlatPhi, hab, hba, ↓reduceIte]
      fin_cases i
      · change (z 0 / z 2) / (z 2)⁻¹ = z 0; field_simp
      · change (z 1 / z 2) / (z 2)⁻¹ = z 1; field_simp
      · change ((z 2)⁻¹)⁻¹ = z 2; exact inv_inv _
  have hAtlas : IsHoloAtlas 3 e1FlatU e1FlatO e1FlatPhi := by
    refine ⟨hU_open, fun i j => ⟨hO_open i j, ?_⟩, fun i => ⟨by simp [e1FlatO], fun x _ => by simp [e1FlatPhi]⟩,
      hPhi_diff, ?_, hPhi_inv, ?_, ?_⟩
    · intro z hz
      by_cases hij : i = j
      · subst hij; simpa [e1FlatO] using hz
      · simp only [e1FlatO, hij, ↓reduceIte] at hz; exact hz.1
    · intro i j z hz
      by_cases hij : i = j
      · subst hij; simpa [e1FlatO, e1FlatPhi] using hz
      · have hba : j ≠ i := Ne.symm hij
        have hz_raw := hz
        simp only [e1FlatO, hij, hba, ↓reduceIte] at hz ⊢
        refine ⟨hz.2.2, ?_, ?_⟩
        · change (e1FlatPhi i j z) 2 ≠ 0
          simp only [e1FlatPhi, hij, ↓reduceIte]; exact inv_ne_zero hz.2.1
        · rw [hPhi_inv i j z hz_raw]; exact hz.1
    · intro i j l x hx hxj
      cases i <;> cases j <;> cases l
      · simp [e1FlatO, e1FlatPhi] at hx ⊢; exact hx
      · simp [e1FlatO, e1FlatPhi] at hx hxj ⊢; exact hxj
      · have hinv := hPhi_inv false true x hx
        simp only [e1FlatO, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        exact ⟨hx.1, by simpa [e1FlatPhi] using hinv⟩
      · simp [e1FlatO, e1FlatPhi] at hx hxj ⊢; exact hx
      · simp [e1FlatO, e1FlatPhi] at hx hxj ⊢; exact hx
      · have hinv := hPhi_inv true false x hx
        simp only [e1FlatO, Bool.true_eq_false, ↓reduceIte] at hx ⊢
        exact ⟨hx.1, by simpa [e1FlatPhi] using hinv⟩
      · simp [e1FlatO, e1FlatPhi] at hx hxj ⊢; exact hxj
      · simp [e1FlatO, e1FlatPhi] at hx ⊢; exact hx
    · intro i j x hx y hy ⟨s, hs_mem, hs_x, hs_y⟩
      by_cases hij : i = j
      · subst hij
        have hs_eq : (fun m => e1FlatPhi i i (s m)) = s := funext (fun m => by simp [e1FlatPhi])
        rw [hs_eq] at hs_y
        have hxy : x = y := tendsto_nhds_unique hs_x hs_y
        subst hxy
        exact ⟨by simpa [e1FlatO] using hx, by simp [e1FlatPhi]⟩
      · have hlim2 : Filter.Tendsto (fun m => s m 2) atTop (𝓝 (x 2)) :=
          (continuous_apply 2).continuousAt.tendsto.comp hs_x
        have hlim2_inv : Filter.Tendsto (fun m => (s m 2)⁻¹) atTop (𝓝 (y 2)) := by
          have h : Filter.Tendsto (fun m => e1FlatPhi i j (s m) 2) atTop (𝓝 (y 2)) :=
            (continuous_apply 2).continuousAt.tendsto.comp hs_y
          have heq : (fun m => e1FlatPhi i j (s m) 2) = fun m => (s m 2)⁻¹ :=
            funext (fun m => by simp [e1FlatPhi, hij])
          rwa [heq] at h
        have hmul_lim : Filter.Tendsto (fun m => s m 2 * (s m 2)⁻¹) atTop (𝓝 (x 2 * y 2)) :=
          hlim2.mul hlim2_inv
        have hconst1 : (fun m => s m 2 * (s m 2)⁻¹) = fun _ => (1 : ℂ) := funext (fun m => by
          have hm := hs_mem m; simp only [e1FlatO, hij, ↓reduceIte] at hm
          exact mul_inv_cancel₀ hm.2.1)
        rw [hconst1] at hmul_lim
        have hxy1 : x 2 * y 2 = 1 := tendsto_nhds_unique hmul_lim tendsto_const_nhds
        have hx2_ne : x 2 ≠ 0 := by intro h0; rw [h0, zero_mul] at hxy1; exact zero_ne_one hxy1
        have hphi_lim : Filter.Tendsto (fun m => e1FlatPhi i j (s m)) atTop (𝓝 (e1FlatPhi i j x)) := by
          have hcont : ContinuousAt (e1FlatPhi i j) x := by
            have heq : e1FlatPhi i j = fun w : Fin 3 → ℂ => ![w 0 / w 2, w 1 / w 2, (w 2)⁻¹] :=
              funext (fun w => by simp [e1FlatPhi, hij])
            rw [heq]
            exact continuousAt_pi.mpr (fun k => by
              fin_cases k
              · exact (continuous_apply 0).continuousAt.div (continuous_apply 2).continuousAt hx2_ne
              · exact (continuous_apply 1).continuousAt.div (continuous_apply 2).continuousAt hx2_ne
              · exact (continuous_apply 2).continuousAt.inv₀ hx2_ne)
          exact hcont.tendsto.comp hs_x
        have hphix : e1FlatPhi i j x = y := tendsto_nhds_unique hphi_lim hs_y
        refine ⟨?_, hphix⟩
        simp only [e1FlatO, hij, ↓reduceIte]
        exact ⟨hx, hx2_ne, by rw [hphix]; exact hy⟩
  have hFlatH_val : ∀ (a : Bool) (x : Point) (ζ : ℂ) (B : SpinIndex),
      e1FlatH a (x, ζ) ⟨B.val, by omega⟩ =
        if a then x (B, 1) + ζ * x (B, 0) else x (B, 0) + ζ * x (B, 1) := by
    intro a x ζ B; cases a <;> fin_cases B <;> rfl
  refine ⟨e5f_flat_hasFlatCommutingAlpha, by norm_num, by norm_num, by norm_num, hAtlas,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q _
      have heq : (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1FlatGamma a r.1 r.2) =
          fun r => ((e1FlatGamma a r.1 r.2).1, r.2 2) := funext (fun r => by cases a <;> rfl)
      rw [heq]
      refine e5f_analyticAt_prodMk (AnalyticAt.pi (fun idx => ?_))
        (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).analyticAt q)
      rcases idx with ⟨B, B'⟩
      have hlamB : AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.1 B) q :=
        ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).analyticAt q
      have hzB : AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.2 ⟨B.val, by omega⟩) q :=
        ((ContinuousLinearMap.proj (⟨B.val, by omega⟩ : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).analyticAt q
      have hz2 : AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.2 2) q :=
        ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).analyticAt q
      cases a <;> fin_cases B'
      · change AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.2 ⟨B.val, by omega⟩ - r.2 2 * r.1 B) q
        exact hzB.fun_sub (hz2.fun_mul hlamB)
      · change AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.1 B) q
        exact hlamB
      · change AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.1 B) q
        exact hlamB
      · change AnalyticAt ℂ (fun r : (Fin 2 → ℂ) × (Fin 3 → ℂ) => r.2 ⟨B.val, by omega⟩ - r.2 2 * r.1 B) q
        exact hzB.fun_sub (hz2.fun_mul hlamB)
    · intro p _
      refine AnalyticAt.pi (fun i => ?_)
      have hfst : ∀ idx : Index, AnalyticAt ℂ (fun q : Point × ℂ => q.1 idx) p := fun idx =>
        ((ContinuousLinearMap.proj idx : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt p
      cases a <;> fin_cases i
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.1 (0, 0) + q.2 * q.1 (0, 1)) p
        exact (hfst (0, 0)).fun_add ((analyticAt_snd (𝕜 := ℂ) (p := p)).fun_mul (hfst (0, 1)))
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.1 (1, 0) + q.2 * q.1 (1, 1)) p
        exact (hfst (1, 0)).fun_add ((analyticAt_snd (𝕜 := ℂ) (p := p)).fun_mul (hfst (1, 1)))
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.2) p
        exact analyticAt_snd (𝕜 := ℂ) (p := p)
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.1 (0, 1) + q.2 * q.1 (0, 0)) p
        exact (hfst (0, 1)).fun_add ((analyticAt_snd (𝕜 := ℂ) (p := p)).fun_mul (hfst (0, 0)))
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.1 (1, 1) + q.2 * q.1 (1, 0)) p
        exact (hfst (1, 1)).fun_add ((analyticAt_snd (𝕜 := ℂ) (p := p)).fun_mul (hfst (1, 0)))
      · change AnalyticAt ℂ (fun q : Point × ℂ => q.2) p
        exact analyticAt_snd (𝕜 := ℂ) (p := p)
    · intro z hz
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Prod.ext
        · funext idx; rcases idx with ⟨B, B'⟩
          cases a <;> fin_cases B <;> fin_cases B' <;>
            simp [e1FlatGamma, e1AlphaSection, e1AlphaMkPoint]
        · cases a <;> rfl
      · rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
        intro idx; rcases idx with ⟨B, B'⟩
        cases a <;> fin_cases B <;> fin_cases B' <;>
          simp [e1AlphaSection, e1AlphaMkPoint] <;> linarith [hz.1, hz.2.1]
      · cases a <;> exact mem_ball_zero_iff.mpr hz.2.2
      · funext i
        cases a <;> fin_cases i <;> simp [e1FlatH, e1AlphaSection, e1AlphaMkPoint]
    · intro z hz lam hlam
      have hlam2 : ‖lam‖ < 2 := by simpa using mem_ball_zero_iff.mp hlam
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 6)]
        intro idx; rcases idx with ⟨B, B'⟩
        have hlamB : ‖lam B‖ < 2 := (norm_le_pi_norm lam B).trans_lt hlam2
        have hzB : ‖z ⟨B.val, by omega⟩‖ < 1 / 2 := by fin_cases B <;> [exact hz.1; exact hz.2.1]
        have hz2 : ‖z 2‖ < 2 := hz.2.2
        have hsub : ‖z ⟨B.val, by omega⟩ - z 2 * lam B‖ < 6 := by
          have hm : ‖z 2 * lam B‖ ≤ 4 := by
            rw [norm_mul]
            exact (mul_le_mul (le_of_lt hz2) (le_of_lt hlamB) (norm_nonneg _) (by norm_num)).trans (by norm_num)
          exact (norm_sub_le _ _).trans_lt (by linarith)
        cases a <;> fin_cases B'
        · change ‖z ⟨B.val, by omega⟩ - z 2 * lam B‖ < 6; exact hsub
        · change ‖lam B‖ < 6; linarith
        · change ‖lam B‖ < 6; linarith
        · change ‖z ⟨B.val, by omega⟩ - z 2 * lam B‖ < 6; exact hsub
      · cases a <;> exact mem_ball_zero_iff.mpr hz.2.2
      · funext B; cases a <;> simp [e1FlatGamma, e1AlphaFree, e1AlphaU, e1AlphaV]
      · have hL : HasFDerivAt (fun mu : Fin 2 → ℂ => e1FlatGamma a mu z)
            ((ContinuousLinearMap.pi (fun idx : Index =>
              if a then
                if idx.2 = 0 then (ContinuousLinearMap.proj idx.1 : (Fin 2 → ℂ) →L[ℂ] ℂ)
                else (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) - z 2 • (ContinuousLinearMap.proj idx.1 : (Fin 2 → ℂ) →L[ℂ] ℂ)
              else
                if idx.2 = 1 then (ContinuousLinearMap.proj idx.1 : (Fin 2 → ℂ) →L[ℂ] ℂ)
                else (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) - z 2 • (ContinuousLinearMap.proj idx.1 : (Fin 2 → ℂ) →L[ℂ] ℂ))).prod 0) lam := by
          have heq : (fun mu : Fin 2 → ℂ => e1FlatGamma a mu z) =
              fun mu => ((e1FlatGamma a mu z).1, z 2) := funext (fun mu => by cases a <;> rfl)
          rw [heq]
          refine (hasFDerivAt_pi.mpr (fun idx => ?_)).prodMk (hasFDerivAt_const _ _)
          rcases idx with ⟨B, B'⟩
          cases a <;> fin_cases B'
          · have h1 := (hasFDerivAt_const (z ⟨B.val, by omega⟩) lam).sub
              ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt.const_mul (z 2))
            refine h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
            funext mu; simp [e1FlatGamma]
          · refine ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt).congr_of_eventuallyEq
              (Filter.EventuallyEq.of_eq (by funext mu; simp [e1FlatGamma]))
          · refine ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt).congr_of_eventuallyEq
              (Filter.EventuallyEq.of_eq (by funext mu; simp [e1FlatGamma]))
          · have h1 := (hasFDerivAt_const (z ⟨B.val, by omega⟩) lam).sub
              ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt.const_mul (z 2))
            refine h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
            funext mu; simp [e1FlatGamma]
        convert hL using 1
        apply ContinuousLinearMap.ext; intro v
        apply Prod.ext
        · funext idx; rcases idx with ⟨B, B'⟩
          simp only [e5f_flat_alphaFieldNorm, e5f_clm_add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            smul_eq_mul, Prod.fst_add, Prod.smul_fst,
            Pi.add_apply, Pi.smul_apply]
          cases a <;> fin_cases B <;> fin_cases B' <;>
            simp [e1FlatGamma] <;> ring
        · simp [e5f_flat_alphaFieldNorm]
    · intro p _ A
      have hf : ∀ idx : Index, HasFDerivAt (fun q : Point × ℂ => q.1 idx)
          ((ContinuousLinearMap.proj idx : Point →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ Point ℂ)) p :=
        fun idx => ((ContinuousLinearMap.proj idx : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt
      have hs : HasFDerivAt (fun q : Point × ℂ => q.2) (ContinuousLinearMap.snd ℂ Point ℂ) p :=
        (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
      have hH_hd : ∀ i : Fin 3, ∃ L : (Point × ℂ) →L[ℂ] ℂ,
          HasFDerivAt (fun q : Point × ℂ => e1FlatH a q i) L p ∧
          L (e1AlphaFieldNorm e1FlatMetric e1FlatFrame a A p) = 0 := by
        intro i
        cases a <;> fin_cases i
        · refine ⟨_, (hf (0, 0)).fun_add (hs.fun_mul (hf (0, 1))), ?_⟩
          rw [e5f_flat_alphaFieldNorm]
          simp only [e5f_clm_add_apply, e5f_clm_smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, e5f_clm_snd_apply, smul_eq_mul]
          fin_cases A <;> simp
        · refine ⟨_, (hf (1, 0)).fun_add (hs.fun_mul (hf (1, 1))), ?_⟩
          rw [e5f_flat_alphaFieldNorm]
          simp only [e5f_clm_add_apply, e5f_clm_smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, e5f_clm_snd_apply, smul_eq_mul]
          fin_cases A <;> simp
        · refine ⟨_, hs, ?_⟩
          rw [e5f_flat_alphaFieldNorm]; rfl
        · refine ⟨_, (hf (0, 1)).fun_add (hs.fun_mul (hf (0, 0))), ?_⟩
          rw [e5f_flat_alphaFieldNorm]
          simp only [e5f_clm_add_apply, e5f_clm_smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, e5f_clm_snd_apply, smul_eq_mul]
          fin_cases A <;> simp
        · refine ⟨_, (hf (1, 1)).fun_add (hs.fun_mul (hf (1, 0))), ?_⟩
          rw [e5f_flat_alphaFieldNorm]
          simp only [e5f_clm_add_apply, e5f_clm_smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, e5f_clm_snd_apply, smul_eq_mul]
          fin_cases A <;> simp
        · refine ⟨_, hs, ?_⟩
          rw [e5f_flat_alphaFieldNorm]; rfl
      choose L hL_hd hL_zero using hH_hd
      have hpi_hd : HasFDerivAt (e1FlatH a) (ContinuousLinearMap.pi L) p := hasFDerivAt_pi.mpr hL_hd
      rw [hpi_hd.fderiv]
      funext i
      exact hL_zero i
    · intro p hp _
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have h1 : ‖e1AlphaFree a p.1‖ ≤ ‖p.1‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro B; cases a <;> exact norm_le_pi_norm p.1 _
        have h2 : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp.1
        linarith
      · apply Prod.ext
        · funext idx; rcases idx with ⟨B, B'⟩
          cases a <;> fin_cases B <;> fin_cases B' <;>
            simp [e1FlatGamma, e1FlatH, e1AlphaFree, e1AlphaU, e1AlphaV]
        · cases a <;> rfl
  · intro a z hz
    have hna : a ≠ !a := by cases a <;> decide
    simp only [e1FlatO, hna, ↓reduceIte] at hz
    have hz2 : z 2 ≠ 0 := hz.2.1
    have hz2_inv : ‖(z 2)⁻¹‖ < 2 := by
      have h := hz.2.2.2.2
      simp only [e1FlatPhi, hna, ↓reduceIte] at h
      exact h
    have hsec2 : (e1AlphaSection a z).2 = z 2 := by cases a <;> rfl
    rw [hsec2]
    refine ⟨hz2, mem_ball_zero_iff.mpr hz2_inv, ?_⟩
    funext i
    cases a <;> fin_cases i <;>
      simp [e1FlatH, e1FlatPhi, e1AlphaSection, e1AlphaMkPoint, div_eq_inv_mul]
  · intro x hx ζ hζ1 hζ2
    have hx8 : ‖x‖ < 1 / 8 := mem_ball_zero_iff.mp hx
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
    have hζi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hHN_U : e1FlatH false (x, ζ) ∈ e1FlatU false := by
      have hc : ∀ B : SpinIndex, ‖x (B, 0) + ζ * x (B, 1)‖ < 1 / 2 := fun B => by
        have h0 : ‖x (B, 0)‖ < 1 / 8 := (norm_le_pi_norm x (B, 0)).trans_lt hx8
        have h1 : ‖x (B, 1)‖ < 1 / 8 := (norm_le_pi_norm x (B, 1)).trans_lt hx8
        have hm : ‖ζ * x (B, 1)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
          rw [norm_mul]; exact mul_le_mul (le_of_lt hζ2) (le_of_lt h1) (norm_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans_lt (by linarith)
      change ‖x (0, 0) + ζ * x (0, 1)‖ < 1 / 2 ∧ ‖x (1, 0) + ζ * x (1, 1)‖ < 1 / 2 ∧ ‖ζ‖ < 2
      exact ⟨hc 0, hc 1, by linarith⟩
    have hHS_eq : e1FlatH true (x, ζ⁻¹) = e1FlatPhi false true (e1FlatH false (x, ζ)) := by
      funext i; fin_cases i
      · change x (0, 1) + ζ⁻¹ * x (0, 0) = (x (0, 0) + ζ * x (0, 1)) / ζ; field_simp; ring
      · change x (1, 1) + ζ⁻¹ * x (1, 0) = (x (1, 0) + ζ * x (1, 1)) / ζ; field_simp; ring
      · rfl
    have hHS_U : e1FlatH true (x, ζ⁻¹) ∈ e1FlatU true := by
      have hc : ∀ B : SpinIndex, ‖x (B, 1) + ζ⁻¹ * x (B, 0)‖ < 1 / 2 := fun B => by
        have h0 : ‖x (B, 0)‖ < 1 / 8 := (norm_le_pi_norm x (B, 0)).trans_lt hx8
        have h1 : ‖x (B, 1)‖ < 1 / 8 := (norm_le_pi_norm x (B, 1)).trans_lt hx8
        have hm : ‖ζ⁻¹ * x (B, 0)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
          rw [norm_mul]; exact mul_le_mul (le_of_lt hζi) (le_of_lt h0) (norm_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans_lt (by linarith)
      change ‖x (0, 1) + ζ⁻¹ * x (0, 0)‖ < 1 / 2 ∧ ‖x (1, 1) + ζ⁻¹ * x (1, 0)‖ < 1 / 2 ∧ ‖ζ⁻¹‖ < 2
      exact ⟨hc 0, hc 1, by linarith⟩
    refine ⟨⟨hHN_U, hζ0, by rw [← hHS_eq]; exact hHS_U⟩, hHS_eq, fun s hs => ?_⟩
    have hsn : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
    have hp2 : (e1FlatGamma false ((s : ℂ) • e1AlphaFree false x) (e1FlatH false (x, ζ))).2 = ζ := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
      intro idx; rcases idx with ⟨B, B'⟩
      have h0 : ‖x (B, 0)‖ < 1 / 8 := (norm_le_pi_norm x (B, 0)).trans_lt hx8
      have h1 : ‖x (B, 1)‖ < 1 / 8 := (norm_le_pi_norm x (B, 1)).trans_lt hx8
      fin_cases B'
      · change ‖e1FlatH false (x, ζ) ⟨B.val, by omega⟩ - ζ * ((s : ℂ) * x (B, 1))‖ < 1
        rw [hFlatH_val false x ζ B]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hm1 : ‖ζ * x (B, 1)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
          rw [norm_mul]; exact mul_le_mul (le_of_lt hζ2) (le_of_lt h1) (norm_nonneg _) (by norm_num)
        have hm2 : ‖ζ * ((s : ℂ) * x (B, 1))‖ ≤ (4 / 3 : ℝ) * (1 * (1 / 8)) := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul (le_of_lt hζ2)
            (mul_le_mul hsn (le_of_lt h1) (norm_nonneg _) zero_le_one) (by positivity) (by norm_num)
        exact (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt (by linarith))
      · change ‖(s : ℂ) * x (B, 1)‖ < 1
        rw [norm_mul]
        exact (mul_le_mul hsn (le_of_lt h1) (norm_nonneg _) zero_le_one).trans_lt (by linarith)
    · rw [hp2]; exact mem_ball_zero_iff.mpr (by linarith)
    · rw [hp2]; exact hζ0
    · rw [hp2]; exact mem_ball_zero_iff.mpr (by linarith)
    · funext i; fin_cases i <;> simp [e1FlatH, e1FlatGamma, e1AlphaFree, e1AlphaV]
    · rw [← hHS_eq]; funext i; fin_cases i
      · change (s : ℂ) * x (0, 1) + ζ⁻¹ * ((x (0, 0) + ζ * x (0, 1)) - ζ * ((s : ℂ) * x (0, 1))) =
          x (0, 1) + ζ⁻¹ * x (0, 0)
        field_simp; ring
      · change (s : ℂ) * x (1, 1) + ζ⁻¹ * ((x (1, 0) + ζ * x (1, 1)) - ζ * ((s : ℂ) * x (1, 1))) =
          x (1, 1) + ζ⁻¹ * x (1, 0)
        field_simp; ring
      · rfl
  · intro a x hx ζ hζ
    have hx8 : ‖x‖ < 1 / 8 := mem_ball_zero_iff.mp hx
    have hζ43 : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    refine ⟨?_, fun s hs => ?_⟩
    · have hc : ∀ B : SpinIndex,
          ‖if a then x (B, 1) + ζ * x (B, 0) else x (B, 0) + ζ * x (B, 1)‖ < 1 / 2 := fun B => by
        have h0 : ‖x (B, 0)‖ < 1 / 8 := (norm_le_pi_norm x (B, 0)).trans_lt hx8
        have h1 : ‖x (B, 1)‖ < 1 / 8 := (norm_le_pi_norm x (B, 1)).trans_lt hx8
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hm : ‖ζ * x (B, 1)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
            rw [norm_mul]; exact mul_le_mul (le_of_lt hζ43) (le_of_lt h1) (norm_nonneg _) (by norm_num)
          exact (norm_add_le _ _).trans_lt (by linarith)
        · simp only [↓reduceIte]
          have hm : ‖ζ * x (B, 0)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
            rw [norm_mul]; exact mul_le_mul (le_of_lt hζ43) (le_of_lt h0) (norm_nonneg _) (by norm_num)
          exact (norm_add_le _ _).trans_lt (by linarith)
      cases a
      · change ‖x (0, 0) + ζ * x (0, 1)‖ < 1 / 2 ∧ ‖x (1, 0) + ζ * x (1, 1)‖ < 1 / 2 ∧ ‖ζ‖ < 2
        exact ⟨by simpa using hc 0, by simpa using hc 1, by linarith⟩
      · change ‖x (0, 1) + ζ * x (0, 0)‖ < 1 / 2 ∧ ‖x (1, 1) + ζ * x (1, 0)‖ < 1 / 2 ∧ ‖ζ‖ < 2
        exact ⟨by simpa using hc 0, by simpa using hc 1, by linarith⟩
    · have hsn : ‖(s : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
      have hp2 : (e1FlatGamma a ((s : ℂ) • e1AlphaFree a x) (e1FlatH a (x, ζ))).2 = ζ := by
        cases a <;> rfl
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
        intro idx; rcases idx with ⟨B, B'⟩
        have h0 : ‖x (B, 0)‖ < 1 / 8 := (norm_le_pi_norm x (B, 0)).trans_lt hx8
        have h1 : ‖x (B, 1)‖ < 1 / 8 := (norm_le_pi_norm x (B, 1)).trans_lt hx8
        cases a <;> fin_cases B'
        · change ‖e1FlatH false (x, ζ) ⟨B.val, by omega⟩ - ζ * ((s : ℂ) * x (B, 1))‖ < 1
          rw [hFlatH_val false x ζ B]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hm1 : ‖ζ * x (B, 1)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
            rw [norm_mul]; exact mul_le_mul (le_of_lt hζ43) (le_of_lt h1) (norm_nonneg _) (by norm_num)
          have hm2 : ‖ζ * ((s : ℂ) * x (B, 1))‖ ≤ (4 / 3 : ℝ) * (1 * (1 / 8)) := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (le_of_lt hζ43)
              (mul_le_mul hsn (le_of_lt h1) (norm_nonneg _) zero_le_one) (by positivity) (by norm_num)
          exact (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt (by linarith))
        · change ‖(s : ℂ) * x (B, 1)‖ < 1
          rw [norm_mul]
          exact (mul_le_mul hsn (le_of_lt h1) (norm_nonneg _) zero_le_one).trans_lt (by linarith)
        · change ‖(s : ℂ) * x (B, 0)‖ < 1
          rw [norm_mul]
          exact (mul_le_mul hsn (le_of_lt h0) (norm_nonneg _) zero_le_one).trans_lt (by linarith)
        · change ‖e1FlatH true (x, ζ) ⟨B.val, by omega⟩ - ζ * ((s : ℂ) * x (B, 0))‖ < 1
          rw [hFlatH_val true x ζ B]; simp only [↓reduceIte]
          have hm1 : ‖ζ * x (B, 0)‖ ≤ (4 / 3 : ℝ) * (1 / 8) := by
            rw [norm_mul]; exact mul_le_mul (le_of_lt hζ43) (le_of_lt h0) (norm_nonneg _) (by norm_num)
          have hm2 : ‖ζ * ((s : ℂ) * x (B, 0))‖ ≤ (4 / 3 : ℝ) * (1 * (1 / 8)) := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (le_of_lt hζ43)
              (mul_le_mul hsn (le_of_lt h0) (norm_nonneg _) zero_le_one) (by positivity) (by norm_num)
          exact (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt (by linarith))
      · rw [hp2]; exact mem_ball_zero_iff.mpr (by linarith)
  · intro a ζ hζ
    have hζ43 : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    refine ⟨?_, ?_⟩
    · funext i; cases a <;> fin_cases i <;> simp [e1FlatH]
    · change ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖ζ‖ < 2
      exact ⟨by norm_num, by norm_num, by linarith⟩
  · intro ζ hζ1 hζ2
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
    have hζi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hphi : e1FlatPhi false true ![0, 0, ζ] = ![0, 0, ζ⁻¹] := by
      funext i; fin_cases i <;> simp [e1FlatPhi]
    refine ⟨?_, hphi⟩
    simp only [e1FlatO, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hζ0, ?_⟩
    · change ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖ζ‖ < 2
      exact ⟨by norm_num, by norm_num, by linarith⟩
    · rw [hphi]
      change ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖(0 : ℂ)‖ < 1 / 2 ∧ ‖ζ⁻¹‖ < 2
      exact ⟨by norm_num, by norm_num, by linarith⟩

private theorem e5f_flat_holoShortLeafFamily :
    IsHoloShortLeafFamily (Set.univ : Set ℂ) (fun _ => 0) (fun _ => e1FlatMetric) 6
      (fun _ => e1FlatFrame) 6 1 (1 / 8 : ℝ)
      (fun _ => e1FlatU) (fun _ => e1FlatO) e1FlatU (e1FlatO false true)
      (fun _ => e1FlatPhi) (fun _ => e1FlatH) (fun _ => e1FlatGamma) := by
  have hD := e5f_flat_shortLeafData
  have hA := hD.2.2.2.2.1
  refine ⟨isOpen_univ, Set.univ_nonempty, le_rfl, hA.1, (hA.2.1 false true).1, ?_, ?_, ?_,
    fun _ _ _ _ => analyticAt_const, fun _ _ _ _ => analyticAt_const, ?_, ?_, ?_⟩
  · intro _ _
    refine ⟨e5f_flat_markedNormalEinstein, e5f_flat_radialFrame, hD, fun _ => Subset.rfl, Subset.rfl,
      fun z hz => (hA.2.1 true false).2 (hA.2.2.2.2.1 false true hz), ?_⟩
    intro x hx ζ hζ1 hζ2
    have hov := (hD.2.2.2.2.2.2.2.1 x hx ζ (by linarith) (by linarith)).1
    exact ⟨hov, (hA.2.1 false true).2 hov⟩
  · intro a ζ hζ
    have h43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hζ; linarith)
    exact (hD.2.2.2.2.2.2.2.2.2.1 a ζ h43).2
  · intro ζ hζ1 hζ2
    exact (hD.2.2.2.2.2.2.2.2.2.2 ζ (by linarith) (by linarith)).1
  · intro q hq
    have hz2 : q.2 2 ≠ 0 := hq.2.2.1
    have heq : (fun r : ℂ × (Fin 3 → ℂ) => e1FlatPhi false true r.2) =
        fun r => ![r.2 0 / r.2 2, r.2 1 / r.2 2, (r.2 2)⁻¹] :=
      funext (fun r => by simp [e1FlatPhi])
    rw [heq]
    have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun r : ℂ × (Fin 3 → ℂ) => r.2 k) q := fun k =>
      ((ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin 3 → ℂ))).analyticAt q
    refine AnalyticAt.pi (fun i => ?_)
    fin_cases i
    · change AnalyticAt ℂ (fun r : ℂ × (Fin 3 → ℂ) => r.2 0 / r.2 2) q
      simpa only [div_eq_mul_inv] using (hp 0).fun_mul ((hp 2).fun_inv hz2)
    · change AnalyticAt ℂ (fun r : ℂ × (Fin 3 → ℂ) => r.2 1 / r.2 2) q
      simpa only [div_eq_mul_inv] using (hp 1).fun_mul ((hp 2).fun_inv hz2)
    · change AnalyticAt ℂ (fun r : ℂ × (Fin 3 → ℂ) => (r.2 2)⁻¹) q
      exact (hp 2).fun_inv hz2
  · intro a q hq
    exact e5f_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q))
      ((hD.2.2.2.2.2.1 a).2.1 q.2 hq.2)
  · intro a q hq
    exact e5f_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q))
      ((hD.2.2.2.2.2.1 a).1 q.2 hq.2)


/-! ### Part 2: Clause (1) — §E.5 Filtration preservation, analytic identity theorem, and Cauchy derivative bound -/

private theorem e5f_analyticAt_deriv {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (deriv f) c := by
  have h1 : AnalyticAt ℂ (fun z => fderiv ℂ f z (1 : ℂ)) c :=
    e5f_analyticAt_comp hf.fderiv ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (fderiv ℂ f c))
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have h := hfz.differentiableAt.hasDerivAt.hasFDerivAt.fderiv
  rw [h]
  simp

private theorem e5f_iteratedDeriv_fun_add {f g : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    ∀ k : ℕ, iteratedDeriv k (fun z => f z + g z) c = iteratedDeriv k f c + iteratedDeriv k g c := by
  intro k
  induction k generalizing f g with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun z => f z + g z) =ᶠ[𝓝 c] (fun z => deriv f z + deriv g z) := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
      exact deriv_fun_add hfz.differentiableAt hgz.differentiableAt
    rw [hev.iteratedDeriv_eq]
    exact ih (e5f_analyticAt_deriv hf) (e5f_analyticAt_deriv hg)

private theorem e5f_iteratedDeriv_id_mul (k : ℕ) :
    ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
      iteratedDeriv (k + 1) (fun z : ℂ => z * f z) 0 = ((k + 1 : ℕ) : ℂ) * iteratedDeriv k f 0 := by
  induction k with
  | zero =>
    intro f hf
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    have hd : HasDerivAt (fun z : ℂ => z * f z) (1 * f 0 + 0 * deriv f 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).fun_mul hf.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simp
  | succ k ih =>
    intro f hf
    rw [iteratedDeriv_succ' (n := k + 1)]
    have hev : deriv (fun z : ℂ => z * f z) =ᶠ[𝓝 (0 : ℂ)] (fun z => f z + z * deriv f z) := by
      filter_upwards [hf.eventually_analyticAt] with z hfz
      have hd : HasDerivAt (fun w : ℂ => w * f w) (1 * f z + z * deriv f z) z :=
        (hasDerivAt_id z).fun_mul hfz.differentiableAt.hasDerivAt
      simpa only [one_mul] using hd.deriv
    have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id (𝕜 := ℂ)
    rw [hev.iteratedDeriv_eq,
      e5f_iteratedDeriv_fun_add hf (hid.fun_mul (e5f_analyticAt_deriv hf)),
      ih (e5f_analyticAt_deriv hf), ← iteratedDeriv_succ']
    push_cast
    ring

private theorem e5f_iteratedDeriv_pow_mul_zero (k : ℕ) :
    ∀ {n : ℕ} {g h : ℂ → ℂ}, k < n → AnalyticAt ℂ h 0 →
      g =ᶠ[𝓝 (0 : ℂ)] (fun t => t ^ n * h t) → iteratedDeriv k g 0 = 0 := by
  induction k with
  | zero =>
    intro n g h hkn _ hgh
    rw [iteratedDeriv_zero, hgh.self_of_nhds]
    dsimp only
    rw [zero_pow (Nat.ne_of_gt hkn), zero_mul]
  | succ k ih =>
    intro n g h hkn hh hgh
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    have hkm : k < m := Nat.lt_of_succ_lt_succ hkn
    rw [iteratedDeriv_succ']
    have hev : deriv g =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => t ^ m * (((m + 1 : ℕ) : ℂ) * h t + t * deriv h t)) := by
      filter_upwards [hgh.deriv, hh.eventually_analyticAt] with t hgt hht
      rw [hgt]
      have hd := (hasDerivAt_pow (m + 1) t).fun_mul hht.differentiableAt.hasDerivAt
      rw [hd.deriv, Nat.add_sub_cancel, pow_succ]
      ring
    have hh' : AnalyticAt ℂ (fun t : ℂ => ((m + 1 : ℕ) : ℂ) * h t + t * deriv h t) 0 :=
      (analyticAt_const.fun_mul hh).fun_add ((analyticAt_id (𝕜 := ℂ)).fun_mul (e5f_analyticAt_deriv hh))
    exact ih hkm hh' hev

private theorem e5f_dslope_analyticOnNhd
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) r)) :
    AnalyticOnNhd ℂ (dslope g 0) (ball (0 : ℂ) r) := by
  have hg'_an : AnalyticOnNhd ℂ (deriv g) (ball (0 : ℂ) r) := fun z hz =>
    e5f_analyticAt_deriv (hg z hz)
  set F : ℂ → ℝ → ℂ := fun z s => deriv g ((s : ℂ) * z)
  have hmem : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) r := by
    intro z hz s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < r := mem_ball_zero_iff.mp hz
  have hF_cont : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (ball (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) :=
    hg'_an.continuousOn.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
      (fun p hp => hmem p.1 hp.1 p.2 hp.2)
  have hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => F z s) (ball (0 : ℂ) r) :=
    fun s hs => hg'_an.differentiableOn.comp
      (differentiable_id.const_mul (s : ℂ)).differentiableOn (fun z hz => hmem z hz s hs)
  have hI_an : AnalyticOnNhd ℂ (fun z => ∫ s in (0 : ℝ)..1, F z s) (ball (0 : ℂ) r) :=
    hOsgood ℂ (ball (0 : ℂ) r) _ isOpen_ball
      (hIntFDeriv ℂ (ball (0 : ℂ) r) F 0 1 isOpen_ball zero_le_one hF_cont hF_diff).1
  have heq : ∀ z ∈ ball (0 : ℂ) r, (∫ s in (0 : ℝ)..1, F z s) = dslope g 0 z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp only [dslope_same, F, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => g ((t : ℂ) * z)) (F z s * z) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
          simpa only [one_mul] using (e5f_hasDerivAt_ofReal s).mul_const z
        have hfd := ((hg _ (hmem z hz s hs)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
        have hval : (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (deriv g ((s : ℂ) * z)))) z = F z s * z := by
          change z • deriv g ((s : ℂ) * z) = deriv g ((s : ℂ) * z) * z
          rw [smul_eq_mul, mul_comm]
        exact hfd.congr_deriv hval
      have hcont : ContinuousOn (fun s : ℝ => F z s * z) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hc : ContinuousOn (fun s : ℝ => F z s) (Icc (0 : ℝ) 1) :=
          hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hz, hs⟩)
        exact hc.mul continuousOn_const
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at hint
      rw [intervalIntegral.integral_mul_const] at hint
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, ← hint, mul_div_cancel_right₀ _ hz0]
  intro z hz
  exact (hI_an z hz).congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hz) heq)

private theorem e5f_bound_exists_pow_mul
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood) (n : ℕ) :
    ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 →
      (∃ (C r : ℝ), 0 < r ∧ ∀ t ∈ ball (0 : ℂ) r, ‖g t‖ ≤ C * ‖t‖ ^ n) →
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ g =ᶠ[𝓝 (0 : ℂ)] (fun t => t ^ n * h t) := by
  induction n with
  | zero =>
    intro g hg _
    exact ⟨g, hg, Filter.EventuallyEq.of_eq (by funext t; simp)⟩
  | succ n ih =>
    intro g hg ⟨C, r, hr, hbd⟩
    obtain ⟨r', hr', hg_an⟩ : ∃ r' : ℝ, 0 < r' ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) r') := by
      obtain ⟨s, hs, hgs⟩ := (Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g)) 0 hg
      exact ⟨s, hs, fun z hz => hgs hz⟩
    have hg0 : g 0 = 0 := by
      have h0 := hbd 0 (mem_ball_self hr)
      rw [norm_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    have hd_an : AnalyticOnNhd ℂ (dslope g 0) (ball (0 : ℂ) r') :=
      e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hg_an
    have hd0 : AnalyticAt ℂ (dslope g 0) 0 := hd_an 0 (mem_ball_self hr')
    have hd_bd : ∃ (C' r₁ : ℝ), 0 < r₁ ∧ ∀ t ∈ ball (0 : ℂ) r₁, ‖dslope g 0 t‖ ≤ C' * ‖t‖ ^ n := by
      refine ⟨max C ‖dslope g 0 0‖, min r r', lt_min hr hr', ?_⟩
      intro t ht
      have htr : t ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _) ht
      by_cases ht0 : t = 0
      · subst ht0
        cases n with
        | zero => simp
        | succ m =>
          have hlim : Filter.Tendsto (fun z : ℂ => ‖dslope g 0 z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖dslope g 0 0‖) :=
            hd0.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
          have hlim0 : Filter.Tendsto (fun z : ℂ => max C 0 * ‖z‖ ^ (m + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            have h1 : ContinuousAt (fun z : ℂ => max C 0 * ‖z‖ ^ (m + 1)) (0 : ℂ) :=
              continuousAt_const.mul (continuousAt_id.norm.pow (m + 1))
            have h2 : Filter.Tendsto (fun z : ℂ => max C 0 * ‖z‖ ^ (m + 1)) (𝓝[≠] (0 : ℂ))
                (𝓝 (max C 0 * ‖(0 : ℂ)‖ ^ (m + 1))) :=
              h1.tendsto.mono_left nhdsWithin_le_nhds
            simpa only [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero] using h2
          have hev_le : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖dslope g 0 z‖ ≤ max C 0 * ‖z‖ ^ (m + 1) := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
              self_mem_nhdsWithin] with z hzr hz0
            rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg0, sub_zero, norm_div]
            have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            have h1 := hbd z hzr
            rw [pow_succ'] at h1
            have h2 : ‖g z‖ / ‖z‖ ≤ C * ‖z‖ ^ (m + 1) := by
              rw [div_le_iff₀ hzpos]
              linarith
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
          have hle0 : ‖dslope g 0 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim hlim0 hev_le
          rw [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
          exact hle0
      · rw [dslope_of_ne _ ht0, slope_def_field, sub_zero, hg0, sub_zero, norm_div]
        have hzpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        have h1 := hbd t htr
        rw [pow_succ'] at h1
        have h2 : ‖g t‖ / ‖t‖ ≤ C * ‖t‖ ^ n := by
          rw [div_le_iff₀ hzpos]
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left C _) (by positivity))
    obtain ⟨h, hh, hdh⟩ := ih hd0 hd_bd
    refine ⟨h, hh, ?_⟩
    filter_upwards [hdh] with t ht
    have hmul : t * dslope g 0 t = g t := by
      have h1 := sub_smul_dslope g (0 : ℂ) t
      simpa only [sub_zero, hg0, smul_eq_mul] using h1
    rw [← hmul, ht, pow_succ', mul_assoc]

private theorem e5f_ray_iteratedDeriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {r_a : ℝ} (hf : AnalyticOnNhd ℂ f (ball (0 : E) r_a)) (x : E) :
    ∀ k : ℕ, ∀ t : ℂ, t • x ∈ ball (0 : E) r_a →
      iteratedDeriv k (fun s : ℂ => f (s • x)) t = iteratedFDeriv ℂ k f (t • x) (fun _ => x) := by
  intro k
  induction k with
  | zero =>
    intro t _
    rw [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {s : ℂ | s • x ∈ ball (0 : E) r_a} :=
      isOpen_ball.preimage (continuous_id.smul continuous_const)
    have hev : iteratedDeriv k (fun s : ℂ => f (s • x)) =ᶠ[𝓝 t]
        (fun s => iteratedFDeriv ℂ k f (s • x) (fun _ => x)) :=
      Filter.Eventually.mono (hopen.mem_nhds ht) (fun s hs => ih s hs)
    rw [hev.deriv_eq]
    have hF_diff : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (t • x) :=
      ((hf (t • x) ht).contDiffAt (n := (k + 1 : ℕ))).differentiableAt_iteratedFDeriv (m := k)
        (by exact_mod_cast Nat.lt_succ_self k)
    have hline : HasDerivAt (fun s : ℂ => s • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    have hcomp1 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (s • x))
        (fderiv ℂ (iteratedFDeriv ℂ k f) (t • x) x) t :=
      hF_diff.hasFDerivAt.comp_hasDerivAt t hline
    let happly : (ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ) →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ (fun _ => x)
    have hcomp2' := happly.hasFDerivAt.comp_hasDerivAt t hcomp1
    have hcomp2 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (s • x) (fun _ => x))
        (fderiv ℂ (iteratedFDeriv ℂ k f) (t • x) x (fun _ => x)) t := hcomp2'
    rw [hcomp2.deriv, iteratedFDeriv_succ_apply_left]
    rfl

private theorem e5f_ray_vanish_explicit
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {r_a : ℝ} {f : Point → ℂ} (hr_a : 0 < r_a)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) r_a)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (x : Point), x ∈ ball (0 : Point) (r_a / 4) →
      (∀ k < n, iteratedDeriv k (fun t : ℂ => f (t • x)) 0 = 0) →
      ‖f x‖ ≤ 2 * M * (2 / r_a) ^ n * ‖x‖ ^ n := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Point) (r_a / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball (by linarith)))
  set M := max 1 M0
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 M0)
  have hM_le : ∀ y ∈ closedBall (0 : Point) (r_a / 2), ‖f y‖ ≤ M := fun y hy =>
    (hM0 y hy).trans (le_max_right 1 M0)
  refine ⟨M, hM_pos, ?_⟩
  intro n x hx hg_van
  have hx4 : ‖x‖ < r_a / 4 := mem_ball_zero_iff.mp hx
  by_cases hx0 : x = 0
  · subst hx0
    cases n with
    | zero =>
      have h0 := hM_le 0 (mem_closedBall_self (by positivity))
      simp only [norm_zero, pow_zero, mul_one]
      linarith
    | succ m =>
      have h0 := hg_van 0 (Nat.succ_pos m)
      rw [iteratedDeriv_zero, zero_smul] at h0
      rw [h0, norm_zero, norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set R : ℝ := (r_a / 2) / ‖x‖
    have hR_gt2 : 2 < R := by
      rw [lt_div_iff₀ hx_pos]; linarith
    have hR_pos : 0 < R := by linarith
    set R' : ℝ := (3 * r_a / 4) / ‖x‖
    have hR_lt_R' : R < R' := by
      apply div_lt_div_of_pos_right _ hx_pos; linarith
    set g : ℂ → ℂ := fun t => f (t • x)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) R') := by
      intro t ht
      have htx : t • x ∈ ball (0 : Point) r_a := by
        rw [mem_ball_zero_iff, norm_smul]
        have ht' : ‖t‖ < (3 * r_a / 4) / ‖x‖ := mem_ball_zero_iff.mp ht
        have hm := (lt_div_iff₀ hx_pos).mp ht'
        linarith
      have hline_an : AnalyticAt ℂ (fun s : ℂ => s • x) t :=
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) x).analyticAt t)
      exact e5f_analyticAt_comp hline_an (hf (t • x) htx)
    have hfact : ∀ m ≤ n, ∃ h : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) R') ∧
        (∀ z ∈ ball (0 : ℂ) R', g z = z ^ m * h z) ∧
        (∀ j < n - m, iteratedDeriv j h 0 = 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨g, hg_an, fun z _ => by simp, fun j hj => hg_van j (by omega)⟩
      | succ m ih =>
        intro hmn
        obtain ⟨h, hh_an, hh_eq, hh_van⟩ := ih (Nat.le_of_succ_le hmn)
        have hh0 : h 0 = 0 := by
          have h0 := hh_van 0 (by omega)
          rwa [iteratedDeriv_zero] at h0
        refine ⟨dslope h 0, e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hh_an, ?_, ?_⟩
        · intro z hz
          have hmul : z * dslope h 0 z = h z := by
            have h1 := sub_smul_dslope h (0 : ℂ) z
            simpa only [sub_zero, hh0, smul_eq_mul] using h1
          rw [hh_eq z hz, ← hmul, pow_succ, mul_assoc]
        · intro j hj
          have hdh_an : AnalyticAt ℂ (dslope h 0) 0 :=
            (e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hh_an) 0 (mem_ball_self (by linarith))
          have heq_fn : h = fun z => z * dslope h 0 z := funext (fun z => by
            have h1 := sub_smul_dslope h (0 : ℂ) z
            simpa only [sub_zero, hh0, smul_eq_mul] using h1.symm)
          have h1 := hh_van (j + 1) (by omega)
          rw [heq_fn, e5f_iteratedDeriv_id_mul j hdh_an] at h1
          have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          exact (mul_eq_zero.mp h1).resolve_left hne
    obtain ⟨hn, hhn_an, hhn_eq, _⟩ := hfact n le_rfl
    have hcauchy0 : (∮ z in C(0, R), (z - 1)⁻¹ • hn z) = (2 * (Real.pi : ℂ) * I) • hn 1 :=
      Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (mem_ball_zero_iff.mpr (by rw [norm_one]; linarith))
        (hhn_an.continuousOn.mono (closedBall_subset_ball hR_lt_R'))
        (fun z hz => (hhn_an z (ball_subset_ball (le_of_lt hR_lt_R') hz.1)).differentiableAt)
    have hcauchy : (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ z in C(0, R), (z - 1)⁻¹ • hn z) = hn 1 := by
      rw [hcauchy0, smul_smul, inv_mul_cancel₀ e5f_two_pi_I_ne_zero, one_smul]
    have hfx : f x = hn 1 := by
      have h1 := hhn_eq 1 (mem_ball_zero_iff.mpr (by rw [norm_one]; linarith))
      simpa only [g, one_smul, one_pow, one_mul] using h1
    rw [hfx, ← hcauchy]
    have hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖(z - 1)⁻¹ • hn z‖ ≤ (2 / R) * (M / R ^ n) := by
      intro z hz
      have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hz_in : z ∈ ball (0 : ℂ) R' := mem_ball_zero_iff.mpr (by rw [hzR]; exact hR_lt_R')
      have hzx : z • x ∈ closedBall (0 : Point) (r_a / 2) := by
        rw [mem_closedBall_zero_iff, norm_smul, hzR, div_mul_cancel₀ _ (ne_of_gt hx_pos)]
      have hgz : ‖g z‖ ≤ M := hM_le (z • x) hzx
      have hhn_le : ‖hn z‖ ≤ M / R ^ n := by
        rw [hhn_eq z hz_in, norm_mul, norm_pow, hzR] at hgz
        rw [le_div_iff₀ (pow_pos hR_pos n)]
        linarith
      have hsub_ge : R / 2 ≤ ‖z - 1‖ := by
        have htri := norm_sub_norm_le z (1 : ℂ)
        rw [hzR, norm_one] at htri
        linarith
      have hinv_le : ‖(z - 1)⁻¹‖ ≤ 2 / R := by
        rw [norm_inv]
        have hle := inv_anti₀ (by positivity : (0 : ℝ) < R / 2) hsub_ge
        have heq : (R / 2)⁻¹ = 2 / R := by rw [inv_div]
        rwa [heq] at hle
      rw [smul_eq_mul, norm_mul]
      exact mul_le_mul hinv_le hhn_le (norm_nonneg _) (by positivity)
    have hint := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hR_pos) hbound
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hR_ne : R ≠ 0 := ne_of_gt hR_pos
    rw [norm_smul, h2pi_norm]
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), (z - 1)⁻¹ • hn z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * ((2 / R) * (M / R ^ n))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 2 * M / R ^ n := by
          have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
          have h2 : R * (2 / R) = 2 := by rw [mul_div_cancel₀ _ hR_ne]
          calc (2 * Real.pi)⁻¹ * (2 * Real.pi * R * ((2 / R) * (M / R ^ n)))
              = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (R * (2 / R)) * (M / R ^ n) := by ring
            _ = 1 * 2 * (M / R ^ n) := by rw [h1, h2]
            _ = 2 * M / R ^ n := by ring
      _ = 2 * M * (2 / r_a) ^ n * ‖x‖ ^ n := by
          have hR_inv : R⁻¹ = (2 / r_a) * ‖x‖ := by
            simp only [R, inv_div]; ring
          rw [div_eq_mul_inv, ← inv_pow, hR_inv, mul_pow]
          ring

private theorem e5f_iteratedFDeriv_zero_spatialVanishes
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {n : ℕ} {r_a : ℝ} {f : Point → ℂ} (hr_a : 0 < r_a)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) r_a))
    (hvan : ∀ k < n, iteratedFDeriv ℂ k f 0 = 0) :
    e1SpatialVanishes n f := by
  obtain ⟨M, _, hM⟩ := e5f_ray_vanish_explicit hIntFDeriv hOsgood hr_a hf
  refine ⟨2 * M * (2 / r_a) ^ n, r_a / 4, by positivity, fun x hx => hM n x hx (fun k hkn => ?_)⟩
  rw [e5f_ray_iteratedDeriv_eq_iteratedFDeriv hf x k 0 (by simpa using hr_a),
    zero_smul, hvan k hkn, zero_apply]

private theorem e5f_zero_on_quarter_ball
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {r_a : ℝ} {f : Point → ℂ} (hr_a : 0 < r_a)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) r_a))
    (h0 : f =ᶠ[𝓝 (0 : Point)] 0) :
    ∀ x ∈ ball (0 : Point) (r_a / 4), f x = 0 := by
  obtain ⟨M, _, hM⟩ := e5f_ray_vanish_explicit hIntFDeriv hOsgood hr_a hf
  intro x hx
  have hray_zero : ∀ k : ℕ, iteratedDeriv k (fun t : ℂ => f (t • x)) 0 = 0 := by
    have hev : (fun t : ℂ => f (t • x)) =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => (0 : ℂ)) := by
      have hc : Filter.Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 (0 : Point)) := by
        have hcont : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
        have ht : Filter.Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) • x)) :=
          hcont.continuousAt
        simpa only [zero_smul] using ht
      exact h0.comp_tendsto hc
    intro k
    rw [hev.iteratedDeriv_eq]
    clear hev
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := funext (fun _ => deriv_const _ _)
      rw [hd]
      exact ih
  have hle_half : ∀ n : ℕ, ‖f x‖ ≤ 2 * M * (1 / 2 : ℝ) ^ n := by
    intro n
    have h1 := hM n x hx (fun k _ => hray_zero k)
    have hlt : (2 / r_a) * ‖x‖ ≤ 1 / 2 := by
      have hx4 : ‖x‖ < r_a / 4 := mem_ball_zero_iff.mp hx
      have h2 : (2 / r_a) * (r_a / 4) = 1 / 2 := by
        have hr_ne : r_a ≠ 0 := ne_of_gt hr_a
        field_simp
        ring
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hx4) (by positivity : (0 : ℝ) ≤ 2 / r_a)
      linarith
    have hpow : (2 / r_a) ^ n * ‖x‖ ^ n ≤ (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlt n
    calc ‖f x‖ ≤ 2 * M * (2 / r_a) ^ n * ‖x‖ ^ n := h1
      _ = 2 * M * ((2 / r_a) ^ n * ‖x‖ ^ n) := by ring
      _ ≤ 2 * M * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * M * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [mul_zero] using h1.const_mul (2 * M)
  have hle0 : ‖f x‖ ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hle_half)
  exact norm_le_zero_iff.mp hle0

private theorem e5f_identity_ball
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {R r₀ : ℝ} {f : Point → ℂ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) R))
    (hzero : ∀ x ∈ ball (0 : Point) r₀, f x = 0) :
    ∀ x ∈ ball (0 : Point) R, f x = 0 := by
  set S : Set Point := {x ∈ ball (0 : Point) R | f =ᶠ[𝓝 x] 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1) (eventually_eventually_nhds.mpr hx.2)
  have hT_open : IsOpen (ball (0 : Point) R \ S) := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx.1
    refine ⟨η / 5, by positivity, fun y hy => ⟨hη_sub (ball_subset_ball (by linarith) hy), ?_⟩⟩
    intro hyS
    set g : Point → ℂ := fun u => f (y + u)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : Point) (4 * (η / 5))) := by
      intro u hu
      have hmem : y + u ∈ ball (0 : Point) R := by
        refine hη_sub ?_
        rw [Metric.mem_ball] at hy ⊢
        calc dist (y + u) x ≤ dist (y + u) y + dist y x := dist_triangle _ _ _
          _ = ‖u‖ + dist y x := by simp [dist_eq_norm]
          _ < 4 * (η / 5) + η / 5 := add_lt_add (mem_ball_zero_iff.mp hu) hy
          _ = η := by ring
      exact e5f_analyticAt_comp (analyticAt_const.add (analyticAt_id (𝕜 := ℂ))) (hf (y + u) hmem)
    have hg0 : g =ᶠ[𝓝 (0 : Point)] 0 := by
      have hc : Filter.Tendsto (fun u : Point => y + u) (𝓝 (0 : Point)) (𝓝 y) := by
        have hcont : Continuous (fun u : Point => y + u) := continuous_const.add continuous_id
        have ht : Filter.Tendsto (fun u : Point => y + u) (𝓝 (0 : Point)) (𝓝 (y + 0)) :=
          hcont.continuousAt
        simpa only [add_zero] using ht
      exact hyS.2.comp_tendsto hc
    have hq := e5f_zero_on_quarter_ball hIntFDeriv hOsgood (by positivity : (0 : ℝ) < 4 * (η / 5)) hg_an hg0
    have hfx_ev : f =ᶠ[𝓝 x] 0 := by
      have hxb : x ∈ ball y (η / 5) :=
        Metric.mem_ball.mpr (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
      refine Filter.Eventually.mono (isOpen_ball.mem_nhds hxb) (fun w hw => ?_)
      have hwu : w - y ∈ ball (0 : Point) (4 * (η / 5) / 4) := by
        rw [mem_ball_zero_iff]
        have h1 : ‖w - y‖ < η / 5 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
        linarith
      have h0 := hq (w - y) hwu
      change f w = 0
      simpa only [g, add_sub_cancel] using h0
    exact hx.2 ⟨hx.1, hfx_ev⟩
  have h0S : (0 : Point) ∈ ball (0 : Point) R ∩ S := by
    refine ⟨mem_ball_self (lt_of_lt_of_le hr₀ hr₀R), mem_ball_self (lt_of_lt_of_le hr₀ hr₀R), ?_⟩
    exact Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr₀)) hzero
  intro x hx
  have hxS : x ∈ S := by
    by_contra hxnot
    have hpre := (convex_ball (0 : Point) R).isPreconnected
    obtain ⟨z, _, hzS, hzT⟩ := hpre S (ball (0 : Point) R \ S) hS_open hT_open
      (fun w hw => by by_cases hwS : w ∈ S; exact Or.inl hwS; exact Or.inr ⟨hw, hwS⟩)
      ⟨0, h0S⟩ ⟨x, hx, hx, hxnot⟩
    exact hzT.2 hzS
  exact hxS.2.self_of_nhds

private theorem e5f_cauchy_deriv_zero_bound
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {h : ℂ → ℂ} {ρ₀ M₀ : ℝ} (hρ₀ : 0 < ρ₀) (_hM₀ : 0 ≤ M₀)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) ρ₀))
    (hbd : ∀ t ∈ ball (0 : ℂ) ρ₀, ‖h t‖ ≤ M₀) :
    ‖deriv h 0‖ ≤ (4 / ρ₀) * M₀ := by
  set s := ρ₀ / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < ρ₀ := half_lt_self hρ₀
  set q := dslope h 0
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) ρ₀) := e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hh
  have hq_diff0 : DifferentiableAt ℂ q 0 := (hq_an 0 (mem_ball_self hρ₀)).differentiableAt
  have hq_cont : ContinuousOn q (closedBall (0 : ℂ) s) :=
    hq_an.continuousOn.mono (closedBall_subset_ball hs_lt)
  have hr_cont : ContinuousOn (dslope q 0) (closedBall (0 : ℂ) s) :=
    (continuousOn_dslope (closedBall_mem_nhds 0 hs_pos)).2 ⟨hq_cont, hq_diff0⟩
  have hr_diff : ∀ z ∈ ball (0 : ℂ) s \ ({0} : Set ℂ), DifferentiableAt ℂ (dslope q 0) z := by
    intro z hz
    have hne : z ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
    exact (differentiableAt_dslope_of_ne hne).2 (hq_an z (ball_subset_ball (le_of_lt hs_lt) hz.1)).differentiableAt
  have hzero : circleIntegral (dslope q 0) 0 s = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (le_of_lt hs_pos)
      (Set.countable_singleton 0) hr_cont hr_diff
  have hne_sph : ∀ z ∈ sphere (0 : ℂ) s, z ≠ 0 := by
    intro z hz h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) s) :=
    continuousOn_id.inv₀ hne_sph
  have hq_sph : ContinuousOn q (sphere (0 : ℂ) s) :=
    hq_cont.mono Metric.sphere_subset_closedBall
  have hcongr : Set.EqOn (dslope q 0) (fun z : ℂ => z⁻¹ * q z - q 0 * z⁻¹) (sphere (0 : ℂ) s) := by
    intro z hz
    rw [dslope_of_ne q (hne_sph z hz), slope_def_field, sub_zero]
    ring
  have i1 : CircleIntegrable (fun z : ℂ => z⁻¹ * q z) 0 s :=
    (hinv_cont.mul hq_sph).circleIntegrable (le_of_lt hs_pos)
  have i2 : CircleIntegrable (fun z : ℂ => q 0 * z⁻¹) 0 s :=
    (continuousOn_const.mul hinv_cont).circleIntegrable (le_of_lt hs_pos)
  have hinv_int : circleIntegral (fun z : ℂ => z⁻¹) 0 s = 2 * Real.pi * Complex.I := by
    have h1 := circleIntegral.integral_sub_inv_of_mem_ball (w := (0 : ℂ)) (c := (0 : ℂ)) (mem_ball_self hs_pos)
    have h2 : Set.EqOn (fun z : ℂ => (z - 0)⁻¹) (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) s) :=
      fun z _ => by simp
    rwa [circleIntegral.integral_congr (le_of_lt hs_pos) h2] at h1
  rw [circleIntegral.integral_congr (le_of_lt hs_pos) hcongr,
    circleIntegral.integral_sub i1 i2, circleIntegral.integral_const_mul, hinv_int] at hzero
  have hformula : q 0 * (2 * Real.pi * Complex.I) = circleIntegral (fun z : ℂ => z⁻¹ * q z) 0 s := by
    linear_combination -hzero
  have hsph_bd : ∀ z ∈ sphere (0 : ℂ) s, ‖z⁻¹ * q z‖ ≤ 2 * M₀ / s ^ 2 := by
    intro z hz
    have hzn : ‖z‖ = s := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := hne_sph z hz
    have hz_ball : z ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.mpr (by linarith)
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) ρ₀ := mem_ball_self hρ₀
    have hqz : q z = (h z - h 0) / z := by
      rw [show q = dslope h 0 from rfl, dslope_of_ne h hz0, slope_def_field, sub_zero]
    rw [hqz, norm_mul, norm_inv, norm_div, hzn]
    have hdiff : ‖h z - h 0‖ ≤ 2 * M₀ := by
      calc ‖h z - h 0‖ ≤ ‖h z‖ + ‖h 0‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add (hbd z hz_ball) (hbd 0 h0_ball)
        _ = 2 * M₀ := by ring
    have h1 : s⁻¹ * (‖h z - h 0‖ / s) ≤ s⁻¹ * (2 * M₀ / s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff (le_of_lt hs_pos)) (by positivity)
    have h2 : s⁻¹ * (2 * M₀ / s) = 2 * M₀ / s ^ 2 := by ring
    linarith
  have hint := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hs_pos) hsph_bd
  rw [← hformula, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)] at hint
  have hq0 : q 0 = deriv h 0 := dslope_same h 0
  rw [hq0] at hint
  have hpi2_pos : 0 < 2 * Real.pi := by positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hrhs : 2 * Real.pi * s * (2 * M₀ / s ^ 2) = (4 / ρ₀) * M₀ * (2 * Real.pi) := by
    have hsq : s * (2 * M₀ / s ^ 2) = (4 / ρ₀) * M₀ := by
      have h1 : s ^ 2 = s * s := sq s
      rw [h1, show 2 * M₀ / (s * s) = (2 * M₀ / s) / s by rw [div_div]]
      have h2 : s * (2 * M₀ / s / s) = 2 * M₀ / s := by
        rw [mul_comm, div_mul_cancel₀ _ hs_ne]
      rw [h2]
      change 2 * M₀ / (ρ₀ / 2) = (4 / ρ₀) * M₀
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      ring
    linarith [congrArg (fun x => 2 * Real.pi * x) hsq]
  rw [hrhs] at hint
  exact le_of_mul_le_mul_right hint hpi2_pos

private theorem e5f_cauchy_fderiv_bound
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {f : Point → ℂ} {r R M₀ : ℝ} (hrR : r < R) (hM₀ : 0 ≤ M₀)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) R))
    (hbd : ∀ y ∈ ball (0 : Point) R, ‖f y‖ ≤ M₀) :
    ∀ x ∈ closedBall (0 : Point) r, ‖fderiv ℂ f x‖ ≤ (4 / (R - r)) * M₀ := by
  have hρ₀ : 0 < R - r := sub_pos.mpr hrR
  intro x hx
  have hxR : x ∈ ball (0 : Point) R := closedBall_subset_ball hrR hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : Point := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hv_pos)
    set h : ℂ → ℂ := fun t => f (x + t • u)
    have hmap : ∀ t ∈ ball (0 : ℂ) (R - r), x + t • u ∈ ball (0 : Point) R := by
      intro t ht
      rw [mem_ball_zero_iff] at ht ⊢
      calc ‖x + t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_add_le _ _
        _ = ‖x‖ + ‖t‖ * ‖u‖ := by rw [norm_smul]
        _ = ‖x‖ + ‖t‖ := by rw [hu_norm, mul_one]
        _ < R := by linarith [mem_closedBall_zero_iff.mp hx]
    have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) (R - r)) := fun t ht => by
      have hl : AnalyticAt ℂ (fun s : ℂ => x + s • u) t :=
        analyticAt_const.fun_add
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) u).analyticAt t)
      exact e5f_analyticAt_comp hl (hf _ (hmap t ht))
    have hderiv0 : deriv h 0 = fderiv ℂ f x u := by
      have hline : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const u).const_add x
      have hcomp := (hf (x + (0 : ℂ) • u) (by simpa only [zero_smul, add_zero] using hxR)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
      have hderiv_eq : deriv h 0 = fderiv ℂ f (x + (0 : ℂ) • u) u := hcomp.deriv
      simpa only [zero_smul, add_zero] using hderiv_eq
    have h1 := e5f_cauchy_deriv_zero_bound hIntFDeriv hOsgood hρ₀ hM₀ hh_an
      (fun t ht => hbd _ (hmap t ht))
    rw [hderiv0] at h1
    have hv_eq : v = (‖v‖ : ℂ) • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos)), one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
    calc ‖v‖ * ‖fderiv ℂ f x u‖ ≤ ‖v‖ * ((4 / (R - r)) * M₀) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
      _ = (4 / (R - r)) * M₀ * ‖v‖ := by ring

private theorem e5f_spatialVanishes_fderiv_bound
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {n : ℕ} {ρ' : ℝ} {f : Point → ℂ} (hn : 1 ≤ n) (hρ' : 0 < ρ')
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) ρ'))
    (hvan : e1SpatialVanishes n f) :
    ∃ (C₁ r₁ : ℝ), 0 < r₁ ∧ r₁ ≤ ρ' ∧ 0 ≤ C₁ ∧
      ∀ x ∈ ball (0 : Point) r₁, ‖fderiv ℂ f x‖ ≤ C₁ * ‖x‖ ^ (n - 1) := by
  obtain ⟨C0, r_v, hrv_pos, hbd0⟩ := hvan
  set C := max 0 C0
  have hC_nn : 0 ≤ C := le_max_left 0 C0
  set r₀ := min r_v ρ'
  have hr₀_pos : 0 < r₀ := lt_min hrv_pos hρ'
  have hbd : ∀ y ∈ ball (0 : Point) r₀, ‖f y‖ ≤ C * ‖y‖ ^ n := fun y hy =>
    (hbd0 y (ball_subset_ball (min_le_left _ _) hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 C0) (by positivity))
  refine ⟨C * 2 ^ (n + 1), r₀ / 2, by positivity, (by linarith [min_le_right r_v ρ']), by positivity, ?_⟩
  intro x hx
  have hx_lt : ‖x‖ < r₀ / 2 := mem_ball_zero_iff.mp hx
  have hx_in : x ∈ ball (0 : Point) ρ' :=
    ball_subset_ball ((by linarith : r₀ / 2 ≤ r₀).trans (min_le_right _ _)) hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set w : Point := (‖v‖⁻¹ : ℝ) • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hv_pos)]
  have hvw : v = (‖v‖ : ℂ) • w := by
    simp only [w, Complex.coe_smul]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul]
  have hfv : ‖fderiv ℂ f x v‖ = ‖v‖ * ‖fderiv ℂ f x w‖ := by
    conv_lhs => rw [hvw]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
  rw [hfv, mul_comm (C * 2 ^ (n + 1) * ‖x‖ ^ (n - 1)) ‖v‖]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hv_pos)
  set g : ℂ → ℂ := fun t => f (x + t • w)
  have hg_deriv : deriv g 0 = fderiv ℂ f x w := by
    have hline : HasDerivAt (fun t : ℂ => x + t • w) w 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x
      simpa only [id_eq, one_smul] using h
    have hcomp := (hf x hx_in).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact hcomp.deriv
  by_cases hx0 : x = 0
  · subst hx0
    have hg0 : g 0 = 0 := by
      have h0 := hbd 0 (mem_ball_self hr₀_pos)
      rw [norm_zero, zero_pow (by omega : n ≠ 0), mul_zero] at h0
      simpa only [g, zero_smul, add_zero] using norm_le_zero_iff.mp h0
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) r₀) := fun t ht => by
      have htw : (0 : Point) + t • w ∈ ball (0 : Point) ρ' := by
        rw [zero_add, mem_ball_zero_iff, norm_smul, hw_norm, mul_one]
        exact (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
      have hl : AnalyticAt ℂ (fun s : ℂ => (0 : Point) + s • w) t :=
        analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) w).analyticAt t)
      exact e5f_analyticAt_comp hl (hf _ htw)
    have hd_an : AnalyticAt ℂ (dslope g 0) 0 :=
      (e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hg_an) 0 (mem_ball_self hr₀_pos)
    have hlim : Filter.Tendsto (fun t : ℂ => ‖dslope g 0 t‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖dslope g 0 0‖) :=
      hd_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    rcases eq_or_lt_of_le hn with rfl | hgt1
    · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖dslope g 0 t‖ ≤ C := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)),
          self_mem_nhdsWithin] with t ht ht0
        rw [dslope_of_ne _ ht0, slope_def_field, sub_zero, hg0, sub_zero, norm_div]
        have h1 := hbd (t • w) (by rw [mem_ball_zero_iff, norm_smul, hw_norm, mul_one]; exact mem_ball_zero_iff.mp ht)
        simp only [g, zero_add, norm_smul, hw_norm, mul_one, pow_one] at h1 ⊢
        rw [div_le_iff₀ (norm_pos_iff.mpr ht0)]
        exact h1
      have hle : ‖dslope g 0 0‖ ≤ C := le_of_tendsto hlim hev
      rw [dslope_same, hg_deriv] at hle
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hC4 : C ≤ C * 2 ^ (1 + 1) := by norm_num; linarith [hC_nn]
      linarith
    · have hm : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rcases hm with ⟨m, rfl⟩
      have hlim0 : Filter.Tendsto (fun t : ℂ => C * ‖t‖ ^ (m + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℂ => C * ‖t‖ ^ (m + 1)) (0 : ℂ) :=
          continuousAt_const.mul (continuousAt_id.norm.pow (m + 1))
        have h2 : Filter.Tendsto (fun t : ℂ => C * ‖t‖ ^ (m + 1)) (𝓝[≠] (0 : ℂ))
            (𝓝 (C * ‖(0 : ℂ)‖ ^ (m + 1))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero] using h2
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖dslope g 0 t‖ ≤ C * ‖t‖ ^ (m + 1) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)),
          self_mem_nhdsWithin] with t ht ht0
        rw [dslope_of_ne _ ht0, slope_def_field, sub_zero, hg0, sub_zero, norm_div]
        have h1 := hbd (t • w) (by rw [mem_ball_zero_iff, norm_smul, hw_norm, mul_one]; exact mem_ball_zero_iff.mp ht)
        simp only [g, zero_add, norm_smul, hw_norm, mul_one] at h1 ⊢
        rw [div_le_iff₀ (norm_pos_iff.mpr ht0), mul_assoc, ← pow_succ]
        exact h1
      have hle : ‖dslope g 0 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim hlim0 hev
      rw [dslope_same, hg_deriv] at hle
      rw [norm_zero, zero_pow (by omega : m + 2 - 1 ≠ 0), mul_zero]
      exact hle
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set R := ‖x‖
    set R' := r₀ - R
    have hR_lt_R' : R < R' := by linarith
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) R') := fun t ht => by
      have hmem : x + t • w ∈ ball (0 : Point) ρ' := by
        rw [mem_ball_zero_iff]
        have h1 : ‖x + t • w‖ ≤ ‖x‖ + ‖t‖ := by
          calc ‖x + t • w‖ ≤ ‖x‖ + ‖t • w‖ := norm_add_le _ _
            _ = ‖x‖ + ‖t‖ := by rw [norm_smul, hw_norm, mul_one]
        have ht' : ‖t‖ < r₀ - R := mem_ball_zero_iff.mp ht
        linarith [min_le_right r_v ρ']
      have hl : AnalyticAt ℂ (fun s : ℂ => x + s • w) t :=
        analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) w).analyticAt t)
      exact e5f_analyticAt_comp hl (hf _ hmem)
    have hd_an : AnalyticOnNhd ℂ (dslope g 0) (ball (0 : ℂ) R') :=
      e5f_dslope_analyticOnNhd hIntFDeriv hOsgood hg_an
    have hcauchy0 : (∮ t in C(0, R), (t - 0)⁻¹ • dslope g 0 t) = (2 * (Real.pi : ℂ) * I) • dslope g 0 0 :=
      Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (mem_ball_self hx_pos)
        (hd_an.continuousOn.mono (closedBall_subset_ball hR_lt_R'))
        (fun z hz => (hd_an z (ball_subset_ball (le_of_lt hR_lt_R') hz.1)).differentiableAt)
    have hcauchy : (2 * (Real.pi : ℂ) * I)⁻¹ •
        (∮ t in C(0, R), (t - 0)⁻¹ • dslope g 0 t) = dslope g 0 0 := by
      rw [hcauchy0, smul_smul, inv_mul_cancel₀ e5f_two_pi_I_ne_zero, one_smul]
    rw [← hg_deriv, ← dslope_same (f := g) (a := (0 : ℂ)), ← hcauchy]
    have hbound : ∀ t ∈ sphere (0 : ℂ) R, ‖(t - 0)⁻¹ • dslope g 0 t‖ ≤
        R⁻¹ * (R⁻¹ * (2 * C * (2 * R) ^ n)) := by
      intro t ht
      have htR : ‖t‖ = R := mem_sphere_zero_iff_norm.mp ht
      have ht0 : t ≠ 0 := by intro h0; rw [h0, norm_zero] at htR; linarith
      have hxt_in : x + t • w ∈ ball (0 : Point) r₀ := by
        rw [mem_ball_zero_iff]
        have h1 : ‖x + t • w‖ ≤ 2 * R := by
          calc ‖x + t • w‖ ≤ ‖x‖ + ‖t • w‖ := norm_add_le _ _
            _ = 2 * R := by rw [norm_smul, hw_norm, mul_one, htR]; ring
        linarith
      have hx_r0 : x ∈ ball (0 : Point) r₀ := mem_ball_zero_iff.mpr (by linarith)
      have hgt : ‖g t‖ ≤ C * (2 * R) ^ n := by
        have h1 := hbd (x + t • w) hxt_in
        have h2 : ‖x + t • w‖ ≤ 2 * R := by
          calc ‖x + t • w‖ ≤ ‖x‖ + ‖t • w‖ := norm_add_le _ _
            _ = 2 * R := by rw [norm_smul, hw_norm, mul_one, htR]; ring
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 n) hC_nn)
      have hg0 : ‖g 0‖ ≤ C * (2 * R) ^ n := by
        have h1 := hbd x hx_r0
        have h2 : ‖x‖ ≤ 2 * R := by linarith
        simpa only [g, zero_smul, add_zero] using
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 n) hC_nn)
      have hsub : ‖g t - g 0‖ ≤ 2 * C * (2 * R) ^ n := by
        exact (norm_sub_le _ _).trans (by linarith)
      rw [sub_zero, smul_eq_mul, dslope_of_ne _ ht0, slope_def_field, sub_zero,
        norm_mul, norm_inv, norm_div, htR, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
    have hint := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hx_pos) hbound
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hR_ne : R ≠ 0 := ne_of_gt hx_pos
    have hpow_split : R ^ n = R ^ (n - 1) * R := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [norm_smul, h2pi_norm]
    calc (2 * Real.pi)⁻¹ * ‖∮ t in C(0, R), (t - 0)⁻¹ • dslope g 0 t‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ * (R⁻¹ * (2 * C * (2 * R) ^ n)))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C * 2 ^ (n + 1) * R ^ (n - 1) := by
          rw [mul_pow, hpow_split, pow_succ]
          have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
          have h2 : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_ne
          calc (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ * (R⁻¹ * (2 * C * (2 ^ n * (R ^ (n - 1) * R))))))
              = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (R * R⁻¹) * (R * R⁻¹) *
                  (C * (2 ^ n * 2) * R ^ (n - 1)) := by ring
            _ = C * (2 ^ n * 2) * R ^ (n - 1) := by rw [h1, h2]; ring

private theorem e5f_ftc_norm_bound_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hf : AnalyticOnNhd ℂ f U)
    {a v : E} {M : ℝ}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, a + (s : ℂ) • v ∈ U)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℂ f (a + (s : ℂ) • v)‖ ≤ M) :
    ‖f (a + v) - f a‖ ≤ M * ‖v‖ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (a + (t : ℂ) • v)) (fderiv ℂ f (a + (s : ℂ) • v) v) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) • v) v s := by
      simpa only [one_smul] using (e5f_hasDerivAt_ofReal s).smul_const v
    have h2 : HasDerivAt (fun t : ℝ => a + (t : ℂ) • v) v s := h1.const_add a
    exact ((hf (a + (s : ℂ) • v) (hseg s hs)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
  have hcont : ContinuousOn (fun s : ℝ => fderiv ℂ f (a + (s : ℂ) • v) v) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hpath : Continuous (fun s : ℝ => a + (s : ℂ) • v) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hfd_cont : ContinuousOn (fun y => fderiv ℂ f y v) U := fun y hy =>
      ((ContinuousLinearMap.apply ℂ F v).continuous.continuousAt.comp
        (hf y hy).fderiv.continuousAt).continuousWithinAt
    exact hfd_cont.comp hpath.continuousOn hseg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero] at hint
  rw [← hint]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖fderiv ℂ f (a + (s : ℂ) • v) v‖ ≤ M * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' := Set.Ioc_subset_Icc_self hs
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hbd s hs') (norm_nonneg v))
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [sub_zero, abs_one, mul_one] using hres

private theorem e5f_exists_tube_compact {P : (Fin 3 → ℂ) → Prop}
    (hopen : IsOpen {z : Fin 3 → ℂ | P z}) {K : Set ℂ} (hK : IsCompact K)
    (haxis : ∀ ζ ∈ K, P ![0, 0, ζ]) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Fin 3 → ℂ, ‖z 0‖ ≤ δ → ‖z 1‖ ≤ δ → z 2 ∈ K → P z := by
  by_cases hKne : K.Nonempty
  · have hη : ∀ ζ : K, ∃ η : ℝ, 0 < η ∧ ball (![0, 0, ζ.1] : Fin 3 → ℂ) η ⊆ {z | P z} :=
      fun ζ => Metric.isOpen_iff.mp hopen ![0, 0, ζ.1] (haxis ζ.1 ζ.2)
    choose η hη_pos hη_sub using hη
    have hcov : K ⊆ ⋃ ζ : K, ball ζ.1 (η ζ) := fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun ζ : K => ball ζ.1 (η ζ))
      (fun _ => isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨w, hw⟩ := hKne
      obtain ⟨ζ, hζt, _⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
      exact ⟨ζ, hζt⟩
    set m := t.inf' ht_ne η
    have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun ζ _ => hη_pos ζ)
    refine ⟨m / 2, by linarith, ?_⟩
    intro z hz0 hz1 hz2
    obtain ⟨ζ, hζt, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hz2)
    have hm_le : m ≤ η ζ := Finset.inf'_le η hζt
    have hdist : dist z (![0, 0, ζ.1] : Fin 3 → ℂ) < η ζ := by
      rw [dist_pi_lt_iff (hη_pos ζ)]
      intro i; fin_cases i
      · change dist (z 0) 0 < η ζ; rw [dist_zero_right]; linarith
      · change dist (z 1) 0 < η ζ; rw [dist_zero_right]; linarith
      · exact hz_ball
    exact hη_sub ζ hdist
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, one_pos, fun z _ _ hz2 => by rw [hKne] at hz2; exact hz2.elim⟩

private theorem e5f_H_lipschitz_on_compact {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {K_w : Set ℂ} (hKw_comp : IsCompact K_w) (hKw_sub : K_w ⊆ ball (0 : ℂ) (4 / 3 : ℝ))
    {S_tgt : Set ℂ} (hStgt_open : IsOpen S_tgt) (hKw_tgt : K_w ⊆ S_tgt) :
    ∃ (r_H M_H : ℝ), 0 < r_H ∧ r_H < ε ∧ 0 < M_H ∧
      ∀ x ∈ closedBall (0 : Point) r_H, ∀ w ∈ K_w,
        ‖H false (x, w) 0‖ ≤ M_H * ‖x‖ ∧
        ‖H false (x, w) 1‖ ≤ M_H * ‖x‖ ∧
        H false (x, w) 2 ∈ S_tgt := by
  have hε_pos : 0 < ε := hData.2.1
  have hH_an := (hData.2.2.2.2.2.1 false).2.1
  set K_p : Set (Point × ℂ) := closedBall (0 : Point) (ε / 2) ×ˢ K_w
  have hKp_comp : IsCompact K_p := (isCompact_closedBall (0 : Point) (ε / 2)).prod hKw_comp
  have hKp_sub : K_p ⊆ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2 := fun q hq =>
    ⟨mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hq.1; linarith [hData.2.2.1]),
     ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) (hKw_sub hq.2)⟩
  have hfd_cont : ContinuousOn (fun q : Point × ℂ => ‖fderiv ℂ (H false) q‖) K_p := fun q hq =>
    (hH_an q (hKp_sub hq)).fderiv.continuousAt.norm.continuousWithinAt
  obtain ⟨M0, hM0⟩ := hKp_comp.exists_bound_of_continuousOn hfd_cont
  set M_H := max 1 M0
  have hMH_pos : 0 < M_H := lt_of_lt_of_le one_pos (le_max_left 1 M0)
  have hMH_le : ∀ q ∈ K_p, ‖fderiv ℂ (H false) q‖ ≤ M_H := fun q hq => by
    have h1 := hM0 q hq
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right 1 M0)
  set S_x : Set (Point × ℂ) :=
    {q | q ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2 ∧ H false q 2 ∈ S_tgt}
  have hSx_open : IsOpen S_x := by
    have hcont : ContinuousOn (fun q : Point × ℂ => H false q 2) (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) :=
      (continuous_apply (2 : Fin 3)).comp_continuousOn hH_an.continuousOn
    exact hcont.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hStgt_open
  have hη : ∀ w : K_w, ∃ η : ℝ, 0 < η ∧ ball ((0 : Point), w.1) η ⊆ S_x := by
    intro w
    have hmem : ((0 : Point), w.1) ∈ S_x := by
      refine ⟨⟨mem_ball_self (by linarith [hData.2.2.1]),
        ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) (hKw_sub w.2)⟩, ?_⟩
      rw [(hData.2.2.2.2.2.2.2.2.2.1 false w.1 (hKw_sub w.2)).1]
      exact hKw_tgt w.2
    exact Metric.isOpen_iff.mp hSx_open (0, w.1) hmem
  by_cases hKne : K_w.Nonempty
  · choose η hη_pos hη_sub using hη
    have hcov : K_w ⊆ ⋃ w : K_w, ball w.1 (η w) := fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩
    obtain ⟨t, ht_cov⟩ := hKw_comp.elim_finite_subcover (fun w : K_w => ball w.1 (η w))
      (fun _ => isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨w, hw⟩ := hKne
      obtain ⟨w₀, hw₀t, _⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
      exact ⟨w₀, hw₀t⟩
    set m := t.inf' ht_ne η
    have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun w _ => hη_pos w)
    set r_H := min (ε / 2) (m / 2)
    have hrH_pos : 0 < r_H := lt_min (by positivity) (by positivity)
    refine ⟨r_H, M_H, hrH_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith), hMH_pos, ?_⟩
    intro x hx w hw
    have hx_half : x ∈ closedBall (0 : Point) (ε / 2) :=
      closedBall_subset_closedBall (min_le_left _ _) hx
    have h0w : H false (0, w) = ![0, 0, w] := (hData.2.2.2.2.2.2.2.2.2.1 false w (hKw_sub hw)).1
    have hftc := e5f_ftc_norm_bound_line hH_an (a := ((0 : Point), w)) (v := (x, (0 : ℂ)))
      (fun s hs => by
        have hsx : (s : ℂ) • x ∈ closedBall (0 : Point) (ε / 2) := by
          rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)).trans
            (by simpa using mem_closedBall_zero_iff.mp hx_half)
        have hmem : ((0 : Point) + (s : ℂ) • x, w + (s : ℂ) • (0 : ℂ)) ∈ K_p := by
          simpa only [zero_add, smul_zero, add_zero] using Set.mk_mem_prod hsx hw
        exact hKp_sub hmem)
      (fun s hs => by
        have hsx : (s : ℂ) • x ∈ closedBall (0 : Point) (ε / 2) := by
          rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)).trans
            (by simpa using mem_closedBall_zero_iff.mp hx_half)
        have hmem : ((0 : Point) + (s : ℂ) • x, w + (s : ℂ) • (0 : ℂ)) ∈ K_p := by
          simpa only [zero_add, smul_zero, add_zero] using Set.mk_mem_prod hsx hw
        exact hMH_le _ hmem)
    have hadd : ((0 : Point), w) + (x, (0 : ℂ)) = (x, w) := by apply Prod.ext <;> simp
    have hv_norm : ‖(x, (0 : ℂ))‖ = ‖x‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
    rw [hadd, hv_norm] at hftc
    have hcomp_le : ∀ i : Fin 2, ‖H false (x, w) ⟨i.val, by omega⟩‖ ≤ M_H * ‖x‖ := by
      intro i
      have hdiff : H false (x, w) ⟨i.val, by omega⟩ =
          (H false (x, w) - H false (0, w)) ⟨i.val, by omega⟩ := by
        rw [Pi.sub_apply, h0w]
        fin_cases i <;> simp
      rw [hdiff]
      exact (norm_le_pi_norm _ _).trans hftc
    refine ⟨hcomp_le 0, hcomp_le 1, ?_⟩
    obtain ⟨w₀, hw₀t, hw_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
    have hm_le : m ≤ η w₀ := Finset.inf'_le η hw₀t
    have hmem_ball : (x, w) ∈ ball ((0 : Point), w₀.1) (η w₀) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [min_le_right (ε / 2) (m / 2)]))
        hw_ball
    exact (hη_sub w₀ hmem_ball).2
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨ε / 2, 1, by positivity, by linarith, one_pos, fun _ _ w hw => by rw [hKne] at hw; exact hw.elim⟩

private theorem e5f_clause1_pullback_van (hStage3 : T_e_1_penrose_inverse)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (n : ℕ) (b : (Fin 3 → ℂ) → ℂ) (K_w : Set ℂ)
    (hKw_comp : IsCompact K_w) (hKw_sub : K_w ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3})
    (hb_van : e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b) :
    ∃ (C_pb r_pb : ℝ), 0 < r_pb ∧ r_pb < ε ∧ 0 ≤ C_pb ∧
      ∀ x ∈ closedBall (0 : Point) r_pb, ∀ w ∈ K_w,
        ‖e1QuotientPullback g E H Γ b (x, w)‖ ≤ C_pb * ‖x‖ ^ n := by
  have hPFN := (hStage3 Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData).1.1 false
  have hε_pos : 0 < ε := hData.2.1
  by_cases hKne : K_w.Nonempty
  · have hU_ann : IsOpen {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hη : ∀ w : K_w, ∃ η : ℝ, 0 < η ∧ closedBall w.1 η ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} := by
      intro w
      obtain ⟨η, hηp, hηs⟩ := Metric.isOpen_iff.mp hU_ann w.1 (hKw_sub w.2)
      exact ⟨η / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hηs⟩
    choose η hη_pos hη_sub using hη
    obtain ⟨t, ht_cov⟩ := hKw_comp.elim_finite_subcover (fun w : K_w => ball w.1 (η w))
      (fun _ => isOpen_ball) (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩)
    set K_en : Set ℂ := ⋃ w ∈ t, closedBall w.1 (η w)
    set S_en : Set ℂ := ⋃ w ∈ t, ball w.1 (η w)
    have hKen_comp : IsCompact K_en := t.isCompact_biUnion (fun w _ => isCompact_closedBall w.1 (η w))
    have hKen_sub : K_en ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} :=
      Set.iUnion₂_subset (fun w _ => hη_sub w)
    have hSen_open : IsOpen S_en := isOpen_biUnion (fun w _ => isOpen_ball)
    have hSen_sub : S_en ⊆ K_en := Set.iUnion₂_mono (fun w _ => ball_subset_closedBall)
    obtain ⟨C_b0, δ_b, hδb_pos, hb_bd⟩ := hb_van K_en hKen_comp hKen_sub
    set C_b := max 0 C_b0
    obtain ⟨r_H, M_H, hrH_pos, hrH_lt, hMH_pos, hH_lip⟩ :=
      e5f_H_lipschitz_on_compact hData hKw_comp
        (fun w hw => mem_ball_zero_iff.mpr (hKw_sub hw).2) hSen_open ht_cov
    have ht_cont : ContinuousOn
        (fun q : Point × ℂ => e1ParallelFactor6 g E Γ false (e1AlphaFree false q.1) (H false q))
        (closedBall (0 : Point) r_H ×ˢ K_w) := by
      intro q hq
      have hqx : q.1 ∈ ball (0 : Point) ε := closedBall_subset_ball hrH_lt hq.1
      have hqr : q.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hqx
      have hq43 : q.2 ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (hKw_sub hq.2).2
      have hq2 : q.2 ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hq43
      have hHU : H false q ∈ U false := (hData.2.2.2.2.2.2.2.2.1 false q.1 hqx q.2 hq43).1
      have hfree : e1AlphaFree false q.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        ((hData.2.2.2.2.2.1 false).2.2.2.2.2 q ⟨hqr, hq2⟩ hHU).1
      have hfree_c : ContinuousAt (fun p : Point × ℂ => e1AlphaFree false p.1) q :=
        continuousAt_pi.mpr (fun B => ((continuous_apply (B, (1 : SpinIndex))).comp continuous_fst).continuousAt)
      have hH_c : ContinuousAt (H false) q := ((hData.2.2.2.2.2.1 false).2.1 q ⟨hqr, hq2⟩).continuousAt
      have hc := e5f_contAt_comp (hfree_c.prodMk hH_c)
        (hPFN.2.1 (e1AlphaFree false q.1, H false q) ⟨hfree, hHU⟩).continuousAt
      exact hc.continuousWithinAt
    obtain ⟨Ct0, hCt0⟩ := ((isCompact_closedBall (0 : Point) r_H).prod hKw_comp).exists_bound_of_continuousOn ht_cont
    set Ct := max 1 Ct0
    have hCt_pos : 0 < Ct := lt_of_lt_of_le one_pos (le_max_left 1 Ct0)
    set r_pb := min r_H (δ_b / (2 * M_H))
    have hrpb_pos : 0 < r_pb := lt_min hrH_pos (by positivity)
    refine ⟨Ct * C_b * M_H ^ n, r_pb, hrpb_pos, (min_le_left _ _).trans_lt hrH_lt, by positivity, ?_⟩
    intro x hx w hw
    have hxrH : x ∈ closedBall (0 : Point) r_H := closedBall_subset_closedBall (min_le_left _ _) hx
    have hlip := hH_lip x hxrH w hw
    have hxM : M_H * ‖x‖ < δ_b := by
      have h1 : ‖x‖ ≤ δ_b / (2 * M_H) := (mem_closedBall_zero_iff.mp hx).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hMH_pos)
      have hMH_ne : M_H ≠ 0 := ne_of_gt hMH_pos
      have heq : M_H * (δ_b / (2 * M_H)) = δ_b / 2 := by
        rw [mul_div_assoc', show (2 * M_H : ℝ) = M_H * 2 by ring,
          mul_div_mul_left _ _ hMH_ne]
      linarith
    have hb_w : ‖b (H false (x, w))‖ ≤ C_b * (M_H * ‖x‖) ^ n := by
      have h1 := hb_bd (H false (x, w)) (hlip.1.trans_lt hxM) (hlip.2.1.trans_lt hxM)
        (hSen_sub hlip.2.2)
      have hmax : max ‖H false (x, w) 0‖ ‖H false (x, w) 1‖ ≤ M_H * ‖x‖ := max_le hlip.1 hlip.2.1
      calc ‖b (H false (x, w))‖
          ≤ C_b0 * (max ‖H false (x, w) 0‖ ‖H false (x, w) 1‖) ^ n := h1
        _ ≤ C_b * (max ‖H false (x, w) 0‖ ‖H false (x, w) 1‖) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_right 0 C_b0) (by positivity)
        _ ≤ C_b * (M_H * ‖x‖) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax n) (le_max_left 0 C_b0)
    have ht_w : ‖e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, w))‖ ≤ Ct :=
      (hCt0 (x, w) ⟨hxrH, hw⟩).trans (le_max_right 1 Ct0)
    unfold e1QuotientPullback
    rw [norm_mul]
    calc ‖e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, w))‖ * ‖b (H false (x, w))‖
        ≤ Ct * (C_b * (M_H * ‖x‖) ^ n) := mul_le_mul ht_w hb_w (norm_nonneg _) (le_of_lt hCt_pos)
      _ = Ct * C_b * M_H ^ n * ‖x‖ ^ n := by rw [mul_pow]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, ε / 2, by positivity, by linarith, zero_le_one, fun _ _ w hw => by rw [hKne] at hw; exact hw.elim⟩


private theorem e5f_clause1_split_bounds (hStage2 : T_e_1_complete_fiber_splitting)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {r_v : ℝ} (hrv_R0 : r_v < R₀) :
    ∃ Cm Cb : ℝ, 0 < Cm ∧ 0 < Cb ∧
      (∀ q ∈ closedBall (0 : Point) r_v ×ˢ closedBall (0 : ℂ) 3, ∀ C A,
        ‖(e1AlphaFreeMinor E true q)⁻¹ C A‖ ≤ Cm) ∧
      (∀ x ∈ closedBall (0 : Point) r_v, ∀ C A', ‖e1FrameVec E x C A'‖ ≤ Cb) ∧
      (∀ x ∈ closedBall (0 : Point) r_v, ∀ C A' i j,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i j‖ ≤ Cb) := by
  set K_q : Set (Point × ℂ) := closedBall (0 : Point) r_v ×ˢ closedBall (0 : ℂ) 3
  have hKq_comp : IsCompact K_q :=
    (isCompact_closedBall (0 : Point) r_v).prod (isCompact_closedBall (0 : ℂ) 3)
  have hKq_sub : K_q ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := fun q hq =>
    ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq.1).trans_lt hrv_R0),
     mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq.2).trans_lt (by norm_num))⟩
  have hS2_1 := (hStage2 Λ g ρ E hg hE).1
  have hmin_each : ∀ p : SpinIndex × SpinIndex, ∃ M : ℝ, 0 < M ∧
      ∀ q ∈ K_q, ‖(e1AlphaFreeMinor E true q)⁻¹ p.1 p.2‖ ≤ M := by
    intro p
    have hcont : ContinuousOn (fun q : Point × ℂ => (e1AlphaFreeMinor E true q)⁻¹ p.1 p.2) K_q := by
      intro q hq
      have hq' := hKq_sub hq
      have hdet : (e1AlphaFreeMinor E true q).det ≠ 0 := (hData.1.2 true q hq'.1 hq'.2).1
      have hEA : ∀ i j, AnalyticAt ℂ (fun r : Point × ℂ => e1AlphaFreeMinor E true r i j) q := by
        intro i j
        unfold e1AlphaFreeMinor e1AlphaFree e1AlphaU e1AlphaSpaceVec
        simp only [↓reduceIte, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B _ => ?_)
        refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B' _ => ?_)
        have hE_an : AnalyticAt ℂ (fun r : Point × ℂ => E r.1 (i, 0) (B, B')) q :=
          e5f_analyticAt_comp (analyticAt_fst (𝕜 := ℂ) (p := q))
            ((hE.2 q.1 (ball_subset_ball hR₀ hq'.1)).1 (i, 0) (B, B'))
        have hpi_an : AnalyticAt ℂ (fun r : Point × ℂ => if B = j then e1AlphaPiUp true r.2 B' else 0) q := by
          by_cases hBj : B = j
          · subst hBj; simp only [↓reduceIte]
            exact e5f_analyticAt_alphaPiUp (analyticAt_snd (𝕜 := ℂ) (p := q)) true B'
          · simp only [hBj, ↓reduceIte]; exact analyticAt_const
        exact hE_an.fun_mul hpi_an
      exact (AnalyticMatrixInverse.analyticAt_inverse_component
        (e1AlphaFreeMinor E true) hEA hdet p.1 p.2).continuousAt.continuousWithinAt
    obtain ⟨M0, hM0⟩ := hKq_comp.exists_bound_of_continuousOn hcont
    exact ⟨max 1 M0, lt_of_lt_of_le one_pos (le_max_left 1 M0), fun q hq =>
      (hM0 q hq).trans (le_max_right 1 M0)⟩
  choose M_min hMmin_pos hMmin_le using hmin_each
  have hvec_each : ∀ p : SpinIndex × SpinIndex, ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ closedBall (0 : Point) r_v, ‖e1FrameVec E x p.1 p.2‖ ≤ M := by
    intro p
    have hcont : ContinuousOn (fun x : Point => e1FrameVec E x p.1 p.2) (closedBall (0 : Point) r_v) := by
      intro x hx
      have hxρ : x ∈ ball (0 : Point) ρ :=
        ball_subset_ball hR₀ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hrv_R0))
      have hAn : AnalyticAt ℂ (fun y => e1FrameVec E y p.1 p.2) x := by
        rw [show (fun y => e1FrameVec E y p.1 p.2) = fun y r' => E y r' (p.1, p.2) from
          funext (fun y => funext (fun r' => e5f_frameVec_apply E y p.1 p.2 r'))]
        exact AnalyticAt.pi (fun r' => (hE.2 x hxρ).1 r' (p.1, p.2))
      exact hAn.continuousAt.continuousWithinAt
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Point) r_v).exists_bound_of_continuousOn hcont
    exact ⟨max 1 M0, lt_of_lt_of_le one_pos (le_max_left 1 M0), fun x hx =>
      (hM0 x hx).trans (le_max_right 1 M0)⟩
  choose M_vec hMvec_pos hMvec_le using hvec_each
  have hconn_each : ∀ p : (SpinIndex × SpinIndex) × (SpinIndex × SpinIndex), ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ closedBall (0 : Point) r_v,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x p.1.1 p.1.2) p.2.1 p.2.2‖ ≤ M := by
    intro p
    have hcont : ContinuousOn (fun x : Point =>
        e1PrimedSpinConnDir g E x (e1FrameVec E x p.1.1 p.1.2) p.2.1 p.2.2) (closedBall (0 : Point) r_v) := by
      intro x hx
      have hxρ : x ∈ ball (0 : Point) ρ :=
        ball_subset_ball hR₀ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hrv_R0))
      have hdir : AnalyticAt ℂ (fun y =>
          e1PrimedSpinConnDir g E y (e1FrameVec E y p.1.1 p.1.2) p.2.1 p.2.2) x := by
        unfold e1PrimedSpinConnDir
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m' _ => ?_)
        have hE_m : AnalyticAt ℂ (fun y => e1FrameVec E y p.1.1 p.1.2 m') x := by
          rw [show (fun y => e1FrameVec E y p.1.1 p.1.2 m') = fun y => E y m' (p.1.1, p.1.2) from
            funext (fun y => e5f_frameVec_apply E y p.1.1 p.1.2 m')]
          exact (hE.2 x hxρ).1 m' (p.1.1, p.1.2)
        have hB_m : AnalyticAt ℂ (fun y => e1PrimedSpinConn g E y m' p.2.1 p.2.2) x := by
          unfold e1PrimedSpinConn SpinConnectionAlgebra.beta
          exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex)
            (fun c _ => (hS2_1 x hxρ m').1 (c, p.2.1) (c, p.2.2)))
        exact hE_m.fun_mul hB_m
      exact hdir.continuousAt.continuousWithinAt
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Point) r_v).exists_bound_of_continuousOn hcont
    exact ⟨max 1 M0, lt_of_lt_of_le one_pos (le_max_left 1 M0), fun x hx =>
      (hM0 x hx).trans (le_max_right 1 M0)⟩
  choose M_conn hMconn_pos hMconn_le using hconn_each
  set Cm : ℝ := ∑ p : SpinIndex × SpinIndex, M_min p
  set Cb : ℝ := (∑ p : SpinIndex × SpinIndex, M_vec p) +
    (∑ p : (SpinIndex × SpinIndex) × (SpinIndex × SpinIndex), M_conn p)
  have hCm_pos : 0 < Cm := Finset.sum_pos (fun p _ => hMmin_pos p) ⟨(0, 0), Finset.mem_univ _⟩
  have hCb_pos : 0 < Cb := add_pos
    (Finset.sum_pos (fun p _ => hMvec_pos p) ⟨(0, 0), Finset.mem_univ _⟩)
    (Finset.sum_pos (fun p _ => hMconn_pos p) ⟨((0, 0), (0, 0)), Finset.mem_univ _⟩)
  refine ⟨Cm, Cb, hCm_pos, hCb_pos, ?_, ?_, ?_⟩
  · intro q hq C A
    exact (hMmin_le (C, A) q hq).trans
      (Finset.single_le_sum (fun p _ => le_of_lt (hMmin_pos p)) (Finset.mem_univ (C, A)))
  · intro x hx C A'
    have h1 := (hMvec_le (C, A') x hx).trans
      (Finset.single_le_sum (fun p _ => le_of_lt (hMvec_pos p)) (Finset.mem_univ (C, A')))
    have h2 : 0 ≤ ∑ p : (SpinIndex × SpinIndex) × (SpinIndex × SpinIndex), M_conn p :=
      Finset.sum_nonneg (fun p _ => le_of_lt (hMconn_pos p))
    linarith
  · intro x hx C A' i j
    have h1 := (hMconn_le ((C, A'), (i, j)) x hx).trans
      (Finset.single_le_sum (fun p _ => le_of_lt (hMconn_pos p)) (Finset.mem_univ ((C, A'), (i, j))))
    have h2 : 0 ≤ ∑ p : SpinIndex × SpinIndex, M_vec p :=
      Finset.sum_nonneg (fun p _ => le_of_lt (hMvec_pos p))
    linarith

private theorem e5f_clause1_split_pointwise (hStage2 : T_e_1_complete_fiber_splitting)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (m : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ)
    (hR₀ρ' : R₀ ≤ ρ') (hψ : IsNegMasslessOn g E ρ' ψ)
    (hψ_van : e1FieldVanishes (m + 1) ψ) :
    ∃ (C₀ C_split r_v : ℝ), 0 ≤ C₀ ∧ 0 ≤ C_split ∧ 0 < r_v ∧ r_v < R₀ ∧
      (∀ x ∈ ball (0 : Point) r_v, ∀ B : Fin 4 → SpinIndex, ‖ψ x B‖ ≤ C₀ * ‖x‖ ^ (m + 1)) ∧
      (∀ q ∈ closedBall (0 : Point) r_v ×ˢ closedBall (0 : ℂ) 3, q.1 ∈ ball (0 : Point) r_v →
        ∀ A : SpinIndex, ‖e1SplitNorm g E ψ true A q‖ ≤ C_split * ‖q.1‖ ^ m) := by
  have hR₀_pos : 0 < R₀ := by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]
  have hψ_bd_each : ∀ B : Fin 4 → SpinIndex, ∃ (C0 C1 r_B : ℝ),
      0 < r_B ∧ r_B ≤ ρ' ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ x ∈ ball (0 : Point) r_B,
        ‖ψ x B‖ ≤ C0 * ‖x‖ ^ (m + 1) ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ C1 * ‖x‖ ^ m := by
    intro B
    obtain ⟨C0', r0, hr0_pos, h0⟩ := hψ_van B
    obtain ⟨C1, r1, hr1_pos, hr1_le, hC1_nn, h1⟩ :=
      e5f_spatialVanishes_fderiv_bound hIntFDeriv hOsgood (Nat.succ_pos m) (lt_of_lt_of_le hR₀_pos hR₀ρ')
        (hψ.2.1 B) (hψ_van B)
    refine ⟨max 0 C0', C1, min r0 r1, lt_min hr0_pos hr1_pos, (min_le_right _ _).trans hr1_le,
      le_max_left 0 C0', hC1_nn, fun x hx => ⟨?_, h1 x (ball_subset_ball (min_le_right _ _) hx)⟩⟩
    exact (h0 x (ball_subset_ball (min_le_left _ _) hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 C0') (by positivity))
  choose C0_B C1_B r_B hrB_pos hrB_le hC0_nn hC1_nn hB_bd using hψ_bd_each
  set C₀ : ℝ := ∑ B : Fin 4 → SpinIndex, C0_B B
  set C₁ : ℝ := ∑ B : Fin 4 → SpinIndex, C1_B B
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg (fun B _ => hC0_nn B)
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg (fun B _ => hC1_nn B)
  have huniv_ne : (Finset.univ : Finset (Fin 4 → SpinIndex)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  set r_v : ℝ := min (R₀ / 2) (Finset.univ.inf' huniv_ne r_B)
  have hrv_pos : 0 < r_v := lt_min (by positivity) ((Finset.lt_inf'_iff huniv_ne).mpr (fun B _ => hrB_pos B))
  have hrv_R0 : r_v < R₀ := (min_le_left _ _).trans_lt (by linarith)
  have hψ_unif : ∀ x ∈ ball (0 : Point) r_v, ∀ B : Fin 4 → SpinIndex,
      ‖ψ x B‖ ≤ C₀ * ‖x‖ ^ (m + 1) ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ C₁ * ‖x‖ ^ m := by
    intro x hx B
    have hxB : x ∈ ball (0 : Point) (r_B B) :=
      ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le r_B (Finset.mem_univ B))) hx
    have h := hB_bd B x hxB
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun B' _ => hC0_nn B') (Finset.mem_univ B)) (by positivity)),
      h.2.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun B' _ => hC1_nn B') (Finset.mem_univ B)) (by positivity))⟩
  obtain ⟨Cm, Cb, hCm_pos, hCb_pos, hCm_le, hCb_vec, hCb_conn⟩ :=
    e5f_clause1_split_bounds hStage2 hg hE hR₀ hData hrv_R0
  refine ⟨C₀, 2 * Cm * Cb * (C₁ + 28 * C₀ * r_v), r_v, hC₀_nn, by positivity, hrv_pos, hrv_R0,
    fun x hx B => (hψ_unif x hx B).1, ?_⟩
  intro q hq hq1 A
  have hq2_le : ‖q.2‖ ≤ 3 := mem_closedBall_zero_iff.mp hq.2
  have hq1_le : ‖q.1‖ ≤ r_v := mem_closedBall_zero_iff.mp hq.1
  have hψ_le : ∀ B : Fin 4 → SpinIndex, ‖ψ q.1 B‖ ≤ C₀ * r_v * ‖q.1‖ ^ m := fun B => by
    have h1 := (hψ_unif q.1 hq1 B).1
    rw [pow_succ] at h1
    have h2 : C₀ * (‖q.1‖ ^ m * ‖q.1‖) ≤ C₀ * (‖q.1‖ ^ m * r_v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1_le (by positivity)) hC₀_nn
    have heq : C₀ * (‖q.1‖ ^ m * r_v) = C₀ * r_v * ‖q.1‖ ^ m := by ring
    linarith
  have hfd_le : ∀ B : Fin 4 → SpinIndex, ‖fderiv ℂ (fun y => ψ y B) q.1‖ ≤ C₁ * ‖q.1‖ ^ m :=
    fun B => (hψ_unif q.1 hq1 B).2
  have hcov_le : ∀ C : SpinIndex, ‖e1FrameCovDeriv g E ψ q.1 C 1 (fun _ => 1)‖ ≤
      Cb * (C₁ + 8 * C₀ * r_v) * ‖q.1‖ ^ m := by
    intro C
    dsimp only [e1FrameCovDeriv]
    have h1 : ‖fderiv ℂ (fun y => ψ y (fun _ => 1)) q.1 (e1FrameVec E q.1 C 1)‖ ≤
        Cb * C₁ * ‖q.1‖ ^ m := by
      calc ‖fderiv ℂ (fun y => ψ y (fun _ => 1)) q.1 (e1FrameVec E q.1 C 1)‖
          ≤ ‖fderiv ℂ (fun y => ψ y (fun _ => 1)) q.1‖ * ‖e1FrameVec E q.1 C 1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * ‖q.1‖ ^ m) * Cb :=
            mul_le_mul (hfd_le _) (hCb_vec q.1 hq.1 C 1) (norm_nonneg _) (by positivity)
        _ = Cb * C₁ * ‖q.1‖ ^ m := by ring
    have h2 : ‖∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) C' 1 *
          ψ q.1 (Function.update (fun _ : Fin 4 => (1 : SpinIndex)) k C')‖ ≤
        8 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by
      calc _ ≤ ∑ k : Fin 4, ∑ C' : SpinIndex,
              ‖e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) C' 1 *
                ψ q.1 (Function.update (fun _ : Fin 4 => (1 : SpinIndex)) k C')‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
        _ ≤ ∑ _k : Fin 4, ∑ _C' : SpinIndex, Cb * (C₀ * r_v * ‖q.1‖ ^ m) := by
            refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun C' _ => ?_))
            rw [norm_mul]
            exact mul_le_mul (hCb_conn q.1 hq.1 C 1 C' 1) (hψ_le _) (norm_nonneg _) (le_of_lt hCb_pos)
        _ = 8 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by simp; ring
    have heq : Cb * C₁ * ‖q.1‖ ^ m + 8 * Cb * C₀ * r_v * ‖q.1‖ ^ m =
        Cb * (C₁ + 8 * C₀ * r_v) * ‖q.1‖ ^ m := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hsL_le : ∀ C : SpinIndex, ‖e1SplitSouthL g E ψ C q‖ ≤
      Cb * (C₁ + 28 * C₀ * r_v) * ‖q.1‖ ^ m := by
    intro C
    dsimp only [e1SplitSouthL]
    have hcomp4 : ‖e1FieldComp ψ 4 q.1‖ ≤ C₀ * r_v * ‖q.1‖ ^ m := hψ_le _
    have h0 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 0) 0 1 * e1FieldComp ψ 4 q.1‖ ≤
        5 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hm := mul_le_mul (hCb_conn q.1 hq.1 C 0 0 1) hcomp4 (norm_nonneg _) (le_of_lt hCb_pos)
      have hm5 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 5)
      have heq : 5 * (Cb * (C₀ * r_v * ‖q.1‖ ^ m)) = 5 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by ring
      linarith
    have h1 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) 0 1 * e1FieldComp ψ 4 q.1 * q.2‖ ≤
        15 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have hm := mul_le_mul (hCb_conn q.1 hq.1 C 1 0 1) hcomp4 (norm_nonneg _) (le_of_lt hCb_pos)
      have hm3 := mul_le_mul hm hq2_le (norm_nonneg _) (by positivity)
      have hm5 := mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 5)
      have heq : 5 * (Cb * (C₀ * r_v * ‖q.1‖ ^ m) * 3) = 15 * Cb * C₀ * r_v * ‖q.1‖ ^ m := by ring
      linarith
    have heq : Cb * (C₁ + 8 * C₀ * r_v) * ‖q.1‖ ^ m + 5 * Cb * C₀ * r_v * ‖q.1‖ ^ m +
        15 * Cb * C₀ * r_v * ‖q.1‖ ^ m = Cb * (C₁ + 28 * C₀ * r_v) * ‖q.1‖ ^ m := by ring
    calc ‖e1FrameCovDeriv g E ψ q.1 C 1 (fun _ => 1) +
            (5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 0) 0 1 * e1FieldComp ψ 4 q.1 -
          (5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) 0 1 * e1FieldComp ψ 4 q.1 * q.2‖
        ≤ ‖e1FrameCovDeriv g E ψ q.1 C 1 (fun _ => 1) +
            (5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 0) 0 1 * e1FieldComp ψ 4 q.1‖ +
          ‖(5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) 0 1 * e1FieldComp ψ 4 q.1 * q.2‖ :=
          norm_sub_le _ _
      _ ≤ (‖e1FrameCovDeriv g E ψ q.1 C 1 (fun _ => 1)‖ +
            ‖(5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 0) 0 1 * e1FieldComp ψ 4 q.1‖) +
          ‖(5 : ℂ) * e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 C 1) 0 1 * e1FieldComp ψ 4 q.1 * q.2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ Cb * (C₁ + 28 * C₀ * r_v) * ‖q.1‖ ^ m := by linarith [hcov_le C]
  unfold e1SplitNorm
  simp only [↓reduceIte]
  calc ‖∑ C : SpinIndex, (e1AlphaFreeMinor E true q)⁻¹ C A * e1SplitSouthL g E ψ C q‖
      ≤ ∑ C : SpinIndex, ‖(e1AlphaFreeMinor E true q)⁻¹ C A * e1SplitSouthL g E ψ C q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _C : SpinIndex, Cm * (Cb * (C₁ + 28 * C₀ * r_v) * ‖q.1‖ ^ m) := by
        refine Finset.sum_le_sum (fun C _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hCm_le q hq C A) (hsL_le C) (norm_nonneg _) (le_of_lt hCm_pos)
    _ = 2 * Cm * Cb * (C₁ + 28 * C₀ * r_v) * ‖q.1‖ ^ m := by simp; ring

private theorem e5f_clause1_gamma_lip (hStage3 : T_e_1_penrose_inverse)
    (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3})
    {δ_O : ℝ} (hδO : ∀ z : Fin 3 → ℂ, ‖z 0‖ ≤ δ_O → ‖z 1‖ ≤ δ_O → z 2 ∈ K → z ∈ O false true) :
    ∃ (CtS Cti Cz M_q : ℝ), 0 < CtS ∧ 0 < Cti ∧ 1 ≤ Cz ∧ 1 ≤ M_q ∧
      (∀ w ∈ K, ‖w⁻¹‖ ≤ Cz) ∧
      (∀ z : Fin 3 → ℂ, ‖z 0‖ ≤ δ_O → ‖z 1‖ ≤ δ_O → z 2 ∈ K →
        ‖e1ParallelFactor6 g E Γ true ![z 0, z 1] (φ false true z)‖ ≤ CtS ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          ‖(e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹‖ ≤ Cti ∧
          ‖(Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).1‖ ≤ M_q * max ‖z 0‖ ‖z 1‖ ∧
          (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).2 ∈ closedBall (0 : ℂ) 3) := by
  have hS3 := hStage3 Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
  have hPFS := hS3.1.1 true
  have hAtlas := hData.2.2.2.2.1
  set K_box : Set (Fin 3 → ℂ) := {z : Fin 3 → ℂ | ‖z 0‖ ≤ δ_O ∧ ‖z 1‖ ≤ δ_O ∧ z 2 ∈ K}
  have hKbox_comp : IsCompact K_box := by
    have hcomp_prod : IsCompact ((closedBall (0 : ℂ) δ_O ×ˢ closedBall (0 : ℂ) δ_O) ×ˢ K) :=
      ((isCompact_closedBall (0 : ℂ) δ_O).prod (isCompact_closedBall (0 : ℂ) δ_O)).prod hK
    have hmap_cont : Continuous (fun q : (ℂ × ℂ) × ℂ => (![q.1.1, q.1.2, q.2] : Fin 3 → ℂ)) :=
      continuous_pi (fun i => by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst
        · exact continuous_snd)
    have heq : K_box = (fun q : (ℂ × ℂ) × ℂ => (![q.1.1, q.1.2, q.2] : Fin 3 → ℂ)) ''
        ((closedBall (0 : ℂ) δ_O ×ˢ closedBall (0 : ℂ) δ_O) ×ˢ K) := by
      ext z; constructor
      · intro hz
        refine ⟨((z 0, z 1), z 2), ⟨⟨mem_closedBall_zero_iff.mpr hz.1,
          mem_closedBall_zero_iff.mpr hz.2.1⟩, hz.2.2⟩, ?_⟩
        funext i; fin_cases i <;> rfl
      · rintro ⟨⟨⟨u, v⟩, w⟩, ⟨⟨hu, hv⟩, hw⟩, rfl⟩
        exact ⟨mem_closedBall_zero_iff.mp hu, mem_closedBall_zero_iff.mp hv, hw⟩
    rw [heq]
    exact hcomp_prod.image hmap_cont
  have hKbox_sub : K_box ⊆ O false true := fun z hz => hδO z hz.1 hz.2.1 hz.2.2
  have hφ_an : AnalyticOnNhd ℂ (φ false true) (O false true) := fun z hz =>
    AnalyticAt.pi (fun i => hOsgood (Fin 3 → ℂ) (O false true) _ (hAtlas.2.1 false true).1
      (fun w hw => (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt
        w (hAtlas.2.2.2.1 false true w hw)) z hz)
  have hlam_mem : ∀ z ∈ O false true, (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    intro z hz
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hz
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by
          rw [e5f_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e5f_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
  have hφ_mem : ∀ z ∈ O false true, φ false true z ∈ U true := fun z hz =>
    (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hz)
  set K_seg : Set ((Fin 3 → ℂ) × ℝ) := K_box ×ˢ Icc (0 : ℝ) 1
  have hKseg_comp : IsCompact K_seg := hKbox_comp.prod isCompact_Icc
  have hpair_cont : ContinuousOn (fun q : (Fin 3 → ℂ) × ℝ =>
      ((q.2 : ℂ) • (![q.1 0, q.1 1] : Fin 2 → ℂ), φ false true q.1)) K_seg := by
    have h1 : Continuous (fun q : (Fin 3 → ℂ) × ℝ => (q.2 : ℂ) • (![q.1 0, q.1 1] : Fin 2 → ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_snd).smul
        (continuous_pi (fun i => by
          fin_cases i
          · change Continuous (fun q : (Fin 3 → ℂ) × ℝ => q.1 0)
            exact (continuous_apply (0 : Fin 3)).comp continuous_fst
          · change Continuous (fun q : (Fin 3 → ℂ) × ℝ => q.1 1)
            exact (continuous_apply (1 : Fin 3)).comp continuous_fst))
    have h2 : ContinuousOn (fun q : (Fin 3 → ℂ) × ℝ => φ false true q.1) K_seg :=
      hφ_an.continuousOn.comp continuous_fst.continuousOn (fun q hq => hKbox_sub hq.1)
    exact h1.continuousOn.prodMk h2
  set K_Γ : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    (fun q : (Fin 3 → ℂ) × ℝ => ((q.2 : ℂ) • (![q.1 0, q.1 1] : Fin 2 → ℂ), φ false true q.1)) '' K_seg
  have hKΓ_comp : IsCompact K_Γ := hKseg_comp.image_of_continuousOn hpair_cont
  have hKΓ_sub : K_Γ ⊆ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U true := by
    rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    exact ⟨e5f_smul_mem_ball (hlam_mem z (hKbox_sub hz)) hs, hφ_mem z (hKbox_sub hz)⟩
  have hΓ1_an : AnalyticOnNhd ℂ (fun p : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ true p.1 p.2).1)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U true) := fun p hp =>
    e5f_analyticAt_comp ((hData.2.2.2.2.2.1 true).1 p hp)
      ((ContinuousLinearMap.fst ℂ Point ℂ).analyticAt (Γ true p.1 p.2))
  obtain ⟨LΓ0, hLΓ0⟩ := hKΓ_comp.exists_bound_of_continuousOn
    (fun p hp => (hΓ1_an p (hKΓ_sub hp)).fderiv.continuousAt.norm.continuousWithinAt)
  set L_Γ := max 1 LΓ0
  have hLΓ_pos : 0 < L_Γ := lt_of_lt_of_le one_pos (le_max_left 1 LΓ0)
  have hLΓ_le : ∀ p ∈ K_Γ, ‖fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ true q.1 q.2).1) p‖ ≤ L_Γ :=
    fun p hp => by have h := hLΓ0 p hp; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_right 1 LΓ0)
  obtain ⟨Lφ0, hLφ0⟩ := hKbox_comp.exists_bound_of_continuousOn
    (fun z hz => (hφ_an z (hKbox_sub hz)).fderiv.continuousAt.norm.continuousWithinAt)
  set L_φ := max 1 Lφ0
  have hLφ_pos : 0 < L_φ := lt_of_lt_of_le one_pos (le_max_left 1 Lφ0)
  have hLφ_le : ∀ z ∈ K_box, ‖fderiv ℂ (φ false true) z‖ ≤ L_φ :=
    fun z hz => by have h := hLφ0 z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_right 1 Lφ0)
  have htS_cont : ContinuousOn (fun p : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
      e1ParallelFactor6 g E Γ true p.1 p.2) K_Γ := fun p hp =>
    (hPFS.2.1 p (hKΓ_sub hp)).continuousAt.continuousWithinAt
  obtain ⟨CtS0, hCtS0⟩ := hKΓ_comp.exists_bound_of_continuousOn htS_cont
  set CtS := max 1 CtS0
  have hCtS_pos : 0 < CtS := lt_of_lt_of_le one_pos (le_max_left 1 CtS0)
  have hti_cont : ContinuousOn (fun p : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
      (e1ParallelFactor6 g E Γ true p.1 p.2)⁻¹) K_Γ := fun p hp =>
    ((hPFS.2.1 p (hKΓ_sub hp)).continuousAt.inv₀
      (hPFS.2.2.2 p.1 (hKΓ_sub hp).1 p.2 (hKΓ_sub hp).2).2.1).continuousWithinAt
  obtain ⟨Cti0, hCti0⟩ := hKΓ_comp.exists_bound_of_continuousOn hti_cont
  set Cti := max 1 Cti0
  have hCti_pos : 0 < Cti := lt_of_lt_of_le one_pos (le_max_left 1 Cti0)
  have hinv_cont : ContinuousOn (fun w : ℂ => w⁻¹) K := fun w hw =>
    (continuousAt_inv₀ (by intro h0; have := (hKsub hw).1; rw [h0, norm_zero] at this; norm_num at this)).continuousWithinAt
  obtain ⟨Cz0, hCz0⟩ := hK.exists_bound_of_continuousOn hinv_cont
  set Cz := max 1 Cz0
  set M_q : ℝ := L_Γ * L_φ
  have hMq_ge1 : 1 ≤ M_q := one_le_mul_of_one_le_of_one_le (le_max_left 1 LΓ0) (le_max_left 1 Lφ0)
  refine ⟨CtS, Cti, Cz, M_q, hCtS_pos, hCti_pos, le_max_left 1 Cz0, hMq_ge1,
    fun w hw => (hCz0 w hw).trans (le_max_right 1 Cz0), ?_⟩
  intro z hz0 hz1 hz2
  have hz_box : z ∈ K_box := ⟨hz0, hz1, hz2⟩
  have hp_KΓ1 : ((![z 0, z 1] : Fin 2 → ℂ), φ false true z) ∈ K_Γ :=
    ⟨(z, 1), ⟨hz_box, right_mem_Icc.mpr zero_le_one⟩, by simp⟩
  refine ⟨(hCtS0 _ hp_KΓ1).trans (le_max_right 1 CtS0), fun s hs => ?_⟩
  have hp_KΓ : ((s : ℂ) • ![z 0, z 1], φ false true z) ∈ K_Γ := ⟨(z, s), ⟨hz_box, hs⟩, rfl⟩
  refine ⟨(hCti0 _ hp_KΓ).trans (le_max_right 1 Cti0), ?_, ?_⟩
  · set ρ_z : ℝ := max ‖z 0‖ ‖z 1‖
    have hρz_nn : 0 ≤ ρ_z := le_max_of_le_left (norm_nonneg _)
    set g_s : (Fin 3 → ℂ) → Point := fun w => (Γ true ((s : ℂ) • ![w 0, w 1]) (φ false true w)).1
    have hgs_an : AnalyticOnNhd ℂ g_s (O false true) := fun w hw => by
      have hlam_an : AnalyticAt ℂ (fun u : Fin 3 → ℂ => (s : ℂ) • (![u 0, u 1] : Fin 2 → ℂ)) w :=
        AnalyticAt.pi (fun i => by
          fin_cases i
          · change AnalyticAt ℂ (fun u : Fin 3 → ℂ => (s : ℂ) * u 0) w
            exact analyticAt_const.fun_mul
              ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt w)
          · change AnalyticAt ℂ (fun u : Fin 3 → ℂ => (s : ℂ) * u 1) w
            exact analyticAt_const.fun_mul
              ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt w))
      have hpair_an := e5f_analyticAt_prodMk hlam_an (hφ_an w hw)
      exact e5f_analyticAt_comp hpair_an
        (hΓ1_an ((s : ℂ) • ![w 0, w 1], φ false true w)
          ⟨e5f_smul_mem_ball (hlam_mem w hw) hs, hφ_mem w hw⟩)
    set z₀ : Fin 3 → ℂ := ![0, 0, z 2]
    set dz : Fin 3 → ℂ := ![z 0, z 1, 0]
    have hz_eq : z₀ + dz = z := by funext i; fin_cases i <;> simp [z₀, dz]
    have hdz_norm : ‖dz‖ = ρ_z := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg hρz_nn]
        intro i; fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · simp [dz, hρz_nn]
      · exact max_le (norm_le_pi_norm dz 0) (norm_le_pi_norm dz 1)
    have hgs_z0 : g_s z₀ = 0 := by
      have hφ0 : φ false true z₀ = ![0, 0, (z 2)⁻¹] :=
        (hData.2.2.2.2.2.2.2.2.2.2 (z 2) (hKsub hz2).1 (hKsub hz2).2).2
      have hU_inv : (![0, 0, (z 2)⁻¹] : Fin 3 → ℂ) ∈ U true := by
        have hinv43 : (z 2)⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
          rw [mem_ball_zero_iff, norm_inv]
          have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) (hKsub hz2).1
          simpa only [inv_inv] using hlt
        exact (hData.2.2.2.2.2.2.2.2.2.1 true (z 2)⁻¹ hinv43).2
      have hlam0 : (![z₀ 0, z₀ 1] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
      simp only [g_s, hlam0, smul_zero, hφ0, ((hData.2.2.2.2.2.1 true).2.2.1 _ hU_inv).1]
      funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl
    have hseg_box : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) • dz ∈ K_box := fun t ht => by
      have ht_n : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      refine ⟨?_, ?_, ?_⟩
      · change ‖(0 : ℂ) + (t : ℂ) * z 0‖ ≤ δ_O
        rw [zero_add, norm_mul]
        exact (mul_le_mul ht_n hz_box.1 (norm_nonneg _) zero_le_one).trans (by linarith)
      · change ‖(0 : ℂ) + (t : ℂ) * z 1‖ ≤ δ_O
        rw [zero_add, norm_mul]
        exact (mul_le_mul ht_n hz_box.2.1 (norm_nonneg _) zero_le_one).trans (by linarith)
      · change (z 2 + (t : ℂ) * 0) ∈ K; simpa using hz2
    have hftc := e5f_ftc_norm_bound_line hgs_an (a := z₀) (v := dz) (M := M_q)
      (fun t ht => hKbox_sub (hseg_box t ht)) (fun t ht => ?_)
    · rw [hz_eq, hgs_z0, sub_zero, hdz_norm] at hftc
      exact hftc
    · set w := z₀ + (t : ℂ) • dz
      have hw_box : w ∈ K_box := hseg_box t ht
      have hw_O : w ∈ O false true := hKbox_sub hw_box
      have hp_KΓw : ((s : ℂ) • ![w 0, w 1], φ false true w) ∈ K_Γ := ⟨(w, s), ⟨hw_box, hs⟩, rfl⟩
      set L_lam : (Fin 3 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
        (s : ℂ) • ContinuousLinearMap.pi (fun i : Fin 2 =>
          ContinuousLinearMap.proj (⟨i.val, by omega⟩ : Fin 3))
      have hLlam_eq : ∀ u : Fin 3 → ℂ, L_lam u = (s : ℂ) • ![u 0, u 1] := fun u => by
        funext i; fin_cases i <;> rfl
      have hLlam_norm : ‖L_lam‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => ?_)
        rw [hLlam_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1, one_mul]
        have h1 : ‖(![u 0, u 1] : Fin 2 → ℂ)‖ ≤ ‖u‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
          intro i; fin_cases i <;> exact norm_le_pi_norm u _
        exact (mul_le_mul hs.2 h1 (norm_nonneg _) zero_le_one).trans (by linarith)
      have hpair_hd : HasFDerivAt (fun u : Fin 3 → ℂ => ((s : ℂ) • ![u 0, u 1], φ false true u))
          (L_lam.prod (fderiv ℂ (φ false true) w)) w := by
        have h1 : HasFDerivAt (fun u : Fin 3 → ℂ => (s : ℂ) • ![u 0, u 1]) L_lam w := by
          have heq : (fun u : Fin 3 → ℂ => (s : ℂ) • ![u 0, u 1]) = ⇑L_lam := funext (fun u => (hLlam_eq u).symm)
          rw [heq]; exact L_lam.hasFDerivAt
        exact h1.prodMk (hφ_an w hw_O).differentiableAt.hasFDerivAt
      have hcomp := e5f_hasFDerivAt_comp hpair_hd
        (hΓ1_an ((s : ℂ) • ![w 0, w 1], φ false true w) (hKΓ_sub hp_KΓw)).differentiableAt.hasFDerivAt
      rw [hcomp.fderiv]
      have hprod_op : ‖L_lam.prod (fderiv ℂ (φ false true) w)‖ ≤ L_φ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hLφ_pos) (fun u => ?_)
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le
          ((ContinuousLinearMap.le_opNorm L_lam u).trans
            (mul_le_mul_of_nonneg_right (hLlam_norm.trans (le_max_left 1 Lφ0)) (norm_nonneg u)))
          ((ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right (hLφ_le w hw_box) (norm_nonneg u)))
      calc ‖(fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ true q.1 q.2).1)
              ((s : ℂ) • ![w 0, w 1], φ false true w)).comp
            (L_lam.prod (fderiv ℂ (φ false true) w))‖
          ≤ ‖fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ true q.1 q.2).1)
              ((s : ℂ) • ![w 0, w 1], φ false true w)‖ *
            ‖L_lam.prod (fderiv ℂ (φ false true) w)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L_Γ * L_φ := mul_le_mul (hLΓ_le _ hp_KΓw) hprod_op (norm_nonneg _) (le_of_lt hLΓ_pos)
        _ = M_q := rfl
  · have h2 := mem_ball_zero_iff.mp
      ((hData.2.2.2.2.2.1 true).2.2.2.1 (φ false true z) (hKΓ_sub hp_KΓ).2 _ (hKΓ_sub hp_KΓ).1).2.1
    exact mem_closedBall_zero_iff.mpr (by linarith)

private theorem e5f_clause1_KZ_van (hStage2 : T_e_1_complete_fiber_splitting)
    (hStage3 : T_e_1_penrose_inverse)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ)
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ)
    (hψ_van : e1FieldVanishes n ψ) :
    e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
      (e1PenroseInverse g E φ Γ ψ) := by
  have hS3 := hStage3 Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
  have hAtlas := hData.2.2.2.2.1
  intro K hK hKsub
  have hKz_an : AnalyticOnNhd ℂ (e1PenroseInverse g E φ Γ ψ) (O false true) :=
    (hS3.2.2.1.2.1 ρ' ψ hR₀ρ' hρ' hψ).1
  have hK_axis : ∀ ζ ∈ K, (![0, 0, ζ] : Fin 3 → ℂ) ∈ O false true := fun ζ hζ =>
    (hData.2.2.2.2.2.2.2.2.2.2 ζ (hKsub hζ).1 (hKsub hζ).2).1
  obtain ⟨δ_O, hδO_pos, hδO⟩ := e5f_exists_tube_compact (hAtlas.2.1 false true).1 hK hK_axis
  cases n with
  | zero =>
    set K_box : Set (Fin 3 → ℂ) := {z : Fin 3 → ℂ | ‖z 0‖ ≤ δ_O ∧ ‖z 1‖ ≤ δ_O ∧ z 2 ∈ K}
    have hKbox_comp : IsCompact K_box := by
      have hcomp_prod : IsCompact ((closedBall (0 : ℂ) δ_O ×ˢ closedBall (0 : ℂ) δ_O) ×ˢ K) :=
        ((isCompact_closedBall (0 : ℂ) δ_O).prod (isCompact_closedBall (0 : ℂ) δ_O)).prod hK
      have hmap_cont : Continuous (fun q : (ℂ × ℂ) × ℂ => (![q.1.1, q.1.2, q.2] : Fin 3 → ℂ)) :=
        continuous_pi (fun i => by
          fin_cases i
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd)
      have heq : K_box = (fun q : (ℂ × ℂ) × ℂ => (![q.1.1, q.1.2, q.2] : Fin 3 → ℂ)) ''
          ((closedBall (0 : ℂ) δ_O ×ˢ closedBall (0 : ℂ) δ_O) ×ˢ K) := by
        ext z; constructor
        · intro hz
          refine ⟨((z 0, z 1), z 2), ⟨⟨mem_closedBall_zero_iff.mpr hz.1,
            mem_closedBall_zero_iff.mpr hz.2.1⟩, hz.2.2⟩, ?_⟩
          funext i; fin_cases i <;> rfl
        · rintro ⟨⟨⟨u, v⟩, w⟩, ⟨⟨hu, hv⟩, hw⟩, rfl⟩
          exact ⟨mem_closedBall_zero_iff.mp hu, mem_closedBall_zero_iff.mp hv, hw⟩
      rw [heq]; exact hcomp_prod.image hmap_cont
    obtain ⟨C, hC⟩ := hKbox_comp.exists_bound_of_continuousOn
      (hKz_an.continuousOn.mono (fun z hz => hδO z hz.1 hz.2.1 hz.2.2))
    refine ⟨C, δ_O, hδO_pos, fun z hz0 hz1 hz2 => ?_⟩
    simpa only [pow_zero, mul_one] using hC z ⟨le_of_lt hz0, le_of_lt hz1, hz2⟩
  | succ m =>
    obtain ⟨C₀, C_split, r_v, hC₀_nn, hCsplit_nn, hrv_pos, _, hψ_unif, hsplit_pt⟩ :=
      e5f_clause1_split_pointwise hStage2 hIntFDeriv hOsgood hg hE hR₀ hData m ρ' ψ hR₀ρ' hψ hψ_van
    obtain ⟨CtS, Cti, Cz, M_q, hCtS_pos, hCti_pos, hCz_ge1, hMq_ge1, hCz_le, hγ⟩ :=
      e5f_clause1_gamma_lip hStage3 hOsgood hg hE hR₀ hData hK hKsub hδO
    have hMq_pos : 0 < M_q := lt_of_lt_of_le one_pos hMq_ge1
    set δ : ℝ := min δ_O (r_v / (2 * M_q))
    have hδ_pos : 0 < δ := lt_min hδO_pos (by positivity)
    refine ⟨5 * Cz ^ 5 * C₀ + Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m)), δ, hδ_pos, ?_⟩
    intro z hz0 hz1 hz2
    set ρ_z : ℝ := max ‖z 0‖ ‖z 1‖
    have hρz_lt : ρ_z < δ := max_lt hz0 hz1
    have hρz_nn : 0 ≤ ρ_z := le_max_of_le_left (norm_nonneg _)
    have hz0_O : ‖z 0‖ ≤ δ_O := (le_of_lt hz0).trans (min_le_left _ _)
    have hz1_O : ‖z 1‖ ≤ δ_O := (le_of_lt hz1).trans (min_le_left _ _)
    have hγz := hγ z hz0_O hz1_O hz2
    have hMq_ρz : M_q * ρ_z < r_v := by
      have h1 : ρ_z < r_v / (2 * M_q) := hρz_lt.trans_le (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_left h1 hMq_pos
      have hMq_ne : M_q ≠ 0 := ne_of_gt hMq_pos
      have heq : M_q * (r_v / (2 * M_q)) = r_v / 2 := by
        rw [mul_div_assoc', show (2 * M_q : ℝ) = M_q * 2 by ring, mul_div_mul_left _ _ hMq_ne]
      linarith
    have hCz_z : ‖(z 2)⁻¹‖ ≤ Cz := hCz_le (z 2) hz2
    have hsec_norm : ‖(e1AlphaSection false z).1‖ ≤ ρ_z := by
      rw [pi_norm_le_iff_of_nonneg hρz_nn]
      intro idx; rcases idx with ⟨A, A'⟩
      fin_cases A <;> fin_cases A'
      · exact le_max_left _ _
      · simp [e1AlphaSection, e1AlphaMkPoint, hρz_nn]
      · exact le_max_right _ _
      · simp [e1AlphaSection, e1AlphaMkPoint, hρz_nn]
    have hsec_in : (e1AlphaSection false z).1 ∈ ball (0 : Point) r_v :=
      mem_ball_zero_iff.mpr (hsec_norm.trans_lt (by nlinarith))
    have hfive_le : ‖e1FiveTermLift ψ (e1AlphaSection false z)‖ ≤ 5 * Cz ^ 5 * C₀ * ρ_z ^ (m + 1) := by
      unfold e1FiveTermLift
      calc ‖∑ j : Fin 5, e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖
          ≤ ∑ j : Fin 5, ‖e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin 5, (C₀ * ρ_z ^ (m + 1)) * Cz ^ 5 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [norm_mul]
            have hcomp : ‖e1FieldComp ψ j (e1AlphaSection false z).1‖ ≤ C₀ * ρ_z ^ (m + 1) :=
              (hψ_unif _ hsec_in _).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsec_norm _) hC₀_nn)
            have hpow : ‖(z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ ≤ Cz ^ 5 := by
              have heq : (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [heq, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
              exact (pow_le_pow_left₀ (norm_nonneg _) hCz_z _).trans
                (pow_le_pow_right₀ hCz_ge1 (Nat.succ_le_of_lt j.isLt))
            exact mul_le_mul hcomp hpow (norm_nonneg _) (by positivity)
        _ = 5 * Cz ^ 5 * C₀ * ρ_z ^ (m + 1) := by simp; ring
    have hu_le : ‖(z 2) ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
        Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m)) * ρ_z ^ (m + 1) := by
      have hpow6 : ‖(z 2) ^ (-6 : ℤ)‖ ≤ Cz ^ 6 := by
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, norm_inv, norm_pow,
          ← inv_pow, ← norm_inv]
        exact pow_le_pow_left₀ (norm_nonneg _) hCz_z 6
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖(e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹ *
            ((![z 0, z 1] : Fin 2 → ℂ) 0 * e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
              (![z 0, z 1] : Fin 2 → ℂ) 1 * e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)))‖ ≤
          2 * Cti * C_split * M_q ^ m * ρ_z ^ (m + 1) := by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hγs := hγz.2 s (Set.Ioc_subset_Icc_self hs)
        have hq1_le : ‖(Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).1‖ ≤ M_q * ρ_z := hγs.2.1
        have hq1_lt : (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).1 ∈ ball (0 : Point) r_v :=
          mem_ball_zero_iff.mpr (hq1_le.trans_lt hMq_ρz)
        have hq_Kq : Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z) ∈
            closedBall (0 : Point) r_v ×ˢ closedBall (0 : ℂ) 3 :=
          ⟨mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp hq1_lt)), hγs.2.2⟩
        have hk_le : ∀ A : SpinIndex,
            ‖e1SplitNorm g E ψ true A (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤
              C_split * M_q ^ m * ρ_z ^ m := fun A => by
          have h1 := hsplit_pt _ hq_Kq hq1_lt A
          have h2 := pow_le_pow_left₀ (norm_nonneg _) hq1_le m
          rw [mul_pow] at h2
          calc _ ≤ C_split * ‖(Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).1‖ ^ m := h1
            _ ≤ C_split * (M_q ^ m * ρ_z ^ m) := mul_le_mul_of_nonneg_left h2 hCsplit_nn
            _ = C_split * M_q ^ m * ρ_z ^ m := by ring
        have hsum_le : ‖(![z 0, z 1] : Fin 2 → ℂ) 0 *
              e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            (![z 0, z 1] : Fin 2 → ℂ) 1 *
              e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤
            2 * C_split * M_q ^ m * ρ_z ^ (m + 1) := by
          change ‖z 0 * e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            z 1 * e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤ _
          have h0 : ‖z 0 * e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤
              ρ_z * (C_split * M_q ^ m * ρ_z ^ m) := by
            rw [norm_mul]; exact mul_le_mul (le_max_left _ _) (hk_le 0) (norm_nonneg _) hρz_nn
          have h1 : ‖z 1 * e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤
              ρ_z * (C_split * M_q ^ m * ρ_z ^ m) := by
            rw [norm_mul]; exact mul_le_mul (le_max_right _ _) (hk_le 1) (norm_nonneg _) hρz_nn
          have htri : ‖z 0 * e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
              z 1 * e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))‖ ≤
              2 * (ρ_z * (C_split * M_q ^ m * ρ_z ^ m)) :=
            (norm_add_le _ _).trans (by linarith)
          rw [pow_succ']
          have heq : 2 * (ρ_z * (C_split * M_q ^ m * ρ_z ^ m)) =
              2 * C_split * M_q ^ m * (ρ_z * ρ_z ^ m) := by ring
          linarith
        rw [norm_mul]
        have hm := mul_le_mul hγs.1 hsum_le (norm_nonneg _) (le_of_lt hCti_pos)
        have heq : Cti * (2 * C_split * M_q ^ m * ρ_z ^ (m + 1)) =
            2 * Cti * C_split * M_q ^ m * ρ_z ^ (m + 1) := by ring
        linarith
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simp only [sub_zero, abs_one, mul_one] at hint
      unfold e1RadialPrimitive
      rw [norm_mul, norm_mul]
      have hm1 := mul_le_mul hγz.1 hint (norm_nonneg _) (le_of_lt hCtS_pos)
      have hm2 := mul_le_mul hpow6 hm1 (by positivity) (by positivity)
      have heq : Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m * ρ_z ^ (m + 1))) =
          Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m)) * ρ_z ^ (m + 1) := by ring
      linarith
    unfold e1PenroseInverse
    have hsum_eq : 5 * Cz ^ 5 * C₀ * ρ_z ^ (m + 1) +
        Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m)) * ρ_z ^ (m + 1) =
        (5 * Cz ^ 5 * C₀ + Cz ^ 6 * (CtS * (2 * Cti * C_split * M_q ^ m))) * ρ_z ^ (m + 1) := by ring
    exact (norm_sub_le _ _).trans (by linarith)

private theorem e5f_clause1_filtration (hStage2 : T_e_1_complete_fiber_splitting)
    (hStage3 : T_e_1_penrose_inverse)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      e1FieldVanishes n (e1CurvedContour2Chart g E H Γ b)) ∧
    (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
      e1FieldVanishes n ψ →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (e1PenroseInverse g E φ Γ ψ)) ∧
    (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ₁ → IsNegMasslessOn g E ρ' ψ₂ →
      e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
      e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (fun z => e1PenroseInverse g E φ Γ ψ₁ z - e1PenroseInverse g E φ Γ ψ₂ z)) ∧
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
        (e1CoboundaryCochain g E H Γ b a)) ∧
    (∀ (n : ℕ) (r_a : ℝ) (f : Point → ℂ), 0 < r_a → AnalyticOnNhd ℂ f (ball (0 : Point) r_a) →
      ((∀ k < n, iteratedFDeriv ℂ k f 0 = 0) → e1SpatialVanishes n f) ∧
      (e1SpatialVanishes n f → ∀ v : Point, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f (t • v)) 0 = 0)) ∧
    (∀ (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ), IsOpen S →
      (∀ ζ ∈ S, AnalyticAt ℂ f ![0, 0, ζ]) →
      e1LineNormalVanishesOn n S f →
      ∀ ζ ∈ S, ∀ w : Fin 2 → ℂ, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 = 0) := by
  have hS3 := hStage3 Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
  have hAtlas := hData.2.2.2.2.1
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨?_,
    fun n ρ' ψ hR₀ρ' hρ' hψ hψ_van =>
      e5f_clause1_KZ_van hStage2 hStage3 hIntFDeriv hOsgood hg hE hR₀ hData n ρ' ψ hR₀ρ' hρ' hψ hψ_van,
    ?_, ?_, ?_, ?_⟩
  · intro n b _ hb_van B
    have hsph_sub : sphere (0 : ℂ) 1 ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} := fun ζ hζ => by
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    obtain ⟨C_pb, r_pb, hrpb_pos, _, hCpb_nn, hpb_bd⟩ :=
      e5f_clause1_pullback_van hStage3 hg hE hR₀ hData n b (sphere (0 : ℂ) 1)
        (isCompact_sphere 0 1) hsph_sub hb_van
    refine ⟨C_pb, r_pb, hrpb_pos, fun x hx => ?_⟩
    unfold e1CurvedContour2Chart e1Spin4Contour
    rw [norm_mul, h2pi_norm]
    have hbound : ∀ ζ ∈ sphere (0 : ℂ) 1,
        ‖(∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1QuotientPullback g E H Γ b (x, ζ)‖ ≤
          C_pb * ‖x‖ ^ n := by
      intro ζ hζ
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hpi_norm : ‖∏ i : Fin 4, e1AlphaPiLow false ζ (B i)‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one (fun i _ => ?_)
        generalize B i = bi; fin_cases bi
        · simp [e1AlphaPiLow]
        · simpa [e1AlphaPiLow] using h1
      rw [norm_mul, hpi_norm, one_mul]
      exact hpb_bd x (ball_subset_closedBall hx) ζ hζ
    have hint := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hbound
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, 1), (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
            e1QuotientPullback g E H Γ b (x, ζ)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (C_pb * ‖x‖ ^ n)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_pb * ‖x‖ ^ n := by
          rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  · intro n ρ' ψ₁ ψ₂ hR₀ρ' hρ' hψ₁ hψ₂ hdiff_van K hK hKsub
    have hK_axis : ∀ ζ ∈ K, (![0, 0, ζ] : Fin 3 → ℂ) ∈ O false true := fun ζ hζ =>
      (hData.2.2.2.2.2.2.2.2.2.2 ζ (hKsub hζ).1 (hKsub hζ).2).1
    obtain ⟨δ_O, hδO_pos, hδO⟩ := e5f_exists_tube_compact (hAtlas.2.1 false true).1 hK hK_axis
    have hψ_sub : IsNegMasslessOn g E ρ' (fun x B => ψ₁ x B - ψ₂ x B) := by
      refine ⟨hψ₁.1, fun B x hx => (hψ₁.2.1 B x hx).fun_sub (hψ₂.2.1 B x hx),
        fun x hx B σ => by dsimp only; rw [hψ₁.2.2.1 x hx B σ, hψ₂.2.2.1 x hx B σ],
        fun x hx A B => ?_⟩
      have hlin_cov : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
          e1FrameCovDeriv g E (fun y C => ψ₁ y C - ψ₂ y C) x A A' B' =
            e1FrameCovDeriv g E ψ₁ x A A' B' - e1FrameCovDeriv g E ψ₂ x A A' B' := by
        intro A' B'
        dsimp only [e1FrameCovDeriv]
        have hd1 := (hψ₁.2.1 B' x hx).differentiableAt
        have hd2 := (hψ₂.2.1 B' x hx).differentiableAt
        have hfd := congrArg (fun L : Point →L[ℂ] ℂ => L (e1FrameVec E x A A')) (fderiv_fun_sub hd1 hd2)
        change fderiv ℂ (fun y => ψ₁ y B' - ψ₂ y B') x (e1FrameVec E x A A') =
          fderiv ℂ (fun y => ψ₁ y B') x (e1FrameVec E x A A') -
            fderiv ℂ (fun y => ψ₂ y B') x (e1FrameVec E x A A') at hfd
        rw [hfd]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      unfold e1MasslessDiv
      rw [hlin_cov, hlin_cov]
      have h1 := hψ₁.2.2.2 x hx A B
      have h2 := hψ₂.2.2.2 x hx A B
      unfold e1MasslessDiv at h1 h2
      linear_combination h1 - h2
    obtain ⟨C, δ₁, hδ₁_pos, hbd⟩ :=
      e5f_clause1_KZ_van hStage2 hStage3 hIntFDeriv hOsgood hg hE hR₀ hData (n + 1) ρ'
        (fun x B => ψ₁ x B - ψ₂ x B) hR₀ρ' hρ' hψ_sub hdiff_van K hK hKsub
    refine ⟨C, min δ_O δ₁, lt_min hδO_pos hδ₁_pos, ?_⟩
    intro z hz0 hz1 hz2
    have hzO : z ∈ O false true := hδO z ((le_of_lt hz0).trans (min_le_left _ _))
      ((le_of_lt hz1).trans (min_le_left _ _)) hz2
    have hlin := hS3.2.2.1.1 ρ' 1 (-1) ψ₁ ψ₂ hR₀ρ' hρ' hψ₁ hψ₂ z hzO
    have heq_fn : (fun x B => (1 : ℂ) * ψ₁ x B + (-1 : ℂ) * ψ₂ x B) = fun x B => ψ₁ x B - ψ₂ x B := by
      funext x B; ring
    rw [heq_fn, one_mul, neg_one_mul, ← sub_eq_add_neg] at hlin
    dsimp only
    rw [← hlin]
    exact hbd z (hz0.trans_le (min_le_right _ _)) (hz1.trans_le (min_le_right _ _)) hz2
  · intro n b _ hb_van a K hK hKsub
    set K_circ : Set ℂ := if a then sphere (0 : ℂ) (5 / 6 : ℝ) else sphere (0 : ℂ) (6 / 5 : ℝ)
    have hKcirc_comp : IsCompact K_circ := by cases a <;> exact isCompact_sphere 0 _
    have hKcirc_sub : K_circ ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} := fun w hw => by
      cases a
      · simp only [K_circ, Bool.false_eq_true, ↓reduceIte] at hw
        have h1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
      · simp only [K_circ, ↓reduceIte] at hw
        have h1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    obtain ⟨C_pb, r_pb, hrpb_pos, _, hCpb_nn, hpb_bd⟩ :=
      e5f_clause1_pullback_van hStage3 hg hE hR₀ hData n b K_circ hKcirc_comp hKcirc_sub hb_van
    refine ⟨12 * C_pb, r_pb, hrpb_pos, ?_⟩
    intro z hz0 hz1 hz2
    have hz2_lt : ‖z 2‖ < 11 / 10 := mem_ball_zero_iff.mp (hKsub hz2)
    set ρ_z : ℝ := max ‖z 0‖ ‖z 1‖
    have hρz_nn : 0 ≤ ρ_z := le_max_of_le_left (norm_nonneg _)
    set x := (e1AlphaSection a z).1
    have hx_norm : ‖x‖ ≤ ρ_z := by
      rw [pi_norm_le_iff_of_nonneg hρz_nn]
      intro idx; rcases idx with ⟨A, A'⟩
      cases a <;> fin_cases A <;> fin_cases A' <;>
        first | exact le_max_left _ _ | exact le_max_right _ _ | simp [x, e1AlphaSection, e1AlphaMkPoint, hρz_nn]
    have hx_cl : x ∈ closedBall (0 : Point) r_pb :=
      mem_closedBall_zero_iff.mpr (hx_norm.trans (le_of_lt (max_lt hz0 hz1)))
    have hF_le : ∀ w ∈ K_circ, ‖e1QuotientPullback g E H Γ b (x, w)‖ ≤ C_pb * ρ_z ^ n := fun w hw =>
      (hpb_bd x hx_cl w hw).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm n) hCpb_nn)
    unfold e1CoboundaryCochain
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, e1LaurentNorth]
      rw [norm_mul, norm_neg, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (6 / 5 : ℝ),
          ‖(w - z 2)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖ ≤ 10 * (C_pb * ρ_z ^ n) := by
        intro w hw
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        have hsub_ge : (1 / 10 : ℝ) ≤ ‖w - z 2‖ := by have := norm_sub_norm_le w (z 2); linarith
        have hinv_le : ‖(w - z 2)⁻¹‖ ≤ 10 := by
          rw [norm_inv]; have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 10) hsub_ge; linarith
        rw [norm_mul]
        exact mul_le_mul hinv_le (hF_le w hw) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 6 / 5) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)),
          (w - z 2)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖ ≤ 12 * C_pb * ρ_z ^ n
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)),
              (w - z 2)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (6 / 5 : ℝ) * (10 * (C_pb * ρ_z ^ n))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 12 * C_pb * ρ_z ^ n := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (6 / 5 * 10 * C_pb * ρ_z ^ n) * hpi_cancel
    · simp only [↓reduceIte, e1LaurentSouth]
      rw [norm_mul, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (5 / 6 : ℝ),
          ‖w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖ ≤
            12 * (C_pb * ρ_z ^ n) := by
        intro w hw
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        have hsub_ge : (1 / 12 : ℝ) ≤ ‖1 - z 2 * w‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (z 2 * w)
          rw [norm_one, norm_mul, hw1] at htri; linarith
        have hinv_le : ‖(1 - z 2 * w)⁻¹‖ ≤ 12 := by
          rw [norm_inv]; have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 12) hsub_ge; linarith
        have hpow_le : ‖w ^ (5 : ℕ)‖ ≤ 1 := by rw [norm_pow, hw1]; norm_num
        rw [norm_mul, norm_mul]
        have h1 : ‖w ^ (5 : ℕ)‖ * ‖(1 - z 2 * w)⁻¹‖ ≤ 1 * 12 :=
          mul_le_mul hpow_le hinv_le (norm_nonneg _) zero_le_one
        exact mul_le_mul (by linarith) (hF_le w hw) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 5 / 6) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)),
          w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖ ≤ 12 * C_pb * ρ_z ^ n
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)),
              w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * e1QuotientPullback g E H Γ b (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (5 / 6 : ℝ) * (12 * (C_pb * ρ_z ^ n))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 10 * (C_pb * ρ_z ^ n) := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (5 / 6 * 12 * C_pb * ρ_z ^ n) * hpi_cancel
        _ ≤ 12 * C_pb * ρ_z ^ n := by nlinarith [mul_nonneg hCpb_nn (pow_nonneg hρz_nn n)]
  · intro n r_a f hr_a hf
    refine ⟨fun hvan => e5f_iteratedFDeriv_zero_spatialVanishes hIntFDeriv hOsgood hr_a hf hvan, ?_⟩
    intro hvan v k hkn
    obtain ⟨C0, r_v, hrv_pos, hbd⟩ := hvan
    set C := max 0 C0
    have hline_an : AnalyticAt ℂ (fun t : ℂ => f (t • v)) 0 := by
      have hl : AnalyticAt ℂ (fun t : ℂ => t • v) 0 :=
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt 0
      have h0 : (0 : ℂ) • v ∈ ball (0 : Point) r_a := by simpa using hr_a
      exact e5f_analyticAt_comp hl (hf ((0 : ℂ) • v) h0)
    have hbd_1d : ∃ (C' r' : ℝ), 0 < r' ∧ ∀ t ∈ ball (0 : ℂ) r', ‖f (t • v)‖ ≤ C' * ‖t‖ ^ n := by
      refine ⟨C * ‖v‖ ^ n, r_v / (‖v‖ + 1), by positivity, fun t ht => ?_⟩
      have htv : t • v ∈ ball (0 : Point) r_v := by
        rw [mem_ball_zero_iff, norm_smul]
        have ht' : ‖t‖ < r_v / (‖v‖ + 1) := mem_ball_zero_iff.mp ht
        have hpos : 0 < ‖v‖ + 1 := by positivity
        have hm := (lt_div_iff₀ hpos).mp ht'
        nlinarith [norm_nonneg t]
      have h1 := hbd (t • v) htv
      rw [norm_smul, mul_pow] at h1
      calc ‖f (t • v)‖ ≤ C0 * (‖t‖ ^ n * ‖v‖ ^ n) := h1
        _ ≤ C * (‖t‖ ^ n * ‖v‖ ^ n) := mul_le_mul_of_nonneg_right (le_max_right 0 C0) (by positivity)
        _ = C * ‖v‖ ^ n * ‖t‖ ^ n := by ring
    obtain ⟨h, hh, hgh⟩ := e5f_bound_exists_pow_mul hIntFDeriv hOsgood n hline_an hbd_1d
    exact e5f_iteratedDeriv_pow_mul_zero k hkn hh hgh
  · intro n S f _ hf_an hvan ζ hζ w k hkn
    obtain ⟨C0, δ, hδ_pos, hbd⟩ := hvan {ζ} isCompact_singleton (Set.singleton_subset_iff.mpr hζ)
    set C := max 0 C0
    have hline_an : AnalyticAt ℂ (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 := by
      have hl : AnalyticAt ℂ (fun t : ℂ => (![t * w 0, t * w 1, ζ] : Fin 3 → ℂ)) 0 :=
        AnalyticAt.pi (fun i => by
          fin_cases i
          · change AnalyticAt ℂ (fun t : ℂ => t * w 0) 0
            exact (analyticAt_id (𝕜 := ℂ)).fun_mul analyticAt_const
          · change AnalyticAt ℂ (fun t : ℂ => t * w 1) 0
            exact (analyticAt_id (𝕜 := ℂ)).fun_mul analyticAt_const
          · change AnalyticAt ℂ (fun _ : ℂ => ζ) 0
            exact analyticAt_const)
      have h0 : (![(0 : ℂ) * w 0, (0 : ℂ) * w 1, ζ] : Fin 3 → ℂ) = ![0, 0, ζ] := by
        funext i; fin_cases i <;> simp
      exact e5f_analyticAt_comp hl (by rw [h0]; exact hf_an ζ hζ)
    set M_w := max ‖w 0‖ ‖w 1‖
    have hbd_1d : ∃ (C' r' : ℝ), 0 < r' ∧
        ∀ t ∈ ball (0 : ℂ) r', ‖f ![t * w 0, t * w 1, ζ]‖ ≤ C' * ‖t‖ ^ n := by
      refine ⟨C * M_w ^ n, δ / (M_w + 1), by positivity, fun t ht => ?_⟩
      have hMw_nn : 0 ≤ M_w := le_max_of_le_left (norm_nonneg _)
      have hpos : 0 < M_w + 1 := by linarith
      have ht' : ‖t‖ < δ / (M_w + 1) := mem_ball_zero_iff.mp ht
      have hm := (lt_div_iff₀ hpos).mp ht'
      have h0 : ‖t * w 0‖ < δ := by
        rw [norm_mul]
        have hle := mul_le_mul_of_nonneg_left (le_max_left ‖w 0‖ ‖w 1‖) (norm_nonneg t)
        nlinarith [norm_nonneg t]
      have h1 : ‖t * w 1‖ < δ := by
        rw [norm_mul]
        have hle := mul_le_mul_of_nonneg_left (le_max_right ‖w 0‖ ‖w 1‖) (norm_nonneg t)
        nlinarith [norm_nonneg t]
      have hbd_t := hbd ![t * w 0, t * w 1, ζ] h0 h1 (Set.mem_singleton ζ)
      have hmax : max ‖t * w 0‖ ‖t * w 1‖ = ‖t‖ * M_w := by
        rw [norm_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg t)]
      change ‖f ![t * w 0, t * w 1, ζ]‖ ≤ C0 * (max ‖t * w 0‖ ‖t * w 1‖) ^ n at hbd_t
      rw [hmax, mul_pow] at hbd_t
      calc ‖f ![t * w 0, t * w 1, ζ]‖ ≤ C0 * (‖t‖ ^ n * M_w ^ n) := hbd_t
        _ ≤ C * (‖t‖ ^ n * M_w ^ n) := mul_le_mul_of_nonneg_right (le_max_right 0 C0) (by positivity)
        _ = C * M_w ^ n * ‖t‖ ^ n := by ring
    obtain ⟨h, hh, hgh⟩ := e5f_bound_exists_pow_mul hIntFDeriv hOsgood n hline_an hbd_1d
    exact e5f_iteratedDeriv_pow_mul_zero k hkn hh hgh

/-! ### Part 3: Final Stage 4a theorem -/

theorem S_e_5_filtration_flat_v1
    (hStage2 : T_e_1_complete_fiber_splitting)
    (hStage3 : T_e_1_penrose_inverse)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood) :
    T_e_5_filtration_flat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
    exact e5f_clause1_filtration hStage2 hStage3 hIntFDeriv hOsgood Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
  · exact ⟨e5f_flat_markedNormalEinstein, e5f_flat_radialFrame, e5f_flat_shortLeafData,
      e5f_flat_holoShortLeafFamily, e5f_flat_parallel, e5f_flat_quotientLineTrans,
      e5f_flat_contour_eq_residue⟩
  · intro R r₀ f hr₀ hr₀R hf hzero
    exact e5f_identity_ball hIntFDeriv hOsgood hr₀ hr₀R hf hzero
  · intro f r R M₀ hrR hM₀ hf hbd
    exact e5f_cauchy_fderiv_bound hIntFDeriv hOsgood hrR hM₀ hf hbd

end ProjectiveTwistorEinsteinGerms.Cards
