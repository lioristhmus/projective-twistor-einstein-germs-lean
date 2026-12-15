module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_forms_joint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
import Mathlib.Tactic.Linarith
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open ActualCoordinateCalculus SpinConnectionAlgebra
open scoped BigOperators Matrix Topology

private theorem fam_hasFDerivAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {g' : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g g' x)
    {f : F → G} {f' : F →L[ℂ] G} (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (fun y => f (g y)) (f'.comp g') x := by
  have h : HasFDerivAt (f ∘ g) (f'.comp g') x := hf.comp x hg
  exact h

private theorem fam_analyticAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    {f : F → G} (hf : AnalyticAt ℂ f (g x)) :
    AnalyticAt ℂ (fun y => f (g y)) x := by
  have h : AnalyticAt ℂ (f ∘ g) x := hf.comp hg
  exact h

private theorem fam_analyticAt_prodMk {E F G : Type*}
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

private theorem fam_analyticAt_right {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun v => f (x, v)) y := by
  have hg : AnalyticAt ℂ (fun v : E₂ => (x, v)) y :=
    fam_analyticAt_prodMk analyticAt_const (analyticAt_id (𝕜 := ℂ))
  exact fam_analyticAt_comp hg hf

private theorem fam_alphaPiUp_eq (a : Bool) (ζ : ℂ) :
    alphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    alphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;> simp [alphaPiUp, alphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem fam_analyticAt_alphaPiUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (a : Bool) (B' : SpinIndex) :
    AnalyticAt ℂ (fun r => alphaPiUp a (f r) B') x := by
  have h0 : (fun r => alphaPiUp a (f r) B') =
      if a then (if B' = 0 then fun _ => (-1 : ℂ) else f)
      else (if B' = 0 then fun r => -f r else fun _ => (1 : ℂ)) := by
    funext r
    cases a <;> fin_cases B'
    · simpa using (fam_alphaPiUp_eq false (f r)).1
    · simpa using (fam_alphaPiUp_eq false (f r)).2
    · simpa using (fam_alphaPiUp_eq true (f r)).1
    · simpa using (fam_alphaPiUp_eq true (f r)).2
  rw [h0]
  split_ifs <;> first | exact analyticAt_const | exact hf | exact hf.fun_neg

private theorem fam_param_fderiv_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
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
  have hcomp := fam_hasFDerivAt_comp hinr (hF r hr).differentiableAt.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private theorem fam_param_coordPartial_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} {U : Set Point} (hW : IsOpen W) (hU : IsOpen U)
    {F : P × Point → ℂ} (hF : AnalyticOnNhd ℂ F (W ×ˢ U)) (m : Index) :
    AnalyticOnNhd ℂ (fun q : P × Point => coordPartial m (fun y => F (q.1, y)) q.2) (W ×ˢ U) := by
  intro q hq
  have hfd := fam_param_fderiv_analytic hW hU hF (Pi.single m (1 : ℂ)) q hq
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
    (fam_analyticAt_right (hF r hr)) (Pi.single m (1 : ℂ))).symm

private theorem fam_param_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * g x * E x = FixedTangent.metric) : (E x).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz] at h
  simp only [zero_mul, mul_zero] at h
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm

private theorem fam_param_primedSpinConn_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    (hW : IsOpen W)
    (hFam : ∀ p ∈ W, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) ρ (E p))
    (hg_an : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (hE_an : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) :
    (∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point => frameConnMatrix (g q.1) (E q.1) q.2 m i j)
      (W ×ˢ ball (0 : Point) ρ)) ∧
    (∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point => primedSpinConn (g q.1) (E q.1) q.2 m i j)
      (W ×ˢ ball (0 : Point) ρ)) := by
  have hFC_an : ∀ m i j, AnalyticOnNhd ℂ
      (fun q : P × Point => frameConnMatrix (g q.1) (E q.1) q.2 m i j) (W ×ˢ ball (0 : Point) ρ) := by
    intro m i j q hq
    have hme := (hFam q.1 hq.1).1
    have hrf := (hFam q.1 hq.1).2
    have hg_det : (g q.1 q.2).det ≠ 0 := (hme.2.2 q.2 hq.2).2.1
    have hE_det : (E q.1 q.2).det ≠ 0 := fam_param_frame_det_ne_zero (g q.1) (E q.1) q.2 (hrf.2 q.2 hq.2).2.1
    have hg_inv : ∀ a b, AnalyticAt ℂ (fun r : P × Point => (g r.1 r.2)⁻¹ a b) q := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun r : P × Point => g r.1 r.2)
        (fun r' c' => hg_an r' c' q hq) hg_det a b
    have hE_inv : ∀ a b, AnalyticAt ℂ (fun r : P × Point => (E r.1 r.2)⁻¹ a b) q := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun r : P × Point => E r.1 r.2)
        (fun r' c' => hE_an r' c' q hq) hE_det a b
    have hmf : ∀ a b c, AnalyticAt ℂ (fun r : P × Point => metricFirst (g r.1) r.2 a b c) q :=
      fun a b c => fam_param_coordPartial_analytic hW isOpen_ball (hg_an b c) a q hq
    have hlow : ∀ a b c, AnalyticAt ℂ (fun r : P × Point =>
        CoordinateCurvature.lowerConnection (metricFirst (g r.1) r.2) a b c) q := fun a b c => by
      unfold CoordinateCurvature.lowerConnection
      simp_rw [div_eq_mul_inv]
      exact (((hmf a b c).fun_add (hmf b a c)).fun_sub (hmf c a b)).fun_mul analyticAt_const
    have hconn : ∀ a b c, AnalyticAt ℂ (fun r : P × Point =>
        coordConnMatrix (g r.1) r.2 a b c) q := fun a b c => by
      unfold coordConnMatrix connection
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun d _ => ?_)
      exact (hg_inv b d).fun_mul (hlow a c d)
    have hmp : ∀ a b, AnalyticAt ℂ (fun r : P × Point =>
        ActualMatrixGaugeCurvature.matrixPartial m (E r.1) r.2 a b) q :=
      fun a b => fam_param_coordPartial_analytic hW isOpen_ball (hE_an a b) m q hq
    unfold frameConnMatrix
    simp only [Matrix.mul_apply, Matrix.add_apply]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun k _ => ?_)
    have hsum_k : AnalyticAt ℂ (fun r : P × Point =>
        ∑ l : Index, coordConnMatrix (g r.1) r.2 m k l * E r.1 r.2 l j) q := by
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun l _ => ?_)
      exact (hconn m k l).fun_mul (hE_an l j q hq)
    exact (hE_inv i k).fun_mul ((hmp k j).fun_add hsum_k)
  refine ⟨hFC_an, fun m i j q hq => ?_⟩
  unfold primedSpinConn SpinConnectionAlgebra.beta
  refine analyticAt_const.fun_mul ?_
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun c _ => ?_)
  exact hFC_an m (c, i) (c, j) q hq

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {W K : Set P} {ρ : ℝ} {E : P → Point → Matrix Index Index ℂ}

private theorem fam_space_minor
    (hE_an : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (a : Bool) (q : P × (Point × ℂ)) (hq_ρ : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ) :
    (∀ C idx, AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaSpaceVec (E r.1) a C r.2 idx) q) ∧
    (∀ u v, AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaFreeMinor (E r.1) a r.2 u v) q) := by
  have hvec_an : ∀ C idx,
      AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaSpaceVec (E r.1) a C r.2 idx) q := by
    intro C idx
    have hpx_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => (r.1, r.2.1)) q :=
      fam_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
        (fam_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_fst (𝕜 := ℂ) (p := q.2)))
    have hζ_an : AnalyticAt ℂ (fun r : P × (Point × ℂ) => r.2.2) q :=
      fam_analyticAt_comp (analyticAt_snd (𝕜 := ℂ) (p := q)) (analyticAt_snd (𝕜 := ℂ) (p := q.2))
    unfold alphaSpaceVec
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B _ => ?_)
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun B' _ => ?_)
    have h1 := fam_analyticAt_comp hpx_an (hE_an idx (B, B') (q.1, q.2.1) hq_ρ)
    by_cases hBC : B = C
    · subst hBC; simp only [↓reduceIte]; exact h1.fun_mul (fam_analyticAt_alphaPiUp hζ_an a B')
    · simp only [hBC, ↓reduceIte]; exact h1.fun_mul analyticAt_const
  refine ⟨hvec_an, fun u v => ?_⟩
  cases a
  · exact hvec_an v (u, 1)
  · exact hvec_an v (u, 0)

private abbrev dProj3 (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private def dAlphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun idx : Index =>
      if a then
        if idx.2 = 0 then 0
        else if idx.1 = 0 then dProj3 0
        else dProj3 1
      else
        if idx.2 = 0 then
          if idx.1 = 0 then dProj3 0
          else dProj3 1
        else 0)
    (dProj3 2)

private theorem dAlphaSectionCLM_apply (a : Bool) (z : Fin 3 → ℂ) :
    dAlphaSectionCLM a z = alphaSection a z := by
  apply Prod.ext
  · ext ⟨A, A'⟩
    cases a <;> fin_cases A <;> fin_cases A' <;>
      simp [dAlphaSectionCLM, alphaSection, alphaMkPoint]
  · cases a <;> rfl

private theorem d_alphaSectionVec_eq (a : Bool) (j : Fin 3) :
    alphaSectionVec a j = dAlphaSectionCLM a (Pi.single j 1) :=
  (dAlphaSectionCLM_apply a (Pi.single j 1)).symm

private theorem d_det5_section_false (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 1 * R₁ 3 - R₀ 3 * R₁ 1) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private theorem d_det5_section_true (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 0 * R₁ 2 - R₀ 2 * R₁ 0) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

private def dAKForm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) : ℂ :=
  alphaThreeForm h E a (alphaSection a z)
    (alphaSectionVec a 0) (alphaSectionVec a 1) (alphaSectionVec a 2)

private theorem d_ak_formula (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) :
    dAKForm h E a z = (if a then (1 : ℂ) else -1) * ((E (alphaSection a z).1)⁻¹).det *
      (alphaFreeMinor E a (alphaSection a z)).det := by
  unfold dAKForm alphaThreeForm
  cases a
  · have h0 : alphaVec5 (alphaSectionVec false 0) = ![1, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec false 1) = ![0, 0, 1, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec false 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv1 (w : Point × ℂ) : alphaVec5 w 1 = w.1 (0, 1) := rfl
    have hv3 (w : Point × ℂ) : alphaVec5 w 3 = w.1 (1, 1) := rfl
    rw [h0, h1, h2, d_det5_section_false, Matrix.det_fin_two]
    simp only [hv1, hv3, alphaFreeMinor, alphaFree, alphaV, alphaField, alphaHorizLift,
      Bool.false_eq_true, ↓reduceIte]
    ring
  · have h0 : alphaVec5 (alphaSectionVec true 0) = ![0, 1, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec true 1) = ![0, 0, 0, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec true 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv0 (w : Point × ℂ) : alphaVec5 w 0 = w.1 (0, 0) := rfl
    have hv2 (w : Point × ℂ) : alphaVec5 w 2 = w.1 (1, 0) := rfl
    rw [h0, h1, h2, d_det5_section_true, Matrix.det_fin_two]
    simp only [hv0, hv2, alphaFreeMinor, alphaFree, alphaU, alphaField, alphaHorizLift,
      ↓reduceIte]
    ring

private theorem chart_form_coefficients {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ} (hW : IsOpen W)
    (hData : ∀ p ∈ W, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) ρ (E p))
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (hE : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (a : Bool) (v : P × (Fin 3 → ℂ)) (hv : (v.1,(alphaSection a v.2).1) ∈ W ×ˢ ball (0 : Point) ρ) :
    (∀ j : Fin 3, AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) =>
      alphaThetaForm (g w.1) (E w.1) a (alphaSection a w.2) (alphaSectionVec a j)) v) ∧
    AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) => (if a then (1 : ℂ) else -1) *
      ((E w.1 (alphaSection a w.2).1)⁻¹).det * (alphaFreeMinor (E w.1) a (alphaSection a w.2)).det) v := by
  let q := (v.1,alphaSection a v.2)
  have hsec : AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) => alphaSection a w.2) v := by
    have he : alphaSection a = fun z => dAlphaSectionCLM a z :=
      funext (fun z => (dAlphaSectionCLM_apply a z).symm)
    rw [he]
    exact fam_analyticAt_comp analyticAt_snd ((dAlphaSectionCLM a).analyticAt _)
  have hpx : AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) => (w.1,(alphaSection a w.2).1)) v :=
    fam_analyticAt_prodMk analyticAt_fst (fam_analyticAt_comp hsec analyticAt_fst)
  have hζ : AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) => (alphaSection a w.2).2) v :=
    fam_analyticAt_comp hsec analyticAt_snd
  constructor
  · intro j
    have hB := (fam_param_primedSpinConn_analytic hW hData hg hE).2
    have hdir (i k : SpinIndex) : AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) =>
        primedSpinConnDir (g w.1) (E w.1) (alphaSection a w.2).1 (alphaSectionVec a j).1 i k) v := by
      unfold primedSpinConnDir
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
      exact analyticAt_const.fun_mul (fam_analyticAt_comp hpx (hB m i k (q.1,q.2.1) hv))
    unfold alphaThetaForm alphaSpinQuad
    refine analyticAt_const.fun_add ?_
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun i _ => ?_)
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun k _ => ?_)
    have hπ : AnalyticAt ℂ (fun w : P × (Fin 3 → ℂ) => alphaPiLow a (alphaSection a w.2).2 i) v := by
      unfold alphaPiLow
      split_ifs <;> first | exact analyticAt_const | exact hζ
    exact (hπ.fun_mul (hdir i k)).fun_mul (fam_analyticAt_alphaPiUp hζ a k)
  · have hdet := fam_param_frame_det_ne_zero (g q.1) (E q.1) q.2.1
      ((hData q.1 hv.1).2.2 q.2.1 hv.2).2.1
    have hi := AnalyticMatrixInverse.analyticAt_inverse_component (fun w : P × Point => E w.1 w.2)
      (fun i j => hE i j (q.1,q.2.1) hv) hdet
    have hd := AnalyticMatrixInverse.analyticAt_det (fun w : P × Point => (E w.1 w.2)⁻¹) hi
    have hm := AnalyticMatrixInverse.analyticAt_det
      (fun w : P × (Point × ℂ) => alphaFreeMinor (E w.1) a w.2)
      (fam_space_minor hE a q hv).2
    have hq := fam_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := v)) hsec
    exact (analyticAt_const.fun_mul (fam_analyticAt_comp hpx hd)).fun_mul (fam_analyticAt_comp hq hm)

theorem S_7_3_registered_forms_joint_v1_v1 (hPenrose : T_e_1_penrose_inverse) :
    T_7_3_registered_forms_joint_v1 := by
  intro P _ _ _ W K Λ g ρ E ψ Z hZ
  obtain ⟨V,R,s,t,r,M,Ψ,H,Γ,_,_,hVW,_,_,_,hRρ,_,_,_,_,_,_,hr,_,_,_,_,_,_,_,_,_,_,
    I,ε,U,O,hKI,hIV,_,_,hFam,hβ,hL,_,hA⟩ := hZ
  obtain ⟨hI,_,_,hU,hO,hD,hSky,hAnn,hg,hE,hφ,_,_⟩ := hFam
  refine ⟨I,U,O,hI,hKI,hIV.trans hVW,hU,hO,hSky,hAnn,?_,?_,hL,hβ,?_⟩
  · intro p hp
    obtain ⟨hU',hO',hφ',_⟩ := hA p hp
    rw [hU',hO',hφ']
    have hd := (hD p hp).2.2.2
    exact ⟨hd.1,hd.2.1,hd.2.2.1⟩
  · intro q hq
    apply (hφ q hq).congr
    filter_upwards [(hI.prod hO).mem_nhds hq] with w hw
    rw [(hA w.1 hw.1).2.2.1]
  intro a
  have hData := fun p hp => And.intro (hD p hp).1 (hD p hp).2.1
  have hcoeff : ∀ p ∈ I, ∀ z ∈ U a,
      (∀ j : Fin 3, (Z p).τ a z (Pi.single j 1) =
        alphaThetaForm (g p) (E p) a (alphaSection a z) (alphaSectionVec a j)) ∧
      (Z p).aK a z = (if a then (1 : ℂ) else -1) * ((E p (alphaSection a z).1)⁻¹).det *
        (alphaFreeMinor (E p) a (alphaSection a z)).det := by
    intro p hp z hz
    obtain ⟨hU',_,_,_,_,_,hN,_,hDesc,_⟩ := hA p hp
    have hE2 := hN.2.2.2.2.1
    have hz' : z ∈ (Z p).U a := by rw [hU']; exact (hD p hp).2.2.2.1 a hz
    have hs0 := (hE2.2.2.2.2.2.1 a).2.2.1 z hz'
    have hdH := ((hE2.2.2.2.2.2.1 a).2.1 (e1AlphaSection a z)
      ⟨hs0.2.1,hs0.2.2.1⟩).differentiableAt.hasFDerivAt
    have hId : id =ᶠ[𝓝 z] (fun w => H p a (dAlphaSectionCLM a w)) := by
      filter_upwards [(hE2.2.2.2.2.1.1 a).mem_nhds hz'] with w hw
      rw [dAlphaSectionCLM_apply]
      exact ((hE2.2.2.2.2.2.1 a).2.2.1 w hw).2.2.2.symm
    have hComp : (fderiv ℂ (H p a) (alphaSection a z)).comp (dAlphaSectionCLM a) =
        ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hd' : HasFDerivAt (H p a) (fderiv ℂ (H p a) (alphaSection a z)) (dAlphaSectionCLM a z) := by
        rw [dAlphaSectionCLM_apply]
        exact hdH
      exact ((hd'.comp z (dAlphaSectionCLM a).hasFDerivAt).congr_of_eventuallyEq hId).unique
        (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).hasFDerivAt
    have hv (j : Fin 3) : fderiv ℂ (H p a) (alphaSection a z) (alphaSectionVec a j) = Pi.single j 1 := by
      rw [d_alphaSectionVec_eq]
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single j 1)) hComp
    constructor
    · intro j
      have he : alphaThetaForm (g p) (E p) a (alphaSection a z) (alphaSectionVec a j) =
          (Z p).τ a z (fderiv ℂ (H p a) (alphaSection a z) (alphaSectionVec a j)) :=
        hN.2.2.2.2.2.2.2 a z hz' (alphaSectionVec a j)
      rw [hv] at he
      exact he.symm
    · have hPI := hPenrose (Λ p) (g p) ρ (E p) R (r/2) ε (Z p).U (Z p).O (Z p).φ
        (H p) (Γ p) hN.1 hN.2.1 hRρ hE2
      have hd := (hDesc a z hz' 0 (mem_ball_self hr)).2
        (alphaSectionVec a 0) (alphaSectionVec a 1) (alphaSectionVec a 2)
      have h0 : Γ p a 0 z = alphaSection a z := hs0.1
      have hmat : Matrix.of ![Pi.single (0 : Fin 3) (1 : ℂ),Pi.single 1 1,Pi.single 2 1] =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [((hPI.1.1 a).2.2.1 z hz').1,h0,hv,hv,hv,hmat,Matrix.det_one,one_pow,one_mul,mul_one] at hd
      exact hd.symm.trans (d_ak_formula (g p) (E p) a z)
  have hsection (q : P × (Fin 3 → ℂ)) (hq : q ∈ I ×ˢ U a) :
      (q.1,(alphaSection a q.2).1) ∈ I ×ˢ ball (0 : Point) ρ := by
    have he := (hD q.1 hq.1).2.2.1
    have hmem := ((he.2.2.2.2.2.1 a).2.2.1 q.2 ((hD q.1 hq.1).2.2.2.1 a hq.2)).2.1
    exact ⟨hq.1,ball_subset_ball (by linarith [he.2.2.2.1] : r/2 ≤ ρ) hmem⟩
  refine ⟨hcoeff,?_,?_⟩
  · intro j q hq
    apply ((chart_form_coefficients hI hData hg hE a q (hsection q hq)).1 j).congr
    filter_upwards [(hI.prod (hU a)).mem_nhds hq] with w hw
    exact (hcoeff w.1 hw.1 w.2 hw.2).1 j |>.symm
  · intro q hq
    apply (chart_form_coefficients hI hData hg hE a q (hsection q hq)).2.congr
    filter_upwards [(hI.prod (hU a)).mem_nhds hq] with w hw
    exact (hcoeff w.1 hw.1 w.2 hw.2).2.symm

end ProjectiveTwistorEinsteinGerms.Cards
