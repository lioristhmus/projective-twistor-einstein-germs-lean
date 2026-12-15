module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_uniform_alpha_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Common analytic parent for the alpha fields

We use the component calculations of the single-background proof and the parameter
calculus of E.5, with the metric and frame hypotheses alone. The marked free minors
are units on the entire central line. Two compact tube arguments preserve both
angular parents. Analytic uniqueness on the connected spatial-angular product then
extends the differential identities from the individual radii of Lemma 7.2.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open ActualCoordinateCalculus SpinConnectionAlgebra
open scoped BigOperators Matrix Topology

/-! Parameter differentiation, adapted from the E.5 component proof. -/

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

private theorem fam_minor_tube
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hρ : 0 < ρ)
    (hE0 : ∀ p ∈ W, E p 0 = 1)
    (hE_an : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) :
    ∃ (V : Set P) (R : ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < R ∧ R ≤ ρ ∧
      ∀ p ∈ V, ∀ (a : Bool) (z : Point × ℂ), z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor (E p) a z).det ≠ 0 := by
  let D : Set (P × (Point × ℂ)) :=
    {q | ∀ a, (alphaFreeMinor (E q.1) a q.2).det ≠ 0}
  have hD : K ×ˢ ({(0 : Point)} ×ˢ closedBall (0 : ℂ) 4) ⊆ interior D := by
    rintro ⟨p, x, ζ⟩ ⟨hp, hx, _⟩
    change x = 0 at hx
    subst x
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ q : P × (Point × ℂ) in 𝓝 (p, (0, ζ)), ∀ a, (alphaFreeMinor (E q.1) a q.2).det ≠ 0
    rw [eventually_all]
    intro a
    have hd : (alphaFreeMinor (E p) a (0, ζ)).det ≠ 0 := by
      cases a <;> simp [Matrix.det_fin_two, alphaFreeMinor, alphaSpaceVec, hE0 p (hKW hp),
        alphaFree, alphaU, alphaV, fam_alphaPiUp_eq]
    have hc := AnalyticMatrixInverse.analyticAt_det
      (fun q : P × (Point × ℂ) => alphaFreeMinor (E q.1) a q.2)
      (fam_space_minor hE_an a (p, (0, ζ)) ⟨hKW hp, mem_ball_self hρ⟩).2
    exact hc.continuousAt.eventually_ne hd
  obtain ⟨V, U, hV, hU, hKV, hU0, hVU⟩ := generalized_tube_lemma hK
    (isCompact_singleton.prod (isCompact_closedBall (0 : ℂ) 4)) isOpen_interior hD
  obtain ⟨B, A, hB, _, h0B, hA, hBA⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall (0 : ℂ) 4) hU hU0
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0B (mem_singleton (0 : Point))))
  refine ⟨V ∩ W, min s ρ, hV.inter hW, subset_inter hKV hKW, inter_subset_right,
    lt_min hs hρ, min_le_right _ _, ?_⟩
  intro p hp a z hx hζ
  have hz : z ∈ U := hBA ⟨hsB (ball_subset_ball (min_le_left _ _) hx), hA (ball_subset_closedBall hζ)⟩
  exact (interior_subset (hVU (show (p, z) ∈ V ×ˢ U from ⟨hp.1, hz⟩))) a

private theorem fam_normalized_analytic {g : P → MetricField}
    (hE_an : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (hB_an : ∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point => primedSpinConn (g q.1) (E q.1) q.2 m i j)
      (W ×ˢ ball (0 : Point) ρ))
    (a : Bool) (A : SpinIndex) (q : P × (Point × ℂ)) (hq : (q.1, q.2.1) ∈ W ×ˢ ball (0 : Point) ρ)
    (hdet : (alphaFreeMinor (E q.1) a q.2).det ≠ 0) :
    AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaFieldNorm (g r.1) (E r.1) a A r.2) q ∧
    AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaRelConn (g r.1) (E r.1) a A r.2) q := by
  have hpx : AnalyticAt ℂ (fun r : P × (Point × ℂ) => (r.1, r.2.1)) q :=
    fam_analyticAt_prodMk analyticAt_fst (fam_analyticAt_comp analyticAt_snd analyticAt_fst)
  have hζ : AnalyticAt ℂ (fun r : P × (Point × ℂ) => r.2.2) q :=
    fam_analyticAt_comp analyticAt_snd analyticAt_snd
  have hVM := fam_space_minor hE_an a q hq
  have hInv := AnalyticMatrixInverse.analyticAt_inverse_component
    (fun r : P × (Point × ℂ) => alphaFreeMinor (E r.1) a r.2) hVM.2 hdet
  have hBdir (v : P × (Point × ℂ) → Point)
      (hv : ∀ m, AnalyticAt ℂ (fun r => v r m) q) (i j : SpinIndex) :
      AnalyticAt ℂ (fun r : P × (Point × ℂ) =>
        primedSpinConnDir (g r.1) (E r.1) r.2.1 (v r) i j) q := by
    unfold primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset Index) (fun m _ => ?_)
    exact (hv m).fun_mul (fam_analyticAt_comp hpx (hB_an m i j (q.1, q.2.1) hq))
  have hL (C : SpinIndex) :
      AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaField (g r.1) (E r.1) a C r.2) q := by
    have hv : AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaSpaceVec (E r.1) a C r.2) q :=
      AnalyticAt.pi (hVM.1 C)
    unfold alphaField alphaHorizLift
    refine fam_analyticAt_prodMk hv (analyticAt_const.fun_mul ?_)
    unfold alphaSpinQuad
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun i _ => ?_)
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun j _ => ?_)
    have hπ : AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaPiLow a r.2.2 i) q := by
      unfold alphaPiLow
      split_ifs <;> first | exact analyticAt_const | exact hζ
    exact (hπ.fun_mul (hBdir (fun r => alphaSpaceVec (E r.1) a C r.2) (hVM.1 C) i j)).fun_mul
      (fam_analyticAt_alphaPiUp hζ a j)
  have hN : AnalyticAt ℂ (fun r : P × (Point × ℂ) => alphaFieldNorm (g r.1) (E r.1) a A r.2) q := by
    unfold alphaFieldNorm
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset SpinIndex) (fun C _ => ?_)
    exact (hInv C A).smul (hL C)
  refine ⟨hN, ?_⟩
  have hv (m : Index) :
      AnalyticAt ℂ (fun r : P × (Point × ℂ) => (alphaFieldNorm (g r.1) (E r.1) a A r.2).1 m) q :=
    (((ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt _).comp hN
  have hD := hBdir (fun r => (alphaFieldNorm (g r.1) (E r.1) a A r.2).1) hv
  unfold alphaRelConn alphaLineAlpha
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hD 1 1).fun_sub ((hD 1 0).fun_mul hζ)
  · simp only [↓reduceIte]
    exact (hD 0 0).fun_sub ((hD 0 1).fun_mul hζ)

/-! Pointwise free projection and horizontality, from the algebra of Lemma 7.2. -/

private theorem alphaSpinQuad_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  simp only [alphaSpinQuad, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem alphaSpinQuad_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  simp only [alphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  apply Finset.sum_congr rfl; intro B' _
  ring
private theorem alphaThetaForm_horizLift (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (v : Point) :
    alphaThetaForm g E a p (alphaHorizLift g E a p v) = 0 := by
  cases a <;> simp [alphaThetaForm, alphaHorizLift]

private theorem alphaThetaForm_add (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p w₁ w₂ : Point × ℂ) :
    alphaThetaForm g E a p (w₁ + w₂) =
      alphaThetaForm g E a p w₁ + alphaThetaForm g E a p w₂ := by
  have hB : primedSpinConnDir g E p.1 (w₁.1 + w₂.1) =
      primedSpinConnDir g E p.1 w₁.1 + primedSpinConnDir g E p.1 w₂.1 := by
    simp only [primedSpinConnDir, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  cases a <;> simp [alphaThetaForm, hB, alphaSpinQuad_add] <;> ring

private theorem alphaThetaForm_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (c : ℂ) (w : Point × ℂ) :
    alphaThetaForm g E a p (c • w) = c * alphaThetaForm g E a p w := by
  have hB : primedSpinConnDir g E p.1 (c • w.1) =
      c • primedSpinConnDir g E p.1 w.1 := by
    simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  cases a <;> simp [alphaThetaForm, hB, alphaSpinQuad_smul] <;> ring

private theorem alphaFieldNorm_free (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (hdet : (alphaFreeMinor E a p).det ≠ 0) (A : SpinIndex) :
    alphaFree a (alphaFieldNorm g E a A p).1 = Pi.single A 1 := by
  have hmul : alphaFreeMinor E a p * (alphaFreeMinor E a p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  funext B
  have hB := congrArg (fun M : SpinMatrix => M B A) hmul
  simp only [Matrix.mul_apply, Matrix.one_apply] at hB
  cases a
  · change (∑ C : SpinIndex, (alphaFreeMinor E false p)⁻¹ C A *
      alphaSpaceVec E false C p (B, 1)) = (Pi.single A (1 : ℂ) : SpinIndex → ℂ) B
    rw [Pi.single_apply]
    convert hB using 1
    apply Finset.sum_congr rfl; intro C _
    simp [alphaFreeMinor, alphaFree, alphaV]; ring
  · change (∑ C : SpinIndex, (alphaFreeMinor E true p)⁻¹ C A *
      alphaSpaceVec E true C p (B, 0)) = (Pi.single A (1 : ℂ) : SpinIndex → ℂ) B
    rw [Pi.single_apply]
    convert hB using 1
    apply Finset.sum_congr rfl; intro C _
    simp [alphaFreeMinor, alphaFree, alphaU]; ring

private theorem fam_apply_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Set (Point × ℂ)}
    {f : Point × ℂ → F} {X : Point × ℂ → Point × ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hX : AnalyticOnNhd ℂ X U) :
    AnalyticOnNhd ℂ (fun z => fderiv ℂ f z (X z)) U := by
  intro z hz
  have h := fam_analyticAt_prodMk (hf z hz).fderiv (hX z hz)
  exact fam_analyticAt_comp h
    ((ContinuousLinearMap.id ℂ ((Point × ℂ) →L[ℂ] F)).analyticAt_bilinear _)

/-- The identity principle is applied on each product of balls separately. No
connectedness of the parameter domain or uniform lower bound on the radii returned
by the individual integrability proofs is required. -/
private theorem fam_propagate {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Point × ℂ → F} {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hf : AnalyticOnNhd ℂ f (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))
    (hg : AnalyticOnNhd ℂ g (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))
    (he : ∀ z : Point × ℂ, z.1 ∈ ball (0 : Point) s → z.2 ∈ ball (0 : ℂ) 4 → f z = g z) :
    EqOn f g (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hconn : IsPreconnected (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4) :=
    ((convex_ball (0 : Point) R).prod (convex_ball (0 : ℂ) 4)).isPreconnected
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hconn
    (show ((0 : Point), (0 : ℂ)) ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 from
      ⟨mem_ball_self hR, mem_ball_self h4⟩)
  have hN : ball (0 : Point) s ×ˢ ball (0 : ℂ) 4 ∈ 𝓝 ((0 : Point), (0 : ℂ)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hs, mem_ball_self h4⟩
  filter_upwards [hN] with z hz using he z hz.1 hz.2

/-- Construct a common angular and spatial parent, then use the single-fiber identities
only as germs on that parent. -/
theorem S_e_2_uniform_alpha_family_v1_v1 (hInt : T_7_2_alpha_integrable) :
    T_e_2_uniform_alpha_family_v1 := by
  intro P _ _ _ W K Λ g ρ E hW hK hKne hKW hFam hg_an hE_an
  obtain ⟨p₀, hp₀⟩ := hKne
  have hρ := (hFam p₀ (hKW hp₀)).1.1
  obtain ⟨V, R, hV, hKV, hVW, hR, hRρ, hdet⟩ :=
    fam_minor_tube hW hK hKW hρ (fun p hp => (hFam p hp).2.1.1) hE_an
  have hB := (fam_param_primedSpinConn_analytic (Λ := Λ) hW
    (fun p hp => ⟨(hFam p hp).1, (hFam p hp).2.1⟩) hg_an hE_an).2
  let D := ball (0 : Point) R ×ˢ ball (0 : ℂ) 4
  have hJoint (a : Bool) (A : SpinIndex) (q : P × (Point × ℂ)) (hq : q ∈ V ×ˢ D) :=
    fam_normalized_analytic hE_an hB a A q ⟨hVW hq.1, ball_subset_ball hRρ hq.2.1⟩
      (hdet q.1 hq.1 a q.2 hq.2.1 hq.2.2)
  refine ⟨V, R, hV, hKV, hVW, hR, hRρ, fun a A =>
    ⟨fun q hq => (hJoint a A q hq).1, fun q hq => (hJoint a A q hq).2⟩, ?_⟩
  intro p hp a z hx hζ
  have hX (A : SpinIndex) : AnalyticOnNhd ℂ (alphaFieldNorm (g p) (E p) a A) D :=
    fun y hy => fam_analyticAt_right (hJoint a A (p, y) ⟨hp, hy⟩).1
  have hL (A : SpinIndex) : AnalyticOnNhd ℂ (alphaRelConn (g p) (E p) a A) D :=
    fun y hy => fam_analyticAt_right (hJoint a A (p, y) ⟨hp, hy⟩).2
  obtain ⟨hN, hE, hPsi⟩ := hFam p (hVW hp)
  obtain ⟨-, -, -, -, -, s, hs, -, hGerm⟩ := hInt (Λ p) (g p) ρ (E p) hN hE hPsi
  have hd := hdet p hp a z hx hζ
  refine ⟨hd, fun A => ⟨hX A z ⟨hx, hζ⟩, alphaFieldNorm_free _ _ _ _ hd A, ?_⟩,
    ?_, fun A => hL A z ⟨hx, hζ⟩, ?_⟩
  · unfold alphaFieldNorm alphaField
    rw [Fin.sum_univ_two, alphaThetaForm_add, alphaThetaForm_smul, alphaThetaForm_smul,
      alphaThetaForm_horizLift, alphaThetaForm_horizLift]
    ring
  · unfold VectorField.lieBracket
    apply sub_eq_zero.mpr
    exact fam_propagate hR hs (fam_apply_deriv (hX 1) (hX 0)) (fam_apply_deriv (hX 0) (hX 1))
      (fun y hy hθ => sub_eq_zero.mp (hGerm a y hy hθ).2.2.1) ⟨hx, hζ⟩
  · exact fam_propagate hR hs (fam_apply_deriv (hL 1) (hX 0)) (fam_apply_deriv (hL 0) (hX 1))
      (fun y hy hθ => (hGerm a y hy hθ).2.2.2.2) ⟨hx, hζ⟩

end ProjectiveTwistorEinsteinGerms.Cards
