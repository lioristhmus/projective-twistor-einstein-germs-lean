module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_framed_connection_curvature
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus

/-!
# Solution for `T_7_1_framed_connection_curvature`

Proves the framed Levi-Civita connection, Lie bracket, primed spin curvature, algebraic symmetry,
and framed-to-coordinate Ricci/scalar curvature identities on `Metric.ball 0 r` for an analytic
symmetric metric `g` and analytic `g`-orthonormal frame `E`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator ActualCoordinateCalculus DirectionalDerivatives
open scoped Topology BigOperators Matrix

private lemma metric_det_ne_zero : (metric : Matrix Index Index ℂ).det ≠ 0 := by
  intro h0
  have h1 : (metric * metric).det = 1 := by rw [metric_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma dets_ne_zero_of_gram {G E : Matrix Index Index ℂ}
    (hGram : Eᵀ * G * E = metric) : G.det ≠ 0 ∧ E.det ≠ 0 := by
  have hd : E.det * G.det * E.det ≠ 0 := by
    have h := congrArg Matrix.det hGram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    rw [h]
    exact metric_det_ne_zero
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).2, (mul_ne_zero_iff.mp hd).2⟩

private lemma inverse_eq_frame_metricInverse {G E : Matrix Index Index ℂ}
    (hGram : Eᵀ * G * E = metric) :
    G⁻¹ = E * metricInverse * Eᵀ := by
  obtain ⟨hGd, hEd⟩ := dets_ne_zero_of_gram hGram
  have hETinvL : (Eᵀ)⁻¹ * Eᵀ = 1 :=
    Matrix.nonsing_inv_mul Eᵀ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hEd))
  have hGmul : G * (E * metricInverse * Eᵀ) = 1 := by
    have h1 : Eᵀ * (G * (E * metricInverse * Eᵀ)) = Eᵀ := by
      calc
        Eᵀ * (G * (E * metricInverse * Eᵀ))
          = (Eᵀ * G * E) * metricInverse * Eᵀ := by simp only [Matrix.mul_assoc]
        _ = metric * metricInverse * Eᵀ := by rw [hGram]
        _ = 1 * Eᵀ := by rw [metricInverse_eq_metric, metric_mul_self]
        _ = Eᵀ := Matrix.one_mul _
    calc
      G * (E * metricInverse * Eᵀ)
        = 1 * (G * (E * metricInverse * Eᵀ)) := (Matrix.one_mul _).symm
      _ = ((Eᵀ)⁻¹ * Eᵀ) * (G * (E * metricInverse * Eᵀ)) := by rw [hETinvL]
      _ = (Eᵀ)⁻¹ * (Eᵀ * (G * (E * metricInverse * Eᵀ))) := Matrix.mul_assoc _ _ _
      _ = (Eᵀ)⁻¹ * Eᵀ := by rw [h1]
      _ = 1 := hETinvL
  exact left_inv_eq_right_inv (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hGd)) hGmul

private lemma analyticAt_coordPartial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono fun y hy =>
      ActualSpinTaylor.coordPartial_eq_fderiv f y hy.differentiableAt a
  exact (analyticAt_directional hf (Pi.single a (1 : ℂ))).congr he.symm

private lemma coordPartial_commute_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he : ∀ c : Index, coordPartial c f =ᶠ[𝓝 x] directional (Pi.single c (1 : ℂ)) f := by
    intro c
    filter_upwards [hf.eventually_analyticAt] with y hy
    exact ActualSpinTaylor.coordPartial_eq_fderiv f y hy.differentiableAt c
  have hda : AnalyticAt ℂ (coordPartial a f) x := analyticAt_coordPartial hf a
  have hdb : AnalyticAt ℂ (coordPartial b f) x := analyticAt_coordPartial hf b
  rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x hdb.differentiableAt a,
    ActualSpinTaylor.coordPartial_eq_fderiv _ x hda.differentiableAt b]
  have hb := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a (1 : ℂ)))
    ((he b).fderiv_eq (𝕜 := ℂ))
  have ha := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single b (1 : ℂ)))
    ((he a).fderiv_eq (𝕜 := ℂ))
  exact hb.trans ((directional_commute hf (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))).trans ha.symm)

private lemma differentiableAt_matrix_mul {A B : Point → Matrix Index Index ℂ} {x : Point}
    (hA : ∀ i j, DifferentiableAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℂ (fun y => B y i j) x) (i j : Index) :
    DifferentiableAt ℂ (fun y => (A y * B y) i j) x := by
  change DifferentiableAt ℂ (fun y => ∑ k ∈ Finset.univ, A y i k * B y k j) x
  exact DifferentiableAt.fun_sum fun k _ => (hA i k).fun_mul (hB k j)

private lemma sum2_add (f g : Index → Index → ℂ) :
    (∑ a : Index, ∑ b : Index, (f a b + g a b)) =
      (∑ a : Index, ∑ b : Index, f a b) + ∑ a : Index, ∑ b : Index, g a b := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_add_distrib]

private lemma sum1_mul_sum1 (f g : Index → ℂ) :
    (∑ a : Index, f a) * (∑ b : Index, g b) = ∑ a : Index, ∑ b : Index, f a * g b := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]

private lemma tensorSum_comm (A B C D : SpinConnectionAlgebra.SpinMatrix) :
    SpinConnectionAlgebra.tensorSum A B * SpinConnectionAlgebra.tensorSum C D -
      SpinConnectionAlgebra.tensorSum C D * SpinConnectionAlgebra.tensorSum A B =
    SpinConnectionAlgebra.tensorSum (A * C - C * A) (B * D - D * B) := by
  ext i j
  rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.sub_apply, Matrix.mul_apply, SpinConnectionAlgebra.tensorSum,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private lemma traceFree_comm (A C : SpinConnectionAlgebra.SpinMatrix) :
    SpinConnectionAlgebra.TraceFree (A * C - C * A) := by
  unfold SpinConnectionAlgebra.TraceFree
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply]
  ring

private lemma beta_comm_of_etaSkew {M N : Matrix Index Index ℂ}
    (hM : SpinConnectionAlgebra.EtaSkew M) (hN : SpinConnectionAlgebra.EtaSkew N) :
    SpinConnectionAlgebra.beta (M * N - N * M) =
      SpinConnectionAlgebra.beta M * SpinConnectionAlgebra.beta N -
        SpinConnectionAlgebra.beta N * SpinConnectionAlgebra.beta M := by
  conv_lhs =>
    rw [SpinConnectionAlgebra.decomposition M hM, SpinConnectionAlgebra.decomposition N hN,
      tensorSum_comm]
  exact SpinConnectionAlgebra.beta_tensorSum _ _ (traceFree_comm _ _)

private lemma beta_linear_add (M N : Matrix Index Index ℂ) (p' q' : SpinIndex) :
    SpinConnectionAlgebra.beta (M + N) p' q' =
      SpinConnectionAlgebra.beta M p' q' + SpinConnectionAlgebra.beta N p' q' := by
  simp only [SpinConnectionAlgebra.beta, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

private lemma beta_linear_sub (M N : Matrix Index Index ℂ) (p' q' : SpinIndex) :
    SpinConnectionAlgebra.beta (M - N) p' q' =
      SpinConnectionAlgebra.beta M p' q' - SpinConnectionAlgebra.beta N p' q' := by
  simp only [SpinConnectionAlgebra.beta, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

private lemma beta_linear_smul (c : ℂ) (M : Matrix Index Index ℂ) (p' q' : SpinIndex) :
    SpinConnectionAlgebra.beta (c • M) p' q' = c * SpinConnectionAlgebra.beta M p' q' := by
  simp only [SpinConnectionAlgebra.beta, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma beta_linear_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix Index Index ℂ)
    (p' q' : SpinIndex) :
    SpinConnectionAlgebra.beta (∑ k ∈ s, F k) p' q' =
      ∑ k ∈ s, SpinConnectionAlgebra.beta (F k) p' q' := by
  simp only [SpinConnectionAlgebra.beta, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma framed_alg_symmetries (g : MetricField) (E : Point → Matrix Index Index ℂ) (r : ℝ)
    (hg : ∀ i j : Index, AnalyticOnNhd ℂ (fun x => g x i j) (Metric.ball (0 : Point) r))
    (hsym : ∀ x ∈ Metric.ball (0 : Point) r, ∀ i j : Index, g x i j = g x j i)
    (hGram : ∀ x ∈ Metric.ball (0 : Point) r, (E x)ᵀ * g x * E x = metric) :
    ∀ x ∈ Metric.ball (0 : Point) r, OrderZeroCurvature.IsAlgebraic (framedCurvature g E x) := by
  let B : Set Point := Metric.ball (0 : Point) r
  let I : MetricField := ordinaryMetricInverse g
  intro x hx
  have hdetx := dets_ne_zero_of_gram (hGram x hx)
  have hsymx : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) (fun y hy => hsym y hy)
  have hAlg := ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g x
    (fun i j => hg i j x hx) hdetx.1 hsymx
  have hR0 : ∀ a' b' c' d' : Index,
      ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) =
      curvature g I x a' b' c' d' := fun _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    unfold framedCurvature; simp_rw [hR0]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [hAlg.first_swap]; ring
  · intro a b c d
    unfold framedCurvature; simp_rw [hR0]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro c' _
    rw [hAlg.last_swap]; ring
  · intro a b c d
    unfold framedCurvature; simp_rw [hR0]
    have hsw22 : ∀ (F : Index → Index → Index → Index → ℂ),
        (∑ a', ∑ b', ∑ c', ∑ d', F a' b' c' d') = ∑ c', ∑ d', ∑ a', ∑ b', F a' b' c' d' := by
      intro F
      trans (∑ a', ∑ c', ∑ b', ∑ d', F a' b' c' d')
      · exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      trans (∑ c', ∑ a', ∑ b', ∑ d', F a' b' c' d')
      · exact Finset.sum_comm
      apply Finset.sum_congr rfl; intro c' _
      trans (∑ a', ∑ d', ∑ b', F a' b' c' d')
      · exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hsw22]
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    rw [hAlg.pair_swap]; ring
  · intro a b c d
    unfold framedCurvature; simp_rw [hR0]
    have hrot1 :
        (∑ a', ∑ b', ∑ c', ∑ d',
          curvature g I x a' b' c' d' * E x a' b * E x b' c * E x c' a * E x d' d) =
        ∑ a', ∑ b', ∑ c', ∑ d',
          curvature g I x b' c' a' d' * E x a' a * E x b' b * E x c' c * E x d' d := by
      trans (∑ a', ∑ c', ∑ b', ∑ d',
          curvature g I x a' b' c' d' * E x a' b * E x b' c * E x c' a * E x d' d)
      · exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _; ring
    have hrot2 :
        (∑ a', ∑ b', ∑ c', ∑ d',
          curvature g I x a' b' c' d' * E x a' c * E x b' a * E x c' b * E x d' d) =
        ∑ a', ∑ b', ∑ c', ∑ d',
          curvature g I x c' a' b' d' * E x a' a * E x b' b * E x c' c * E x d' d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _; ring
    rw [hrot1, hrot2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro a' _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro b' _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro c' _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro d' _
    have hb := hAlg.bianchi a' b' c' d'
    linear_combination (E x a' a * E x b' b * E x c' c * E x d' d) * hb

private lemma framed_ricci_bridge (g : MetricField) (E : Point → Matrix Index Index ℂ) (r : ℝ)
    (hGram : ∀ x ∈ Metric.ball (0 : Point) r, (E x)ᵀ * g x * E x = metric) :
    ∀ x ∈ Metric.ball (0 : Point) r,
      let Scal_fr : ℂ := ∑ b : Index, ∑ c : Index,
        metricInverse b c * OrderZeroCurvature.ricci (framedCurvature g E x) b c
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = Scal_fr ∧
      ((∀ b c : Index, OrderZeroCurvature.ricci (framedCurvature g E x) b c =
          (Scal_fr / 4) * metric b c) →
        ∀ b c : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
          (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 4) * g x b c) := by
  let I : MetricField := ordinaryMetricInverse g
  intro x hx
  have hdetx := dets_ne_zero_of_gram (hGram x hx)
  have hIeq : I x = E x * metricInverse * (E x)ᵀ := inverse_eq_frame_metricInverse (hGram x hx)
  have hIentry : ∀ a' d' : Index,
      I x a' d' = ∑ a : Index, ∑ d : Index, E x a' a * metricInverse a d * E x d' d := by
    intro a' d'
    have h := congrFun (congrFun hIeq a') d'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    rw [h, Finset.sum_comm]
  have hRic_fr : ∀ b c : Index,
      OrderZeroCurvature.ricci (framedCurvature g E x) b c =
      ∑ b' : Index, ∑ c' : Index, E x b' b * E x c' c * WaveMetricGeometry.ricci g I x b' c' := by
    intro b c
    unfold OrderZeroCurvature.ricci framedCurvature WaveMetricGeometry.ricci
    change (∑ a : Index, ∑ d : Index, metricInverse a d *
      ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        curvature g I x a' b' c' d' * E x a' a * E x b' b * E x c' c * E x d' d) =
      ∑ b' : Index, ∑ c' : Index, E x b' b * E x c' c *
        ∑ a' : Index, ∑ d' : Index, I x a' d' * curvature g I x a' b' c' d'
    have hLHS :
        (∑ a : Index, ∑ d : Index, metricInverse a d *
          ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            curvature g I x a' b' c' d' * E x a' a * E x b' b * E x c' c * E x d' d) =
        ∑ a, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d',
          metricInverse a d * (curvature g I x a' b' c' d' * E x a' a * E x b' b * E x c' c * E x d' d) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _
      rw [Finset.mul_sum]
    have hRHS :
        (∑ b' : Index, ∑ c' : Index, E x b' b * E x c' c *
          ∑ a' : Index, ∑ d' : Index, I x a' d' * curvature g I x a' b' c' d') =
        ∑ b', ∑ c', ∑ a', ∑ d', ∑ a, ∑ d,
          E x b' b * E x c' c * (E x a' a * metricInverse a d * E x d' d * curvature g I x a' b' c' d') := by
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d' _
      rw [hIentry a' d', Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hLHS, hRHS]
    have hpull : ∀ (F : Index → Index → Index → Index → Index → Index → ℂ),
        (∑ a, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d', F a d a' b' c' d') =
        ∑ b', ∑ c', ∑ a', ∑ d', ∑ a, ∑ d, F a d a' b' c' d' := by
      intro F
      have h2 : ∀ (H : Index → Index → Index → ℂ),
          (∑ a, ∑ d, ∑ z, H a d z) = ∑ z, ∑ a, ∑ d, H a d z := by
        intro H
        trans (∑ a, ∑ z, ∑ d, H a d z)
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [h2 (fun a d a' => ∑ b', ∑ c', ∑ d', F a d a' b' c' d')]
      trans (∑ a', ∑ b', ∑ c', ∑ d', ∑ a, ∑ d, F a d a' b' c' d')
      · apply Finset.sum_congr rfl; intro a' _
        rw [h2 (fun a d b' => ∑ c', ∑ d', F a d a' b' c' d')]
        apply Finset.sum_congr rfl; intro b' _
        rw [h2 (fun a d c' => ∑ d', F a d a' b' c' d')]
        apply Finset.sum_congr rfl; intro c' _
        exact h2 (fun a d d' => F a d a' b' c' d')
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_comm]
    rw [hpull]
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    ring
  have hScal_eq :
      WaveMetricGeometry.scalarCurvature g I x =
      ∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci (framedCurvature g E x) b c := by
    unfold WaveMetricGeometry.scalarCurvature
    have hLHS :
        (∑ b' : Index, ∑ c' : Index, I x b' c' * WaveMetricGeometry.ricci g I x b' c') =
        ∑ b', ∑ c', ∑ b, ∑ c,
          E x b' b * metricInverse b c * E x c' c * WaveMetricGeometry.ricci g I x b' c' := by
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      rw [hIentry b' c', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul]
    have hRHS :
        (∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci (framedCurvature g E x) b c) =
        ∑ b, ∑ c, ∑ b', ∑ c',
          metricInverse b c * (E x b' b * E x c' c * WaveMetricGeometry.ricci g I x b' c') := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [hRic_fr b c, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      rw [Finset.mul_sum]
    rw [hLHS, hRHS]
    have hcomm : ∀ (F : Index → Index → Index → Index → ℂ),
        (∑ b', ∑ c', ∑ b, ∑ c, F b' c' b c) = ∑ b, ∑ c, ∑ b', ∑ c', F b' c' b c := by
      intro F
      trans (∑ b', ∑ b, ∑ c', ∑ c, F b' c' b c)
      · exact Finset.sum_congr rfl fun b' _ => Finset.sum_comm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      trans (∑ b', ∑ c, ∑ c', F b' c' b c)
      · exact Finset.sum_congr rfl fun b' _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hcomm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    ring
  dsimp only
  refine ⟨hScal_eq, ?_⟩
  intro hEin_fr
  rw [hScal_eq]
  let Scal_fr : ℂ := ∑ b : Index, ∑ c : Index,
    metricInverse b c * OrderZeroCurvature.ricci (framedCurvature g E x) b c
  let RicMat : Matrix Index Index ℂ := Matrix.of fun b c => WaveMetricGeometry.ricci g I x b c
  have hMat_eq : (E x)ᵀ * RicMat * E x = (E x)ᵀ * ((Scal_fr / 4) • g x) * E x := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hGram x hx]
    ext b c
    simp only [RicMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    have hLHS :
        (∑ c' : Index, ∑ b' : Index, E x b' b * WaveMetricGeometry.ricci g I x b' c' * E x c' c) =
        OrderZeroCurvature.ricci (framedCurvature g E x) b c := by
      rw [hRic_fr b c, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro b' _; ring
    rw [hLHS, hEin_fr b c]
  have hEinv : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr hdetx.2)
  have hETinv : ((E x)ᵀ)⁻¹ * (E x)ᵀ = 1 :=
    Matrix.nonsing_inv_mul (E x)ᵀ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdetx.2))
  have hRicMat : RicMat = (Scal_fr / 4) • g x := by
    calc
      RicMat = 1 * RicMat * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((E x)ᵀ)⁻¹ * ((E x)ᵀ * RicMat * E x) * (E x)⁻¹ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((E x)ᵀ)⁻¹, hETinv, Matrix.one_mul]
          rw [hEinv]
      _ = ((E x)ᵀ)⁻¹ * ((E x)ᵀ * ((Scal_fr / 4) • g x) * E x) * (E x)⁻¹ := by rw [hMat_eq]
      _ = (Scal_fr / 4) • g x := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((E x)ᵀ)⁻¹, hETinv, Matrix.one_mul]
          rw [hEinv, Matrix.mul_one]
  intro b c
  exact congrFun (congrFun hRicMat b) c

/-- Proof of `T_7_1_framed_connection_curvature`. -/
theorem S_7_1_framed_connection_curvature_v1 : T_7_1_framed_connection_curvature := by
  intro g E r _hr hg hsym hE hGram
  let B : Set Point := Metric.ball (0 : Point) r
  let I : MetricField := ordinaryMetricInverse g
  let Γ := connection g I
  let ω : Point → Index → Matrix Index Index ℂ := fun x a =>
    (E x)⁻¹ * Matrix.of (fun m b =>
      (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
        ∑ p : Index, ∑ q : Index, E x p a * Γ x p q m * E x q b)
  let α : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
    fun x a => SpinConnectionAlgebra.alpha (ω x a)
  let β : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
    fun x a => SpinConnectionAlgebra.beta (ω x a)
  let DE : Point → Index → Matrix Index Index ℂ := fun x a =>
    Matrix.of fun m b => ∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x
  let Gmat : Point → Index → Matrix Index Index ℂ := fun x a =>
    Matrix.of fun m q => ∑ p : Index, E x p a * Γ x p q m
  have hdet : ∀ x ∈ B, (g x).det ≠ 0 ∧ (E x).det ≠ 0 :=
    fun x hx => dets_ne_zero_of_gram (hGram x hx)
  have hEinv_an : ∀ x ∈ B, ∀ i j : Index, AnalyticAt ℂ (fun y => (E y)⁻¹ i j) x :=
    fun x hx i j => AnalyticMatrixInverse.analyticAt_inverse_component E
      (fun a b => hE a b x hx) (hdet x hx).2 i j
  have hΓ_an : ∀ x ∈ B, ∀ a b m : Index, AnalyticAt ℂ (fun y => Γ y a b m) x :=
    fun x hx a b m => analyticAt_connection g x (fun i j => hg i j x hx) (hdet x hx).1 a b m
  have hDE_an : ∀ x ∈ B, ∀ a m b : Index, AnalyticAt ℂ (fun y => DE y a m b) x := fun x hx a m b =>
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      (hE p a x hx).fun_mul (analyticAt_coordPartial (hE m b x hx) p)
  have hGmat_an : ∀ x ∈ B, ∀ a m q : Index, AnalyticAt ℂ (fun y => Gmat y a m q) x :=
    fun x hx a m q => Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      (hE p a x hx).fun_mul (hΓ_an x hx p q m)
  have hω_an : ∀ a i j : Index, AnalyticOnNhd ℂ (fun x => ω x a i j) B := by
    intro a i j x hx
    change AnalyticAt ℂ (fun y => ∑ m : Index, (E y)⁻¹ i m *
      ((∑ p : Index, E y p a * coordPartial p (fun z => E z m j) y) +
        ∑ p : Index, ∑ q : Index, E y p a * Γ y p q m * E y q j)) x
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      (hEinv_an x hx i m).fun_mul
        ((Finset.analyticAt_fun_sum Finset.univ fun p _ =>
          (hE p a x hx).fun_mul (analyticAt_coordPartial (hE m j x hx) p)).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ =>
              ((hE p a x hx).fun_mul (hΓ_an x hx p q m)).fun_mul (hE q j x hx)))
  have hEω : ∀ x ∈ B, ∀ a : Index, E x * ω x a = DE x a + Gmat x a * E x := by
    intro x hx a
    have hEE : E x * (E x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr (hdet x hx).2)
    have hRHS : Matrix.of (fun m b =>
        (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
          ∑ p : Index, ∑ q : Index, E x p a * Γ x p q m * E x q b) =
        DE x a + Gmat x a * E x := by
      ext m b
      simp only [DE, Gmat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    change E x * ((E x)⁻¹ * _) = _
    rw [← Matrix.mul_assoc, hEE, Matrix.one_mul, hRHS]
  let dMat : Index → (Point → Matrix Index Index ℂ) → Point → Matrix Index Index ℂ :=
    fun a F x => Matrix.of fun i j => ∑ s : Index, E x s a * coordPartial s (fun y => F y i j) x
  have hdMat_mul : ∀ (A F : Point → Matrix Index Index ℂ) (x : Point) (a : Index),
      (∀ i j, DifferentiableAt ℂ (fun y => A y i j) x) →
      (∀ i j, DifferentiableAt ℂ (fun y => F y i j) x) →
      dMat a (fun y => A y * F y) x = dMat a A x * F x + A x * dMat a F x := by
    intro A F x a hA hF
    ext i j
    simp only [dMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
    have hstep : ∀ s : Index,
        coordPartial s (fun y => ∑ k : Index, A y i k * F y k j) x =
        ∑ k : Index, (coordPartial s (fun y => A y i k) x * F x k j +
          A x i k * coordPartial s (fun y => F y k j) x) := by
      intro s
      rw [coordPartial_finset_sum Finset.univ (fun k y => A y i k * F y k j) x
        (fun k _ => (hA i k).fun_mul (hF k j)) s]
      apply Finset.sum_congr rfl; intro k _
      exact coordPartial_mul _ _ x (hA i k) (hF k j) s
    have hLHS :
        (∑ s : Index, E x s a * coordPartial s (fun y => ∑ k : Index, A y i k * F y k j) x) =
        ∑ s : Index, ∑ k : Index,
          (E x s a * (coordPartial s (fun y => A y i k) x * F x k j) +
           E x s a * (A x i k * coordPartial s (fun y => F y k j) x)) := by
      apply Finset.sum_congr rfl; intro s _
      rw [hstep s, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mul_add]
    rw [hLHS, sum2_add]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro s _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; ring
  have hdMat_transpose : ∀ (A : Point → Matrix Index Index ℂ) (x : Point) (a : Index),
      dMat a (fun y => (A y)ᵀ) x = (dMat a A x)ᵀ := by
    intro A x a; ext i j; rfl
  have hEtaSkew : ∀ x ∈ B, ∀ a : Index, SpinConnectionAlgebra.EtaSkew (ω x a) := by
    intro x hx a
    have hBnhds : B ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hsymx : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
      Filter.eventually_of_mem hBnhds (fun y hy => hsym y hy)
    have hConst : dMat a (fun y => (E y)ᵀ * g y * E y) x = 0 := by
      ext i j
      simp only [dMat, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro s _
      have hEq : (fun y => ((E y)ᵀ * g y * E y) i j) =ᶠ[𝓝 x] (fun _ => metric i j) :=
        Filter.eventually_of_mem hBnhds (fun y hy => congrFun (congrFun (hGram y hy) i) j)
      rw [coordPartial_congr hEq s]
      have hz : coordPartial s (fun _ => metric i j) x = 0 := by
        simp [coordPartial]
      rw [hz, mul_zero]
    have hET_diff : ∀ i j, DifferentiableAt ℂ (fun y => (E y)ᵀ i j) x :=
      fun i j => (hE j i x hx).differentiableAt
    have hg_diff : ∀ i j, DifferentiableAt ℂ (fun y => g y i j) x :=
      fun i j => (hg i j x hx).differentiableAt
    have hE_diff : ∀ i j, DifferentiableAt ℂ (fun y => E y i j) x :=
      fun i j => (hE i j x hx).differentiableAt
    have hETg_diff : ∀ i j, DifferentiableAt ℂ (fun y => ((E y)ᵀ * g y) i j) x :=
      differentiableAt_matrix_mul hET_diff hg_diff
    have hprod := hdMat_mul (fun y => (E y)ᵀ * g y) E x a hETg_diff hE_diff
    rw [hdMat_mul (fun y => (E y)ᵀ) g x a hET_diff hg_diff, hdMat_transpose] at hprod
    rw [hConst] at hprod
    have hdg : dMat a g x = (Gmat x a)ᵀ * g x + g x * Gmat x a := by
      ext i j
      simp only [dMat, Gmat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      have hmc : ∀ s : Index, coordPartial s (fun y => g y i j) x =
          (∑ m : Index, Γ x s i m * g x m j) + ∑ m : Index, g x i m * Γ x s j m :=
        fun s => ActualMetricCompatibility.actual_metric_compatible g x (hdet x hx).1 hsymx s i j
      have hLHS :
          (∑ s : Index, E x s a * coordPartial s (fun y => g y i j) x) =
          (∑ s : Index, ∑ m : Index, E x s a * (Γ x s i m * g x m j)) +
          (∑ s : Index, ∑ m : Index, E x s a * (g x i m * Γ x s j m)) := by
        rw [← sum2_add]
        apply Finset.sum_congr rfl; intro s _
        rw [hmc s, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hLHS]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring
    have hdE_eq : dMat a E x = DE x a := rfl
    rw [hdg, hdE_eq] at hprod
    have hmat : (ω x a)ᵀ * metric + metric * ω x a = 0 := by
      have hEωa := hEω x hx a
      have hEωT : (ω x a)ᵀ * (E x)ᵀ = (DE x a)ᵀ + (E x)ᵀ * (Gmat x a)ᵀ := by
        have h := congrArg Matrix.transpose hEωa
        simpa only [Matrix.transpose_mul, Matrix.transpose_add] using h
      calc
        (ω x a)ᵀ * metric + metric * ω x a
          = (ω x a)ᵀ * ((E x)ᵀ * g x * E x) + ((E x)ᵀ * g x * E x) * ω x a := by
            rw [hGram x hx]
        _ = ((ω x a)ᵀ * (E x)ᵀ) * g x * E x + (E x)ᵀ * g x * (E x * ω x a) := by
            simp only [Matrix.mul_assoc]
        _ = ((DE x a)ᵀ + (E x)ᵀ * (Gmat x a)ᵀ) * g x * E x +
            (E x)ᵀ * g x * (DE x a + Gmat x a * E x) := by rw [hEωT, hEωa]
        _ = ((DE x a)ᵀ * g x + (E x)ᵀ * ((Gmat x a)ᵀ * g x + g x * Gmat x a)) * E x +
            (E x)ᵀ * g x * DE x a := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
        _ = 0 := hprod.symm
    intro i j
    have h := congrFun (congrFun hmat i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [metric_symmetric k j]; ring
  have hBracket : ∀ x ∈ B, ∀ a b m : Index,
      (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) -
        (∑ p : Index, E x p b * coordPartial p (fun y => E y m a) x) =
        ∑ c : Index, (ω x a c b - ω x b c a) * E x m c := by
    intro x hx a b m
    have hsymx : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) (fun y hy => hsym y hy)
    have htor : ∀ p q, Γ x p q m = Γ x q p m :=
      fun p q => connection_torsion_free g x hsymx p q m
    have hGsym : (Gmat x a * E x) m b = (Gmat x b * E x) m a := by
      simp only [Gmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [htor p q]; ring
    have h1 : (∑ c : Index, E x m c * ω x a c b) =
        (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) + (Gmat x a * E x) m b := by
      have h := congrFun (congrFun (hEω x hx a) m) b
      rw [Matrix.mul_apply] at h
      simpa only [DE, Matrix.add_apply, Matrix.of_apply] using h
    have h2 : (∑ c : Index, E x m c * ω x b c a) =
        (∑ p : Index, E x p b * coordPartial p (fun y => E y m a) x) + (Gmat x b * E x) m a := by
      have h := congrFun (congrFun (hEω x hx b) m) a
      rw [Matrix.mul_apply] at h
      simpa only [DE, Matrix.add_apply, Matrix.of_apply] using h
    calc
      (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) -
          (∑ p : Index, E x p b * coordPartial p (fun y => E y m a) x)
        = ((∑ c : Index, E x m c * ω x a c b) - (Gmat x a * E x) m b) -
          ((∑ c : Index, E x m c * ω x b c a) - (Gmat x b * E x) m a) := by
            linear_combination h1.symm - h2.symm
      _ = ∑ c : Index, (ω x a c b - ω x b c a) * E x m c := by
            rw [hGsym]
            simp only [sub_mul, Finset.sum_sub_distrib]
            have hl : (∑ c : Index, E x m c * ω x a c b) = ∑ c : Index, ω x a c b * E x m c :=
              Finset.sum_congr rfl fun c _ => mul_comm _ _
            have hr' : (∑ c : Index, E x m c * ω x b c a) = ∑ c : Index, ω x b c a * E x m c :=
              Finset.sum_congr rfl fun c _ => mul_comm _ _
            rw [hl, hr']; ring
  have hCurvMat : ∀ x ∈ B, ∀ a b : Index,
      dMat a (fun y => ω y b) x - dMat b (fun y => ω y a) x +
        ω x a * ω x b - ω x b * ω x a -
        ∑ c : Index, (ω x a c b - ω x b c a) • ω x c =
      Matrix.of (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g E x a b c d) := by
    intro x hx a b
    have hBnhds : B ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hEq_a : ∀ y ∈ B, E y * ω y a = DE y a + Gmat y a * E y := fun y hy => hEω y hy a
    have hEq_b : ∀ y ∈ B, E y * ω y b = DE y b + Gmat y b * E y := fun y hy => hEω y hy b
    have hE_diff : ∀ i j, DifferentiableAt ℂ (fun y => E y i j) x :=
      fun i j => (hE i j x hx).differentiableAt
    have hω_diff : ∀ c i j, DifferentiableAt ℂ (fun y => ω y c i j) x :=
      fun c i j => (hω_an c i j x hx).differentiableAt
    have hDE_diff : ∀ c i j, DifferentiableAt ℂ (fun y => DE y c i j) x :=
      fun c i j => (hDE_an x hx c i j).differentiableAt
    have hGm_diff : ∀ c i j, DifferentiableAt ℂ (fun y => Gmat y c i j) x :=
      fun c i j => (hGmat_an x hx c i j).differentiableAt
    have hd_add : ∀ (A F : Point → Matrix Index Index ℂ) (c : Index),
        (∀ i j, DifferentiableAt ℂ (fun y => A y i j) x) →
        (∀ i j, DifferentiableAt ℂ (fun y => F y i j) x) →
        dMat c (fun y => A y + F y) x = dMat c A x + dMat c F x := by
      intro A F c hA hF
      ext i j
      simp only [dMat, Matrix.of_apply, Matrix.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro s _
      rw [coordPartial_add _ _ x (hA i j) (hF i j) s, mul_add]
    have hcongr_dMat : ∀ (A F : Point → Matrix Index Index ℂ) (c : Index),
        (∀ y ∈ B, A y = F y) → dMat c A x = dMat c F x := by
      intro A F c hAF
      ext i j
      simp only [dMat, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro s _
      congr 1
      exact coordPartial_congr (Filter.eventually_of_mem hBnhds
        (fun y hy => congrFun (congrFun (hAF y hy) i) j)) s
    have hDiff_ab :
        DE x a * ω x b + E x * dMat a (fun y => ω y b) x =
        dMat a (fun y => DE y b) x + dMat a (fun y => Gmat y b) x * E x + Gmat x b * DE x a := by
      have hL := hdMat_mul E (fun y => ω y b) x a hE_diff (hω_diff b)
      have hR := hd_add (fun y => DE y b) (fun y => Gmat y b * E y) a (hDE_diff b)
        (differentiableAt_matrix_mul (hGm_diff b) hE_diff)
      rw [hdMat_mul (fun y => Gmat y b) E x a (hGm_diff b) hE_diff] at hR
      have hLR := hcongr_dMat (fun y => E y * ω y b) (fun y => DE y b + Gmat y b * E y) a hEq_b
      rw [hL, hR] at hLR
      change DE x a * ω x b + E x * dMat a (fun y => ω y b) x =
        dMat a (fun y => DE y b) x + (dMat a (fun y => Gmat y b) x * E x + Gmat x b * DE x a) at hLR
      simpa only [add_assoc] using hLR
    have hDiff_ba :
        DE x b * ω x a + E x * dMat b (fun y => ω y a) x =
        dMat b (fun y => DE y a) x + dMat b (fun y => Gmat y a) x * E x + Gmat x a * DE x b := by
      have hL := hdMat_mul E (fun y => ω y a) x b hE_diff (hω_diff a)
      have hR := hd_add (fun y => DE y a) (fun y => Gmat y a * E y) b (hDE_diff a)
        (differentiableAt_matrix_mul (hGm_diff a) hE_diff)
      rw [hdMat_mul (fun y => Gmat y a) E x b (hGm_diff a) hE_diff] at hR
      have hLR := hcongr_dMat (fun y => E y * ω y a) (fun y => DE y a + Gmat y a * E y) b hEq_a
      rw [hL, hR] at hLR
      change DE x b * ω x a + E x * dMat b (fun y => ω y a) x =
        dMat b (fun y => DE y a) x + (dMat b (fun y => Gmat y a) x * E x + Gmat x a * DE x b) at hLR
      simpa only [add_assoc] using hLR
    have hDirComm : ∀ (f : Point → ℂ), AnalyticAt ℂ f x →
        (∑ s : Index, E x s a * coordPartial s (fun y => ∑ p : Index, E y p b * coordPartial p f y) x) -
        (∑ s : Index, E x s b * coordPartial s (fun y => ∑ p : Index, E y p a * coordPartial p f y) x) =
        ∑ c : Index, (ω x a c b - ω x b c a) * (∑ p : Index, E x p c * coordPartial p f x) := by
      intro f hf
      have hexp : ∀ u v : Index,
          (∑ s : Index, E x s u * coordPartial s (fun y => ∑ p : Index, E y p v * coordPartial p f y) x) =
          (∑ p : Index, (∑ s : Index, E x s u * coordPartial s (fun y => E y p v) x) * coordPartial p f x) +
          (∑ s : Index, ∑ p : Index, E x s u * E x p v * coordPartial s (coordPartial p f) x) := by
        intro u v
        have hstep : ∀ s : Index,
            coordPartial s (fun y => ∑ p : Index, E y p v * coordPartial p f y) x =
            ∑ p : Index, (coordPartial s (fun y => E y p v) x * coordPartial p f x +
              E x p v * coordPartial s (coordPartial p f) x) := by
          intro s
          rw [coordPartial_finset_sum Finset.univ (fun p y => E y p v * coordPartial p f y) x
            (fun p _ => (hE p v x hx).differentiableAt.fun_mul
              (analyticAt_coordPartial hf p).differentiableAt) s]
          apply Finset.sum_congr rfl; intro p _
          exact coordPartial_mul _ _ x (hE p v x hx).differentiableAt
            (analyticAt_coordPartial hf p).differentiableAt s
        have hLHS :
            (∑ s : Index, E x s u * coordPartial s (fun y => ∑ p : Index, E y p v * coordPartial p f y) x) =
            ∑ s : Index, ∑ p : Index,
              (E x s u * (coordPartial s (fun y => E y p v) x * coordPartial p f x) +
               E x s u * (E x p v * coordPartial s (coordPartial p f) x)) := by
          apply Finset.sum_congr rfl; intro s _
          rw [hstep s, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          rw [mul_add]
        rw [hLHS, sum2_add]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s _; ring
        · apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro p _; ring
      rw [hexp a b, hexp b a]
      have hsym2 :
          (∑ s : Index, ∑ p : Index, E x s a * E x p b * coordPartial s (coordPartial p f) x) =
          ∑ s : Index, ∑ p : Index, E x s b * E x p a * coordPartial s (coordPartial p f) x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro s _
        rw [coordPartial_commute_analytic hf s p]; ring
      rw [hsym2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      calc
        (∑ p : Index,
          ((∑ s : Index, E x s a * coordPartial s (fun y => E y p b) x) * coordPartial p f x -
           (∑ s : Index, E x s b * coordPartial s (fun y => E y p a) x) * coordPartial p f x))
          = ∑ p : Index, (∑ c : Index, (ω x a c b - ω x b c a) * E x p c) * coordPartial p f x := by
            apply Finset.sum_congr rfl; intro p _
            rw [← sub_mul, hBracket x hx a b p]
        _ = ∑ c : Index, (ω x a c b - ω x b c a) * (∑ p : Index, E x p c * coordPartial p f x) := by
            have h1 :
                (∑ p : Index, (∑ c : Index, (ω x a c b - ω x b c a) * E x p c) * coordPartial p f x) =
                ∑ p : Index, ∑ c : Index, (ω x a c b - ω x b c a) * E x p c * coordPartial p f x :=
              Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _; ring
    have hDE_comm :
        dMat a (fun y => DE y b) x - dMat b (fun y => DE y a) x =
        ∑ c : Index, (ω x a c b - ω x b c a) • DE x c := by
      ext m k
      simp only [dMat, DE, Matrix.sub_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact hDirComm (fun y => E y m k) (hE m k x hx)
    have hGm_comm :
        dMat a (fun y => Gmat y b) x - dMat b (fun y => Gmat y a) x =
        (∑ c : Index, (ω x a c b - ω x b c a) • Gmat x c) +
        Matrix.of (fun m q =>
          ∑ s : Index, ∑ p : Index, E x s a * E x p b *
            (coordPartial s (fun y => Γ y p q m) x - coordPartial p (fun y => Γ y s q m) x)) := by
      ext m q
      simp only [dMat, Gmat, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hexp : ∀ u v : Index,
          (∑ s : Index, E x s u * coordPartial s (fun y => ∑ p : Index, E y p v * Γ y p q m) x) =
          (∑ p : Index, (∑ s : Index, E x s u * coordPartial s (fun y => E y p v) x) * Γ x p q m) +
          (∑ s : Index, ∑ p : Index, E x s u * E x p v * coordPartial s (fun y => Γ y p q m) x) := by
        intro u v
        have hstep : ∀ s : Index,
            coordPartial s (fun y => ∑ p : Index, E y p v * Γ y p q m) x =
            ∑ p : Index, (coordPartial s (fun y => E y p v) x * Γ x p q m +
              E x p v * coordPartial s (fun y => Γ y p q m) x) := by
          intro s
          rw [coordPartial_finset_sum Finset.univ (fun p y => E y p v * Γ y p q m) x
            (fun p _ => (hE p v x hx).differentiableAt.fun_mul (hΓ_an x hx p q m).differentiableAt) s]
          apply Finset.sum_congr rfl; intro p _
          exact coordPartial_mul _ _ x (hE p v x hx).differentiableAt (hΓ_an x hx p q m).differentiableAt s
        have hLHS :
            (∑ s : Index, E x s u * coordPartial s (fun y => ∑ p : Index, E y p v * Γ y p q m) x) =
            ∑ s : Index, ∑ p : Index,
              (E x s u * (coordPartial s (fun y => E y p v) x * Γ x p q m) +
               E x s u * (E x p v * coordPartial s (fun y => Γ y p q m) x)) := by
          apply Finset.sum_congr rfl; intro s _
          rw [hstep s, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          rw [mul_add]
        rw [hLHS, sum2_add]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s _; ring
        · apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro p _; ring
      rw [hexp a b, hexp b a]
      have h1 :
          (∑ p : Index, (∑ s : Index, E x s a * coordPartial s (fun y => E y p b) x) * Γ x p q m) -
          (∑ p : Index, (∑ s : Index, E x s b * coordPartial s (fun y => E y p a) x) * Γ x p q m) =
          ∑ c : Index, (ω x a c b - ω x b c a) * (∑ p : Index, E x p c * Γ x p q m) := by
        rw [← Finset.sum_sub_distrib]
        calc
          (∑ p : Index,
            ((∑ s : Index, E x s a * coordPartial s (fun y => E y p b) x) * Γ x p q m -
             (∑ s : Index, E x s b * coordPartial s (fun y => E y p a) x) * Γ x p q m))
            = ∑ p : Index, (∑ c : Index, (ω x a c b - ω x b c a) * E x p c) * Γ x p q m := by
              apply Finset.sum_congr rfl; intro p _
              rw [← sub_mul, hBracket x hx a b p]
          _ = ∑ c : Index, (ω x a c b - ω x b c a) * (∑ p : Index, E x p c * Γ x p q m) := by
              have h1' :
                  (∑ p : Index, (∑ c : Index, (ω x a c b - ω x b c a) * E x p c) * Γ x p q m) =
                  ∑ p : Index, ∑ c : Index, (ω x a c b - ω x b c a) * E x p c * Γ x p q m :=
                Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
              rw [h1', Finset.sum_comm]
              apply Finset.sum_congr rfl; intro c _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; ring
      have h2 :
          (∑ s : Index, ∑ p : Index, E x s a * E x p b * coordPartial s (fun y => Γ y p q m) x) -
          (∑ s : Index, ∑ p : Index, E x s b * E x p a * coordPartial s (fun y => Γ y p q m) x) =
          ∑ s : Index, ∑ p : Index, E x s a * E x p b *
            (coordPartial s (fun y => Γ y p q m) x - coordPartial p (fun y => Γ y s q m) x) := by
        have hsw :
            (∑ s : Index, ∑ p : Index, E x s b * E x p a * coordPartial s (fun y => Γ y p q m) x) =
            ∑ s : Index, ∑ p : Index, E x s a * E x p b * coordPartial p (fun y => Γ y s q m) x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro p _; ring
        rw [hsw, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro p _; ring
      linear_combination h1 + h2
    let Fmat : Matrix Index Index ℂ :=
      dMat a (fun y => ω y b) x - dMat b (fun y => ω y a) x +
        ω x a * ω x b - ω x b * ω x a -
        ∑ c : Index, (ω x a c b - ω x b c a) • ω x c
    have hDEa : DE x a = E x * ω x a - Gmat x a * E x := eq_sub_of_add_eq (hEω x hx a).symm
    have hDEb : DE x b = E x * ω x b - Gmat x b * E x := eq_sub_of_add_eq (hEω x hx b).symm
    have hEF : E x * Fmat =
        (Matrix.of (fun m q =>
          ∑ s : Index, ∑ p : Index, E x s a * E x p b *
            (coordPartial s (fun y => Γ y p q m) x - coordPartial p (fun y => Γ y s q m) x)) +
          (Gmat x a * Gmat x b - Gmat x b * Gmat x a)) * E x := by
      have h1 : E x * (dMat a (fun y => ω y b) x + ω x a * ω x b) =
          dMat a (fun y => DE y b) x + dMat a (fun y => Gmat y b) x * E x +
          (Gmat x a * E x * ω x b + Gmat x b * E x * ω x a) - Gmat x b * Gmat x a * E x := by
        have h := hDiff_ab
        rw [hDEa] at h
        calc
          E x * (dMat a (fun y => ω y b) x + ω x a * ω x b)
            = (E x * ω x a - Gmat x a * E x) * ω x b + E x * dMat a (fun y => ω y b) x +
                Gmat x a * E x * ω x b := by
              simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
          _ = dMat a (fun y => DE y b) x + dMat a (fun y => Gmat y b) x * E x +
                Gmat x b * (E x * ω x a - Gmat x a * E x) + Gmat x a * E x * ω x b := by rw [h]
          _ = _ := by simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
      have h2 : E x * (dMat b (fun y => ω y a) x + ω x b * ω x a) =
          dMat b (fun y => DE y a) x + dMat b (fun y => Gmat y a) x * E x +
          (Gmat x b * E x * ω x a + Gmat x a * E x * ω x b) - Gmat x a * Gmat x b * E x := by
        have h := hDiff_ba
        rw [hDEb] at h
        calc
          E x * (dMat b (fun y => ω y a) x + ω x b * ω x a)
            = (E x * ω x b - Gmat x b * E x) * ω x a + E x * dMat b (fun y => ω y a) x +
                Gmat x b * E x * ω x a := by
              simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
          _ = dMat b (fun y => DE y a) x + dMat b (fun y => Gmat y a) x * E x +
                Gmat x a * (E x * ω x b - Gmat x b * E x) + Gmat x b * E x * ω x a := by rw [h]
          _ = _ := by simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
      have hEsum : E x * (∑ c : Index, (ω x a c b - ω x b c a) • ω x c) =
          (∑ c : Index, (ω x a c b - ω x b c a) • DE x c) +
          (∑ c : Index, (ω x a c b - ω x b c a) • Gmat x c) * E x := by
        rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hEω x hx c]
      calc
        E x * Fmat
          = E x * (dMat a (fun y => ω y b) x + ω x a * ω x b) -
            E x * (dMat b (fun y => ω y a) x + ω x b * ω x a) -
            E x * (∑ c : Index, (ω x a c b - ω x b c a) • ω x c) := by
              dsimp only [Fmat]; simp only [Matrix.mul_add, Matrix.mul_sub]; abel
        _ = (dMat a (fun y => DE y b) x - dMat b (fun y => DE y a) x) +
            (dMat a (fun y => Gmat y b) x - dMat b (fun y => Gmat y a) x) * E x +
            (Gmat x a * Gmat x b - Gmat x b * Gmat x a) * E x -
            ((∑ c : Index, (ω x a c b - ω x b c a) • DE x c) +
             (∑ c : Index, (ω x a c b - ω x b c a) • Gmat x c) * E x) := by
              rw [h1, h2, hEsum]
              simp only [Matrix.sub_mul, Matrix.mul_assoc]
              abel
        _ = _ := by
              rw [hDE_comm, hGm_comm]
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
              abel
    have hEF_entry : ∀ m c : Index,
        (E x * Fmat) m c =
        ∑ s : Index, ∑ p : Index, ∑ q : Index,
          E x s a * E x p b * E x q c * raisedCurvature g I x s p q m := by
      intro m c
      rw [hEF]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
        Gmat, raisedCurvature]
      have hGG : ∀ q : Index,
          (∑ n : Index, (∑ s : Index, E x s a * Γ x s n m) * (∑ p : Index, E x p b * Γ x p q n) -
           ∑ n : Index, (∑ s : Index, E x s b * Γ x s n m) * (∑ p : Index, E x p a * Γ x p q n)) =
          ∑ s : Index, ∑ p : Index, E x s a * E x p b *
            ∑ n : Index, (Γ x s n m * Γ x p q n - Γ x p n m * Γ x s q n) := by
        intro q
        have h1 :
            (∑ n : Index, (∑ s : Index, E x s a * Γ x s n m) * (∑ p : Index, E x p b * Γ x p q n)) =
            ∑ s : Index, ∑ p : Index, ∑ n : Index, E x s a * E x p b * (Γ x s n m * Γ x p q n) := by
          have hexp :
              (∑ n : Index, (∑ s : Index, E x s a * Γ x s n m) * (∑ p : Index, E x p b * Γ x p q n)) =
              ∑ n : Index, ∑ s : Index, ∑ p : Index, (E x s a * Γ x s n m) * (E x p b * Γ x p q n) :=
            Finset.sum_congr rfl fun n _ => sum1_mul_sum1 _ _
          rw [hexp, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro n _; ring
        have h2 :
            (∑ n : Index, (∑ p : Index, E x p b * Γ x p n m) * (∑ s : Index, E x s a * Γ x s q n)) =
            ∑ s : Index, ∑ p : Index, ∑ n : Index, E x s a * E x p b * (Γ x p n m * Γ x s q n) := by
          have hexp :
              (∑ n : Index, (∑ p : Index, E x p b * Γ x p n m) * (∑ s : Index, E x s a * Γ x s q n)) =
              ∑ n : Index, ∑ p : Index, ∑ s : Index, (E x p b * Γ x p n m) * (E x s a * Γ x s q n) :=
            Finset.sum_congr rfl fun n _ => sum1_mul_sum1 _ _
          rw [hexp, Finset.sum_comm]
          trans (∑ p : Index, ∑ s : Index, ∑ n : Index, (E x p b * Γ x p n m) * (E x s a * Γ x s q n))
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro n _; ring
        rw [h1, h2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro n _; ring
      have hstep :
          (∑ q : Index,
            ((∑ s : Index, ∑ p : Index, E x s a * E x p b *
                (coordPartial s (fun y => Γ y p q m) x - coordPartial p (fun y => Γ y s q m) x)) +
              (∑ n : Index, (∑ s : Index, E x s a * Γ x s n m) * (∑ p : Index, E x p b * Γ x p q n) -
               ∑ n : Index, (∑ s : Index, E x s b * Γ x s n m) * (∑ p : Index, E x p a * Γ x p q n))) *
              E x q c) =
          ∑ q : Index, ∑ s : Index, ∑ p : Index,
            E x s a * E x p b * E x q c *
              (coordPartial s (fun y => Γ y p q m) x - coordPartial p (fun y => Γ y s q m) x +
                ∑ n : Index, (Γ x s n m * Γ x p q n - Γ x p n m * Γ x s q n)) := by
        apply Finset.sum_congr rfl; intro q _
        rw [hGG q, ← sum2_add, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _; ring
      rw [hstep, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      exact Finset.sum_comm
    have hF_from_EF : Fmat = metricInverse * ((E x)ᵀ * g x * (E x * Fmat)) := by
      calc
        Fmat = 1 * Fmat := (Matrix.one_mul _).symm
        _ = (metricInverse * metric) * Fmat := by rw [metricInverse_eq_metric, metric_mul_self]
        _ = metricInverse * ((E x)ᵀ * g x * E x) * Fmat := by rw [hGram x hx]
        _ = metricInverse * ((E x)ᵀ * g x * (E x * Fmat)) := by simp only [Matrix.mul_assoc]
    have hLower : ∀ d c : Index,
        ((E x)ᵀ * g x * (E x * Fmat)) d c = framedCurvature g E x a b c d := by
      intro d c
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hEF_entry]
      unfold framedCurvature
      change (∑ m' : Index, E x m' d * ∑ m : Index, g x m' m *
        ∑ s : Index, ∑ p : Index, ∑ q : Index,
          E x s a * E x p b * E x q c * raisedCurvature g I x s p q m) =
        ∑ s : Index, ∑ p : Index, ∑ q : Index, ∑ m' : Index,
          (∑ m : Index, g x m' m * raisedCurvature g I x s p q m) *
            E x s a * E x p b * E x q c * E x m' d
      have hL :
          (∑ m' : Index, E x m' d * ∑ m : Index, g x m' m *
            ∑ s : Index, ∑ p : Index, ∑ q : Index,
              E x s a * E x p b * E x q c * raisedCurvature g I x s p q m) =
          ∑ m', ∑ m, ∑ s, ∑ p, ∑ q,
            E x m' d * (g x m' m * (E x s a * E x p b * E x q c * raisedCurvature g I x s p q m)) := by
        apply Finset.sum_congr rfl; intro m' _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, Finset.mul_sum]
      have hR :
          (∑ s : Index, ∑ p : Index, ∑ q : Index, ∑ m' : Index,
            (∑ m : Index, g x m' m * raisedCurvature g I x s p q m) *
              E x s a * E x p b * E x q c * E x m' d) =
          ∑ s, ∑ p, ∑ q, ∑ m', ∑ m,
            g x m' m * raisedCurvature g I x s p q m * E x s a * E x p b * E x q c * E x m' d := by
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro m' _
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      rw [hL, hR]
      have hcomm : ∀ (F : Index → Index → Index → Index → Index → ℂ),
          (∑ m', ∑ m, ∑ s, ∑ p, ∑ q, F m' m s p q) =
          ∑ s, ∑ p, ∑ q, ∑ m', ∑ m, F m' m s p q := by
        intro F
        have h1 : ∀ (H : Index → Index → Index → ℂ),
            (∑ m', ∑ m, ∑ z, H m' m z) = ∑ z, ∑ m', ∑ m, H m' m z := by
          intro H
          trans (∑ m', ∑ z, ∑ m, H m' m z)
          · exact Finset.sum_congr rfl fun m' _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [h1 (fun m' m s => ∑ p, ∑ q, F m' m s p q)]
        apply Finset.sum_congr rfl; intro s _
        rw [h1 (fun m' m p => ∑ q, F m' m s p q)]
        apply Finset.sum_congr rfl; intro p _
        exact h1 (fun m' m q => F m' m s p q)
      rw [hcomm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro m' _
      apply Finset.sum_congr rfl; intro m _
      ring
    ext e c
    change Fmat e c = _
    rw [hF_from_EF]
    simp only [Matrix.mul_apply, Matrix.of_apply, hLower]
  have hBetaCurv : ∀ x ∈ B, ∀ a b : Index, ∀ p' q' : SpinIndex,
      (∑ s : Index, E x s a * coordPartial s (fun y => β y b p' q') x) -
        (∑ s : Index, E x s b * coordPartial s (fun y => β y a p' q') x) +
        (β x a * β x b - β x b * β x a) p' q' -
        ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' =
        SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g E x a b c d) p' q' := by
    intro x hx a b p' q'
    have hM := congrArg (fun M => SpinConnectionAlgebra.beta M p' q') (hCurvMat x hx a b)
    rw [beta_linear_sub, beta_linear_sub, beta_linear_add, beta_linear_sub] at hM
    have hbeta_dMat : ∀ u v : Index,
        SpinConnectionAlgebra.beta (dMat u (fun y => ω y v) x) p' q' =
        ∑ s : Index, E x s u * coordPartial s (fun y => β y v p' q') x := by
      intro u v
      simp only [SpinConnectionAlgebra.beta, dMat, β, Matrix.of_apply]
      have hcp : ∀ s : Index,
          coordPartial s (fun y => (1 / 2 : ℂ) * ∑ c : SpinIndex, ω y v (c, p') (c, q')) x =
          (1 / 2 : ℂ) * ∑ c : SpinIndex, coordPartial s (fun y => ω y v (c, p') (c, q')) x := by
        intro s
        rw [WaveMetricGeometry.coordPartial_const_mul,
          coordPartial_finset_sum Finset.univ (fun c y => ω y v (c, p') (c, q')) x
            (fun c _ => (hω_an v (c, p') (c, q') x hx).differentiableAt) s]
      have hR :
          (∑ s : Index, E x s u *
            coordPartial s (fun y => (1 / 2 : ℂ) * ∑ c : SpinIndex, ω y v (c, p') (c, q')) x) =
          ∑ s : Index, ∑ c : SpinIndex,
            E x s u * ((1 / 2 : ℂ) * coordPartial s (fun y => ω y v (c, p') (c, q')) x) := by
        apply Finset.sum_congr rfl; intro s _
        rw [hcp s, Finset.mul_sum, Finset.mul_sum]
      rw [hR, Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; ring
    have hbeta_comm :
        SpinConnectionAlgebra.beta (ω x a * ω x b) p' q' -
          SpinConnectionAlgebra.beta (ω x b * ω x a) p' q' =
        (β x a * β x b - β x b * β x a) p' q' := by
      rw [← beta_linear_sub, beta_comm_of_etaSkew (hEtaSkew x hx a) (hEtaSkew x hx b)]
    have hbeta_sum :
        SpinConnectionAlgebra.beta (∑ c : Index, (ω x a c b - ω x b c a) • ω x c) p' q' =
        ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' := by
      rw [beta_linear_sum]
      apply Finset.sum_congr rfl; intro c _
      exact beta_linear_smul _ _ p' q'
    rw [hbeta_dMat a b, hbeta_dMat b a, hbeta_sum] at hM
    have hre :
        (∑ s : Index, E x s a * coordPartial s (fun y => β y b p' q') x) -
          (∑ s : Index, E x s b * coordPartial s (fun y => β y a p' q') x) +
          SpinConnectionAlgebra.beta (ω x a * ω x b) p' q' -
          SpinConnectionAlgebra.beta (ω x b * ω x a) p' q' -
          ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' =
        (∑ s : Index, E x s a * coordPartial s (fun y => β y b p' q') x) -
          (∑ s : Index, E x s b * coordPartial s (fun y => β y a p' q') x) +
          (SpinConnectionAlgebra.beta (ω x a * ω x b) p' q' -
            SpinConnectionAlgebra.beta (ω x b * ω x a) p' q') -
          ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' := by ring
    rw [hre, hbeta_comm] at hM
    exact hM
  refine ⟨hdet, hω_an, ?_, hBracket, hBetaCurv, framed_alg_symmetries g E r hg hsym hGram,
    framed_ricci_bridge g E r hGram⟩
  intro x hx a
  have hsk := hEtaSkew x hx a
  exact ⟨hsk, SpinConnectionAlgebra.trace_alpha _ hsk, SpinConnectionAlgebra.trace_beta _ hsk,
    SpinConnectionAlgebra.decomposition _ hsk⟩

end ProjectiveTwistorEinsteinGerms.Cards
