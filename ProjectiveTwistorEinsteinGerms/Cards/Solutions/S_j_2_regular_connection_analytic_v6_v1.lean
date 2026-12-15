module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_connection_analytic_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_flag_transport_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

open ActualMetricCovariantSlotCommutator
  (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open CoordinateCurvature

private theorem j1_analyticAt_normalSchouten (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => normalSchouten g y b c) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hc := fun p q r => analyticAt_connection g x hg hdet p q r
  have hrc : ∀ p q r s, AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y p q r s) x := by
    intro p q r s
    unfold raisedCurvature
    exact ((analytic_coordPartial_at _ x (hc q r s) p).fun_sub
      (analytic_coordPartial_at _ x (hc p r s) q)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hc p n s).fun_mul (hc q r n)).fun_sub ((hc q n s).fun_mul (hc p r n)))
  have hric : ∀ p q, AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y p q) x := by
    intro p q
    unfold WaveMetricGeometry.ricci curvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg d m).fun_mul (hrc a p q m))
  have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  exact ((hric b c).fun_sub ((hscal.div_const).fun_mul (hg b c))).div_const

private theorem j1_analyticAt_normalSchoutenSharp (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a c : Index) :
    AnalyticAt ℂ (fun y => normalSchoutenSharp g y a c) x :=
  Finset.analyticAt_fun_sum Finset.univ fun d _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a d).fun_mul
      (j1_analyticAt_normalSchouten g x hg hdet d c)

private theorem j6_adj2_smul (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    j1Adj2 (a • M) = a • j1Adj2 M := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (mul_neg _ _).symm

private theorem j6_block4_smul (a : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    j1Block4 (a • A) (a • B) (a • C) (a • D) = a • j1Block4 A B C D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_block4_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    j1Block4 A₁ B₁ C₁ D₁ + j1Block4 A₂ B₂ C₂ D₂ =
      j1Block4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_analyticAt_block4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B C D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hA : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => A p a b) x)
    (hB : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => B p a b) x)
    (hC : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => C p a b) x)
    (hD : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => D p a b) x)
    (i j : Fin 4) : AnalyticAt ℂ (fun p => j1Block4 (A p) (B p) (C p) (D p) i j) x := by
  fin_cases i <;> fin_cases j <;> dsimp [j1Block4] <;>
    first | exact hA _ _ | exact hB _ _ | exact hC _ _ | exact hD _ _

private theorem j6_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  have hEq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M y (σ i) i := by
    ext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hM (σ i) i)

private theorem j6_analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  have hEq : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    ext y
    exact Matrix.adjugate_apply (M y) i j
  rw [hEq]
  refine j6_analyticAt_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    have : (fun y => (M y).updateRow a (Pi.single i (1 : ℂ)) a b) =
        fun _ : E => (Pi.single i (1 : ℂ) : n → ℂ) b := by
      ext y; simp [Matrix.updateRow_self]
    rw [this]
    exact analyticAt_const
  · have : (fun y => (M y).updateRow j (Pi.single i (1 : ℂ)) a b) = fun y => M y a b := by
      ext y; simp [Matrix.updateRow_ne ha]
    rw [this]
    exact hM a b

private theorem j6_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  have hdetA : AnalyticAt ℂ (fun y => (M y).det) x := j6_analyticAt_det hM
  have hadjA : AnalyticAt ℂ (fun y => (M y).adjugate i j) x := j6_analyticAt_adjugate hM i j
  have hEv : (fun y => (M y)⁻¹ i j) =ᶠ[𝓝 x] fun y => ((M y).det)⁻¹ * (M y).adjugate i j := by
    filter_upwards [hdetA.continuousAt.eventually_ne hdet] with y _
    simp [Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((hdetA.inv hdet).mul hadjA).congr hEv.symm

private theorem j6_analyticAt_coordPartial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    AnalyticAt ℂ (coordPartial a f) x := by
  have hEv : coordPartial a f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single a (1 : ℂ)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    have hsh : HasDerivAt (shift y a) (Pi.single a (1 : ℂ)) 0 := by
      have hpi : ContinuousLinearMap.toSpanSingleton ℂ (Pi.single a (1 : ℂ)) =
          ContinuousLinearMap.pi fun j =>
            ContinuousLinearMap.toSpanSingleton ℂ ((Pi.single a (1 : ℂ) : Point) j) := by
        ext t; simp
      rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
      intro j
      rw [← hasDerivAt_iff_hasFDerivAt]
      by_cases hj : j = a
      · subst hj
        have hEq : (fun t : ℂ => shift y j t j) = fun t => y j + t := by
          ext t; simp [shift]
        rw [hEq, Pi.single_eq_same]
        exact (hasDerivAt_id (0 : ℂ)).const_add (y j)
      · have hEq : (fun t : ℂ => shift y a t j) = fun _ => y j := by
          ext t; simp [shift, hj]
        rw [hEq, Pi.single_eq_of_ne hj]
        exact hasDerivAt_const (0 : ℂ) (y j)
    have hcomp : HasDerivAt (fun t : ℂ => f (shift y a t)) (fderiv ℂ f y (Pi.single a (1 : ℂ))) 0 := by
      have hf' : HasFDerivAt f (fderiv ℂ f y) (shift y a 0) := by
        simpa [shift_zero] using hy.differentiableAt.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 hsh
    exact hcomp.deriv
  have hclm : AnalyticAt ℂ (fun L : Point →L[ℂ] ℂ => L (Pi.single a (1 : ℂ))) (fderiv ℂ f x) :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ))).analyticAt (fderiv ℂ f x)
  exact (hclm.comp hf.fderiv).congr hEv.symm

private theorem j6_frame_det_ne_zero {M F : Matrix Index Index ℂ}
    (hGram : Fᵀ * M * F = FixedTangent.metric) : F.det ≠ 0 := by
  have hmet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  intro h0
  have hd := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
  exact hmet hd.symm

private theorem j6_frameConn_smul (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (y v : Point) (a : ℂ) :
    j6FrameConn g F y (a • v) = a • j6FrameConn g F y v := by
  unfold j6FrameConn
  dsimp only
  have hM : Matrix.of (fun m i =>
      (∑ b : Index, (a • v) b * coordPartial b (fun z => F z m i) y) +
      ∑ b : Index, ∑ n : Index,
        connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
            (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
          (a • v) b * F y n i) =
      a • Matrix.of (fun m i =>
        (∑ b : Index, v b * coordPartial b (fun z => F z m i) y) +
        ∑ b : Index, ∑ n : Index,
          connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
            v b * F y n i) := by
    ext m i
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_add,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hM, Matrix.mul_smul]

private theorem regLT_smul (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (y v : Point) (a : ℂ) :
    j2RegularLTConnV6 g F y (a • v) = a • j2RegularLTConnV6 g F y v := by
  unfold j2RegularLTConnV6 j1FullSpinConn j1SpinConnBlock
  dsimp only
  rw [j6_frameConn_smul]
  have hU : SpinConnectionAlgebra.alpha (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.alpha (j6FrameConn g F y v) := by
    ext p q
    simp [SpinConnectionAlgebra.alpha]
    ring
  have hV : SpinConnectionAlgebra.beta (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.beta (j6FrameConn g F y v) := by
    ext p q
    simp [SpinConnectionAlgebra.beta]
    ring
  have hθ : i3SolderMat ((F y)⁻¹.mulVec (a • v)) = a • i3SolderMat ((F y)⁻¹.mulVec v) := by
    rw [Matrix.mulVec_smul]
    ext p q
    simp [i3SolderMat, Pi.smul_apply, smul_eq_mul]
  have hP : i3SolderMat ((F y)⁻¹.mulVec ((normalSchoutenSharp g y).mulVec (a • v))) =
      a • i3SolderMat ((F y)⁻¹.mulVec ((normalSchoutenSharp g y).mulVec v)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext p q
    simp [i3SolderMat, Pi.smul_apply, smul_eq_mul]
  rw [hU, hV, hθ, hP, Matrix.transpose_smul, ← smul_neg, j6_adj2_smul]
  rw [smul_comm Complex.I a, smul_comm Complex.I a, smul_add,
    ← j6_block4_smul, ← j6_block4_smul]
  simp only [smul_zero]

private theorem j6_frameConn_eta_skew
    (htrace : T_j_2_regular_flag_transport_v6)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ} {y : Point}
    (hy : ‖y‖ < ρ)
    (hgReg : ∀ z : Point, ‖z‖ < ρ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) z) ∧
      (∀ a b, g z a b = g z b a) ∧ (g z).det ≠ 0)
    (hRad : IsRadialFrameOn g ρ F)
    (v : Point) :
    let ω := j6FrameConn g F y v
    SpinConnectionAlgebra.EtaSkew ω ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha ω) ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta ω) ∧
    ω = SpinConnectionAlgebra.tensorSum
      (SpinConnectionAlgebra.alpha ω) (SpinConnectionAlgebra.beta ω) ∧
    (j2RegularLTConnV6 g F y v).trace = 0 := by
  let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
  let inv := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS
  have hyBall : y ∈ Metric.ball (0 : Point) ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hgS_eq : ∀ z ∈ Metric.ball (0 : Point) ρ, gS z = g z := by
    intro z hz
    have hz' : ‖z‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    ext a b; simp [gS, (hgReg z hz').2.1 a b]; ring
  have hgS_sym : ∀ z b d, gS z b d = gS z d b := fun z b d => by simp [gS, add_comm]
  have hgS_an : ∀ b d, AnalyticAt ℂ (fun z => gS z b d) y := fun b d =>
    analyticAt_const.mul (((hgReg y hy).1 b d).add ((hgReg y hy).1 d b))
  have hgS_inv : gS y * inv y = 1 := by
    have hu : IsUnit (gS y).det := isUnit_iff_ne_zero.mpr (by rw [hgS_eq y hyBall]; exact (hgReg y hy).2.2)
    exact Matrix.mul_nonsing_inv (gS y) hu
  have hGram_y : (F y)ᵀ * gS y * F y = FixedTangent.metric := by
    rw [hgS_eq y hyBall]; exact (hRad.2 y hyBall).2.1
  have hFdet : (F y).det ≠ 0 := j6_frame_det_ne_zero hGram_y
  have hF_mul : F y * (F y)⁻¹ = 1 := Matrix.mul_nonsing_inv (F y) (isUnit_iff_ne_zero.mpr hFdet)
  have hF_pair : ∀ u w : Point,
      MetricFrameOperations.pair (gS y) ((F y).mulVec u) ((F y).mulVec w) =
        MetricFrameOperations.pair FixedTangent.metric u w := by
    intro u w
    have hEq1 : ∀ M : Matrix Index Index ℂ, ∀ p q : Point,
        MetricFrameOperations.pair M p q = dotProduct p (M.mulVec q) := by
      intro M p q
      simp [MetricFrameOperations.pair, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hEq1, hEq1, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hGram_y,
      Matrix.dotProduct_mulVec]
  -- Define per-direction frame connection ω_a and show EtaSkew ω_a
  let ωa : Index → Matrix Index Index ℂ := fun a =>
    (F y)⁻¹ * Matrix.of (fun m i =>
      coordPartial a (fun z => F z m i) y +
      ∑ n : Index, connection gS inv y a n m * F y n i)
  have hω_sum : j6FrameConn g F y v = ∑ a : Index, v a • ωa a := by
    ext p q
    simp only [j6FrameConn, ωa, gS, inv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ => by ring
  have hEta_a : ∀ a : Index, SpinConnectionAlgebra.EtaSkew (ωa a) := by
    intro a i j
    have hm : ∀ b c, HasDerivAt (fun t => gS (shift y a t) b c) (metricFirst gS y a b c) 0 := by
      intro b c
      have hh : AnalyticAt ℂ (fun z => gS z b c) (shift y a 0) := by simpa [shift_zero] using hgS_an b c
      exact (hh.comp (FiniteWaveGeometry.analyticAt_shift y a)).differentiableAt.hasDerivAt
    have hdF : ∀ k b, HasDerivAt (fun t => F (shift y a t) b k)
        (coordPartial a (fun z => F z b k) y) 0 := by
      intro k b
      have hh : AnalyticAt ℂ (fun z => F z b k) (shift y a 0) := by
        simpa [shift_zero] using (hRad.2 y hyBall).1 b k
      exact (hh.comp (FiniteWaveGeometry.analyticAt_shift y a)).differentiableAt.hasDerivAt
    have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        ((hm b c).fun_mul (hdF i b)).fun_mul (hdF j c)))
    have ht : Tendsto (shift y a) (𝓝 0) (𝓝 y) := by
      simpa only [shift_zero] using ((continuous_shift y a).continuousAt (x := (0 : ℂ))).tendsto
    have he : (fun t => ∑ b : Index, ∑ c : Index,
        gS (shift y a t) b c * F (shift y a t) b i * F (shift y a t) c j) =ᶠ[𝓝 0]
        (fun _ => FixedTangent.metric i j) := by
      filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hyBall)] with t htB
      have hG : (F (shift y a t))ᵀ * gS (shift y a t) * F (shift y a t) = FixedTangent.metric := by
        rw [hgS_eq _ htB]; exact (hRad.2 _ htB).2.1
      have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hG
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hij
      rw [Finset.sum_comm] at hij
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hij
    have hz := (hp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (FixedTangent.metric i j))
    simp only [shift_zero] at hz
    have hdiff_gram :
        (∑ b : Index, ∑ c : Index, metricFirst gS y a b c * F y b i * F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => coordPartial a (fun z => F z b i) y) (fun c => F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => F y b i) (fun c => coordPartial a (fun z => F z c j) y) = 0 := by
      have h1 : (∑ b : Index, ∑ c : Index,
          ((metricFirst gS y a b c * F y b i + gS y b c * coordPartial a (fun z => F z b i) y) * F y c j +
            gS y b c * F y b i * coordPartial a (fun z => F z c j) y)) = 0 := hz
      simpa only [add_mul, mul_add, Finset.sum_add_distrib, MetricFrameOperations.pair, mul_assoc,
        mul_left_comm, mul_comm] using h1
    rw [MetricFrameConnection.metric_compatible_pair gS inv y hgS_inv hgS_sym a
      (fun b => F y b i) (fun c => F y c j)] at hdiff_gram
    let covF : Index → Point := fun k m =>
      coordPartial a (fun z => F z m k) y + ∑ n : Index, connection gS inv y a n m * F y n k
    have hcov_pair :
        MetricFrameOperations.pair (gS y) (covF i) (fun c => F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => F y b i) (covF j) = 0 := by
      have hL : MetricFrameOperations.pair (gS y) (covF i) (fun c => F y c j) =
          MetricFrameOperations.pair (gS y) (fun b => coordPartial a (fun z => F z b i) y) (fun c => F y c j) +
          MetricFrameOperations.pair (gS y) (MetricFrameConnection.connectionVector gS inv y a (fun b => F y b i))
            (fun c => F y c j) := by
        simp [covF, MetricFrameOperations.pair, MetricFrameConnection.connectionVector,
          add_mul, mul_add, Finset.sum_add_distrib]
      have hR : MetricFrameOperations.pair (gS y) (fun b => F y b i) (covF j) =
          MetricFrameOperations.pair (gS y) (fun b => F y b i) (fun c => coordPartial a (fun z => F z c j) y) +
          MetricFrameOperations.pair (gS y) (fun b => F y b i)
            (MetricFrameConnection.connectionVector gS inv y a (fun c => F y c j)) := by
        simp [covF, MetricFrameOperations.pair, MetricFrameConnection.connectionVector,
          mul_add, Finset.sum_add_distrib]
      rw [hL, hR]; linear_combination hdiff_gram
    have hcov_col : ∀ k, (F y).mulVec (fun r => ωa a r k) = covF k := by
      intro k
      have hcol : (F y * ωa a) = Matrix.of (fun m r => covF r m) := by
        simp only [ωa, ← Matrix.mul_assoc, hF_mul, Matrix.one_mul]; rfl
      funext m
      have hm := congrArg (fun M : Matrix Index Index ℂ => M m k) hcol
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hm
    have hF_col : ∀ k, (F y).mulVec (Pi.single k 1) = fun c => F y c k := by
      intro k; funext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcov_col i, ← hF_col j, ← hF_col i, ← hcov_col j, hF_pair, hF_pair] at hcov_pair
    simpa [MetricFrameOperations.pair, Pi.single_apply, mul_comm] using hcov_pair
  have hEta : SpinConnectionAlgebra.EtaSkew (j6FrameConn g F y v) := by
    intro i j
    rw [hω_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      arg 1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (∑ k : Index, FixedTangent.metric k j * (v a * ωa a k i)) +
        (∑ k : Index, FixedTangent.metric i k * (v a * ωa a k j)) =
        v a * ((∑ k : Index, FixedTangent.metric k j * ωa a k i) +
          (∑ k : Index, FixedTangent.metric i k * ωa a k j)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hEta_a a i j, mul_zero]
  have hU : SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha (j6FrameConn g F y v)) :=
    SpinConnectionAlgebra.trace_alpha _ hEta
  have hV : SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta (j6FrameConn g F y v)) :=
    SpinConnectionAlgebra.trace_beta _ hEta
  exact ⟨hEta, hU, hV, SpinConnectionAlgebra.decomposition _ hEta,
    htrace.1 _ _ _ _ hU hV⟩

private theorem j6_frameConn_analyticAt
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg0 : ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric)) (hρ : 0 < ρ) (hRad : IsRadialFrameOn g ρ F) :
    ∀ p q : Index, AnalyticAt ℂ (fun z : Point × Point => j6FrameConn g F z.1 z.2 p q) (0, 0) := by
  let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
  let inv := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS
  have hgS_an : ∀ a b, AnalyticAt ℂ (fun y => gS y a b) 0 := fun a b =>
    analyticAt_const.mul ((hg0.1 a b).add (hg0.1 b a))
  have hgS_0 : gS 0 = FixedTangent.metric := by
    ext a b
    have hs : FixedTangent.metric a b = FixedTangent.metric b a := FixedTangent.metric_symmetric a b
    simp [gS, hg0.2.2, hs]; ring
  have hDet0 : (gS 0).det ≠ 0 := by
    rw [hgS_0]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  have hinv_an : ∀ a b, AnalyticAt ℂ (fun y => inv y a b) 0 := fun a b =>
    j6_analyticAt_inv hgS_an hDet0 a b
  have hF_an : ∀ a b, AnalyticAt ℂ (fun y => F y a b) 0 :=
    (hRad.2 0 (by simpa using hρ)).1
  have hF_det0 : (F 0).det ≠ 0 := by rw [hRad.1, Matrix.det_one]; exact one_ne_zero
  have hFinv_an : ∀ a b, AnalyticAt ℂ (fun y => (F y)⁻¹ a b) 0 := fun a b =>
    j6_analyticAt_inv hF_an hF_det0 a b
  have hconn_an : ∀ a b m, AnalyticAt ℂ (fun y => connection gS inv y a b m) 0 := by
    intro a b m
    unfold connection CoordinateCurvature.lowerConnection metricFirst
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum Finset.univ fun c _ => ?_
    refine (hinv_an m c).mul ?_
    exact (((j6_analyticAt_coordPartial (hgS_an b c) a).add
      (j6_analyticAt_coordPartial (hgS_an a c) b)).sub
      (j6_analyticAt_coordPartial (hgS_an a b) c)).div analyticAt_const (by norm_num)
  have hv_an : ∀ a : Index, AnalyticAt ℂ (fun z : Point × Point => z.2 a) (0, 0) := fun a =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
      (ContinuousLinearMap.snd ℂ Point Point)).analyticAt (0, 0)
  intro p q
  have hEq : (fun z : Point × Point => j6FrameConn g F z.1 z.2 p q) =
      fun z => ∑ m : Index, (F z.1)⁻¹ p m *
        ((∑ a : Index, z.2 a * coordPartial a (fun x => F x m q) z.1) +
         ∑ a : Index, ∑ n : Index, connection gS inv z.1 a n m * z.2 a * F z.1 n q) := by
    funext z; simp [j6FrameConn, gS, inv, Matrix.mul_apply]
  rw [hEq]
  have hfst : AnalyticAt ℂ (fun z : Point × Point => z.1) (0, 0) :=
    (ContinuousLinearMap.fst ℂ Point Point).analyticAt (0, 0)
  refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
  refine ((hFinv_an p m).comp_of_eq hfst rfl).mul ?_
  refine (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hv_an a).mul ((j6_analyticAt_coordPartial (hF_an m q) a).comp_of_eq hfst rfl)).add ?_
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun n _ => ?_
  exact (((hconn_an a n m).comp_of_eq hfst rfl).mul
    (hv_an a)).mul ((hF_an n q).comp_of_eq hfst rfl)

private theorem regLT_analyticAt
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg0 : ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric)) (hρ : 0 < ρ) (hRad : IsRadialFrameOn g ρ F) :
    ∀ i j : Fin 4, AnalyticAt ℂ (fun p : Point × Point => j2RegularLTConnV6 g F p.1 p.2 i j) (0, 0) := by
  have hfc_an := j6_frameConn_analyticAt hg0 hρ hRad
  have hF_an : ∀ a b, AnalyticAt ℂ (fun y => F y a b) 0 := (hRad.2 0 (by simpa using hρ)).1
  have hF_det0 : (F 0).det ≠ 0 := by rw [hRad.1, Matrix.det_one]; exact one_ne_zero
  have hFinv_an : ∀ a b, AnalyticAt ℂ (fun y => (F y)⁻¹ a b) 0 := fun a b =>
    j6_analyticAt_inv hF_an hF_det0 a b
  have hv_an : ∀ a : Index, AnalyticAt ℂ (fun z : Point × Point => z.2 a) (0, 0) := fun a =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
      (ContinuousLinearMap.snd ℂ Point Point)).analyticAt (0, 0)
  have hU_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      SpinConnectionAlgebra.alpha (j6FrameConn g F z.1 z.2) p q) (0, 0) := fun p q =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (p, r) (q, r))
  have hV_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      SpinConnectionAlgebra.beta (j6FrameConn g F z.1 z.2) p q) (0, 0) := fun p q =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (r, p) (r, q))
  have hθ_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      i3SolderMat ((F z.1)⁻¹.mulVec z.2) p q) (0, 0) := by
    intro p q
    have hEq : (fun z : Point × Point => i3SolderMat ((F z.1)⁻¹.mulVec z.2) p q) =
        fun z => ∑ b : Index, (F z.1)⁻¹ (p, q) b * z.2 b := by
      ext z; simp [i3SolderMat, Matrix.mulVec, dotProduct]
    rw [hEq]
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    exact ((hFinv_an (p, q) b).comp (f := fun z : Point × Point => z.1) analyticAt_fst).mul (hv_an b)
  have hI_an : AnalyticAt ℂ (fun _ : Point × Point => Complex.I) (0, 0) := analyticAt_const
  have hgdet : (g 0).det ≠ 0 := by
    rw [hg0.2.2]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  let ψ := fun z : Point × Point =>
    i3SolderMat ((F z.1)⁻¹.mulVec ((normalSchoutenSharp g z.1).mulVec z.2))
  have hP_dir : ∀ p q, AnalyticAt ℂ (fun z => ψ z p q) (0, 0) := by
    intro p q
    have hEq : (fun z : Point × Point => ψ z p q) =
        fun z => ∑ b : Index, (F z.1)⁻¹ (p, q) b *
          ∑ c : Index, normalSchoutenSharp g z.1 b c * z.2 c := by
      rfl
    rw [hEq]
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    have hfst : AnalyticAt ℂ (fun z : Point × Point => z.1) (0,0) := analyticAt_fst
    have hf : AnalyticAt ℂ (fun z : Point × Point => (F z.1)⁻¹ (p,q) b) (0,0) := (hFinv_an (p,q) b).comp_of_eq hfst rfl
    have hg : AnalyticAt ℂ (fun z : Point × Point => ∑ c : Index, normalSchoutenSharp g z.1 b c * z.2 c) (0,0) := by
      exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        ((j1_analyticAt_normalSchoutenSharp g 0 hg0.1 hgdet b c).comp_of_eq hfst rfl).fun_mul (hv_an c)
    exact hf.fun_mul hg
  have hAdj_an : ∀ p q : Fin 2, AnalyticAt ℂ (fun z : Point × Point =>
      (Complex.I • j1Adj2 (ψ z)) p q) (0, 0) := by
    intro p q
    refine hI_an.mul (g := fun z => j1Adj2 (ψ z) p q) ?_
    fin_cases p <;> fin_cases q <;>
      dsimp only [j1Adj2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hP_dir 1 1
    · exact (hP_dir 0 1).neg
    · exact (hP_dir 1 0).neg
    · exact hP_dir 0 0
  have hEqFull : (fun z : Point × Point => j2RegularLTConnV6 g F z.1 z.2) =
      fun z => j1Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn g F z.1 z.2))
        (Complex.I • i3SolderMat ((F z.1)⁻¹.mulVec z.2))
        (Complex.I • j1Adj2 (ψ z))
        (-(SpinConnectionAlgebra.beta (j6FrameConn g F z.1 z.2)).transpose) := by
    funext z
    unfold j2RegularLTConnV6 j1FullSpinConn j1SpinConnBlock
    dsimp only
    rw [j6_block4_add, add_zero, zero_add, zero_add, add_zero]
  intro i j
  rw [show (fun p : Point × Point => j2RegularLTConnV6 g F p.1 p.2 i j) =
      fun p => j1Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn g F p.1 p.2))
        (Complex.I • i3SolderMat ((F p.1)⁻¹.mulVec p.2))
        (Complex.I • j1Adj2 (ψ p))
        (-(SpinConnectionAlgebra.beta (j6FrameConn g F p.1 p.2)).transpose) i j by
    funext p; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (congrFun hEqFull p)]
  exact j6_analyticAt_block4 hU_dir (fun p q => hI_an.mul (hθ_dir p q)) hAdj_an
    (fun p q => (hV_dir q p).neg) i j

theorem S_j_2_regular_connection_analytic_v6_v1
    (htrace : T_j_2_regular_flag_transport_v6) : T_j_2_regular_connection_analytic_v6 := by
  refine ⟨regLT_smul, @j6_frameConn_eta_skew htrace, ?_⟩
  intro g F ρ hg hρ hF
  exact ⟨j6_frameConn_analyticAt hg hρ hF, regLT_analyticAt hg hρ hF⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
