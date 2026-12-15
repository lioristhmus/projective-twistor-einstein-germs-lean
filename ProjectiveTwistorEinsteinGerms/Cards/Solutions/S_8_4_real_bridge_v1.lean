module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_complexify_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedConnectionReality
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Filter
open ActualMetricCovariantSlotCommutator ActualNonlinearMetricPullback
open ActualCoordinateCalculus ActualLCTransformation ActualGeodesicAcceleration
open ActualGeodesicNormality
open scoped BigOperators Topology Matrix ComplexConjugate

/-! ### Part 0: Frame matrices, continuous maps, and linear algebra contractions -/

private theorem physFrameMatrix_eq_toMatrix :
    physFrameMatrix = LinearMap.toMatrix' PhysicalFrame.complexFrameEquiv.toLinearMap := by
  ext a j
  change PhysicalFrame.frame j a = PhysicalFrame.coordinatesToPoint (Pi.single j (1 : ℂ)) a
  unfold PhysicalFrame.coordinatesToPoint
  simp [Pi.single_apply]

private theorem physFrame_PQ : physFrameMatrix * physFrameInvMatrix = 1 := by
  rw [physFrameMatrix_eq_toMatrix, physFrameInvMatrix, ← LinearMap.toMatrix'_comp]
  have h : PhysicalFrame.complexFrameEquiv.toLinearMap.comp
      PhysicalFrame.complexFrameEquiv.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => PhysicalFrame.complexFrameEquiv.apply_symm_apply v
  rw [h, LinearMap.toMatrix'_id]

private theorem physFrame_QP : physFrameInvMatrix * physFrameMatrix = 1 := by
  rw [physFrameMatrix_eq_toMatrix, physFrameInvMatrix, ← LinearMap.toMatrix'_comp]
  have h : PhysicalFrame.complexFrameEquiv.symm.toLinearMap.comp
      PhysicalFrame.complexFrameEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => PhysicalFrame.complexFrameEquiv.symm_apply_apply v
  rw [h, LinearMap.toMatrix'_id]

private theorem physFrame_PT_QT : physFrameMatrixᵀ * physFrameInvMatrixᵀ = 1 := by
  rw [← Matrix.transpose_mul, physFrame_QP, Matrix.transpose_one]

private theorem physFrame_QT_PT : physFrameInvMatrixᵀ * physFrameMatrixᵀ = 1 := by
  rw [← Matrix.transpose_mul, physFrame_PQ, Matrix.transpose_one]

private theorem dotProduct_PT_mulVec_Q_mulVec (u w : Index → ℂ) :
    dotProduct (physFrameMatrixᵀ *ᵥ u) (physFrameInvMatrix *ᵥ w) = dotProduct u w := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, physFrame_PQ, Matrix.vecMul_one]

private theorem det_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

private theorem map_ofReal_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem toPhysMetric_fromPhysMetric (G : PhysMetricField) :
    toPhysMetric (fromPhysMetric G) = G := by
  funext y
  unfold toPhysMetric fromPhysMetric
  rw [PhysicalFrame.coordinates_left_inverse]
  calc
    physFrameMatrixᵀ * (physFrameInvMatrixᵀ * G y * physFrameInvMatrix) * physFrameMatrix =
        (physFrameMatrixᵀ * physFrameInvMatrixᵀ) * G y * (physFrameInvMatrix * physFrameMatrix) := by
      simp only [Matrix.mul_assoc]
    _ = G y := by rw [physFrame_PT_QT, physFrame_QP, Matrix.one_mul, Matrix.mul_one]

private theorem fromPhysMetric_toPhysMetric (g : MetricField) :
    fromPhysMetric (toPhysMetric g) = g := by
  funext x
  unfold fromPhysMetric toPhysMetric
  rw [PhysicalFrame.coordinates_right_inverse]
  calc
    physFrameInvMatrixᵀ * (physFrameMatrixᵀ * g x * physFrameMatrix) * physFrameInvMatrix =
        (physFrameInvMatrixᵀ * physFrameMatrixᵀ) * g x * (physFrameMatrix * physFrameInvMatrix) := by
      simp only [Matrix.mul_assoc]
    _ = g x := by rw [physFrame_QT_PT, physFrame_PQ, Matrix.one_mul, Matrix.mul_one]

private def coordToPointCLM : PhysPoint →L[ℂ] Point :=
  PhysicalFrame.complexFrameEquiv.toLinearMap.toContinuousLinearMap

private def pointToCoordCLM : Point →L[ℂ] PhysPoint :=
  PhysicalFrame.complexFrameEquiv.symm.toLinearMap.toContinuousLinearMap

private def ofRealVecCLM4 : RealPoint →L[ℝ] PhysPoint :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private theorem ofRealVec4_zero : ofRealVec (0 : RealPoint) = 0 := by
  funext i
  simp [ofRealVec]

private theorem coordToPoint_zero : PhysicalFrame.coordinatesToPoint 0 = 0 :=
  map_zero PhysicalFrame.complexFrameEquiv

private theorem pointToCoord_zero : PhysicalFrame.pointToCoordinates 0 = 0 :=
  map_zero PhysicalFrame.complexFrameEquiv.symm

private theorem tendsto_ofRealVec4 (u : RealPoint) :
    Tendsto (ofRealVec (N := 4)) (𝓝 u) (𝓝 (ofRealVec u)) :=
  (ofRealVecCLM4.continuous.continuousAt (x := u)).tendsto

private theorem tendsto_coordToPoint (y : PhysPoint) :
    Tendsto PhysicalFrame.coordinatesToPoint (𝓝 y) (𝓝 (PhysicalFrame.coordinatesToPoint y)) :=
  (coordToPointCLM.continuous.continuousAt (x := y)).tendsto

private theorem tendsto_pointToCoord (x : Point) :
    Tendsto PhysicalFrame.pointToCoordinates (𝓝 x) (𝓝 (PhysicalFrame.pointToCoordinates x)) :=
  (pointToCoordCLM.continuous.continuousAt (x := x)).tendsto

private theorem analyticAt_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y)) (i j : Fin 4) :
    AnalyticAt ℂ (fun z => toPhysMetric g z i j) y := by
  change AnalyticAt ℂ (fun z => ∑ b : Index,
    (∑ a : Index, physFrameMatrix a i * g (PhysicalFrame.coordinatesToPoint z) a b) *
      physFrameMatrix b j) y
  apply Finset.analyticAt_fun_sum
  intro b _
  apply AnalyticAt.fun_mul _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro a _
  exact analyticAt_const.fun_mul
    ((hg a b).comp_of_eq (coordToPointCLM.analyticAt y) rfl)

private theorem analyticAt_fromPhysMetric (G : PhysMetricField) (x : Point)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) (PhysicalFrame.pointToCoordinates x)) (a b : Index) :
    AnalyticAt ℂ (fun z => fromPhysMetric G z a b) x := by
  change AnalyticAt ℂ (fun z => ∑ j : Fin 4,
    (∑ i : Fin 4, physFrameInvMatrix i a * G (PhysicalFrame.pointToCoordinates z) i j) *
      physFrameInvMatrix j b) x
  apply Finset.analyticAt_fun_sum
  intro j _
  apply AnalyticAt.fun_mul _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.fun_mul
    ((hG i j).comp_of_eq (pointToCoordCLM.analyticAt x) rfl)

private theorem hasDerivAt_comp_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {w : E} {t : ℝ} (hg : HasDerivAt g w (t : ℂ)) :
    HasDerivAt (fun s : ℝ => g (s : ℂ)) w t := by
  have h1 := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (Complex.ofRealCLM.hasDerivAt (x := t))
  have hw : ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ) (Complex.ofRealCLM 1) = w := by
    change (1 : ℂ) • w = w
    exact one_smul ℂ w
  exact h1.congr_deriv hw

private theorem hasDerivAt_affine_line_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u

private theorem hasDerivAt_smul_const_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ℂ} {f' t : ℂ} (hf : HasDerivAt f f' t) (v : E) :
    HasDerivAt (fun s => f s • v) (f' • v) t :=
  hf.smul_const v

private theorem hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h := (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  have hw : ((ContinuousLinearMap.toSpanSingleton ℝ f').prod
      (ContinuousLinearMap.toSpanSingleton ℝ g')) (1 : ℝ) = (f', g') := by
    apply Prod.ext <;> exact one_smul ℝ _
  exact h.congr_deriv hw

/-! ### Part 1: Complex physical-frame Ricci and constant-frame transformation -/

private def physShift (y : PhysPoint) (i : Fin 4) (t : ℂ) : PhysPoint :=
  fun j => y j + if j = i then t else 0

private def physPartial (i : Fin 4) (f : PhysPoint → ℂ) (y : PhysPoint) : ℂ :=
  deriv (fun t : ℂ => f (physShift y i t)) 0

private def physMetricFirst (G : PhysMetricField) (y : PhysPoint) (i b c : Fin 4) : ℂ :=
  physPartial i (fun z => G z b c) y

private def physLowerConnection (G : PhysMetricField) (y : PhysPoint) (b c d : Fin 4) : ℂ :=
  (physMetricFirst G y b c d + physMetricFirst G y c b d - physMetricFirst G y d b c) / 2

private def physInverse (G : PhysMetricField) (y : PhysPoint) : Matrix (Fin 4) (Fin 4) ℂ :=
  (G y)⁻¹

private def physConnection (G : PhysMetricField) (y : PhysPoint) (b c m : Fin 4) : ℂ :=
  ((physInverse G y).mulVec (fun n => physLowerConnection G y b c n)) m

private def physRaisedCurvature (G : PhysMetricField) (y : PhysPoint) (a b c m : Fin 4) : ℂ :=
  physPartial a (fun z => physConnection G z b c m) y -
    physPartial b (fun z => physConnection G z a c m) y +
      ∑ n : Fin 4, (physConnection G y a n m * physConnection G y b c n -
        physConnection G y b n m * physConnection G y a c n)

private def physCurvature (G : PhysMetricField) (y : PhysPoint) (a b c d : Fin 4) : ℂ :=
  ∑ m : Fin 4, G y d m * physRaisedCurvature G y a b c m

private def physRicci (G : PhysMetricField) (y : PhysPoint) (b c : Fin 4) : ℂ :=
  ∑ a : Fin 4, ∑ d : Fin 4, physInverse G y a d * physCurvature G y a b c d

private theorem physShift_eq_add (y : PhysPoint) (i : Fin 4) (t : ℂ) :
    physShift y i t = y + t • Pi.single i (1 : ℂ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [physShift]
  · simp [physShift, hj]

private theorem hasDerivAt_physShift (y : PhysPoint) (i : Fin 4) :
    HasDerivAt (physShift y i) (Pi.single i (1 : ℂ)) 0 := by
  have hfun : physShift y i = fun t : ℂ => y + t • Pi.single i (1 : ℂ) :=
    funext fun t => physShift_eq_add y i t
  rw [hfun]
  exact DirectionalDerivatives.hasDerivAt_affine_line y (Pi.single i (1 : ℂ))

private theorem physPartial_eq_fderiv (f : PhysPoint → ℂ) (y : PhysPoint)
    (hf : DifferentiableAt ℂ f y) (i : Fin 4) :
    physPartial i f y = fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  have hd : HasDerivAt (fun t : ℂ => f (physShift y i t)) (fderiv ℂ f y (Pi.single i (1 : ℂ))) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_physShift y i)
      (by simp [physShift_eq_add])
  exact hd.deriv

private theorem analyticAt_physPartial (f : PhysPoint → ℂ) (y : PhysPoint)
    (hf : AnalyticAt ℂ f y) (i : Fin 4) :
    AnalyticAt ℂ (physPartial i f) y :=
  (DirectionalDerivatives.analyticAt_directional hf (Pi.single i (1 : ℂ))).congr
    (hf.eventually_analyticAt.mono fun z hz => (physPartial_eq_fderiv f z hz.differentiableAt i).symm)

private theorem physPartial_congr (f₁ f₂ : PhysPoint → ℂ) (y : PhysPoint) (i : Fin 4)
    (h : f₁ =ᶠ[𝓝 y] f₂) : physPartial i f₁ y = physPartial i f₂ y := by
  have ht : Tendsto (physShift y i) (𝓝 (0 : ℂ)) (𝓝 y) := by
    have h0 : physShift y i 0 = y := by simp [physShift_eq_add]
    simpa only [h0] using (hasDerivAt_physShift y i).continuousAt.tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem analyticAt_physConnection (G : PhysMetricField) (y : PhysPoint)
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) y) (hd : (G y).det ≠ 0) (b c m : Fin 4) :
    AnalyticAt ℂ (fun z => physConnection G z b c m) y := by
  unfold physConnection Matrix.mulVec dotProduct
  apply Finset.analyticAt_fun_sum
  intro n _
  apply (AnalyticMatrixInverse.analyticAt_inverse_component G hG hd m n).fun_mul
  unfold physLowerConnection physMetricFirst
  exact (((analyticAt_physPartial _ y (hG c n) b).fun_add
    (analyticAt_physPartial _ y (hG b n) c)).fun_sub
    (analyticAt_physPartial _ y (hG b c) n)).div_const

private theorem analyticAt_physRicci (G : PhysMetricField) (y : PhysPoint)
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) y) (hd : (G y).det ≠ 0) (b c : Fin 4) :
    AnalyticAt ℂ (fun z => physRicci G z b c) y := by
  unfold physRicci
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply (AnalyticMatrixInverse.analyticAt_inverse_component G hG hd a d).fun_mul
  unfold physCurvature
  apply Finset.analyticAt_fun_sum
  intro m _
  apply (hG d m).fun_mul
  unfold physRaisedCurvature
  apply ((analyticAt_physPartial _ y (analyticAt_physConnection G y hG hd b c m) a).fun_sub
    (analyticAt_physPartial _ y (analyticAt_physConnection G y hG hd a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((analyticAt_physConnection G y hG hd a n m).fun_mul
    (analyticAt_physConnection G y hG hd b c n)).fun_sub
    ((analyticAt_physConnection G y hG hd b n m).fun_mul
      (analyticAt_physConnection G y hG hd a c n))

private theorem physPartial_comp_coordToPoint (f : Point → ℂ) (y : PhysPoint) (i : Fin 4)
    (hf : DifferentiableAt ℂ f (PhysicalFrame.coordinatesToPoint y)) :
    physPartial i (fun z => f (PhysicalFrame.coordinatesToPoint z)) y =
      ∑ a : Index, physFrameMatrix a i * coordPartial a f (PhysicalFrame.coordinatesToPoint y) := by
  have hcomp : DifferentiableAt ℂ (fun z => f (PhysicalFrame.coordinatesToPoint z)) y :=
    hf.comp y coordToPointCLM.differentiableAt
  rw [physPartial_eq_fderiv _ y hcomp i]
  have hfderiv : fderiv ℂ (fun z => f (PhysicalFrame.coordinatesToPoint z)) y (Pi.single i (1 : ℂ)) =
      fderiv ℂ f (PhysicalFrame.coordinatesToPoint y) (PhysicalFrame.frame i) := by
    have h1 := congrArg (fun L : PhysPoint →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
      (fderiv_comp y hf coordToPointCLM.differentiableAt)
    change fderiv ℂ (fun z => f (PhysicalFrame.coordinatesToPoint z)) y (Pi.single i (1 : ℂ)) =
      fderiv ℂ f (PhysicalFrame.coordinatesToPoint y)
        (fderiv ℂ coordToPointCLM y (Pi.single i (1 : ℂ))) at h1
    rw [h1, ContinuousLinearMap.fderiv]
    congr 1
    change PhysicalFrame.coordinatesToPoint (Pi.single i (1 : ℂ)) = PhysicalFrame.frame i
    funext a
    simp [PhysicalFrame.coordinatesToPoint, Pi.single_apply]
  rw [hfderiv, clm_apply_coordinate_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [ActualSpinTaylor.coordPartial_eq_fderiv f (PhysicalFrame.coordinatesToPoint y) hf a]
  change _ * physFrameMatrix a i = _
  ring

private theorem physPartial_const_mul (c : ℂ) (f : PhysPoint → ℂ) (y : PhysPoint) (i : Fin 4)
    (hf : DifferentiableAt ℂ f y) :
    physPartial i (fun z => c * f z) y = c * physPartial i f y := by
  rw [physPartial_eq_fderiv _ y (hf.const_mul c) i, physPartial_eq_fderiv f y hf i]
  exact congrArg (fun L : PhysPoint →L[ℂ] ℂ => L (Pi.single i (1 : ℂ))) (fderiv_const_mul hf c)

private theorem physPartial_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PhysPoint → ℂ)
    (y : PhysPoint) (hf : ∀ k ∈ s, DifferentiableAt ℂ (f k) y) (i : Fin 4) :
    physPartial i (fun z => ∑ k ∈ s, f k z) y = ∑ k ∈ s, physPartial i (f k) y := by
  have hsum : DifferentiableAt ℂ (fun z => ∑ k ∈ s, f k z) y :=
    (HasFDerivAt.fun_sum (u := s) (fun k hk => (hf k hk).hasFDerivAt)).differentiableAt
  rw [physPartial_eq_fderiv _ y hsum i, fderiv_fun_sum hf, sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  exact (physPartial_eq_fderiv (f k) y (hf k hk) i).symm

private theorem physMetricFirst_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (i j k : Fin 4) :
    physMetricFirst (toPhysMetric g) y i j k =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          metricFirst g (PhysicalFrame.coordinatesToPoint y) a b c := by
  have hGeq : (fun z => toPhysMetric g z j k) =
      (fun z => ∑ b : Index, ∑ c : Index,
        (physFrameMatrix b j * physFrameMatrix c k) * g (PhysicalFrame.coordinatesToPoint z) b c) := by
    funext z
    change (∑ c : Index, (∑ b : Index, physFrameMatrix b j * g (PhysicalFrame.coordinatesToPoint z) b c) *
      physFrameMatrix c k) = _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  have hdiff (b c : Index) : DifferentiableAt ℂ (fun z => g (PhysicalFrame.coordinatesToPoint z) b c) y :=
    (hg b c).differentiableAt.comp y coordToPointCLM.differentiableAt
  unfold physMetricFirst
  rw [hGeq, physPartial_finset_sum Finset.univ _ y (fun b _ =>
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      ((hdiff b c).const_mul _).hasFDerivAt)).differentiableAt) i]
  calc
    (∑ b : Index, physPartial i (fun z => ∑ c : Index,
        (physFrameMatrix b j * physFrameMatrix c k) * g (PhysicalFrame.coordinatesToPoint z) b c) y) =
        ∑ b : Index, ∑ c : Index, (physFrameMatrix b j * physFrameMatrix c k) *
          ∑ a : Index, physFrameMatrix a i *
            metricFirst g (PhysicalFrame.coordinatesToPoint y) a b c := by
      apply Finset.sum_congr rfl; intro b _
      rw [physPartial_finset_sum Finset.univ _ y (fun c _ => (hdiff b c).const_mul _) i]
      apply Finset.sum_congr rfl; intro c _
      rw [physPartial_const_mul _ _ y i (hdiff b c),
        physPartial_comp_coordToPoint (fun x => g x b c) y i (hg b c).differentiableAt]
      rfl
    _ = ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          metricFirst g (PhysicalFrame.coordinatesToPoint y) a b c := by
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      ring

private theorem physLowerConnection_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (j k l : Fin 4) :
    physLowerConnection (toPhysMetric g) y j k l =
      (physFrameMatrixᵀ *ᵥ (fun d : Index =>
        ∑ b : Index, ∑ c : Index,
          physFrameMatrix b j * physFrameMatrix c k *
            lowerConnection (metricFirst g (PhysicalFrame.coordinatesToPoint y)) b c d)) l := by
  unfold physLowerConnection lowerConnection
  rw [physMetricFirst_toPhysMetric g y hg j k l,
    physMetricFirst_toPhysMetric g y hg k j l,
    physMetricFirst_toPhysMetric g y hg l j k]
  have h2 : (∑ c : Index, ∑ b : Index, ∑ d : Index,
      physFrameMatrix c k * physFrameMatrix b j * physFrameMatrix d l *
        metricFirst g (PhysicalFrame.coordinatesToPoint y) c b d) =
      ∑ b : Index, ∑ c : Index, ∑ d : Index,
        physFrameMatrix b j * physFrameMatrix c k * physFrameMatrix d l *
          metricFirst g (PhysicalFrame.coordinatesToPoint y) c b d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h3 : (∑ d : Index, ∑ b : Index, ∑ c : Index,
      physFrameMatrix d l * physFrameMatrix b j * physFrameMatrix c k *
        metricFirst g (PhysicalFrame.coordinatesToPoint y) d b c) =
      ∑ b : Index, ∑ c : Index, ∑ d : Index,
        physFrameMatrix b j * physFrameMatrix c k * physFrameMatrix d l *
          metricFirst g (PhysicalFrame.coordinatesToPoint y) d b c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  rw [h2, h3]
  have hrhs : (physFrameMatrixᵀ *ᵥ (fun d : Index =>
      ∑ b : Index, ∑ c : Index,
        physFrameMatrix b j * physFrameMatrix c k *
          ((metricFirst g (PhysicalFrame.coordinatesToPoint y) b c d +
            metricFirst g (PhysicalFrame.coordinatesToPoint y) c b d -
            metricFirst g (PhysicalFrame.coordinatesToPoint y) d b c) / 2))) l =
      ∑ b : Index, ∑ c : Index, ∑ d : Index,
        physFrameMatrix d l * (physFrameMatrix b j * physFrameMatrix c k *
          ((metricFirst g (PhysicalFrame.coordinatesToPoint y) b c d +
            metricFirst g (PhysicalFrame.coordinatesToPoint y) c b d -
            metricFirst g (PhysicalFrame.coordinatesToPoint y) d b c) / 2)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
  rw [hrhs]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

private theorem physInverse_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) :
    physInverse (toPhysMetric g) y =
      physFrameInvMatrix * ordinaryMetricInverse g (PhysicalFrame.coordinatesToPoint y) *
        physFrameInvMatrixᵀ := by
  let M := g (PhysicalFrame.coordinatesToPoint y)
  let N := physFrameInvMatrix * M⁻¹ * physFrameInvMatrixᵀ
  have hMN : toPhysMetric g y * N = 1 := by
    change (physFrameMatrixᵀ * M * physFrameMatrix) *
      (physFrameInvMatrix * M⁻¹ * physFrameInvMatrixᵀ) = 1
    calc
      (physFrameMatrixᵀ * M * physFrameMatrix) *
          (physFrameInvMatrix * M⁻¹ * physFrameInvMatrixᵀ) =
          physFrameMatrixᵀ * M * (physFrameMatrix * physFrameInvMatrix) *
            M⁻¹ * physFrameInvMatrixᵀ := by simp only [Matrix.mul_assoc]
      _ = physFrameMatrixᵀ * (M * M⁻¹) * physFrameInvMatrixᵀ := by
        rw [physFrame_PQ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = physFrameMatrixᵀ * physFrameInvMatrixᵀ := by
        rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]
      _ = 1 := physFrame_PT_QT
  have hdet : (toPhysMetric g y).det ≠ 0 := by
    have h1 : (toPhysMetric g y).det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  have hleft : physInverse (toPhysMetric g) y * toPhysMetric g y = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  exact left_inv_eq_right_inv hleft hMN

private theorem physConnection_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (j k m : Fin 4) :
    physConnection (toPhysMetric g) y j k m =
      (physFrameInvMatrix *ᵥ (fun p : Index =>
        ∑ b : Index, ∑ c : Index,
          physFrameMatrix b j * physFrameMatrix c k *
            connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint y) b c p)) m := by
  let x := PhysicalFrame.coordinatesToPoint y
  let I := ordinaryMetricInverse g x
  let v : Index → ℂ := fun d =>
    ∑ b : Index, ∑ c : Index,
      physFrameMatrix b j * physFrameMatrix c k * lowerConnection (metricFirst g x) b c d
  have hlow : (fun l => physLowerConnection (toPhysMetric g) y j k l) = physFrameMatrixᵀ *ᵥ v :=
    funext fun l => physLowerConnection_toPhysMetric g y hg j k l
  unfold physConnection
  rw [physInverse_toPhysMetric g y hd, hlow, Matrix.mulVec_mulVec]
  have hmat : (physFrameInvMatrix * I * physFrameInvMatrixᵀ) * physFrameMatrixᵀ =
      physFrameInvMatrix * I := by
    calc
      (physFrameInvMatrix * I * physFrameInvMatrixᵀ) * physFrameMatrixᵀ =
          physFrameInvMatrix * I * (physFrameInvMatrixᵀ * physFrameMatrixᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = physFrameInvMatrix * I := by rw [physFrame_QT_PT, Matrix.mul_one]
  rw [hmat, ← Matrix.mulVec_mulVec]
  congr 1
  funext p
  simp only [Matrix.mulVec, dotProduct, v, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  unfold connection Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  ring

private theorem det_eventually_ne_zero_at_pt (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) x) (hd : (g x).det ≠ 0) :
    ∀ᶠ z in 𝓝 x, (∀ a b, AnalyticAt ℂ (fun w => g w a b) z) ∧ (g z).det ≠ 0 := by
  have hall : ∀ᶠ z in 𝓝 x, ∀ a b, AnalyticAt ℂ (fun w => g w a b) z :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hg a b).eventually_analyticAt
  have hdet : ∀ᶠ z in 𝓝 x, (g z).det ≠ 0 := by
    have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((g x).det) :=
      isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hd)
    have he := (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.tendsto.eventually hn
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using he
  exact hall.and hdet

private theorem physPartial_physConnection_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (i j k m : Fin 4) :
    physPartial i (fun z => physConnection (toPhysMetric g) z j k m) y =
      (physFrameInvMatrix *ᵥ (fun p : Index =>
        ∑ a : Index, ∑ b : Index, ∑ c : Index,
          physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
            coordPartial a (fun x => connection g (ordinaryMetricInverse g) x b c p)
              (PhysicalFrame.coordinatesToPoint y))) m := by
  let x := PhysicalFrame.coordinatesToPoint y
  have hloc : ∀ᶠ z in 𝓝 y,
      (∀ a b, AnalyticAt ℂ (fun w => g w a b) (PhysicalFrame.coordinatesToPoint z)) ∧
      (g (PhysicalFrame.coordinatesToPoint z)).det ≠ 0 :=
    (tendsto_coordToPoint y).eventually (det_eventually_ne_zero_at_pt g x hg hd)
  have heq : (fun z => physConnection (toPhysMetric g) z j k m) =ᶠ[𝓝 y]
      (fun z => ∑ p : Index, ∑ b : Index, ∑ c : Index,
        (physFrameInvMatrix m p * physFrameMatrix b j * physFrameMatrix c k) *
          connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint z) b c p) := by
    filter_upwards [hloc] with z hz
    rw [physConnection_toPhysMetric g z hz.1 hz.2 j k m]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  have hdiff (b c p : Index) : DifferentiableAt ℂ
      (fun z => connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint z) b c p) y := by
    change DifferentiableAt ℂ
      ((fun w => connection g (ordinaryMetricInverse g) w b c p) ∘ coordToPointCLM) y
    exact (analyticAt_connection g x hg hd b c p).differentiableAt.comp y
      coordToPointCLM.differentiableAt
  rw [physPartial_congr _ _ y i heq]
  rw [physPartial_finset_sum Finset.univ _ y (fun p _ =>
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        ((hdiff b c p).const_mul _).hasFDerivAt)))).differentiableAt) i]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [physPartial_finset_sum Finset.univ _ y (fun b _ =>
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      ((hdiff b c p).const_mul _).hasFDerivAt)).differentiableAt) i]
  calc
    (∑ b : Index, physPartial i (fun z => ∑ c : Index,
        (physFrameInvMatrix m p * physFrameMatrix b j * physFrameMatrix c k) *
          connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint z) b c p) y) =
        ∑ b : Index, ∑ c : Index,
          (physFrameInvMatrix m p * physFrameMatrix b j * physFrameMatrix c k) *
            ∑ a : Index, physFrameMatrix a i *
              coordPartial a (fun w => connection g (ordinaryMetricInverse g) w b c p) x := by
      apply Finset.sum_congr rfl; intro b _
      rw [physPartial_finset_sum Finset.univ _ y (fun c _ => (hdiff b c p).const_mul _) i]
      apply Finset.sum_congr rfl; intro c _
      rw [physPartial_const_mul _ _ y i (hdiff b c p),
        physPartial_comp_coordToPoint (fun w => connection g (ordinaryMetricInverse g) w b c p) y i
          (analyticAt_connection g x hg hd b c p).differentiableAt]
    _ = ∑ a : Index, ∑ b : Index, ∑ c : Index,
          physFrameInvMatrix m p *
            (physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
              coordPartial a (fun w => connection g (ordinaryMetricInverse g) w b c p) x) := by
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      ring

private theorem physConnection_quad_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (i j k m : Fin 4) :
    (∑ n : Fin 4, physConnection (toPhysMetric g) y i n m *
        physConnection (toPhysMetric g) y j k n) =
      (physFrameInvMatrix *ᵥ (fun p : Index =>
        ∑ a : Index, ∑ b : Index, ∑ c : Index,
          physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
            ∑ q : Index,
              connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint y) a q p *
                connection g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint y) b c q)) m := by
  let x := PhysicalFrame.coordinatesToPoint y
  let Γ := connection g (ordinaryMetricInverse g) x
  let u : Index → ℂ := fun q =>
    ∑ p : Index, ∑ a : Index, physFrameInvMatrix m p * physFrameMatrix a i * Γ a q p
  let w : Index → ℂ := fun q =>
    ∑ b : Index, ∑ c : Index, physFrameMatrix b j * physFrameMatrix c k * Γ b c q
  have h1 (n : Fin 4) : physConnection (toPhysMetric g) y i n m = (physFrameMatrixᵀ *ᵥ u) n := by
    rw [physConnection_toPhysMetric g y hg hd i n m]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro q _
    change physFrameInvMatrix m p * (physFrameMatrix a i * physFrameMatrix q n * Γ a q p) =
      physFrameMatrix q n * (physFrameInvMatrix m p * physFrameMatrix a i * Γ a q p)
    ring
  have h2 (n : Fin 4) : physConnection (toPhysMetric g) y j k n = (physFrameInvMatrix *ᵥ w) n :=
    physConnection_toPhysMetric g y hg hd j k n
  have hdot : (∑ n : Fin 4, physConnection (toPhysMetric g) y i n m *
      physConnection (toPhysMetric g) y j k n) = dotProduct u w := by
    calc
      (∑ n : Fin 4, physConnection (toPhysMetric g) y i n m *
          physConnection (toPhysMetric g) y j k n) =
          dotProduct (physFrameMatrixᵀ *ᵥ u) (physFrameInvMatrix *ᵥ w) := by
        apply Finset.sum_congr rfl; intro n _
        rw [h1 n, h2 n]
      _ = dotProduct u w := dotProduct_PT_mulVec_Q_mulVec u w
  rw [hdot]
  have hexpL : dotProduct u w =
      ∑ q : Index, ∑ p : Index, ∑ a : Index, ∑ b : Index, ∑ c : Index,
        (physFrameInvMatrix m p * physFrameMatrix a i * Γ a q p) *
          (physFrameMatrix b j * physFrameMatrix c k * Γ b c q) := by
    unfold dotProduct
    apply Finset.sum_congr rfl; intro q _
    dsimp only [u, w]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hexpR : (physFrameInvMatrix *ᵥ (fun p : Index =>
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          ∑ q : Index, Γ a q p * Γ b c q)) m =
      ∑ p : Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ q : Index,
        physFrameInvMatrix m p * (physFrameMatrix a i * physFrameMatrix b j *
          physFrameMatrix c k * (Γ a q p * Γ b c q)) := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
  rw [hexpL]
  change _ = (physFrameInvMatrix *ᵥ (fun p : Index =>
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          ∑ q : Index, Γ a q p * Γ b c q)) m
  rw [hexpR]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro q _
  ring

private theorem physRaisedCurvature_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (i j k m : Fin 4) :
    physRaisedCurvature (toPhysMetric g) y i j k m =
      (physFrameInvMatrix *ᵥ (fun p : Index =>
        ∑ a : Index, ∑ b : Index, ∑ c : Index,
          physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
            raisedCurvature g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint y) a b c p)) m := by
  let x := PhysicalFrame.coordinatesToPoint y
  unfold physRaisedCurvature
  rw [Finset.sum_sub_distrib,
    physPartial_physConnection_toPhysMetric g y hg hd i j k m,
    physPartial_physConnection_toPhysMetric g y hg hd j i k m,
    physConnection_quad_toPhysMetric g y hg hd i j k m,
    physConnection_quad_toPhysMetric g y hg hd j i k m]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [← mul_sub, ← mul_sub, ← mul_add]
  congr 1
  have hswap1 : (∑ b : Index, ∑ a : Index, ∑ c : Index,
      physFrameMatrix b j * physFrameMatrix a i * physFrameMatrix c k *
        coordPartial b (fun w => connection g (ordinaryMetricInverse g) w a c p) x) =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          coordPartial b (fun w => connection g (ordinaryMetricInverse g) w a c p) x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  have hswap2 : (∑ b : Index, ∑ a : Index, ∑ c : Index,
      physFrameMatrix b j * physFrameMatrix a i * physFrameMatrix c k *
        ∑ q : Index, connection g (ordinaryMetricInverse g) x b q p *
          connection g (ordinaryMetricInverse g) x a c q) =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
          ∑ q : Index, connection g (ordinaryMetricInverse g) x b q p *
            connection g (ordinaryMetricInverse g) x a c q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  change (∑ a, ∑ b, ∑ c, physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
        coordPartial a (fun w => connection g (ordinaryMetricInverse g) w b c p) x) -
      (∑ b, ∑ a, ∑ c, physFrameMatrix b j * physFrameMatrix a i * physFrameMatrix c k *
        coordPartial b (fun w => connection g (ordinaryMetricInverse g) w a c p) x) +
      ((∑ a, ∑ b, ∑ c, physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k *
        ∑ q, connection g (ordinaryMetricInverse g) x a q p *
          connection g (ordinaryMetricInverse g) x b c q) -
       (∑ b, ∑ a, ∑ c, physFrameMatrix b j * physFrameMatrix a i * physFrameMatrix c k *
        ∑ q, connection g (ordinaryMetricInverse g) x b q p *
          connection g (ordinaryMetricInverse g) x a c q)) = _
  rw [hswap1, hswap2]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  unfold raisedCurvature
  rw [Finset.sum_sub_distrib]
  ring

private theorem physCurvature_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (i j k l : Fin 4) :
    physCurvature (toPhysMetric g) y i j k l =
      (physFrameMatrixᵀ * Matrix.of (fun a d : Index =>
        ∑ b : Index, ∑ c : Index,
          physFrameMatrix b j * physFrameMatrix c k *
            curvature g (ordinaryMetricInverse g) (PhysicalFrame.coordinatesToPoint y) a b c d) *
        physFrameMatrix) i l := by
  let x := PhysicalFrame.coordinatesToPoint y
  let R := raisedCurvature g (ordinaryMetricInverse g) x
  let u : Index → ℂ := fun p => ∑ d : Index, physFrameMatrix d l * g x d p
  let w : Index → ℂ := fun p =>
    ∑ a : Index, ∑ b : Index, ∑ c : Index,
      physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k * R a b c p
  have h1 (m : Fin 4) : toPhysMetric g y l m = (physFrameMatrixᵀ *ᵥ u) m := by
    change (∑ p : Index, (∑ d : Index, physFrameMatrix d l * g x d p) * physFrameMatrix p m) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u]
    apply Finset.sum_congr rfl; intro p _
    ring
  have h2 (m : Fin 4) : physRaisedCurvature (toPhysMetric g) y i j k m = (physFrameInvMatrix *ᵥ w) m :=
    physRaisedCurvature_toPhysMetric g y hg hd i j k m
  have hdot : physCurvature (toPhysMetric g) y i j k l = dotProduct u w := by
    unfold physCurvature
    calc
      (∑ m : Fin 4, toPhysMetric g y l m * physRaisedCurvature (toPhysMetric g) y i j k m) =
          dotProduct (physFrameMatrixᵀ *ᵥ u) (physFrameInvMatrix *ᵥ w) := by
        apply Finset.sum_congr rfl; intro m _
        rw [h1 m, h2 m]
      _ = dotProduct u w := dotProduct_PT_mulVec_Q_mulVec u w
  rw [hdot]
  have hexpL : dotProduct u w =
      ∑ p : Index, ∑ d : Index, ∑ a : Index, ∑ b : Index, ∑ c : Index,
        (physFrameMatrix d l * g x d p) *
          (physFrameMatrix a i * physFrameMatrix b j * physFrameMatrix c k * R a b c p) := by
    unfold dotProduct
    apply Finset.sum_congr rfl; intro p _
    dsimp only [u, w]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hexpR : (physFrameMatrixᵀ * Matrix.of (fun a d : Index =>
        ∑ b : Index, ∑ c : Index,
          physFrameMatrix b j * physFrameMatrix c k * curvature g (ordinaryMetricInverse g) x a b c d) *
        physFrameMatrix) i l =
      ∑ d : Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ p : Index,
        physFrameMatrix a i * (physFrameMatrix b j * physFrameMatrix c k *
          (g x d p * R a b c p)) * physFrameMatrix d l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, curvature]
    apply Finset.sum_congr rfl; intro d _
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rfl
  rw [hexpL]
  change _ = (physFrameMatrixᵀ * Matrix.of (fun a d : Index =>
        ∑ b : Index, ∑ c : Index,
          physFrameMatrix b j * physFrameMatrix c k * curvature g (ordinaryMetricInverse g) x a b c d) *
        physFrameMatrix) i l
  rw [hexpR]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro p _
  ring

private theorem physRicci_toPhysMetric (g : MetricField) (y : PhysPoint)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (PhysicalFrame.coordinatesToPoint y))
    (hd : (g (PhysicalFrame.coordinatesToPoint y)).det ≠ 0) (j k : Fin 4) :
    physRicci (toPhysMetric g) y j k =
      (physFrameMatrixᵀ *
        Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
          (PhysicalFrame.coordinatesToPoint y)) *
        physFrameMatrix) j k := by
  let x := PhysicalFrame.coordinatesToPoint y
  let I := ordinaryMetricInverse g x
  let C : Matrix Index Index ℂ := Matrix.of fun a d =>
    ∑ b : Index, ∑ c : Index,
      physFrameMatrix b j * physFrameMatrix c k * curvature g (ordinaryMetricInverse g) x a b c d
  have htr : physRicci (toPhysMetric g) y j k =
      Matrix.trace ((physFrameInvMatrix * I * physFrameInvMatrixᵀ) *
        (physFrameMatrixᵀ * C * physFrameMatrix)ᵀ) := by
    unfold physRicci
    rw [physInverse_toPhysMetric g y hd]
    change (∑ i, ∑ l, (physFrameInvMatrix * I * physFrameInvMatrixᵀ) i l *
        physCurvature (toPhysMetric g) y i j k l) =
      ∑ i, ∑ l, (physFrameInvMatrix * I * physFrameInvMatrixᵀ) i l *
        (physFrameMatrixᵀ * C * physFrameMatrix) i l
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro l _
    congr 1
    exact physCurvature_toPhysMetric g y hg hd i j k l
  rw [htr]
  have hprod : (physFrameInvMatrix * I * physFrameInvMatrixᵀ) *
      (physFrameMatrixᵀ * C * physFrameMatrix)ᵀ =
      (physFrameInvMatrix * I * Cᵀ) * physFrameMatrix := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (physFrameInvMatrix * I * physFrameInvMatrixᵀ) * (physFrameMatrixᵀ * (Cᵀ * physFrameMatrix)) =
          physFrameInvMatrix * I * (physFrameInvMatrixᵀ * physFrameMatrixᵀ) * Cᵀ * physFrameMatrix := by
        simp only [Matrix.mul_assoc]
      _ = (physFrameInvMatrix * I * Cᵀ) * physFrameMatrix := by
        rw [physFrame_QT_PT, Matrix.mul_one]
  rw [hprod, Matrix.trace_mul_comm]
  have hprod2 : physFrameMatrix * (physFrameInvMatrix * I * Cᵀ) = I * Cᵀ := by
    calc
      physFrameMatrix * (physFrameInvMatrix * I * Cᵀ) =
          (physFrameMatrix * physFrameInvMatrix) * I * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = I * Cᵀ := by rw [physFrame_PQ, Matrix.one_mul]
  rw [hprod2]
  have hlhs : Matrix.trace (I * Cᵀ) =
      ∑ a : Index, ∑ d : Index, ∑ b : Index, ∑ c : Index,
        I a d * physFrameMatrix b j * physFrameMatrix c k *
          curvature g (ordinaryMetricInverse g) x a b c d := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, C,
      Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  have hrhs : (physFrameMatrixᵀ *
      Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x) *
      physFrameMatrix) j k =
      ∑ c : Index, ∑ b : Index, ∑ a : Index, ∑ d : Index,
        I a d * physFrameMatrix b j * physFrameMatrix c k *
          curvature g (ordinaryMetricInverse g) x a b c d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      WaveMetricGeometry.ricci, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    ring
  rw [hlhs, hrhs]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-! ### Part 2: Real-slice Ricci compatibility, complexification, and real restriction -/

private theorem physShift_ofReal (u : RealPoint) (i : Fin 4) (t : ℝ) :
    physShift (ofRealVec u) i (t : ℂ) = ofRealVec (realShift u i t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [physShift, realShift, ofRealVec]
  · simp [physShift, realShift, ofRealVec, hj]

private theorem physPartial_eq_realPartial (F : PhysPoint → ℂ) (f : RealPoint → ℝ)
    (u : RealPoint) (i : Fin 4) (hF : AnalyticAt ℂ F (ofRealVec u))
    (heq : ∀ᶠ v in 𝓝 u, F (ofRealVec v) = (f v : ℂ)) :
    physPartial i F (ofRealVec u) = (realPartial i f u : ℂ) := by
  have hdC : HasDerivAt (fun t : ℂ => F (physShift (ofRealVec u) i t))
      (physPartial i F (ofRealVec u)) 0 := by
    have h1 := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (hasDerivAt_physShift (ofRealVec u) i) (by simp [physShift_eq_add])
    rwa [← physPartial_eq_fderiv F (ofRealVec u) hF.differentiableAt i] at h1
  have hdR : HasDerivAt (fun t : ℝ => F (physShift (ofRealVec u) i (t : ℂ)))
      (physPartial i F (ofRealVec u)) 0 :=
    hasDerivAt_comp_ofReal hdC
  have hshift : Tendsto (realShift u i) (𝓝 (0 : ℝ)) (𝓝 u) := by
    have hfun : realShift u i = fun t : ℝ => u + t • Pi.single i (1 : ℝ) := by
      funext t j
      by_cases hj : j = i
      · subst j; simp [realShift]
      · simp [realShift, hj]
    have h0 : realShift u i 0 = u := by funext j; simp [realShift]
    rw [hfun] at *
    simpa only [h0] using (hasDerivAt_affine_line_real u (Pi.single i (1 : ℝ))).continuousAt.tendsto
  have hev : (fun t : ℝ => F (physShift (ofRealVec u) i (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (f (realShift u i t) : ℂ)) := by
    filter_upwards [hshift.eventually heq] with t ht
    rw [physShift_ofReal, ht]
  have hdRealC : HasDerivAt (fun t : ℝ => (f (realShift u i t) : ℂ))
      (physPartial i F (ofRealVec u)) 0 := hdR.congr_of_eventuallyEq hev.symm
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdRealC
  have h0real : realShift u i 0 = u := by funext j; simp [realShift]
  have hslope_eq : (fun t : ℝ => t⁻¹ • (((f (realShift u i (0 + t)) : ℂ)) - (f (realShift u i 0) : ℂ))) =
      (fun t : ℝ => ((t⁻¹ * (f (realShift u i t) - f u) : ℝ) : ℂ)) := by
    funext t
    rw [zero_add, h0real, Complex.real_smul]
    push_cast
    rfl
  rw [hslope_eq] at hslope
  have hImFun : Complex.im ∘ (fun t : ℝ => ((t⁻¹ * (f (realShift u i t) - f u) : ℝ) : ℂ)) =
      fun _ => (0 : ℝ) := funext fun _ => Complex.ofReal_im _
  have hImTend : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (physPartial i F (ofRealVec u)).im) := by
    rw [← hImFun]
    exact Complex.continuous_im.continuousAt.tendsto.comp hslope
  have him : (physPartial i F (ofRealVec u)).im = 0 :=
    tendsto_nhds_unique hImTend tendsto_const_nhds
  have hReFun : Complex.re ∘ (fun t : ℝ => ((t⁻¹ * (f (realShift u i t) - f u) : ℝ) : ℂ)) =
      fun t => t⁻¹ * (f (realShift u i t) - f u) := funext fun _ => Complex.ofReal_re _
  have hReTend : Tendsto (fun t : ℝ => t⁻¹ * (f (realShift u i t) - f u))
      (𝓝[≠] (0 : ℝ)) (𝓝 (physPartial i F (ofRealVec u)).re) := by
    rw [← hReFun]
    exact Complex.continuous_re.continuousAt.tendsto.comp hslope
  have hdRe : HasDerivAt (fun t : ℝ => f (realShift u i t)) (physPartial i F (ofRealVec u)).re 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [zero_add, h0real, smul_eq_mul] using hReTend
  have hre : (physPartial i F (ofRealVec u)).re = realPartial i f u := hdRe.deriv.symm
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using hre
  · simpa only [Complex.ofReal_im] using him

private theorem physInverse_eq_realInverse (G : PhysMetricField) (gR : RealMetricField)
    (u : RealPoint) (hd : (G (ofRealVec u)).det ≠ 0)
    (hG : ∀ i j, G (ofRealVec u) i j = (gR u i j : ℂ)) :
    ∀ i j, physInverse G (ofRealVec u) i j = (realInverse gR u i j : ℂ) := by
  have hM : G (ofRealVec u) = (gR u).map Complex.ofReal := by
    ext i j
    exact hG i j
  have hdR : (gR u).det ≠ 0 := by
    intro hz
    apply hd
    rw [hM, det_map_ofReal, hz, Complex.ofReal_zero]
  have hmulR : gR u * realInverse gR u = 1 :=
    Matrix.mul_nonsing_inv (gR u) (isUnit_iff_ne_zero.mpr hdR)
  have hmulC : G (ofRealVec u) * (realInverse gR u).map Complex.ofReal = 1 := by
    rw [hM, map_ofReal_mul, hmulR]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hleft : physInverse G (ofRealVec u) * G (ofRealVec u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have heq : physInverse G (ofRealVec u) = (realInverse gR u).map Complex.ofReal :=
    left_inv_eq_right_inv hleft hmulC
  intro i j
  exact congrFun (congrFun heq i) j

private theorem physRicci_eq_realRicci (G : PhysMetricField) (gR : RealMetricField)
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) 0) (hd0 : (G 0).det ≠ 0)
    (heq : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j, G (ofRealVec u) i j = (gR u i j : ℂ)) :
    ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ b c,
      physRicci G (ofRealVec u) b c = (realRicci gR u b c : ℂ) := by
  have hGloc : ∀ᶠ y in 𝓝 (0 : PhysPoint),
      (∀ i j, AnalyticAt ℂ (fun z => G z i j) y) ∧ (G y).det ≠ 0 := by
    have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j, AnalyticAt ℂ (fun z => G z i j) y :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hG i j).eventually_analyticAt
    have hdet : ∀ᶠ y in 𝓝 (0 : PhysPoint), (G y).det ≠ 0 := by
      have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((G 0).det) :=
        isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hd0)
      have he := (AnalyticMatrixInverse.analyticAt_det G hG).continuousAt.tendsto.eventually hn
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using he
    exact hall.and hdet
  have hT : Tendsto (ofRealVec (N := 4)) (𝓝 (0 : RealPoint)) (𝓝 (0 : PhysPoint)) := by
    simpa only [ofRealVec4_zero] using tendsto_ofRealVec4 0
  have hconn : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ b c m,
      physConnection G (ofRealVec u) b c m = (realConnection gR u b c m : ℂ) := by
    filter_upwards [hT.eventually hGloc, heq, heq.eventually_nhds] with u hu huEq huN b c m
    have hmf (i p q : Fin 4) :
        physMetricFirst G (ofRealVec u) i p q = (realMetricFirst gR u i p q : ℂ) :=
      physPartial_eq_realPartial (fun z => G z p q) (fun v => gR v p q) u i (hu.1 p q)
        (huN.mono fun v hv => hv p q)
    have hlow (n : Fin 4) :
        physLowerConnection G (ofRealVec u) b c n = (realLowerConnection gR u b c n : ℂ) := by
      unfold physLowerConnection realLowerConnection
      rw [hmf b c n, hmf c b n, hmf n b c]
      push_cast
      rfl
    have hinv := physInverse_eq_realInverse G gR u hu.2 huEq
    unfold physConnection realConnection Matrix.mulVec dotProduct
    push_cast
    apply Finset.sum_congr rfl; intro n _
    rw [hinv m n, hlow n]
  filter_upwards [hT.eventually hGloc, heq, hconn, hconn.eventually_nhds] with u hu huEq hcu hcuN b c
  have hinv := physInverse_eq_realInverse G gR u hu.2 huEq
  have hraised (a m : Fin 4) :
      physRaisedCurvature G (ofRealVec u) a b c m = (realRaisedCurvature gR u a b c m : ℂ) := by
    have hp1 : physPartial a (fun z => physConnection G z b c m) (ofRealVec u) =
        (realPartial a (fun v => realConnection gR v b c m) u : ℂ) :=
      physPartial_eq_realPartial _ _ u a (analyticAt_physConnection G (ofRealVec u) hu.1 hu.2 b c m)
        (hcuN.mono fun v hv => hv b c m)
    have hp2 : physPartial b (fun z => physConnection G z a c m) (ofRealVec u) =
        (realPartial b (fun v => realConnection gR v a c m) u : ℂ) :=
      physPartial_eq_realPartial _ _ u b (analyticAt_physConnection G (ofRealVec u) hu.1 hu.2 a c m)
        (hcuN.mono fun v hv => hv a c m)
    unfold physRaisedCurvature realRaisedCurvature
    rw [hp1, hp2]
    push_cast
    congr 1
    apply Finset.sum_congr rfl; intro n _
    rw [hcu a n m, hcu b c n, hcu b n m, hcu a c n]
  unfold physRicci realRicci physCurvature realCurvature
  push_cast
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro d _
  rw [hinv a d]
  congr 1
  apply Finset.sum_congr rfl; intro m _
  rw [huEq d m, hraised a m]

private theorem exists_complexification_of_real
    (hBasic : T_8_4_real_complexify_basic)
    (Λ : ℝ) (gR : RealMetricField)
    (hgR : IsMarkedRealLorentzEinsteinGerm Λ gR) :
    ∃ g : MetricField, IsMarkedEinsteinGerm (Λ : ℂ) g ∧ IsLorentzRealGerm g ∧
      IsComplexificationOf g gR ∧ restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR := by
  rcases hgR with ⟨hAnR, hSymR, h0R, hEinR⟩
  have hex (i j : Fin 4) := hBasic.2.2.2.2.1 4 (fun u => gR u i j) (hAnR i j)
  choose F hFAn hFConj hFReal using hex
  let G : PhysMetricField := fun y i j => F i j y
  let g : MetricField := fromPhysMetric G
  have htoPhys : toPhysMetric g = G := toPhysMetric_fromPhysMetric G
  have hG0 : G 0 = fun i j => (minkowskiMatrix i j : ℂ) := by
    ext i j
    have h0 := (hFReal i j).self_of_nhds
    rw [ofRealVec4_zero, h0R] at h0
    exact h0
  have hG0_det : (G 0).det ≠ 0 := by
    have hm : G 0 = minkowskiMatrix.map Complex.ofReal := by
      ext i j; exact congrFun (congrFun hG0 i) j
    rw [hm, det_map_ofReal, hBasic.2.1.1]
    norm_num
  have hgAn : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0 := by
    intro a b
    apply analyticAt_fromPhysMetric G 0
    intro i j
    simpa only [pointToCoord_zero] using hFAn i j
  have hg0 : g 0 = FixedTangent.metric := by
    have h1 : toPhysMetric g 0 = physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix := by
      rw [htoPhys, hG0, hBasic.2.1.2.2]
    have h2 : g 0 = fromPhysMetric (toPhysMetric g) 0 :=
      congrFun (fromPhysMetric_toPhysMetric g).symm 0
    rw [h2]
    unfold fromPhysMetric
    rw [pointToCoord_zero, h1]
    calc
      physFrameInvMatrixᵀ * (physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix) *
          physFrameInvMatrix =
          (physFrameInvMatrixᵀ * physFrameMatrixᵀ) * FixedTangent.metric *
            (physFrameMatrix * physFrameInvMatrix) := by simp only [Matrix.mul_assoc]
      _ = FixedTangent.metric := by rw [physFrame_QT_PT, physFrame_PQ, Matrix.one_mul, Matrix.mul_one]
  have hGConj : ∀ᶠ y in 𝓝 (0 : PhysPoint), G (conjVec y) = conjMat (G y) := by
    have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j, F i j (conjVec y) = star (F i j y) :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hFConj i j
    exact hall.mono fun y hy => by ext i j; exact hy i j
  have hgReal : IsLorentzRealGerm g := by
    rw [hBasic.2.2.2.1 g, htoPhys]
    exact hGConj
  have hGReal : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j, G (ofRealVec u) i j = (gR u i j : ℂ) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hFReal i j
  have hGSym : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j, G y i j = G y j i := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    apply hBasic.2.2.2.2.2.1 4 (F i j) (F j i) (hFAn i j) (hFAn j i)
    filter_upwards [hGReal, hSymR] with u hu hs
    change G (ofRealVec u) i j = G (ofRealVec u) j i
    rw [hu i j, hu j i, hs i j]
  have hgSym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, g x a b = g x b a := by
    have hT : Tendsto PhysicalFrame.pointToCoordinates (𝓝 (0 : Point)) (𝓝 (0 : PhysPoint)) := by
      simpa only [pointToCoord_zero] using tendsto_pointToCoord 0
    filter_upwards [hT.eventually hGSym] with x hx a b
    have hGt : (G (PhysicalFrame.pointToCoordinates x))ᵀ = G (PhysicalFrame.pointToCoordinates x) := by
      ext i j; exact hx j i
    have hgt : (g x)ᵀ = g x := by
      change (physFrameInvMatrixᵀ * G (PhysicalFrame.pointToCoordinates x) * physFrameInvMatrix)ᵀ =
        physFrameInvMatrixᵀ * G (PhysicalFrame.pointToCoordinates x) * physFrameInvMatrix
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGt, Matrix.mul_assoc]
    exact congrFun (congrFun hgt b) a
  have hGRic : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ b c, physRicci G y b c = (Λ : ℂ) * G y b c := by
    have hRicR := physRicci_eq_realRicci G gR hFAn hG0_det hGReal
    apply Filter.eventually_all.mpr; intro b
    apply Filter.eventually_all.mpr; intro c
    apply hBasic.2.2.2.2.2.1 4
      (fun y => physRicci G y b c) (fun y => (Λ : ℂ) * G y b c)
      (analyticAt_physRicci G 0 hFAn hG0_det b c) (analyticAt_const.fun_mul (hFAn b c))
    filter_upwards [hRicR, hEinR, hGReal] with u hru heu hgu
    rw [hru b c, heu b c, hgu b c]
    push_cast
    rfl
  have hgEin : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = (Λ : ℂ) * g x b c := by
    have hT : Tendsto PhysicalFrame.pointToCoordinates (𝓝 (0 : Point)) (𝓝 (0 : PhysPoint)) := by
      simpa only [pointToCoord_zero] using tendsto_pointToCoord 0
    have hd0g : (g 0).det ≠ 0 := by
      have hmul : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
        ext a b
        rcases a with ⟨a, a'⟩; rcases b with ⟨b, b'⟩
        fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
          norm_num [FixedTangent.metric, FixedTangent.metricInverse, FixedTangent.epsilonLower,
            FixedTangent.epsilonUpper, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
            Matrix.one_apply]
      rw [hg0]
      have hdet : FixedTangent.metric.det * FixedTangent.metricInverse.det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hdet
    have hloc := det_eventually_ne_zero_at_pt g 0 hgAn hd0g
    filter_upwards [hloc, hT.eventually hGRic] with x hx hric b c
    let y := PhysicalFrame.pointToCoordinates x
    have hyx : PhysicalFrame.coordinatesToPoint y = x := PhysicalFrame.coordinates_right_inverse x
    have hmat : physFrameMatrixᵀ *
          Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x) * physFrameMatrix =
        physFrameMatrixᵀ * ((Λ : ℂ) • g x) * physFrameMatrix := by
      ext j k
      have hp := physRicci_toPhysMetric g y (by simpa only [hyx] using hx.1)
        (by simpa only [hyx] using hx.2) j k
      rw [hyx, htoPhys] at hp
      rw [← hp, hric j k]
      have hGyk : G y j k = (physFrameMatrixᵀ * g x * physFrameMatrix) j k := by
        rw [← htoPhys]
        unfold toPhysMetric
        rw [hyx]
      rw [hGyk]
      simp [Matrix.mul_smul, Matrix.smul_mul]
    have hmul := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
      physFrameInvMatrixᵀ * M * physFrameInvMatrix) hmat
    have hsimp (M : Matrix Index Index ℂ) :
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix = M := by
      calc
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix =
            (physFrameInvMatrixᵀ * physFrameMatrixᵀ) * M * (physFrameMatrix * physFrameInvMatrix) := by
          simp only [Matrix.mul_assoc]
        _ = M := by rw [physFrame_QT_PT, physFrame_PQ, Matrix.one_mul, Matrix.mul_one]
    simp only [hsimp] at hmul
    exact congrFun (congrFun hmul b) c
  refine ⟨g, ⟨hgAn, hgSym, hg0, hgEin⟩, hgReal, ⟨hgAn, hgReal, ?_⟩, ?_⟩
  · simpa only [htoPhys] using hGReal
  · filter_upwards [hGReal] with u hu
    ext i j
    unfold restrictToRealMetric
    rw [htoPhys, hu i j, Complex.ofReal_re]

private theorem restrict_of_lorentzReal
    (hBasic : T_8_4_real_complexify_basic)
    (Λ : ℝ) (g : MetricField)
    (hE : IsMarkedEinsteinGerm (Λ : ℂ) g) (hR : IsLorentzRealGerm g) :
    IsMarkedRealLorentzEinsteinGerm Λ (restrictToRealMetric g) ∧
      IsComplexificationOf g (restrictToRealMetric g) := by
  rcases hE with ⟨hgAn, hgSym, hg0, hgEin⟩
  let G : PhysMetricField := toPhysMetric g
  have hGAn : ∀ i j, AnalyticAt ℂ (fun y => G y i j) 0 := fun i j =>
    analyticAt_toPhysMetric g 0 (by simpa only [coordToPoint_zero] using hgAn) i j
  have hGConj : ∀ᶠ y in 𝓝 (0 : PhysPoint), G (conjVec y) = conjMat (G y) :=
    (hBasic.2.2.2.1 g).mp hR
  have hres (i j : Fin 4) := hBasic.2.2.2.2.2.2 4 (fun y => G y i j) (hGAn i j)
    (hGConj.mono fun y hy => congrFun (congrFun hy i) j)
  have hAnR : ∀ i j, AnalyticAt ℝ (fun u => restrictToRealMetric g u i j) 0 := fun i j => (hres i j).1
  have hEqR : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j, G (ofRealVec u) i j = (restrictToRealMetric g u i j : ℂ) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hres i j).2
  have hTreal : Tendsto (ofRealVec (N := 4)) (𝓝 (0 : RealPoint)) (𝓝 (0 : PhysPoint)) := by
    simpa only [ofRealVec4_zero] using tendsto_ofRealVec4 0
  have hTpt : Tendsto (fun u : RealPoint => PhysicalFrame.coordinatesToPoint (ofRealVec u))
      (𝓝 (0 : RealPoint)) (𝓝 (0 : Point)) := by
    have h1 := (tendsto_coordToPoint 0).comp hTreal
    rw [coordToPoint_zero] at h1
    exact h1
  have hSymR : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j,
      restrictToRealMetric g u i j = restrictToRealMetric g u j i := by
    filter_upwards [hTpt.eventually hgSym] with u hu i j
    have hgt : (g (PhysicalFrame.coordinatesToPoint (ofRealVec u)))ᵀ =
        g (PhysicalFrame.coordinatesToPoint (ofRealVec u)) := by
      ext a b; exact hu b a
    have hGt : (G (ofRealVec u))ᵀ = G (ofRealVec u) := by
      change (physFrameMatrixᵀ * g (PhysicalFrame.coordinatesToPoint (ofRealVec u)) * physFrameMatrix)ᵀ =
        physFrameMatrixᵀ * g (PhysicalFrame.coordinatesToPoint (ofRealVec u)) * physFrameMatrix
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hgt, Matrix.mul_assoc]
    have hij := congrFun (congrFun hGt j) i
    unfold restrictToRealMetric
    exact congrArg Complex.re hij
  have h0R : restrictToRealMetric g 0 = minkowskiMatrix := by
    ext i j
    unfold restrictToRealMetric toPhysMetric
    rw [ofRealVec4_zero, coordToPoint_zero, hg0, hBasic.2.1.2.2]
    exact Complex.ofReal_re (minkowskiMatrix i j)
  have hG0_det : (G 0).det ≠ 0 := by
    have h0 : G 0 = minkowskiMatrix.map Complex.ofReal := by
      ext i j
      change (physFrameMatrixᵀ * g (PhysicalFrame.coordinatesToPoint 0) * physFrameMatrix) i j =
        (minkowskiMatrix i j : ℂ)
      rw [coordToPoint_zero, hg0, hBasic.2.1.2.2]
    rw [h0, det_map_ofReal, hBasic.2.1.1]
    norm_num
  have hd0g : (g 0).det ≠ 0 := by
    have hmul : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
      ext a b
      rcases a with ⟨a, a'⟩; rcases b with ⟨b, b'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        norm_num [FixedTangent.metric, FixedTangent.metricInverse, FixedTangent.epsilonLower,
          FixedTangent.epsilonUpper, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.one_apply]
    rw [hg0]
    have hdet : FixedTangent.metric.det * FixedTangent.metricInverse.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  have hloc := det_eventually_ne_zero_at_pt g 0 hgAn hd0g
  have hRicEq := physRicci_eq_realRicci G (restrictToRealMetric g) hGAn hG0_det hEqR
  have hEinR : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ b c,
      realRicci (restrictToRealMetric g) u b c = Λ * restrictToRealMetric g u b c := by
    filter_upwards [hRicEq, hEqR, hTpt.eventually hloc, hTpt.eventually hgEin] with u hru heu hlu heinu b c
    apply Complex.ofReal_injective
    rw [← hru b c, physRicci_toPhysMetric g (ofRealVec u) hlu.1 hlu.2 b c]
    have hrmat : Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
        (PhysicalFrame.coordinatesToPoint (ofRealVec u))) =
        (Λ : ℂ) • g (PhysicalFrame.coordinatesToPoint (ofRealVec u)) := by
      ext p q; exact heinu p q
    rw [hrmat]
    change (physFrameMatrixᵀ * ((Λ : ℂ) • g (PhysicalFrame.coordinatesToPoint (ofRealVec u))) *
      physFrameMatrix) b c = ((Λ * restrictToRealMetric g u b c : ℝ) : ℂ)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    change (Λ : ℂ) * G (ofRealVec u) b c = _
    rw [heu b c]
    push_cast
    rfl
  exact ⟨⟨hAnR, hSymR, h0R, hEinR⟩, ⟨hgAn, hR, hEqR⟩⟩

private theorem complexification_unique
    (hBasic : T_8_4_real_complexify_basic)
    (g₁ g₂ : MetricField) (gR : RealMetricField)
    (h1 : IsComplexificationOf g₁ gR) (h2 : IsComplexificationOf g₂ gR) :
    g₁ =ᶠ[𝓝 (0 : Point)] g₂ := by
  have hG1 : ∀ i j, AnalyticAt ℂ (fun y => toPhysMetric g₁ y i j) 0 := fun i j =>
    analyticAt_toPhysMetric g₁ 0 (by simpa only [coordToPoint_zero] using h1.1) i j
  have hG2 : ∀ i j, AnalyticAt ℂ (fun y => toPhysMetric g₂ y i j) 0 := fun i j =>
    analyticAt_toPhysMetric g₂ 0 (by simpa only [coordToPoint_zero] using h2.1) i j
  have hGeq : ∀ᶠ y in 𝓝 (0 : PhysPoint), toPhysMetric g₁ y = toPhysMetric g₂ y := by
    have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j, toPhysMetric g₁ y i j = toPhysMetric g₂ y i j := by
      apply Filter.eventually_all.mpr; intro i
      apply Filter.eventually_all.mpr; intro j
      apply hBasic.2.2.2.2.2.1 4
        (fun y => toPhysMetric g₁ y i j) (fun y => toPhysMetric g₂ y i j) (hG1 i j) (hG2 i j)
      filter_upwards [h1.2.2, h2.2.2] with u hu1 hu2
      rw [hu1 i j, hu2 i j]
    exact hall.mono fun y hy => by ext i j; exact hy i j
  have hT : Tendsto PhysicalFrame.pointToCoordinates (𝓝 (0 : Point)) (𝓝 (0 : PhysPoint)) := by
    simpa only [pointToCoord_zero] using tendsto_pointToCoord 0
  filter_upwards [hT.eventually hGeq] with x hx
  have h1x := congrFun (fromPhysMetric_toPhysMetric g₁) x
  have h2x := congrFun (fromPhysMetric_toPhysMetric g₂) x
  rw [← h1x, ← h2x]
  unfold fromPhysMetric
  rw [hx]

private theorem isMarkedEinsteinGerm_congr (Λ : ℂ) (g₁ g₂ : MetricField)
    (h1 : IsMarkedEinsteinGerm Λ g₁) (heq : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    IsMarkedEinsteinGerm Λ g₂ := by
  rcases h1 with ⟨han, hsym, h0, hein⟩
  have hric : WaveMetricGeometry.ricci g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 (0 : Point)]
      WaveMetricGeometry.ricci g₂ (ordinaryMetricInverse g₂) := by
    have hmf : metricFirst g₁ =ᶠ[𝓝 (0 : Point)] metricFirst g₂ := by
      filter_upwards [heq.eventually_nhds] with y hy
      funext i b c
      exact ActualCoordinateCalculus.coordPartial_congr
        (hy.mono fun z hz => congrFun (congrFun hz b) c) i
    have hconn : connection g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 (0 : Point)]
        connection g₂ (ordinaryMetricInverse g₂) := by
      filter_upwards [heq, hmf] with y hy hmfy
      funext b c m
      simp only [connection, ordinaryMetricInverse, hy, hmfy]
    have hrc : raisedCurvature g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 (0 : Point)]
        raisedCurvature g₂ (ordinaryMetricInverse g₂) := by
      filter_upwards [hconn, hconn.eventually_nhds] with y hy hyN
      funext a b c m
      have hp1 := ActualCoordinateCalculus.coordPartial_congr
        (hyN.mono fun z hz => congrFun (congrFun (congrFun hz b) c) m) a
      have hp2 := ActualCoordinateCalculus.coordPartial_congr
        (hyN.mono fun z hz => congrFun (congrFun (congrFun hz a) c) m) b
      simp only [raisedCurvature, hp1, hp2, hy]
    filter_upwards [heq, hrc] with y hy hrcy
    funext b c
    simp only [WaveMetricGeometry.ricci, curvature, ordinaryMetricInverse, hy, hrcy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact (han i j).congr (heq.mono fun x hx => congrFun (congrFun hx i) j)
  · filter_upwards [heq, hsym] with x hx hs i j
    rw [← hx, hs i j]
  · rw [← heq.self_of_nhds, h0]
  · filter_upwards [heq, hric, hein] with x hx hrx hex b c
    rw [← congrFun (congrFun hrx b) c, ← hx]
    exact hex b c

private theorem isMarkedEinsteinGerm_of_complexification
    (hBasic : T_8_4_real_complexify_basic)
    (Λ : ℝ) (g : MetricField)
    (gR : RealMetricField) (hgR : IsMarkedRealLorentzEinsteinGerm Λ gR)
    (hc : IsComplexificationOf g gR) :
    IsMarkedEinsteinGerm (Λ : ℂ) g := by
  obtain ⟨g', hg'E, _, hg'C, _⟩ := exists_complexification_of_real hBasic Λ gR hgR
  exact isMarkedEinsteinGerm_congr (Λ : ℂ) g' g hg'E (complexification_unique hBasic g' g gR hg'C hc)

/-! ### Part 3: Fixed-mark isometry germ rigidity via geodesic ODE uniqueness -/

private theorem jacobian_comp_at (F χ : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F (χ x)) (hχ : DifferentiableAt ℂ χ x) :
    jacobian (F ∘ χ) x = jacobian F (χ x) * jacobian χ x := by
  unfold jacobian
  rw [fderiv_comp x hF hχ]
  change LinearMap.toMatrix' ((fderiv ℂ F (χ x)).toLinearMap.comp (fderiv ℂ χ x).toLinearMap) = _
  exact LinearMap.toMatrix'_comp _ _

private theorem pullback_comp_at (F χ : Point → Point) (h : MetricField) (x : Point)
    (hF : DifferentiableAt ℂ F (χ x)) (hχ : DifferentiableAt ℂ χ x) :
    pullback (F ∘ χ) h x = (jacobian χ x)ᵀ * pullback F h (χ x) * jacobian χ x := by
  unfold pullback
  rw [jacobian_comp_at F χ x hF hχ, Matrix.transpose_mul]
  simp only [Function.comp_apply, Matrix.mul_assoc]

private theorem hessian_eq_of_radial_pullback (G : Point → Point) (h : MetricField) (x : Point)
    (hG : AnalyticAt ℂ G x) (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (G x))
    (hhs : ∀ᶠ y in 𝓝 (G x), ∀ p q, h y p q = h y q p)
    (hd : (pullback G h x).det ≠ 0)
    (hrad : ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection (pullback G h) (ordinaryMetricInverse (pullback G h)) x a b m * x a * x b) = 0)
    (p : Index) :
    hessianAction G x x p =
      -(∑ q : Index, ∑ r : Index,
        connection h (ordinaryMetricInverse h) (G x) q r p *
          (jacobian G x *ᵥ x) q * (jacobian G x *ᵥ x) r) := by
  have hLC (a b : Index) :
      (∑ m : Index, jacobian G x p m *
        connection (pullback G h) (ordinaryMetricInverse (pullback G h)) x a b m) =
        coordPartial a (fun y => jacobian G y p b) x +
          ∑ r : Index, ∑ q : Index,
            connection h (ordinaryMetricInverse h) (G x) q r p *
              jacobian G x q a * jacobian G x r b :=
    LC_coordinate_formula G h x hG hh hhs hd a p b
  have h0 : (∑ a : Index, ∑ b : Index,
      (∑ m : Index, jacobian G x p m *
        connection (pullback G h) (ordinaryMetricInverse (pullback G h)) x a b m) *
        x a * x b) = 0 := by
    calc
      (∑ a : Index, ∑ b : Index,
          (∑ m : Index, jacobian G x p m *
            connection (pullback G h) (ordinaryMetricInverse (pullback G h)) x a b m) *
            x a * x b) =
          ∑ m : Index, jacobian G x p m *
            (∑ a : Index, ∑ b : Index,
              connection (pullback G h) (ordinaryMetricInverse (pullback G h)) x a b m *
                x a * x b) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        ring
      _ = 0 := by simp [hrad]
  simp_rw [hLC, add_mul, Finset.sum_add_distrib] at h0
  change hessianAction G x x p +
      (∑ a : Index, ∑ b : Index,
        (∑ r : Index, ∑ q : Index,
          connection h (ordinaryMetricInverse h) (G x) q r p *
            jacobian G x q a * jacobian G x r b) * x a * x b) = 0 at h0
  rw [quadratic_jacobian_contraction (jacobian G x)
    (fun q r : Index => connection h (ordinaryMetricInverse h) (G x) q r p) x] at h0
  exact eq_neg_of_add_eq_zero_left h0

private theorem radial_velocity_hasDerivAt (G : Point → Point) (v : Point) (t : ℂ)
    (hG : AnalyticAt ℂ G (t • v)) :
    HasDerivAt (fun s : ℂ => jacobian G (s • v) *ᵥ v) (hessianAction G (t • v) v) t := by
  have hcoord (p : Index) :
      HasDerivAt (fun s : ℂ => (jacobian G (s • v) *ᵥ v) p) (hessianAction G (t • v) v p) t := by
    have hd (b : Index) :=
      (radial_scalar_derivative (fun y => jacobian G y p b) v t
        (jacobian_analytic_at G (t • v) hG p b).differentiableAt).mul_const (v b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd b)
    apply hsum.congr_deriv
    simp only [hessianAction, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum : HasDerivAt (fun s : ℂ => ∑ p : Index, (jacobian G (s • v) *ᵥ v) p • Pi.single p (1 : ℂ))
      (∑ p : Index, hessianAction G (t • v) v p • Pi.single p (1 : ℂ)) t :=
    HasDerivAt.fun_sum fun p _ => hasDerivAt_smul_const_poly (E := Point) (hcoord p) (Pi.single p (1 : ℂ))
  have h1 : (fun s : ℂ => ∑ p : Index, (jacobian G (s • v) *ᵥ v) p • Pi.single p (1 : ℂ)) =
      (fun s : ℂ => jacobian G (s • v) *ᵥ v) := by
    funext s
    exact (pi_eq_sum_univ' _).symm
  have h2 : (∑ p : Index, hessianAction G (t • v) v p • Pi.single p (1 : ℂ)) =
      hessianAction G (t • v) v := (pi_eq_sum_univ' _).symm
  rwa [h1, h2] at hsum

private theorem fixedMarkIsometry_unique
    (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℂ) (g h : MetricField) (F₁ F₂ : Point → Point)
    (hg : IsMarkedEinsteinGerm Λ g) (hh : IsMarkedEinsteinGerm Λ h)
    (hF₁ : IsFixedMarkIsometryVia F₁ g h) (hF₂ : IsFixedMarkIsometryVia F₂ g h) :
    F₁ =ᶠ[𝓝 (0 : Point)] F₂ := by
  have hd_met : FixedTangent.metric.det ≠ 0 := by
    have hmul : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
      ext a b
      rcases a with ⟨a, a'⟩; rcases b with ⟨b, b'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        norm_num [FixedTangent.metric, FixedTangent.metricInverse, FixedTangent.epsilonLower,
          FixedTangent.epsilonUpper, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.one_apply]
    have hdet : FixedTangent.metric.det * FixedTangent.metricInverse.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  have hdg : (g 0).det ≠ 0 := by rw [hg.2.2.1]; exact hd_met
  have hdh : (h 0).det ≠ 0 := by rw [hh.2.2.1]; exact hd_met
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = FixedTangent.metric := by
    have hid : ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
      change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = 1
      exact LinearMap.toMatrix'_id
    rw [hid, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hg.2.2.1]
  obtain ⟨χ, ψ, hχ, hχ0, hψ, hψ0, hDχ, _, hχψ, hRad, _, _⟩ :=
    exists_marked_analytic_normal_chart g 0 hg.1 hdg hg.2.1 (LinearEquiv.refl ℂ Point) hGram
  have hDχid : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 := hDχ
  let G₁ : Point → Point := F₁ ∘ χ
  let G₂ : Point → Point := F₂ ∘ χ
  have hGprops : ∀ (F : Point → Point), IsFixedMarkIsometryVia F g h →
      AnalyticAt ℂ (F ∘ χ) 0 ∧ (F ∘ χ) 0 = 0 ∧
      HasFDerivAt (F ∘ χ) (ContinuousLinearMap.id ℂ Point) 0 ∧
      pullback (F ∘ χ) h =ᶠ[𝓝 (0 : Point)] pullback χ g := by
    intro F hF
    have hAn : AnalyticAt ℂ (F ∘ χ) 0 := hF.1.comp_of_eq hχ hχ0
    have h0 : (F ∘ χ) 0 = 0 := by simp [hχ0, hF.2.1]
    have hD : HasFDerivAt (F ∘ χ) (ContinuousLinearMap.id ℂ Point) 0 := by
      have hc := (show HasFDerivAt F (ContinuousLinearMap.id ℂ Point) (χ 0) by
        rw [hχ0]; exact hF.2.2.1).comp 0 hDχid
      simpa only [ContinuousLinearMap.comp_id] using hc
    have hTχ : Tendsto χ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      simpa only [hχ0] using hχ.continuousAt.tendsto
    have hpb : pullback (F ∘ χ) h =ᶠ[𝓝 (0 : Point)] pullback χ g := by
      filter_upwards [hχ.eventually_analyticAt, hTχ.eventually hF.1.eventually_analyticAt,
        hTχ.eventually hF.2.2.2] with x hχx hFx hpbx
      rw [pullback_comp_at F χ h x hFx.differentiableAt hχx.differentiableAt, hpbx]
      rfl
    exact ⟨hAn, h0, hD, hpb⟩
  obtain ⟨hG₁An, hG₁0, hG₁D, hG₁pb⟩ := hGprops F₁ hF₁
  obtain ⟨hG₂An, hG₂0, hG₂D, hG₂pb⟩ := hGprops F₂ hF₂
  let V : ℂ × (Point × Point) → Point × Point := fun z =>
    (z.2.2, fun p => -(∑ q : Index, ∑ r : Index,
      connection h (ordinaryMetricInverse h) z.2.1 q r p * z.2.2 q * z.2.2 r))
  have hVAn : AnalyticAt ℂ V (0, (0, 0)) := by
    apply AnalyticAt.prod
    · exact analyticAt_snd.comp analyticAt_snd
    · apply AnalyticAt.pi; intro p
      apply AnalyticAt.neg
      apply Finset.analyticAt_fun_sum; intro q _
      apply Finset.analyticAt_fun_sum; intro r _
      have hΓ : AnalyticAt ℂ
          (fun z : ℂ × (Point × Point) => connection h (ordinaryMetricInverse h) z.2.1 q r p)
          (0, (0, 0)) :=
        (analyticAt_connection h 0 hh.1 hdh q r p).comp_of_eq
          (analyticAt_fst.comp analyticAt_snd) rfl
      have hq : AnalyticAt ℂ (fun z : ℂ × (Point × Point) => z.2.2 q) (0, (0, 0)) :=
        ((ContinuousLinearMap.proj q : Point →L[ℂ] ℂ).analyticAt 0).comp_of_eq
          (analyticAt_snd.comp analyticAt_snd) rfl
      have hr : AnalyticAt ℂ (fun z : ℂ × (Point × Point) => z.2.2 r) (0, (0, 0)) :=
        ((ContinuousLinearMap.proj r : Point →L[ℂ] ℂ).analyticAt 0).comp_of_eq
          (analyticAt_snd.comp analyticAt_snd) rfl
      exact (hΓ.fun_mul hq).fun_mul hr
  have hVloc : ∀ᶠ z in 𝓝 ((0 : ℂ), ((0 : Point), (0 : Point))),
      AnalyticAt ℂ V z ∧ ‖V z‖ ≤ ‖V (0, (0, 0))‖ + 1 := by
    have hb : ∀ᶠ z in 𝓝 ((0 : ℂ), ((0 : Point), (0 : Point))),
        dist (V z) (V (0, (0, 0))) < 1 :=
      hVAn.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hVAn.eventually_analyticAt, hb] with z hza hzb
    refine ⟨hza, ?_⟩
    have hle : ‖V z - V (0, (0, 0))‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact hzb.le
    calc
      ‖V z‖ = ‖(V z - V (0, (0, 0))) + V (0, (0, 0))‖ := by rw [sub_add_cancel]
      _ ≤ ‖V z - V (0, (0, 0))‖ + ‖V (0, (0, 0))‖ := norm_add_le _ _
      _ ≤ ‖V (0, (0, 0))‖ + 1 := by linarith
  obtain ⟨R, hRpos, hRball⟩ := Metric.eventually_nhds_iff_ball.mp hVloc
  let M : ℝ := ‖V (0, (0, 0))‖ + 1
  let ρ : ℝ := R / 2
  have hρpos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρR : ρ < R := by dsimp only [ρ]; linarith
  have hAcc : ∀ (G : Point → Point),
      AnalyticAt ℂ G 0 → G 0 = 0 → HasFDerivAt G (ContinuousLinearMap.id ℂ Point) 0 →
      pullback G h =ᶠ[𝓝 (0 : Point)] pullback χ g →
      ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ G x ∧
        ∀ p : Index, hessianAction G x x p =
          -(∑ q : Index, ∑ r : Index,
            connection h (ordinaryMetricInverse h) (G x) q r p *
              (jacobian G x *ᵥ x) q * (jacobian G x *ᵥ x) r) := by
    intro G hGAn hG0 hGD hGpb
    have hTG : Tendsto G (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      simpa only [hG0] using hGAn.continuousAt.tendsto
    have hdet : ∀ᶠ x in 𝓝 (0 : Point), (pullback G h x).det ≠ 0 := by
      have hAnpb := pullback_analytic G hGAn h 0 hG0 hh.1
      have h0det : (pullback G h 0).det ≠ 0 := by
        have hJ0 : jacobian G 0 = 1 := by
          unfold jacobian
          rw [hGD.fderiv]
          exact LinearMap.toMatrix'_id
        change ((jacobian G 0)ᵀ * h (G 0) * jacobian G 0).det ≠ 0
        rw [hJ0, hG0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        exact hdh
      exact ActualMarkedMetricTaylor.determinant_eventually_ne_zero (pullback G h) hAnpb h0det
    have hconnEq : connection (pullback G h) (ordinaryMetricInverse (pullback G h)) =ᶠ[𝓝 (0 : Point)]
        connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) := by
      have hmf : metricFirst (pullback G h) =ᶠ[𝓝 (0 : Point)] metricFirst (pullback χ g) := by
        filter_upwards [hGpb.eventually_nhds] with y hy
        funext i b c
        exact ActualCoordinateCalculus.coordPartial_congr
          (hy.mono fun z hz => congrFun (congrFun hz b) c) i
      filter_upwards [hGpb, hmf] with y hy hmfy
      funext b c m
      simp only [connection, ordinaryMetricInverse, hy, hmfy]
    have hHloc : ∀ᶠ y in 𝓝 (0 : Point),
        (∀ p q, AnalyticAt ℂ (fun z => h z p q) y) ∧
        (∀ᶠ z in 𝓝 y, ∀ p q, h z p q = h z q p) :=
      (Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q =>
        (hh.1 p q).eventually_analyticAt).and hh.2.1.eventually_nhds
    filter_upwards [hGAn.eventually_analyticAt, hTG.eventually hHloc, hdet, hconnEq, hRad]
      with x hGx hHx hdx hcx hradx
    refine ⟨hGx, fun p => hessian_eq_of_radial_pullback G h x hGx hHx.1 hHx.2 hdx ?_ p⟩
    intro m
    simpa only [hcx] using hradx m
  have hAcc1 := hAcc G₁ hG₁An hG₁0 hG₁D hG₁pb
  have hAcc2 := hAcc G₂ hG₂An hG₂0 hG₂D hG₂pb
  have hBound : ∀ (G : Point → Point), AnalyticAt ℂ G 0 → G 0 = 0 →
      ∀ᶠ x in 𝓝 (0 : Point), ‖G x‖ ≤ ρ ∧ ∀ p b, ‖jacobian G x p b‖ ≤ ‖jacobian G 0 p b‖ + 1 := by
    intro G hGAn hG0
    have h1 : ∀ᶠ x in 𝓝 (0 : Point), ‖G x‖ ≤ ρ := by
      have hTG : Tendsto G (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa only [hG0] using hGAn.continuousAt.tendsto
      have hb : ∀ᶠ x in 𝓝 (0 : Point), dist (G x) 0 < ρ :=
        hTG.eventually (Metric.ball_mem_nhds (0 : Point) hρpos)
      exact hb.mono fun x hx => by simpa only [dist_zero_right] using hx.le
    have h2 : ∀ᶠ x in 𝓝 (0 : Point), ∀ p b, ‖jacobian G x p b‖ ≤ ‖jacobian G 0 p b‖ + 1 := by
      apply Filter.eventually_all.mpr; intro p
      apply Filter.eventually_all.mpr; intro b
      have hb : ∀ᶠ x in 𝓝 (0 : Point), dist (jacobian G x p b) (jacobian G 0 p b) < 1 :=
        (jacobian_analytic G hGAn p b).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds _ zero_lt_one)
      exact hb.mono fun x hx => by
        have hle : ‖jacobian G x p b - jacobian G 0 p b‖ ≤ 1 := by
          rw [← dist_eq_norm]; exact hx.le
        calc
          ‖jacobian G x p b‖ = ‖(jacobian G x p b - jacobian G 0 p b) + jacobian G 0 p b‖ := by
            rw [sub_add_cancel]
          _ ≤ ‖jacobian G x p b - jacobian G 0 p b‖ + ‖jacobian G 0 p b‖ := norm_add_le _ _
          _ ≤ ‖jacobian G 0 p b‖ + 1 := by linarith
    exact h1.and h2
  have hComb := (hAcc1.and hAcc2).and ((hBound G₁ hG₁An hG₁0).and (hBound G₂ hG₂An hG₂0))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hComb
  have hJ10 : jacobian G₁ 0 = 1 := by
    unfold jacobian; rw [hG₁D.fderiv]; exact LinearMap.toMatrix'_id
  have hJ20 : jacobian G₂ 0 = 1 := by
    unfold jacobian; rw [hG₂D.fderiv]; exact LinearMap.toMatrix'_id
  have hJbound (G : Point → Point) (hJ0 : jacobian G 0 = 1) (x v : Point)
      (hx : ∀ p b, ‖jacobian G x p b‖ ≤ ‖jacobian G 0 p b‖ + 1) :
      ‖jacobian G x *ᵥ v‖ ≤ 8 * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    change ‖∑ b : Index, jacobian G x p b * v b‖ ≤ 8 * ‖v‖
    calc
      ‖∑ b : Index, jacobian G x p b * v b‖ ≤ ∑ b : Index, ‖jacobian G x p b * v b‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _b : Index, 2 * ‖v‖ := by
        apply Finset.sum_le_sum; intro b _
        rw [norm_mul]
        have h1 : ‖jacobian G x p b‖ ≤ 2 := by
          have h01 : ‖jacobian G 0 p b‖ ≤ 1 := by
            rw [hJ0, Matrix.one_apply]
            split_ifs <;> norm_num
          linarith [hx p b]
        exact mul_le_mul h1 (norm_le_pi_norm v b) (norm_nonneg _) (by norm_num)
      _ = 8 * ‖v‖ := by
        have hcard : Fintype.card Index = 4 := by simp [Fintype.card_prod]
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        ring
  let ε : ℝ := min δ (ρ / 8)
  have hεpos : 0 < ε := lt_min hδpos (by positivity)
  have hGeq : G₁ =ᶠ[𝓝 (0 : Point)] G₂ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hεpos] with v hv
    have hvδ : ‖v‖ < δ := lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
      (min_le_left _ _)
    have hvρ : 8 * ‖v‖ ≤ ρ := by
      have h1 : ‖v‖ < ρ / 8 := lt_of_lt_of_le
        (by simpa only [Metric.mem_ball, dist_zero_right] using hv) (min_le_right _ _)
      linarith
    let γ₁ : ℝ → Point × Point := fun t => (G₁ ((t : ℂ) • v), jacobian G₁ ((t : ℂ) • v) *ᵥ v)
    let γ₂ : ℝ → Point × Point := fun t => (G₂ ((t : ℂ) • v), jacobian G₂ ((t : ℂ) • v) *ᵥ v)
    have hγ0 : γ₁ 0 = γ₂ 0 := by
      dsimp only [γ₁, γ₂]
      rw [Complex.ofReal_zero, zero_smul, hJ10, hJ20]
      change ((F₁ ∘ χ) 0, (1 : Matrix Index Index ℂ) *ᵥ v) =
        ((F₂ ∘ χ) 0, (1 : Matrix Index Index ℂ) *ᵥ v)
      rw [hG₁0, hG₂0]
    have hsol : ∀ (G : Point → Point) (hJ0 : jacobian G 0 = 1),
        (∀ x ∈ Metric.ball (0 : Point) δ,
          (AnalyticAt ℂ G x ∧ ∀ p : Index, hessianAction G x x p =
            -(∑ q : Index, ∑ r : Index,
              connection h (ordinaryMetricInverse h) (G x) q r p *
                (jacobian G x *ᵥ x) q * (jacobian G x *ᵥ x) r)) ∧
          (‖G x‖ ≤ ρ ∧ ∀ p b, ‖jacobian G x p b‖ ≤ ‖jacobian G 0 p b‖ + 1)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s : ℝ => (G ((s : ℂ) • v), jacobian G ((s : ℂ) • v) *ᵥ v))
            (V (0, (G ((t : ℂ) • v), jacobian G ((t : ℂ) • v) *ᵥ v))) (Set.Icc (0 : ℝ) 1) t ∧
          ‖(G ((t : ℂ) • v), jacobian G ((t : ℂ) • v) *ᵥ v)‖ ≤ ρ := by
      intro G hJ0 hdata t ht
      have htv : (t : ℂ) • v ∈ Metric.ball (0 : Point) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc
          t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < δ := hvδ
      obtain ⟨⟨hGt, _⟩, hGtρ, hJtB⟩ := hdata ((t : ℂ) • v) htv
      have hderiv1 : HasDerivAt (fun s : ℝ => G ((s : ℂ) • v))
          (jacobian G ((t : ℂ) • v) *ᵥ v) t :=
        hasDerivAt_comp_ofReal (radial_curve_derivative G v (t : ℂ) hGt.differentiableAt)
      have hderiv2raw : HasDerivAt (fun s : ℝ => jacobian G ((s : ℂ) • v) *ᵥ v)
          (hessianAction G ((t : ℂ) • v) v) t :=
        hasDerivAt_comp_ofReal (radial_velocity_hasDerivAt G v (t : ℂ) hGt)
      have hacc_eq : hessianAction G ((t : ℂ) • v) v =
          (V (0, (G ((t : ℂ) • v), jacobian G ((t : ℂ) • v) *ᵥ v))).2 := by
        have hpos (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
            hessianAction G ((s : ℂ) • v) v =
              (V (0, (G ((s : ℂ) • v), jacobian G ((s : ℂ) • v) *ᵥ v))).2 := by
          have hsv : (s : ℂ) • v ∈ Metric.ball (0 : Point) δ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
            calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
              _ = ‖v‖ := one_mul _
              _ < δ := hvδ
          have hAs := (hdata ((s : ℂ) • v) hsv).1.2
          funext p
          have hsp := hAs p
          have hs2 : ((s : ℂ) * (s : ℂ)) ≠ 0 := by
            have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
            exact mul_ne_zero hne hne
          have hL : hessianAction G ((s : ℂ) • v) ((s : ℂ) • v) p =
              ((s : ℂ) * (s : ℂ)) * hessianAction G ((s : ℂ) • v) v p := by
            unfold hessianAction
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          have hR : -(∑ q : Index, ∑ r : Index,
              connection h (ordinaryMetricInverse h) (G ((s : ℂ) • v)) q r p *
                (jacobian G ((s : ℂ) • v) *ᵥ ((s : ℂ) • v)) q *
                (jacobian G ((s : ℂ) • v) *ᵥ ((s : ℂ) • v)) r) =
              ((s : ℂ) * (s : ℂ)) * -(∑ q : Index, ∑ r : Index,
                connection h (ordinaryMetricInverse h) (G ((s : ℂ) • v)) q r p *
                  (jacobian G ((s : ℂ) • v) *ᵥ v) q *
                  (jacobian G ((s : ℂ) • v) *ᵥ v) r) := by
            rw [Matrix.mulVec_smul]
            simp only [Pi.smul_apply, smul_eq_mul, mul_neg]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            ring
          rw [hL, hR] at hsp
          exact mul_left_cancel₀ hs2 hsp
        by_cases ht0 : t = 0
        · subst t
          let L : ℝ → Point := fun s => hessianAction G ((s : ℂ) • v) v
          let R' : ℝ → Point := fun s => (V (0, (G ((s : ℂ) • v), jacobian G ((s : ℂ) • v) *ᵥ v))).2
          have hLcont : ContinuousAt L 0 := by
            have h0v : ((0 : ℝ) : ℂ) • v = 0 := by simp
            have hAnL : AnalyticAt ℂ (fun z => hessianAction G z v) 0 := by
              apply AnalyticAt.pi; intro p
              apply Finset.analyticAt_fun_sum; intro a _
              apply Finset.analyticAt_fun_sum; intro b _
              exact ((analytic_coordPartial_at _ 0
                (jacobian_analytic_at G 0 (hdata 0 (Metric.mem_ball_self hδpos)).1.1 p b) a).fun_mul
                  analyticAt_const).fun_mul analyticAt_const
            have hc1 : ContinuousAt (fun s : ℝ => ((s : ℂ) • v)) 0 :=
              (Complex.ofRealCLM.continuous.smul continuous_const).continuousAt
            exact hAnL.continuousAt.comp_of_eq hc1 h0v
          have hRcont : ContinuousAt R' 0 := by
            have h0v : ((0 : ℝ) : ℂ) • v = 0 := by simp
            have hG0v : G 0 ∈ Metric.ball (0 : Point) R := by
              rw [Metric.mem_ball, dist_zero_right]
              exact lt_of_le_of_lt (hdata 0 (Metric.mem_ball_self hδpos)).2.1 hρR
            have hJ0v : jacobian G 0 *ᵥ v ∈ Metric.ball (0 : Point) R := by
              rw [Metric.mem_ball, dist_zero_right]
              exact lt_of_le_of_lt (hJbound G hJ0 0 v (hdata 0 (Metric.mem_ball_self hδpos)).2.2)
                (lt_of_le_of_lt hvρ hρR)
            have hV0 : AnalyticAt ℂ V (0, (G 0, jacobian G 0 *ᵥ v)) := by
              have hmem : ((0 : ℂ), (G 0, jacobian G 0 *ᵥ v)) ∈
                  Metric.ball ((0 : ℂ), ((0 : Point), (0 : Point))) R := by
                rw [Metric.mem_ball, Prod.dist_eq, dist_self, Prod.dist_eq]
                exact max_lt (lt_trans hρpos hρR) (max_lt hG0v hJ0v)
              exact (hRball _ hmem).1
            have hcG : ContinuousAt (fun s : ℝ => G ((s : ℂ) • v)) 0 :=
              (hdata 0 (Metric.mem_ball_self hδpos)).1.1.continuousAt.comp_of_eq
                (Complex.ofRealCLM.continuous.smul continuous_const).continuousAt h0v
            have hcJ : ContinuousAt (fun s : ℝ => jacobian G ((s : ℂ) • v) *ᵥ v) 0 := by
              apply continuousAt_pi.mpr; intro p
              change ContinuousAt (fun s : ℝ => ∑ b : Index, jacobian G ((s : ℂ) • v) p b * v b) 0
              have hAnp : AnalyticAt ℂ (fun z => ∑ b : Index, jacobian G z p b * v b) 0 :=
                Finset.univ.analyticAt_fun_sum fun b _ =>
                  (jacobian_analytic_at G 0 (hdata 0 (Metric.mem_ball_self hδpos)).1.1 p b).fun_mul
                    analyticAt_const
              exact hAnp.continuousAt.comp_of_eq
                (Complex.ofRealCLM.continuous.smul continuous_const).continuousAt h0v
            have hcV : ContinuousAt (fun s : ℝ => V (0, (G ((s : ℂ) • v), jacobian G ((s : ℂ) • v) *ᵥ v))) 0 :=
              hV0.continuousAt.comp_of_eq (continuousAt_const.prodMk (hcG.prodMk hcJ)) (by simp)
            exact continuous_snd.continuousAt.comp hcV
          have hseq : ∀ n : ℕ, L (1 / ((n : ℝ) + 1)) = R' (1 / ((n : ℝ) + 1)) := by
            intro n
            have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn
            have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
            exact hpos _ h1 h2
          have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact tendsto_nhds_unique (hLcont.tendsto.comp htend)
            ((hRcont.tendsto.comp htend).congr fun n => (hseq n).symm)
        · exact hpos t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2
      have hderiv2 : HasDerivAt (fun s : ℝ => jacobian G ((s : ℂ) • v) *ᵥ v)
          (V (0, (G ((t : ℂ) • v), jacobian G ((t : ℂ) • v) *ᵥ v))).2 t :=
        hderiv2raw.congr_deriv hacc_eq
      refine ⟨(hasDerivAt_prodMk hderiv1 hderiv2).hasDerivWithinAt, ?_⟩
      rw [Prod.norm_def]
      exact max_le hGtρ ((hJbound G hJ0 ((t : ℂ) • v) v hJtB).trans hvρ)
    have hVAnOn : AnalyticOnNhd ℂ V (({0} : Set ℂ) ×ˢ Metric.ball (0 : Point × Point) R) := by
      intro z hz
      have hmem : z ∈ Metric.ball ((0 : ℂ), ((0 : Point), (0 : Point))) R := by
        rw [Metric.mem_ball, Prod.dist_eq]
        have h1 : dist z.1 (0 : ℂ) = 0 := by rw [Set.mem_singleton_iff.mp hz.1, dist_self]
        rw [h1]
        exact max_lt hRpos hz.2
      exact (hRball z hmem).1
    have hVBd : ∀ z ∈ ({0} : Set ℂ) ×ˢ Metric.ball (0 : Point × Point) R, ‖V z‖ ≤ M := by
      intro z hz
      have hmem : z ∈ Metric.ball ((0 : ℂ), ((0 : Point), (0 : Point))) R := by
        rw [Metric.mem_ball, Prod.dist_eq]
        have h1 : dist z.1 (0 : ℂ) = 0 := by rw [Set.mem_singleton_iff.mp hz.1, dist_self]
        rw [h1]
        exact max_lt hRpos hz.2
      exact (hRball z hmem).2
    have h1eq := hFlow ℂ (Point × Point) ({0} : Set ℂ) V R M ρ 1 hρR
      hVAnOn hVBd 0 rfl γ₁ γ₂ hγ0
      (hsol G₁ hJ10 fun x hx => ⟨(hδball x hx).1.1, (hδball x hx).2.1⟩)
      (hsol G₂ hJ20 fun x hx => ⟨(hδball x hx).1.2, (hδball x hx).2.2⟩)
      1 ⟨zero_le_one, le_rfl⟩
    have hfst := congrArg Prod.fst h1eq
    simpa only [γ₁, γ₂, Complex.ofReal_one, one_smul] using hfst
  have hTψ : Tendsto ψ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hψ0] using hψ.continuousAt.tendsto
  filter_upwards [hTψ.eventually hGeq, hχψ] with x hx hinv
  change F₁ (χ (ψ x)) = F₂ (χ (ψ x)) at hx
  rwa [hinv] at hx

/-! ### Part 4: `σ`-equivariance and `RealFixedMarkIsometric ↔ FixedMarkIsometric` -/

private theorem sigma_zero_pt : LorentzWavePair.sigma (0 : Point) = 0 := by
  funext a; simp [LorentzWavePair.sigma]

private theorem isFixedMarkIsometryVia_sigma
    (hConj : T_8_4_conj_holomorphic)
    (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℂ) (g h : MetricField) (F : Point → Point)
    (hg : IsMarkedEinsteinGerm Λ g) (hh : IsMarkedEinsteinGerm Λ h)
    (hgR : IsLorentzRealGerm g) (hhR : IsLorentzRealGerm h)
    (hF : IsFixedMarkIsometryVia F g h) :
    ∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x) := by
  let Fσ : Point → Point := fun x => LorentzWavePair.sigma (F (LorentzWavePair.sigma x))
  have hFσAn : AnalyticAt ℂ Fσ 0 := by
    apply AnalyticAt.pi; intro a
    have hcomp : AnalyticAt ℂ (fun y => F y a.swap) 0 :=
      ((ContinuousLinearMap.proj a.swap : Point →L[ℂ] ℂ).analyticAt (F 0)).comp (f := F) hF.1
    have hconj := hConj.2.2.2.2.1 (fun y => F y a.swap) 0 hcomp
    simpa only [Fσ, LorentzWavePair.sigma, sigma_zero_pt, Complex.star_def] using hconj
  have hFσ0 : Fσ 0 = 0 := by
    simp only [Fσ, sigma_zero_pt, hF.2.1]
  have hTσ : Tendsto LorentzWavePair.sigma (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    have hc : Continuous LorentzWavePair.sigma := LorentzWavePair.sigmaCLM.continuous
    simpa only [sigma_zero_pt] using (hc.continuousAt (x := (0 : Point))).tendsto
  have hJσ : ∀ᶠ x in 𝓝 (0 : Point),
      jacobian Fσ (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (jacobian F x) := by
    filter_upwards [hF.1.eventually_analyticAt, hTσ.eventually hFσAn.eventually_analyticAt]
      with x hFx hFσx
    ext a b
    have hcomp : AnalyticAt ℂ (fun y => F y a.swap) x :=
      ((ContinuousLinearMap.proj a.swap : Point →L[ℂ] ℂ).analyticAt (F x)).comp (f := F) hFx
    have hpart := PairedConnectionReality.coordPartial_conjugate_direction
      (fun y => F y a.swap) (fun y => Fσ y a) x b.swap hcomp (fun y => by
        simp only [Fσ, LorentzWavePair.sigma, LorentzWavePair.sigma_sigma])
    rw [jacobian_eq_partial Fσ (LorentzWavePair.sigma x) hFσx.differentiableAt a b,
      LorentzWavePair.sigmaMatrix,
      jacobian_eq_partial F x hFx.differentiableAt a.swap b.swap]
    simpa only [Prod.swap_swap] using hpart
  have hFσD : HasFDerivAt Fσ (ContinuousLinearMap.id ℂ Point) 0 := by
    have hJ0 : jacobian Fσ 0 = 1 := by
      have h0 := hJσ.self_of_nhds
      rw [sigma_zero_pt] at h0
      have hJF0 : jacobian F 0 = 1 := by
        unfold jacobian; rw [hF.2.2.1.fderiv]; exact LinearMap.toMatrix'_id
      rw [h0, hJF0, LorentzWavePair.sigmaMatrix_one]
    have hfd : fderiv ℂ Fσ 0 = ContinuousLinearMap.id ℂ Point := by
      apply ContinuousLinearMap.ext; intro v
      have hlin : (fderiv ℂ Fσ 0).toLinearMap = LinearMap.id := by
        apply LinearMap.toMatrix'.injective
        rw [LinearMap.toMatrix'_id]
        exact hJ0
      exact congrArg (fun L : Point →ₗ[ℂ] Point => L v) hlin
    rw [← hfd]
    exact hFσAn.differentiableAt.hasFDerivAt
  have hTF : Tendsto F (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hF.2.1] using hF.1.continuousAt.tendsto
  have hFσpb : pullback Fσ h =ᶠ[𝓝 (0 : Point)] g := by
    filter_upwards [hTσ.eventually hJσ, hTσ.eventually (hTF.eventually hhR),
      hTσ.eventually hF.2.2.2, hgR] with x hJx hhx hpbx hgx
    have hJ : jacobian Fσ x = LorentzWavePair.sigmaMatrix (jacobian F (LorentzWavePair.sigma x)) := by
      simpa only [LorentzWavePair.sigma_sigma] using hJx
    have hJT : (LorentzWavePair.sigmaMatrix (jacobian F (LorentzWavePair.sigma x)))ᵀ =
        LorentzWavePair.sigmaMatrix (jacobian F (LorentzWavePair.sigma x))ᵀ := by
      ext a b; rfl
    unfold pullback
    rw [hJ, hJT]
    change LorentzWavePair.sigmaMatrix (jacobian F (LorentzWavePair.sigma x))ᵀ *
        h (LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) *
        LorentzWavePair.sigmaMatrix (jacobian F (LorentzWavePair.sigma x)) = g x
    rw [hhx, ← LorentzWavePair.sigmaMatrix_mul, ← LorentzWavePair.sigmaMatrix_mul]
    change LorentzWavePair.sigmaMatrix (pullback F h (LorentzWavePair.sigma x)) = g x
    rw [hpbx, hgx, LorentzWavePair.sigmaMatrix_sigmaMatrix]
  have heq := fixedMarkIsometry_unique hFlow Λ g h Fσ F hg hh ⟨hFσAn, hFσ0, hFσD, hFσpb⟩ hF
  filter_upwards [heq] with x hx
  have h1 := congrArg LorentzWavePair.sigma hx
  simpa only [Fσ, LorentzWavePair.sigma_sigma] using h1

private theorem realJacobian_eq_realPartial (FR : RealPoint → RealPoint) (u : RealPoint)
    (hFR : DifferentiableAt ℝ FR u) (i j : Fin 4) :
    realJacobian FR u i j = realPartial j (fun v => FR v i) u := by
  have hcomp : HasFDerivAt (fun v => FR v i)
      ((ContinuousLinearMap.proj i : RealPoint →L[ℝ] ℝ).comp (fderiv ℝ FR u)) u :=
    (ContinuousLinearMap.proj i : RealPoint →L[ℝ] ℝ).hasFDerivAt.comp u hFR.hasFDerivAt
  have hshift : HasDerivAt (realShift u j) (Pi.single j (1 : ℝ)) 0 := by
    have hfun : realShift u j = fun t : ℝ => u + t • Pi.single j (1 : ℝ) := by
      funext t k
      by_cases hk : k = j
      · subst k; simp [realShift]
      · simp [realShift, hk]
    rw [hfun]
    exact hasDerivAt_affine_line_real u (Pi.single j (1 : ℝ))
  have hd : HasDerivAt (fun t : ℝ => FR (realShift u j t) i)
      (fderiv ℝ FR u (Pi.single j (1 : ℝ)) i) 0 :=
    hcomp.comp_hasDerivAt_of_eq (0 : ℝ) hshift (by funext k; simp [realShift])
  exact hd.deriv.symm

private def physJacobian (F : PhysPoint → PhysPoint) (y : PhysPoint) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap

private theorem physJacobian_eq_physPartial (F : PhysPoint → PhysPoint) (y : PhysPoint)
    (hF : DifferentiableAt ℂ F y) (i j : Fin 4) :
    physJacobian F y i j = physPartial j (fun z => F z i) y := by
  have hcomp : HasFDerivAt (fun z => F z i)
      ((ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).comp (fderiv ℂ F y)) y :=
    (ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).hasFDerivAt.comp y hF.hasFDerivAt
  have hd : HasDerivAt (fun t : ℂ => F (physShift y j t) i)
      (fderiv ℂ F y (Pi.single j (1 : ℂ)) i) 0 :=
    hcomp.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_physShift y j) (by simp [physShift_eq_add])
  exact hd.deriv.symm

private theorem realFixedMarkIsometric_iff
    (hBasic : T_8_4_real_complexify_basic)
    (hConj : T_8_4_conj_holomorphic)
    (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℝ) (gR hR : RealMetricField)
    (g h : MetricField)
    (hgR : IsMarkedRealLorentzEinsteinGerm Λ gR) (hhR : IsMarkedRealLorentzEinsteinGerm Λ hR)
    (hgC : IsComplexificationOf g gR) (hhC : IsComplexificationOf h hR) :
    RealFixedMarkIsometric gR hR ↔ FixedMarkIsometric g h := by
  have hgE : IsMarkedEinsteinGerm (Λ : ℂ) g :=
    isMarkedEinsteinGerm_of_complexification hBasic Λ g gR hgR hgC
  have hhE : IsMarkedEinsteinGerm (Λ : ℂ) h :=
    isMarkedEinsteinGerm_of_complexification hBasic Λ h hR hhR hhC
  have hTreal : Tendsto (ofRealVec (N := 4)) (𝓝 (0 : RealPoint)) (𝓝 (0 : PhysPoint)) := by
    simpa only [ofRealVec4_zero] using tendsto_ofRealVec4 0
  have hPtoM : LinearMap.toMatrix' coordToPointCLM.toLinearMap = physFrameMatrix := by
    ext a j
    change PhysicalFrame.coordinatesToPoint (Pi.single j (1 : ℂ)) a = PhysicalFrame.frame j a
    unfold PhysicalFrame.coordinatesToPoint
    simp [Pi.single_apply]
  have hQtoM : LinearMap.toMatrix' pointToCoordCLM.toLinearMap = physFrameInvMatrix := by
    ext i a; rfl
  constructor
  · rintro ⟨FR, hFRAn, hFR0, hFRD, hFRpb⟩
    have hex (i : Fin 4) := hBasic.2.2.2.2.1 4 (fun u => FR u i)
      (((ContinuousLinearMap.proj i : RealPoint →L[ℝ] ℝ).analyticAt (FR 0)).comp (f := FR) hFRAn)
    choose Fp hFpAn _ hFpReal using hex
    let Fphys : PhysPoint → PhysPoint := fun y i => Fp i y
    have hFphysAn : AnalyticAt ℂ Fphys 0 := AnalyticAt.pi hFpAn
    have hFphysReal : ∀ᶠ u in 𝓝 (0 : RealPoint), Fphys (ofRealVec u) = ofRealVec (FR u) := by
      have hall : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i, Fp i (ofRealVec u) = (FR u i : ℂ) :=
        Filter.eventually_all.mpr hFpReal
      exact hall.mono fun u hu => funext fun i => hu i
    have hFphys0 : Fphys 0 = 0 := by
      have h0 := hFphysReal.self_of_nhds
      rw [ofRealVec4_zero, hFR0, ofRealVec4_zero] at h0
      exact h0
    have hJphys0 : physJacobian Fphys 0 = 1 := by
      ext i j
      rw [physJacobian_eq_physPartial Fphys 0 hFphysAn.differentiableAt i j]
      have hp := physPartial_eq_realPartial (Fp i) (fun v => FR v i) 0 j
        (by simpa only [ofRealVec4_zero] using hFpAn i) (hFpReal i)
      rw [ofRealVec4_zero] at hp
      rw [hp, ← realJacobian_eq_realPartial FR 0 hFRAn.differentiableAt i j]
      have hJR0 : realJacobian FR 0 = 1 := by
        unfold realJacobian; rw [hFRD.fderiv]; exact LinearMap.toMatrix'_id
      rw [hJR0, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    let F : Point → Point := fun x => PhysicalFrame.coordinatesToPoint (Fphys (PhysicalFrame.pointToCoordinates x))
    have hFAn : AnalyticAt ℂ F 0 := by
      change AnalyticAt ℂ (coordToPointCLM ∘ (fun x => Fphys (pointToCoordCLM x))) 0
      exact (coordToPointCLM.analyticAt (Fphys (pointToCoordCLM 0))).comp
        (f := fun x => Fphys (pointToCoordCLM x))
        (hFphysAn.comp_of_eq (pointToCoordCLM.analyticAt 0) pointToCoord_zero)
    have hF0 : F 0 = 0 := by
      simp only [F, pointToCoord_zero, hFphys0, coordToPoint_zero]
    have hJF_eq : ∀ x : Point, AnalyticAt ℂ Fphys (PhysicalFrame.pointToCoordinates x) →
        jacobian F x = physFrameMatrix * physJacobian Fphys (PhysicalFrame.pointToCoordinates x) *
          physFrameInvMatrix := by
      intro x hFpx
      unfold jacobian physJacobian
      have hdiff1 : DifferentiableAt ℂ Fphys (pointToCoordCLM x) := hFpx.differentiableAt
      have h1 : fderiv ℂ (fun z => Fphys (pointToCoordCLM z)) x =
          (fderiv ℂ Fphys (pointToCoordCLM x)).comp pointToCoordCLM := by
        have hc := fderiv_comp x hdiff1 pointToCoordCLM.differentiableAt
        rw [ContinuousLinearMap.fderiv] at hc
        exact hc
      have h2 : fderiv ℂ F x = coordToPointCLM.comp
          ((fderiv ℂ Fphys (pointToCoordCLM x)).comp pointToCoordCLM) := by
        have hc := fderiv_comp x (g := coordToPointCLM) (f := fun z => Fphys (pointToCoordCLM z))
          coordToPointCLM.differentiableAt (hdiff1.comp x pointToCoordCLM.differentiableAt)
        rw [ContinuousLinearMap.fderiv, h1] at hc
        exact hc
      rw [h2]
      change LinearMap.toMatrix' (coordToPointCLM.toLinearMap.comp
        ((fderiv ℂ Fphys (PhysicalFrame.pointToCoordinates x)).toLinearMap.comp
          pointToCoordCLM.toLinearMap)) = _
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hPtoM, hQtoM, Matrix.mul_assoc]
    have hFD : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0 := by
      have hJ0 : jacobian F 0 = 1 := by
        rw [hJF_eq 0 (by simpa only [pointToCoord_zero] using hFphysAn),
          pointToCoord_zero, hJphys0, Matrix.mul_one, physFrame_PQ]
      have hfd : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ Point := by
        apply ContinuousLinearMap.ext; intro v
        have hlin : (fderiv ℂ F 0).toLinearMap = LinearMap.id := by
          apply LinearMap.toMatrix'.injective
          rw [LinearMap.toMatrix'_id]
          exact hJ0
        exact congrArg (fun L : Point →ₗ[ℂ] Point => L v) hlin
      rw [← hfd]
      exact hFAn.differentiableAt.hasFDerivAt
    have hFpb : pullback F h =ᶠ[𝓝 (0 : Point)] g := by
      have hJphysAn (i j : Fin 4) : AnalyticAt ℂ (fun y => physJacobian Fphys y i j) 0 := by
        obtain ⟨s, r, hs⟩ := hFphysAn
        exact (((ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).comp
          (ContinuousLinearMap.apply ℂ PhysPoint (Pi.single j (1 : ℂ)))).comp_hasFPowerSeriesOnBall
            hs.fderiv).analyticAt
      have hHAn (i j : Fin 4) : AnalyticAt ℂ (fun y => toPhysMetric h y i j) 0 :=
        analyticAt_toPhysMetric h 0 (by simpa only [coordToPoint_zero] using hhC.1) i j
      have hGAn (i j : Fin 4) : AnalyticAt ℂ (fun y => toPhysMetric g y i j) 0 :=
        analyticAt_toPhysMetric g 0 (by simpa only [coordToPoint_zero] using hgC.1) i j
      let pbPhys : PhysMetricField := fun y =>
        (physJacobian Fphys y)ᵀ * toPhysMetric h (Fphys y) * physJacobian Fphys y
      have hpbPhysAn (i j : Fin 4) : AnalyticAt ℂ (fun y => pbPhys y i j) 0 := by
        change AnalyticAt ℂ (fun y => ∑ k : Fin 4,
          (∑ l : Fin 4, physJacobian Fphys y l i * toPhysMetric h (Fphys y) l k) *
            physJacobian Fphys y k j) 0
        apply Finset.analyticAt_fun_sum; intro k _
        apply AnalyticAt.fun_mul _ (hJphysAn k j)
        apply Finset.analyticAt_fun_sum; intro l _
        exact (hJphysAn l i).fun_mul ((hHAn l k).comp_of_eq hFphysAn hFphys0)
      have hTFR : Tendsto FR (𝓝 (0 : RealPoint)) (𝓝 (0 : RealPoint)) := by
        simpa only [hFR0] using hFRAn.continuousAt.tendsto
      have hpbEq : ∀ᶠ y in 𝓝 (0 : PhysPoint), pbPhys y = toPhysMetric g y := by
        have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j, pbPhys y i j = toPhysMetric g y i j := by
          apply Filter.eventually_all.mpr; intro i
          apply Filter.eventually_all.mpr; intro j
          apply hBasic.2.2.2.2.2.1 4
            (fun y => pbPhys y i j) (fun y => toPhysMetric g y i j) (hpbPhysAn i j) (hGAn i j)
          filter_upwards [hTreal.eventually hFphysAn.eventually_analyticAt, hFRAn.eventually_analyticAt,
            hFphysReal, hFphysReal.eventually_nhds, hTFR.eventually hhC.2.2, hgC.2.2, hFRpb]
            with u hFpu hFRu hFu hFuN hhu hgu hpbu
          have hJeq (a b : Fin 4) : physJacobian Fphys (ofRealVec u) a b = (realJacobian FR u a b : ℂ) := by
            rw [physJacobian_eq_physPartial Fphys (ofRealVec u) hFpu.differentiableAt a b,
              realJacobian_eq_realPartial FR u hFRu.differentiableAt a b]
            exact physPartial_eq_realPartial (Fp a) (fun v => FR v a) u b
              (((ContinuousLinearMap.proj a : PhysPoint →L[ℂ] ℂ).analyticAt _).comp (f := Fphys) hFpu)
              (hFuN.mono fun v hv => congrFun hv a)
          have hHeq (a b : Fin 4) : toPhysMetric h (Fphys (ofRealVec u)) a b = (hR (FR u) a b : ℂ) := by
            rw [hFu]; exact hhu a b
          have hmat : pbPhys (ofRealVec u) i j = (realPullback FR hR u i j : ℂ) := by
            change (∑ k : Fin 4, (∑ l : Fin 4, physJacobian Fphys (ofRealVec u) l i *
              toPhysMetric h (Fphys (ofRealVec u)) l k) * physJacobian Fphys (ofRealVec u) k j) = _
            unfold realPullback
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
              Complex.ofReal_mul]
            apply Finset.sum_congr rfl; intro k _
            rw [hJeq k j]
            congr 1
            apply Finset.sum_congr rfl; intro l _
            rw [hJeq l i, hHeq l k]
          rw [hmat, hpbu, ← hgu i j]
        exact hall.mono fun y hy => by ext i j; exact hy i j
      have hTpt : Tendsto PhysicalFrame.pointToCoordinates (𝓝 (0 : Point)) (𝓝 (0 : PhysPoint)) := by
        simpa only [pointToCoord_zero] using tendsto_pointToCoord 0
      filter_upwards [hTpt.eventually hpbEq, hTpt.eventually hFphysAn.eventually_analyticAt]
        with x hx hFpx
      let y := PhysicalFrame.pointToCoordinates x
      have hJF := hJF_eq x hFpx
      have hpbx : pullback F h x = physFrameInvMatrixᵀ * pbPhys y * physFrameInvMatrix := by
        unfold pullback pbPhys toPhysMetric
        rw [hJF, Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [F, Matrix.mul_assoc]
        rfl
      rw [hpbx, hx]
      exact congrFun (fromPhysMetric_toPhysMetric g) x
    exact ⟨F, hFAn, hF0, hFD, hFpb⟩
  · rintro ⟨F, hFAn, hF0, hFD, hFpb⟩
    have hFsig := isFixedMarkIsometryVia_sigma hConj hFlow (Λ : ℂ) g h F hgE hhE hgC.2.1 hhC.2.1
      ⟨hFAn, hF0, hFD, hFpb⟩
    let Fphys : PhysPoint → PhysPoint := fun y =>
      PhysicalFrame.pointToCoordinates (F (PhysicalFrame.coordinatesToPoint y))
    have hFphysAn : AnalyticAt ℂ Fphys 0 := by
      change AnalyticAt ℂ (pointToCoordCLM ∘ (fun y => F (coordToPointCLM y))) 0
      exact (pointToCoordCLM.analyticAt (F (coordToPointCLM 0))).comp
        (f := fun y => F (coordToPointCLM y))
        (hFAn.comp_of_eq (coordToPointCLM.analyticAt 0) coordToPoint_zero)
    have hJphys_eq : ∀ y : PhysPoint, AnalyticAt ℂ F (PhysicalFrame.coordinatesToPoint y) →
        physJacobian Fphys y =
          physFrameInvMatrix * jacobian F (PhysicalFrame.coordinatesToPoint y) *
            physFrameMatrix := by
      intro y hFy
      unfold physJacobian jacobian
      have hdiff1 : DifferentiableAt ℂ F (coordToPointCLM y) := hFy.differentiableAt
      have h1 : fderiv ℂ (fun z => F (coordToPointCLM z)) y =
          (fderiv ℂ F (coordToPointCLM y)).comp coordToPointCLM := by
        have hc := fderiv_comp y hdiff1 coordToPointCLM.differentiableAt
        rw [ContinuousLinearMap.fderiv] at hc
        exact hc
      have h2 : fderiv ℂ Fphys y = pointToCoordCLM.comp
          ((fderiv ℂ F (coordToPointCLM y)).comp coordToPointCLM) := by
        have hc := fderiv_comp y (g := pointToCoordCLM) (f := fun z => F (coordToPointCLM z))
          pointToCoordCLM.differentiableAt (hdiff1.comp y coordToPointCLM.differentiableAt)
        rw [ContinuousLinearMap.fderiv, h1] at hc
        exact hc
      rw [h2]
      change LinearMap.toMatrix' (pointToCoordCLM.toLinearMap.comp
        ((fderiv ℂ F (PhysicalFrame.coordinatesToPoint y)).toLinearMap.comp
          coordToPointCLM.toLinearMap)) = _
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hQtoM, hPtoM, Matrix.mul_assoc]
    have hFphysConj : ∀ᶠ y in 𝓝 (0 : PhysPoint), Fphys (conjVec y) = conjVec (Fphys y) := by
      have hT : Tendsto PhysicalFrame.coordinatesToPoint (𝓝 (0 : PhysPoint)) (𝓝 (0 : Point)) := by
        simpa only [coordToPoint_zero] using tendsto_coordToPoint 0
      have hcv (z : PhysPoint) : conjVec z = fun j => conj (z j) :=
        funext fun j => congrFun Complex.star_def (z j)
      filter_upwards [hT.eventually hFsig] with y hy
      unfold Fphys
      rw [hcv y, ← PhysicalFrame.coordinates_sigma, hy, PhysicalFrame.pointToCoordinates_sigma, hcv]
    let FR : RealPoint → RealPoint := fun u i => (Fphys (ofRealVec u) i).re
    have hcomp (i : Fin 4) := hBasic.2.2.2.2.2.2 4
      (fun y => Fphys y i)
      (((ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).analyticAt (Fphys 0)).comp (f := Fphys) hFphysAn)
      (hFphysConj.mono fun y hy => congrFun hy i)
    have hFRAn : AnalyticAt ℝ FR 0 := AnalyticAt.pi fun i => (hcomp i).1
    have hFphysReal : ∀ᶠ u in 𝓝 (0 : RealPoint), Fphys (ofRealVec u) = ofRealVec (FR u) := by
      have hall : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i, Fphys (ofRealVec u) i = (FR u i : ℂ) :=
        Filter.eventually_all.mpr fun i => (hcomp i).2
      exact hall.mono fun u hu => funext fun i => hu i
    have hFphys0 : Fphys 0 = 0 := by
      simp only [Fphys, coordToPoint_zero, hF0, pointToCoord_zero]
    have hFR0 : FR 0 = 0 := by
      funext i; simp only [FR, ofRealVec4_zero, hFphys0, Pi.zero_apply, Complex.zero_re]
    have hFRD : HasFDerivAt FR (ContinuousLinearMap.id ℝ RealPoint) 0 := by
      have hJR0 : realJacobian FR 0 = 1 := by
        ext i j
        apply Complex.ofReal_injective
        rw [realJacobian_eq_realPartial FR 0 hFRAn.differentiableAt i j]
        have hp := physPartial_eq_realPartial (fun y => Fphys y i) (fun v => FR v i) 0 j
          (by rw [ofRealVec4_zero]
              exact ((ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).analyticAt _).comp (f := Fphys) hFphysAn)
          (hFphysReal.mono fun v hv => congrFun hv i)
        rw [ofRealVec4_zero] at hp
        rw [← hp, ← physJacobian_eq_physPartial Fphys 0 hFphysAn.differentiableAt i j]
        have hJF0 : jacobian F 0 = 1 := by
          unfold jacobian; rw [hFD.fderiv]; exact LinearMap.toMatrix'_id
        have hJp0 : physJacobian Fphys 0 = 1 := by
          rw [hJphys_eq 0 (by simpa only [coordToPoint_zero] using hFAn),
            coordToPoint_zero, hJF0, Matrix.mul_one, physFrame_QP]
        rw [hJp0, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hfd : fderiv ℝ FR 0 = ContinuousLinearMap.id ℝ RealPoint := by
        apply ContinuousLinearMap.ext; intro v
        have hlin : (fderiv ℝ FR 0).toLinearMap = LinearMap.id := by
          apply LinearMap.toMatrix'.injective
          rw [LinearMap.toMatrix'_id]
          exact hJR0
        exact congrArg (fun L : RealPoint →ₗ[ℝ] RealPoint => L v) hlin
      rw [← hfd]
      exact hFRAn.differentiableAt.hasFDerivAt
    have hTpt : Tendsto (fun u : RealPoint => PhysicalFrame.coordinatesToPoint (ofRealVec u))
        (𝓝 (0 : RealPoint)) (𝓝 (0 : Point)) := by
      have h1 := (tendsto_coordToPoint 0).comp hTreal
      rw [coordToPoint_zero] at h1
      exact h1
    have hTFR : Tendsto FR (𝓝 (0 : RealPoint)) (𝓝 (0 : RealPoint)) := by
      simpa only [hFR0] using hFRAn.continuousAt.tendsto
    have hFRpb : realPullback FR hR =ᶠ[𝓝 (0 : RealPoint)] gR := by
      filter_upwards [hTreal.eventually hFphysAn.eventually_analyticAt, hFRAn.eventually_analyticAt,
        hTpt.eventually hFAn.eventually_analyticAt, hTpt.eventually hFpb,
        hFphysReal, hFphysReal.eventually_nhds, hTFR.eventually hhC.2.2, hgC.2.2]
        with u hFpu hFRu hFuAn hpbu hFu hFuN hhu hgu
      ext i j
      apply Complex.ofReal_injective
      have hJeq (a b : Fin 4) : (realJacobian FR u a b : ℂ) = physJacobian Fphys (ofRealVec u) a b := by
        rw [realJacobian_eq_realPartial FR u hFRu.differentiableAt a b,
          physJacobian_eq_physPartial Fphys (ofRealVec u) hFpu.differentiableAt a b]
        exact (physPartial_eq_realPartial (fun y => Fphys y a) (fun v => FR v a) u b
          (((ContinuousLinearMap.proj a : PhysPoint →L[ℂ] ℂ).analyticAt _).comp (f := Fphys) hFpu)
          (hFuN.mono fun v hv => congrFun hv a)).symm
      have hJphys := hJphys_eq (ofRealVec u) hFuAn
      have hpbC : ((realPullback FR hR u i j : ℝ) : ℂ) =
          ((physJacobian Fphys (ofRealVec u))ᵀ * toPhysMetric h (Fphys (ofRealVec u)) *
            physJacobian Fphys (ofRealVec u)) i j := by
        unfold realPullback
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [hJeq k j]
        congr 1
        apply Finset.sum_congr rfl; intro l _
        rw [hJeq l i, hFu, hhu l k]
      have hpbMat : (physJacobian Fphys (ofRealVec u))ᵀ * toPhysMetric h (Fphys (ofRealVec u)) *
          physJacobian Fphys (ofRealVec u) =
          physFrameMatrixᵀ * pullback F h (PhysicalFrame.coordinatesToPoint (ofRealVec u)) *
            physFrameMatrix := by
        unfold toPhysMetric pullback
        have harg : PhysicalFrame.coordinatesToPoint (Fphys (ofRealVec u)) =
            F (PhysicalFrame.coordinatesToPoint (ofRealVec u)) :=
          PhysicalFrame.coordinates_right_inverse _
        rw [harg, hJphys, Matrix.transpose_mul, Matrix.transpose_mul]
        calc
          (physFrameMatrixᵀ * ((jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u)))ᵀ *
              physFrameInvMatrixᵀ)) *
            (physFrameMatrixᵀ * h (F (PhysicalFrame.coordinatesToPoint (ofRealVec u))) *
              physFrameMatrix) *
            (physFrameInvMatrix * jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u)) *
              physFrameMatrix) =
              physFrameMatrixᵀ * (jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u)))ᵀ *
                (physFrameInvMatrixᵀ * physFrameMatrixᵀ) *
                h (F (PhysicalFrame.coordinatesToPoint (ofRealVec u))) *
                (physFrameMatrix * physFrameInvMatrix) *
                jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u)) *
                physFrameMatrix := by simp only [Matrix.mul_assoc]
          _ = physFrameMatrixᵀ *
                ((jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u)))ᵀ *
                  h (F (PhysicalFrame.coordinatesToPoint (ofRealVec u))) *
                  jacobian F (PhysicalFrame.coordinatesToPoint (ofRealVec u))) *
                physFrameMatrix := by
            rw [physFrame_QT_PT, physFrame_PQ, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      rw [hpbC, hpbMat, hpbu]
      exact hgu i j
    exact ⟨FR, hFRAn, hFR0, hFRD, hFRpb⟩

theorem S_8_4_real_bridge_v1
    (hBasic : T_8_4_real_complexify_basic)
    (hConj : T_8_4_conj_holomorphic)
    (hFlow : T_4_1_flow_uniqueness) :
    T_8_4_real_bridge :=
  ⟨exists_complexification_of_real hBasic,
   restrict_of_lorentzReal hBasic,
   complexification_unique hBasic,
   isMarkedEinsteinGerm_of_complexification hBasic,
   fixedMarkIsometry_unique hFlow,
   isFixedMarkIsometryVia_sigma hConj hFlow,
   realFixedMarkIsometric_iff hBasic hConj hFlow⟩

end ProjectiveTwistorEinsteinGerms.Cards
