module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_complexify_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinInvolution
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_4_real_spin_arrows_v1` (Section 8.4 Block LR4: Full Real Lorentz Spin Arrows)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix ComplexConjugate

/-! ### Part 0: Basic real-slice, physical-frame, matrix, and calculus helpers -/

private def lr4_coordToPointCLM : PhysPoint →L[ℂ] Point :=
  PhysicalFrame.complexFrameEquiv.toLinearMap.toContinuousLinearMap

private def lr4_pointToCoordCLM : Point →L[ℂ] PhysPoint :=
  PhysicalFrame.complexFrameEquiv.symm.toLinearMap.toContinuousLinearMap

private def lr4_ofRealMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofRealHom

private lemma lr4_ofRealMat_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    lr4_ofRealMat (A * B) = lr4_ofRealMat A * lr4_ofRealMat B := by
  ext i j
  simp only [lr4_ofRealMat, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

private lemma lr4_ofRealMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (lr4_ofRealMat A)ᵀ = lr4_ofRealMat Aᵀ := rfl

private lemma lr4_ofRealMat_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (lr4_ofRealMat A).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

private lemma lr4_ofRealMat_inj {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : lr4_ofRealMat A = lr4_ofRealMat B) : A = B := by
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

private lemma lr4_mulVec_single_one {m n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] (M : Matrix m n R) (i : m) (j : n) :
    M.mulVec (Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma lr4_toMatrix'_toLin' {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommSemiring R] (M : Matrix m m R) :
    LinearMap.toMatrix' (Matrix.toLin' M) = M := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.toLin'_apply, lr4_mulVec_single_one]

private lemma lr4_toCLM_one {m : Type*} [Fintype m] [DecidableEq m]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] :
    (Matrix.toLin' (1 : Matrix m m 𝕜)).toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (m → 𝕜) := by
  apply ContinuousLinearMap.ext
  intro v
  change (1 : Matrix m m 𝕜).mulVec v = v
  exact Matrix.one_mulVec v

private def lr4_indexEquivFin4 : Index ≃ Fin 4 where
  toFun p := ⟨p.1.val + 2 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun k := (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 2, by omega⟩)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

private lemma lr4_realToPoint_sigma (u : RealPoint) :
    LorentzWavePair.sigma (realToPoint u) = realToPoint u := by
  unfold realToPoint ofRealVec
  rw [PhysicalFrame.coordinates_sigma]
  congr 1
  funext j
  exact Complex.conj_ofReal (u j)

private lemma lr4_pointToReal_realToPoint (u : RealPoint) :
    pointToReal (realToPoint u) = u := by
  funext j
  unfold pointToReal realToPoint ofRealVec
  rw [PhysicalFrame.coordinates_left_inverse]
  rfl

private lemma lr4_realToPoint_pointToReal {x : Point} (hx : LorentzWavePair.sigma x = x) :
    realToPoint (pointToReal x) = x := by
  unfold realToPoint pointToReal ofRealVec
  have hcast : (fun j : Fin 4 => ((PhysicalFrame.pointToCoordinates x j).re : ℂ)) =
      PhysicalFrame.pointToCoordinates x := by
    funext j
    exact PhysicalFrame.real_coordinates_cast x hx j
  rw [hcast]
  exact PhysicalFrame.coordinates_right_inverse x

private lemma lr4_realToPoint_zero : realToPoint (0 : RealPoint) = 0 := by
  funext a
  simp [realToPoint, PhysicalFrame.coordinatesToPoint, ofRealVec]

private lemma lr4_pointToReal_zero : pointToReal (0 : Point) = 0 := by
  rw [← lr4_realToPoint_zero, lr4_pointToReal_realToPoint]

private lemma lr4_coordToPoint_zero : PhysicalFrame.coordinatesToPoint (0 : PhysPoint) = 0 :=
  map_zero PhysicalFrame.complexFrameEquiv

private lemma lr4_pointToCoord_zero : PhysicalFrame.pointToCoordinates (0 : Point) = 0 :=
  map_zero PhysicalFrame.complexFrameEquiv.symm

private lemma lr4_pointToCoordCLM_zero : lr4_pointToCoordCLM 0 = 0 :=
  map_zero lr4_pointToCoordCLM

private lemma lr4_sigma_norm (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro a
    change ‖conj (x a.swap)‖ ≤ ‖x‖
    rw [Complex.norm_conj]
    exact norm_le_pi_norm x a.swap
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (LorentzWavePair.sigma x))]
    intro a
    have h1 := norm_le_pi_norm (LorentzWavePair.sigma x) a.swap
    change ‖conj (x a.swap.swap)‖ ≤ ‖LorentzWavePair.sigma x‖ at h1
    simpa only [Prod.swap_swap, Complex.norm_conj] using h1

private lemma lr4_sigma_mem_ball {ρ : ℝ} {x : Point} (hx : x ∈ Metric.ball (0 : Point) ρ) :
    LorentzWavePair.sigma x ∈ Metric.ball (0 : Point) ρ := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [lr4_sigma_norm]
  exact hx

private lemma lr4_sigma_smul (z : ℂ) (x : Point) :
    LorentzWavePair.sigma (z • x) = (conj z) • LorentzWavePair.sigma x := by
  funext a
  change conj (z * x a.swap) = conj z * conj (x a.swap)
  exact map_mul (starRingEnd ℂ) z (x a.swap)

private lemma lr4_sigma_add (x y : Point) :
    LorentzWavePair.sigma (x + y) = LorentzWavePair.sigma x + LorentzWavePair.sigma y := by
  funext a
  change conj (x a.swap + y a.swap) = conj (x a.swap) + conj (y a.swap)
  exact map_add (starRingEnd ℂ) (x a.swap) (y a.swap)

private lemma lr4_sigma_neg (x : Point) :
    LorentzWavePair.sigma (-x) = -LorentzWavePair.sigma x := by
  funext a
  change conj (-(x a.swap)) = -conj (x a.swap)
  exact map_neg (starRingEnd ℂ) (x a.swap)

private lemma lr4_sigma_zero : LorentzWavePair.sigma (0 : Point) = 0 := by
  funext a
  change conj (0 : ℂ) = 0
  exact map_zero (starRingEnd ℂ)

private lemma lr4_sigma_single (b : Index) :
    LorentzWavePair.sigma (Pi.single b (1 : ℂ)) = Pi.single b.swap (1 : ℂ) := by
  funext k
  by_cases hk : k = b.swap
  · subst hk; simp [LorentzWavePair.sigma]
  · have hk' : k.swap ≠ b := fun hc => hk (by simpa using congrArg Prod.swap hc)
    simp [LorentzWavePair.sigma, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']

private lemma lr4_sigmaMatrix_transpose (M : Matrix Index Index ℂ) :
    LorentzWavePair.sigmaMatrix Mᵀ = (LorentzWavePair.sigmaMatrix M)ᵀ := by
  ext a b
  rfl

private lemma lr4_sigma_mulVec (N : Matrix Index Index ℂ) (v : Point) :
    LorentzWavePair.sigma (N.mulVec v) =
      (LorentzWavePair.sigmaMatrix N).mulVec (LorentzWavePair.sigma v) := by
  funext i
  simp only [LorentzWavePair.sigma, LorentzWavePair.sigmaMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap, map_add, map_mul]
  ring

private lemma lr4_real_iff_sigma_mulVec (N : Matrix Index Index ℂ) :
    LorentzWavePair.sigmaMatrix N = N ↔
      ∀ v : Point, LorentzWavePair.sigma (N.mulVec v) = N.mulVec (LorentzWavePair.sigma v) := by
  constructor
  · intro hN v
    rw [lr4_sigma_mulVec, hN]
  · intro hN
    ext i j
    have hh := hN (LorentzWavePair.sigma (Pi.single j 1))
    rw [lr4_sigma_mulVec, LorentzWavePair.sigma_sigma] at hh
    have he := congrFun hh i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using he

private lemma lr4_alpha_sigmaMatrix (N : Matrix Index Index ℂ) (a b : SpinIndex) :
    SpinConnectionAlgebra.alpha (LorentzWavePair.sigmaMatrix N) a b =
      conj (SpinConnectionAlgebra.beta N a b) := by
  simp [SpinConnectionAlgebra.alpha, SpinConnectionAlgebra.beta, LorentzWavePair.sigmaMatrix,
    Fin.sum_univ_two, Prod.swap, map_ofNat]

private lemma lr4_beta_sigmaMatrix (N : Matrix Index Index ℂ) (a b : SpinIndex) :
    SpinConnectionAlgebra.beta (LorentzWavePair.sigmaMatrix N) a b =
      conj (SpinConnectionAlgebra.alpha N a b) := by
  simp [SpinConnectionAlgebra.alpha, SpinConnectionAlgebra.beta, LorentzWavePair.sigmaMatrix,
    Fin.sum_univ_two, Prod.swap, map_ofNat]

private lemma lr4_sigmaMatrix_inv {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    LorentzWavePair.sigmaMatrix M⁻¹ = (LorentzWavePair.sigmaMatrix M)⁻¹ := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmulR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hsR : LorentzWavePair.sigmaMatrix M * LorentzWavePair.sigmaMatrix M⁻¹ = 1 := by
    rw [← LorentzWavePair.sigmaMatrix_mul, hmulR, LorentzWavePair.sigmaMatrix_one]
  have hdet' : (LorentzWavePair.sigmaMatrix M).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hsR
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinvL := Matrix.nonsing_inv_mul (LorentzWavePair.sigmaMatrix M)
    (isUnit_iff_ne_zero.mpr hdet')
  calc
    LorentzWavePair.sigmaMatrix M⁻¹
      = 1 * LorentzWavePair.sigmaMatrix M⁻¹ := (Matrix.one_mul _).symm
    _ = ((LorentzWavePair.sigmaMatrix M)⁻¹ * LorentzWavePair.sigmaMatrix M) *
          LorentzWavePair.sigmaMatrix M⁻¹ := by rw [hinvL]
    _ = (LorentzWavePair.sigmaMatrix M)⁻¹ *
          (LorentzWavePair.sigmaMatrix M * LorentzWavePair.sigmaMatrix M⁻¹) := Matrix.mul_assoc _ _ _
    _ = (LorentzWavePair.sigmaMatrix M)⁻¹ := by rw [hsR, Matrix.mul_one]

private lemma lr4_physFrameMatrix_mulVec (y : PhysPoint) :
    physFrameMatrix.mulVec y = PhysicalFrame.coordinatesToPoint y := by
  funext a
  simp only [physFrameMatrix, Matrix.mulVec, dotProduct, PhysicalFrame.coordinatesToPoint]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma lr4_physFrameInvMatrix_mulVec (x : Point) :
    physFrameInvMatrix.mulVec x = PhysicalFrame.pointToCoordinates x := by
  unfold physFrameInvMatrix
  exact LinearMap.toMatrix'_mulVec PhysicalFrame.complexFrameEquiv.symm.toLinearMap x

private lemma lr4_physFrame_conj_sim (M : Matrix Index Index ℂ) :
    physFrameInvMatrix * LorentzWavePair.sigmaMatrix M * physFrameMatrix =
      conjMat (physFrameInvMatrix * M * physFrameMatrix) := by
  ext i j
  have hvec : ∀ y : PhysPoint,
      (physFrameInvMatrix * LorentzWavePair.sigmaMatrix M * physFrameMatrix).mulVec y =
        conjVec ((physFrameInvMatrix * M * physFrameMatrix).mulVec (conjVec y)) := by
    intro y
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      lr4_physFrameMatrix_mulVec]
    have h1 : (LorentzWavePair.sigmaMatrix M).mulVec (PhysicalFrame.coordinatesToPoint y) =
        LorentzWavePair.sigma (M.mulVec (PhysicalFrame.coordinatesToPoint (conjVec y))) := by
      have hsm := lr4_sigma_mulVec M (PhysicalFrame.coordinatesToPoint (conjVec y))
      have hsc : LorentzWavePair.sigma (PhysicalFrame.coordinatesToPoint (conjVec y)) =
          PhysicalFrame.coordinatesToPoint y := by
        rw [PhysicalFrame.coordinates_sigma]
        congr 1
        funext k
        simp only [conjVec, Complex.star_def, starRingEnd_self_apply]
      rw [hsc] at hsm
      exact hsm.symm
    rw [h1, lr4_physFrameInvMatrix_mulVec, PhysicalFrame.pointToCoordinates_sigma]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      lr4_physFrameMatrix_mulVec, lr4_physFrameInvMatrix_mulVec]
    funext k
    simp only [conjVec, Complex.star_def]
  have he := congrFun (hvec (Pi.single j (1 : ℂ))) i
  have hcs : conjVec (Pi.single j (1 : ℂ) : PhysPoint) = Pi.single j (1 : ℂ) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [conjVec]
    · simp [conjVec, Pi.single_eq_of_ne hk]
  rw [hcs, lr4_mulVec_single_one] at he
  have hhe : conjVec ((physFrameInvMatrix * M * physFrameMatrix).mulVec (Pi.single j 1)) i =
      conjMat (physFrameInvMatrix * M * physFrameMatrix) i j := by
    simp only [conjVec, conjMat, lr4_mulVec_single_one]
  exact he.trans hhe

private lemma lr4_ofReal_realFrameOfComplex {M : Matrix Index Index ℂ}
    (hM : LorentzWavePair.sigmaMatrix M = M) :
    physFrameInvMatrix * M * physFrameMatrix = lr4_ofRealMat (realFrameOfComplex M) := by
  have hc := lr4_physFrame_conj_sim M
  rw [hM] at hc
  ext i j
  have hij := congrFun (congrFun hc i) j
  change (physFrameInvMatrix * M * physFrameMatrix) i j =
    star ((physFrameInvMatrix * M * physFrameMatrix) i j) at hij
  rw [Complex.star_def] at hij
  have him : ((physFrameInvMatrix * M * physFrameMatrix) i j).im = 0 := by
    have h2 := congrArg Complex.im hij
    simp only [Complex.conj_im] at h2
    linarith
  apply Complex.ext
  · rfl
  · change ((physFrameInvMatrix * M * physFrameMatrix) i j).im = 0
    exact him

private lemma lr4_realFrameOfComplex_one (hBasic : T_8_4_real_complexify_basic) :
    realFrameOfComplex (1 : Matrix Index Index ℂ) = 1 := by
  ext i j
  unfold realFrameOfComplex
  rw [Matrix.mul_one, hBasic.1.2]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

private lemma lr4_realFrameOfComplex_mul (hBasic : T_8_4_real_complexify_basic)
    {M₁ M₂ : Matrix Index Index ℂ}
    (hM₁ : LorentzWavePair.sigmaMatrix M₁ = M₁)
    (hM₂ : LorentzWavePair.sigmaMatrix M₂ = M₂) :
    realFrameOfComplex (M₁ * M₂) = realFrameOfComplex M₁ * realFrameOfComplex M₂ := by
  have hprod :
      physFrameInvMatrix * (M₁ * M₂) * physFrameMatrix =
        (physFrameInvMatrix * M₁ * physFrameMatrix) *
        (physFrameInvMatrix * M₂ * physFrameMatrix) := by
    calc
      physFrameInvMatrix * (M₁ * M₂) * physFrameMatrix
        = physFrameInvMatrix * (M₁ * ((1 : Matrix Index Index ℂ) * M₂)) * physFrameMatrix := by
          rw [Matrix.one_mul]
      _ = physFrameInvMatrix * (M₁ * ((physFrameMatrix * physFrameInvMatrix) * M₂)) *
            physFrameMatrix := by rw [hBasic.1.1]
      _ = (physFrameInvMatrix * M₁ * physFrameMatrix) *
            (physFrameInvMatrix * M₂ * physFrameMatrix) := by simp only [Matrix.mul_assoc]
  have hM12 : LorentzWavePair.sigmaMatrix (M₁ * M₂) = M₁ * M₂ := by
    rw [LorentzWavePair.sigmaMatrix_mul, hM₁, hM₂]
  apply lr4_ofRealMat_inj
  rw [lr4_ofRealMat_mul, ← lr4_ofReal_realFrameOfComplex hM₁,
    ← lr4_ofReal_realFrameOfComplex hM₂, ← hprod, lr4_ofReal_realFrameOfComplex hM12]

private lemma lr4_toPhysMetric_of_sigma_real (hBasic : T_8_4_real_complexify_basic)
    {h : MetricField} {u : RealPoint}
    (hhu : LorentzWavePair.sigmaMatrix (h (realToPoint u)) = h (realToPoint u)) :
    toPhysMetric h (ofRealVec u) = lr4_ofRealMat (restrictToRealMetric h u) := by
  have hch := hBasic.2.2.1 (h (realToPoint u))
  rw [hhu] at hch
  ext i j
  have hij := congrFun (congrFun hch i) j
  have him : (toPhysMetric h (ofRealVec u) i j).im = 0 := by
    have h2 := congrArg Complex.im hij
    simp only [conjMat, Complex.star_def, Complex.conj_im] at h2
    unfold toPhysMetric
    change ((physFrameMatrixᵀ * h (realToPoint u) * physFrameMatrix) i j).im = 0
    linarith
  apply Complex.ext
  · rfl
  · exact him

private lemma lr4_mark_of_normal {Λ : ℂ} {h : MetricField} {ρ : ℝ}
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) : IsMarkedEinsteinGerm Λ h := by
  have h0 := hNorm.2.2 0 (Metric.mem_ball_self hNorm.1)
  refine ⟨h0.1, ?_, hNorm.2.1, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with y hy
    exact (hNorm.2.2 y hy).2.2.1
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with y hy
    exact (hNorm.2.2 y hy).2.2.2.1

private lemma lr4_jacobian_id (x : Point) :
    ActualNonlinearMetricPullback.jacobian id x = 1 := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [fderiv_id]
  exact LinearMap.toMatrix'_id

private lemma lr4_pullback_id_pt (h : MetricField) (x : Point) :
    ActualNonlinearMetricPullback.pullback id h x = h x := by
  unfold ActualNonlinearMetricPullback.pullback
  rw [lr4_jacobian_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

private lemma lr4_pullback_id (h : MetricField) (x : Point) :
    ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 x] h :=
  Eventually.of_forall fun y => lr4_pullback_id_pt h y

private lemma lr4_analyticAt_proj (a : Index) {F : Point → Point} {x : Point}
    (hF : AnalyticAt ℂ F x) : AnalyticAt ℂ (fun y => F y a) x :=
  ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt (F x)).comp (f := F) hF

private lemma lr4_jacobian_apply {F : Point → Point} {z : Point}
    (hF : AnalyticAt ℂ F z) (p q : Index) :
    ActualNonlinearMetricPullback.jacobian F z p q =
      fderiv ℂ (fun w => F w p) z (Pi.single q 1) := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [LinearMap.toMatrix'_apply]
  have hp := ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).hasFDerivAt.comp z
    hF.differentiableAt.hasFDerivAt).fderiv
  exact (congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single q 1)) hp).symm

private lemma lr4_jacobian_analyticAt {F : Point → Point} {x : Point}
    (hF : AnalyticAt ℂ F x) (a b : Index) :
    AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.jacobian F y a b) x := by
  have hfun : (fun y => ActualNonlinearMetricPullback.jacobian F y a b) =
      fun y => ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ)))) (fderiv ℂ F y) := by
    funext y
    change (LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap) a b = _
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [hfun]
  exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ)))).analyticAt (fderiv ℂ F x)).comp
    hF.fderiv

private lemma lr4_pullback_analyticAt {Ξ : Point → Point} {h : MetricField} {x : Point}
    (hΞ : AnalyticAt ℂ Ξ x) (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (Ξ x)) (i j : Index) :
    AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) x := by
  have hfun : (fun y => ActualNonlinearMetricPullback.pullback Ξ h y i j) =
      fun y => ∑ q : Index, ∑ p : Index,
        ActualNonlinearMetricPullback.jacobian Ξ y p i * h (Ξ y) p q *
          ActualNonlinearMetricPullback.jacobian Ξ y q j := by
    funext y
    change ((ActualNonlinearMetricPullback.jacobian Ξ y)ᵀ * h (Ξ y) *
      ActualNonlinearMetricPullback.jacobian Ξ y) i j = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hfun]
  exact Finset.analyticAt_fun_sum Finset.univ fun q _ =>
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      ((lr4_jacobian_analyticAt hΞ p i).fun_mul
        ((hh p q).comp (f := Ξ) hΞ)).fun_mul (lr4_jacobian_analyticAt hΞ q j)

private lemma lr4_hasDerivAt_line (x v : Point) :
    HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
  have hclm : HasFDerivAt (fun t : ℂ => t • v)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt
  have hd : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      using hclm.hasDerivAt
  exact hd.const_add x

private lemma lr4_hasDerivAt_conj_conj {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' (conj x)) :
    HasDerivAt (fun z : ℂ => conj (f (conj z))) (conj f') x := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hcont : Filter.Tendsto (fun z : ℂ => conj z) (𝓝 x) (𝓝 (conj x)) :=
    Complex.conjCLE.continuous.continuousAt.tendsto
  have hcomp := hf.comp hcont
  refine hcomp.congr fun z => ?_
  dsimp only [Function.comp_apply]
  have h1 : ‖z - x‖⁻¹ = ‖conj z - conj x‖⁻¹ := by
    rw [← map_sub, Complex.norm_conj]
  have h2 : ‖conj (f (conj z)) - conj (f (conj x)) - (z - x) • conj f'‖ =
      ‖f (conj z) - f (conj x) - (conj z - conj x) • f'‖ := by
    rw [smul_eq_mul, smul_eq_mul,
      ← Complex.norm_conj (f (conj z) - f (conj x) - (conj z - conj x) * f')]
    simp only [map_sub, map_mul, starRingEnd_self_apply]
  rw [h1, h2]

private lemma lr4_fderiv_conj {f fσ : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hfσ : AnalyticAt ℂ fσ (LorentzWavePair.sigma x))
    (heq : ∀ᶠ y in 𝓝 x, fσ (LorentzWavePair.sigma y) = conj (f y)) (v : Point) :
    fderiv ℂ fσ (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) =
      conj (fderiv ℂ f x v) := by
  have hd1 : HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
    have h0 : x + (0 : ℂ) • v = x := by simp
    have hfd : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      rw [h0]; exact hf.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (lr4_hasDerivAt_line x v)
  have hd1c : HasDerivAt (fun t : ℂ => conj (f (x + (conj t) • v)))
      (conj (fderiv ℂ f x v)) 0 := by
    have hd1' : HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) (conj (0 : ℂ)) := by
      simpa only [map_zero] using hd1
    exact lr4_hasDerivAt_conj_conj hd1'
  have hd2 : HasDerivAt (fun t : ℂ => fσ (LorentzWavePair.sigma x + t • LorentzWavePair.sigma v))
      (fderiv ℂ fσ (LorentzWavePair.sigma x) (LorentzWavePair.sigma v)) 0 := by
    have h0 : LorentzWavePair.sigma x + (0 : ℂ) • LorentzWavePair.sigma v =
        LorentzWavePair.sigma x := by simp
    have hfd : HasFDerivAt fσ (fderiv ℂ fσ (LorentzWavePair.sigma x))
        (LorentzWavePair.sigma x + (0 : ℂ) • LorentzWavePair.sigma v) := by
      rw [h0]; exact hfσ.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (lr4_hasDerivAt_line (LorentzWavePair.sigma x) (LorentzWavePair.sigma v))
  have hcont : ContinuousAt (fun t : ℂ => x + (conj t) • v) 0 :=
    continuousAt_const.add ((Complex.conjCLE.continuousAt).smul continuousAt_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ),
      conj (f (x + (conj t) • v)) =
        fσ (LorentzWavePair.sigma x + t • LorentzWavePair.sigma v) := by
    have h0 : x + (conj (0 : ℂ)) • v = x := by simp
    have ht : ∀ᶠ t in 𝓝 (0 : ℂ), fσ (LorentzWavePair.sigma (x + (conj t) • v)) =
        conj (f (x + (conj t) • v)) :=
      hcont.tendsto.eventually (by rw [h0]; exact heq)
    filter_upwards [ht] with t ht'
    have harg : LorentzWavePair.sigma (x + (conj t) • v) =
        LorentzWavePair.sigma x + t • LorentzWavePair.sigma v := by
      rw [lr4_sigma_add, lr4_sigma_smul, starRingEnd_self_apply]
    rw [← harg]
    exact ht'.symm
  exact (hd2.congr_of_eventuallyEq hev).unique hd1c

private lemma lr4_jacobian_sigma {F : Point → Point} {z : Point}
    (hFz : AnalyticAt ℂ F z) (hFsz : AnalyticAt ℂ F (LorentzWavePair.sigma z))
    (hSig : ∀ᶠ y in 𝓝 z, F (LorentzWavePair.sigma y) = LorentzWavePair.sigma (F y)) :
    ActualNonlinearMetricPullback.jacobian F (LorentzWavePair.sigma z) =
      LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian F z) := by
  ext a b
  have hfa : AnalyticAt ℂ (fun y => F y a.swap) z := lr4_analyticAt_proj a.swap hFz
  have hfas : AnalyticAt ℂ (fun y => F y a) (LorentzWavePair.sigma z) := lr4_analyticAt_proj a hFsz
  have heq : ∀ᶠ y in 𝓝 z, F (LorentzWavePair.sigma y) a = conj (F y a.swap) := by
    filter_upwards [hSig] with y hy
    exact congrFun hy a
  have hfd := lr4_fderiv_conj hfa hfas heq (Pi.single b.swap (1 : ℂ))
  rw [lr4_sigma_single, Prod.swap_swap] at hfd
  rw [lr4_jacobian_apply hFsz a b, hfd]
  change conj (fderiv ℂ (fun w => F w a.swap) z (Pi.single b.swap 1)) =
    conj (ActualNonlinearMetricPullback.jacobian F z a.swap b.swap)
  rw [lr4_jacobian_apply hFz a.swap b.swap]

private lemma lr4_jacobian_sigma_comp {F : Point → Point} {z : Point}
    (hFz : AnalyticAt ℂ F (LorentzWavePair.sigma z))
    (hFσz : AnalyticAt ℂ (fun x => LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) z) :
    ActualNonlinearMetricPullback.jacobian
        (fun x => LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) z =
      LorentzWavePair.sigmaMatrix
        (ActualNonlinearMetricPullback.jacobian F (LorentzWavePair.sigma z)) := by
  ext a b
  have hfa : AnalyticAt ℂ (fun y => F y a.swap) (LorentzWavePair.sigma z) :=
    lr4_analyticAt_proj a.swap hFz
  have hfσa : AnalyticAt ℂ (fun y => LorentzWavePair.sigma (F (LorentzWavePair.sigma y)) a)
      (LorentzWavePair.sigma (LorentzWavePair.sigma z)) := by
    rw [LorentzWavePair.sigma_sigma]
    exact lr4_analyticAt_proj a hFσz
  have hfd := lr4_fderiv_conj hfa hfσa
    (Eventually.of_forall (fun y => by simp only [LorentzWavePair.sigma, LorentzWavePair.sigma_sigma]))
    (Pi.single b.swap (1 : ℂ))
  rw [LorentzWavePair.sigma_sigma, lr4_sigma_single, Prod.swap_swap] at hfd
  rw [lr4_jacobian_apply hFσz a b, hfd]
  change conj (fderiv ℂ (fun w => F w a.swap) (LorentzWavePair.sigma z) (Pi.single b.swap 1)) =
    conj (ActualNonlinearMetricPullback.jacobian F (LorentzWavePair.sigma z) a.swap b.swap)
  rw [lr4_jacobian_apply hFz a.swap b.swap]

private lemma lr4_right_inv_of_left_inv (φ ψ : Point → Point) (a : Point)
    (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ (φ a))
    (hleft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id) :
    (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id := by
  have hcomp_d : (fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a) = ContinuousLinearMap.id ℂ Point := by
    have hd := (hψ.differentiableAt.hasFDerivAt.comp a hφ.differentiableAt.hasFDerivAt).fderiv
    rw [← hd]
    change fderiv ℂ (fun x => ψ (φ x)) a = ContinuousLinearMap.id ℂ Point
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
  let Mφ := ActualNonlinearMetricPullback.jacobian φ a
  let Mψ := ActualNonlinearMetricPullback.jacobian ψ (φ a)
  have hmul1 : Mψ * Mφ = 1 := by
    have h1 := LinearMap.toMatrix'_comp (fderiv ℂ ψ (φ a)).toLinearMap (fderiv ℂ φ a).toLinearMap
    change LinearMap.toMatrix' (fderiv ℂ ψ (φ a)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap = 1
    rw [← h1]
    have h2 : ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = LinearMap.id := by
      rw [hcomp_d]; rfl
    change LinearMap.toMatrix' ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = 1
    rw [h2]
    exact LinearMap.toMatrix'_id
  have hdetφ : Mφ.det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv_eq : Mψ = Mφ⁻¹ := by
    calc Mψ = Mψ * 1 := (Matrix.mul_one Mψ).symm
      _ = Mψ * (Mφ * Mφ⁻¹) := by
            rw [Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)]
      _ = (Mψ * Mφ) * Mφ⁻¹ := (Matrix.mul_assoc Mψ Mφ Mφ⁻¹).symm
      _ = Mφ⁻¹ := by rw [hmul1, Matrix.one_mul]
  have hmul2 : Mφ * Mψ = 1 := by
    rw [hinv_eq]
    exact Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)
  let L_eq : Point ≃L[ℂ] Point :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' Mφ) (Matrix.toLin' Mψ)
      (by rw [← Matrix.toLin'_mul, hmul2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hmul1, Matrix.toLin'_one])).toContinuousLinearEquiv
  have hLeq : (L_eq : Point →L[ℂ] Point) = fderiv ℂ φ a := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap).mulVec v = fderiv ℂ φ a v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ φ a).toLinearMap v
  have hstrict : HasStrictFDerivAt φ (L_eq : Point →L[ℂ] Point) a := by
    rw [hLeq]
    exact hφ.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph φ
  have ha_src : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφa_tgt : φ a ∈ e.target := e.map_source ha_src
  have hesymm_φa : e.symm (φ a) = a := e.left_inv ha_src
  have htend : Tendsto e.symm (𝓝 (φ a)) (𝓝 a) := by
    have hc := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hφa_tgt)).tendsto
    rw [hesymm_φa] at hc
    exact hc
  filter_upwards [e.open_target.mem_nhds hφa_tgt, htend.eventually hleft] with z hz hle
  have hrinv : φ (e.symm z) = z := e.right_inv hz
  change ψ (φ (e.symm z)) = e.symm z at hle
  rw [hrinv] at hle
  change φ (ψ z) = z
  rw [hle, hrinv]

/-! ### Part 1: Real Lorentz spin subgroup and `SO⁺(1, 3)` representation -/

private lemma lr4_isRealLorentzSpin_iff_conjMat (A : FullSpinGroup.Spin) :
    IsRealLorentzSpin A ↔ A.2.val = conjMat A.1.val := by
  constructor
  · intro h
    ext a b
    have hab := congrArg (fun F : FullSpinGroup.Factor => F.val a b) h
    change A.2.val a b = star (A.1.val a b)
    rw [Complex.star_def]
    exact hab
  · intro h
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    have hab := congrFun (congrFun h a) b
    change A.2.val a b = star (A.1.val a b) at hab
    rw [Complex.star_def] at hab
    exact hab

private lemma lr4_isRealLorentzSpin_iff_spinConj (A : FullSpinGroup.Spin) :
    IsRealLorentzSpin A ↔ spinConj A = A := by
  constructor
  · intro h
    apply Prod.ext
    · change FullSpinLorentz.conjugateFactor A.2 = A.1
      rw [h, FullSpinLorentz.conjugateFactor_conjugateFactor]
    · exact h.symm
  · intro h
    exact (congrArg Prod.snd h).symm

private lemma lr4_isRealLorentzSpin_iff_lorentz (A : FullSpinGroup.Spin) :
    IsRealLorentzSpin A ↔ ∃ u : FullSpinGroup.Factor, A = FullSpinLorentz.lorentz u := by
  constructor
  · intro h
    unfold IsRealLorentzSpin at h
    exact ⟨A.1, Prod.ext rfl h⟩
  · rintro ⟨u, rfl⟩
    rfl

private lemma lr4_vectorMatrix_sigmaMatrix_of_real {A : FullSpinGroup.Spin}
    (hA : IsRealLorentzSpin A) :
    LorentzWavePair.sigmaMatrix (FullSpinGroup.vectorMatrix A) = FullSpinGroup.vectorMatrix A := by
  rw [lr4_real_iff_sigma_mulVec]
  rcases (lr4_isRealLorentzSpin_iff_lorentz A).mp hA with ⟨u, rfl⟩
  intro v
  exact FullSpinLorentz.lorentz_sigma u v

private lemma lr4_det_block2x2 (a b c d : ℂ) (hdet : a * d - b * c = 1) :
    (Matrix.of ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, a, b], ![0, 0, c, d]] :
      Matrix (Fin 4) (Fin 4) ℂ).det = 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, a, b], ![0, 0, c, d]]
  have hsub0 : M.submatrix Fin.succ (0 : Fin 4).succAbove =
      Matrix.of ![![d, 0, 0], ![0, a, b], ![0, c, d]] := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  have hsub1 : M.submatrix Fin.succ (1 : Fin 4).succAbove =
      Matrix.of ![![c, 0, 0], ![0, a, b], ![0, c, d]] := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  have hd0 : (M.submatrix Fin.succ (0 : Fin 4).succAbove).det = d * (a * d - b * c) := by
    rw [hsub0, Matrix.det_fin_three]; simp; ring
  have hd1 : (M.submatrix Fin.succ (1 : Fin 4).succAbove).det = c * (a * d - b * c) := by
    rw [hsub1, Matrix.det_fin_three]; simp; ring
  change M.det = 1
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hM00 : M 0 0 = a := rfl
  have hM01 : M 0 1 = b := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM03 : M 0 3 = 0 := rfl
  rw [hM00, hM01, hM02, hM03, hd0, hd1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_zero, zero_mul, add_zero]
  linear_combination (a * d - b * c + 1) * hdet

private lemma lr4_det_vectorMatrix_left (u : FullSpinGroup.Factor) :
    (FullSpinGroup.vectorMatrix (u, 1)).det = 1 := by
  have hre : Matrix.reindex lr4_indexEquivFin4 lr4_indexEquivFin4
        (FullSpinGroup.vectorMatrix (u, 1)) =
      Matrix.of ![![u 0 0, u 0 1, 0, 0], ![u 1 0, u 1 1, 0, 0],
        ![0, 0, u 0 0, u 0 1], ![0, 0, u 1 0, u 1 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lr4_indexEquivFin4, FullSpinGroup.vectorMatrix]
  have hdet := Matrix.det_reindex_self lr4_indexEquivFin4 (FullSpinGroup.vectorMatrix (u, 1))
  rw [← hdet, hre]
  exact lr4_det_block2x2 (u 0 0) (u 0 1) (u 1 0) (u 1 1) (FullSpinGroup.determinant_one u)

private lemma lr4_det_vectorMatrix_right (v : FullSpinGroup.Factor) :
    (FullSpinGroup.vectorMatrix (1, v)).det = 1 := by
  let e : Index ≃ Fin 4 :=
    { toFun := fun p => ⟨p.2.val + 2 * p.1.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
      right_inv := by intro k; fin_cases k <;> rfl }
  have hre : Matrix.reindex e e (FullSpinGroup.vectorMatrix (1, v)) =
      Matrix.of ![![v 0 0, v 0 1, 0, 0], ![v 1 0, v 1 1, 0, 0],
        ![0, 0, v 0 0, v 0 1], ![0, 0, v 1 0, v 1 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, FullSpinGroup.vectorMatrix]
  have hdet := Matrix.det_reindex_self e (FullSpinGroup.vectorMatrix (1, v))
  rw [← hdet, hre]
  exact lr4_det_block2x2 (v 0 0) (v 0 1) (v 1 0) (v 1 1) (FullSpinGroup.determinant_one v)

private lemma lr4_det_vectorMatrix (A : FullSpinGroup.Spin) :
    (FullSpinGroup.vectorMatrix A).det = 1 := by
  have hsplit : A = (A.1, (1 : FullSpinGroup.Factor)) * ((1 : FullSpinGroup.Factor), A.2) := by
    apply Prod.ext <;> simp
  rw [hsplit, FullSpinGroup.vectorMatrix_mul, Matrix.det_mul,
    lr4_det_vectorMatrix_left, lr4_det_vectorMatrix_right, mul_one]

private lemma lr4_det_physFrame_conj (hBasic : T_8_4_real_complexify_basic)
    (M : Matrix Index Index ℂ) :
    (physFrameInvMatrix * M * physFrameMatrix).det = M.det := by
  let e := lr4_indexEquivFin4
  let P : Matrix (Fin 4) (Fin 4) ℂ := fun i j => physFrameMatrix (e.symm i) j
  let Q : Matrix (Fin 4) (Fin 4) ℂ := fun i j => physFrameInvMatrix i (e.symm j)
  have hQP : Q * P = 1 := by
    ext i j
    change (∑ k : Fin 4, physFrameInvMatrix i (e.symm k) * physFrameMatrix (e.symm k) j) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
    rw [Equiv.sum_comp e.symm (fun a : Index => physFrameInvMatrix i a * physFrameMatrix a j)]
    exact congrFun (congrFun hBasic.1.2 i) j
  have hsim : Q * Matrix.reindex e e M * P = physFrameInvMatrix * M * physFrameMatrix := by
    ext i j
    change (∑ b : Fin 4, (∑ a : Fin 4,
        physFrameInvMatrix i (e.symm a) * M (e.symm a) (e.symm b)) *
        physFrameMatrix (e.symm b) j) =
      ∑ b : Index, (∑ a : Index, physFrameInvMatrix i a * M a b) * physFrameMatrix b j
    trans (∑ b : Fin 4, (∑ a : Index, physFrameInvMatrix i a * M a (e.symm b)) *
        physFrameMatrix (e.symm b) j)
    · apply Finset.sum_congr rfl
      intro b _
      congr 1
      exact Equiv.sum_comp e.symm (fun a : Index => physFrameInvMatrix i a * M a (e.symm b))
    · exact Equiv.sum_comp e.symm
        (fun b : Index => (∑ a : Index, physFrameInvMatrix i a * M a b) * physFrameMatrix b j)
  rw [← hsim, Matrix.det_mul, Matrix.det_mul, mul_comm Q.det, mul_assoc,
    ← Matrix.det_mul, hQP, Matrix.det_one, mul_one, Matrix.det_reindex_self]

private lemma lr4_realLorentzMatrix_00_ge_one {A : FullSpinGroup.Spin}
    (hA : IsRealLorentzSpin A) :
    1 ≤ realLorentzMatrix A 0 0 := by
  have hM00 :
      (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix) 0 0 =
        PhysicalFrame.pointToCoordinates
          (FullSpinGroup.vectorAction A (PhysicalFrame.frame 0)) 0 := by
    have hv := congrFun (by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        lr4_physFrameMatrix_mulVec, lr4_physFrameInvMatrix_mulVec] :
      (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix).mulVec
          (Pi.single (0 : Fin 4) (1 : ℂ)) =
        PhysicalFrame.pointToCoordinates
          ((FullSpinGroup.vectorMatrix A).mulVec
            (PhysicalFrame.coordinatesToPoint (Pi.single 0 1)))) 0
    have hframe0 : PhysicalFrame.coordinatesToPoint (Pi.single 0 1) = PhysicalFrame.frame 0 := by
      funext a
      simp [PhysicalFrame.coordinatesToPoint, Fin.sum_univ_four]
    rw [hframe0, lr4_mulVec_single_one] at hv
    exact hv
  have h2 : A.2 = FullSpinLorentz.conjugateFactor A.1 := hA
  have h2app : ∀ a b : SpinIndex, A.2 a b = conj (A.1 a b) := fun a b => by
    rw [h2]; rfl
  have hexpr :
      (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix) 0 0 =
        (1 / 2 : ℂ) * (A.1 0 0 * conj (A.1 0 0) + A.1 0 1 * conj (A.1 0 1) +
          A.1 1 0 * conj (A.1 1 0) + A.1 1 1 * conj (A.1 1 1)) := by
    rw [hM00]
    simp only [PhysicalFrame.pointToCoordinates, FullSpinGroup.vectorAction_apply,
      PhysicalFrame.frame, PhysicalFrame.rawFrame, Fintype.sum_prod_type, Fin.sum_univ_two,
      h2app]
    norm_num
    have hsq := PhysicalFrame.halfRoot_sq
    ring_nf
    rw [hsq]
    ring
  have hre_mul_conj : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hL00 : realLorentzMatrix A 0 0 =
      (1 / 2 : ℝ) * (‖A.1 0 0‖ ^ 2 + ‖A.1 0 1‖ ^ 2 + ‖A.1 1 0‖ ^ 2 + ‖A.1 1 1‖ ^ 2) := by
    change ((physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix) 0 0).re = _
    rw [hexpr]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.re_ofReal_mul]
    simp only [Complex.add_re, hre_mul_conj]
  have hdet := FullSpinGroup.determinant_one A.1
  have hnorm1 : (1 : ℝ) ≤ ‖A.1 0 0‖ * ‖A.1 1 1‖ + ‖A.1 0 1‖ * ‖A.1 1 0‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0‖ := by rw [hdet]
      _ ≤ ‖A.1 0 0 * A.1 1 1‖ + ‖A.1 0 1 * A.1 1 0‖ := norm_sub_le _ _
      _ = ‖A.1 0 0‖ * ‖A.1 1 1‖ + ‖A.1 0 1‖ * ‖A.1 1 0‖ := by rw [norm_mul, norm_mul]
  rw [hL00]
  nlinarith [sq_nonneg (‖A.1 0 0‖ - ‖A.1 1 1‖), sq_nonneg (‖A.1 0 1‖ - ‖A.1 1 0‖)]

private lemma lr4_realLorentzMatrix_props (hBasic : T_8_4_real_complexify_basic)
    {A : FullSpinGroup.Spin} (hA : IsRealLorentzSpin A) :
    (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix =
      fun i j => (realLorentzMatrix A i j : ℂ)) ∧
    IsSOPlus13 (realLorentzMatrix A) ∧
    1 ≤ realLorentzMatrix A 0 0 ∧
    (realLorentzMatrix A = 1 ↔ A = 1 ∨ A = FullSpinGroup.central) := by
  have hsig : LorentzWavePair.sigmaMatrix (FullSpinGroup.vectorMatrix A) =
      FullSpinGroup.vectorMatrix A := lr4_vectorMatrix_sigmaMatrix_of_real hA
  have hcast : physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix =
      lr4_ofRealMat (realLorentzMatrix A) := lr4_ofReal_realFrameOfComplex hsig
  have hL00 : 1 ≤ realLorentzMatrix A 0 0 := lr4_realLorentzMatrix_00_ge_one hA
  have hO13 : (realLorentzMatrix A)ᵀ * minkowskiMatrix * realLorentzMatrix A = minkowskiMatrix := by
    have hV : (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric *
        FullSpinGroup.vectorMatrix A = FixedTangent.metric := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      have hcol := FullSpinGroup.metric_columns_preserved A a b
      rw [← hcol, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hC :
        (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix)ᵀ *
          (physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix) *
          (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix) =
        physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix := by
      calc
        (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix)ᵀ *
            (physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix) *
            (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix)
          = physFrameMatrixᵀ * (FullSpinGroup.vectorMatrix A)ᵀ *
              (physFrameMatrix * physFrameInvMatrix)ᵀ * FixedTangent.metric *
              (physFrameMatrix * physFrameInvMatrix) *
              FullSpinGroup.vectorMatrix A * physFrameMatrix := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = physFrameMatrixᵀ * ((FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric *
              FullSpinGroup.vectorMatrix A) * physFrameMatrix := by
            rw [hBasic.1.1, Matrix.transpose_one]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix := by rw [hV]
    have hmink : physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix =
        lr4_ofRealMat minkowskiMatrix := hBasic.2.1.2.2
    rw [hmink, hcast, lr4_ofRealMat_transpose, ← lr4_ofRealMat_mul, ← lr4_ofRealMat_mul] at hC
    exact lr4_ofRealMat_inj hC
  have hdet : (realLorentzMatrix A).det = 1 := by
    have hC : ((realLorentzMatrix A).det : ℂ) = (FullSpinGroup.vectorMatrix A).det := by
      rw [← lr4_ofRealMat_det, ← hcast, lr4_det_physFrame_conj hBasic]
    rw [lr4_det_vectorMatrix] at hC
    exact Complex.ofReal_injective hC
  have hker : realLorentzMatrix A = 1 ↔ A = 1 ∨ A = FullSpinGroup.central := by
    rw [← FullSpinGroup.vectorMatrix_kernel]
    constructor
    · intro hL
      have hM : physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix =
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [hcast, hL]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [lr4_ofRealMat]
        · simp [lr4_ofRealMat, Matrix.one_apply_ne hij]
      calc
        FullSpinGroup.vectorMatrix A
          = 1 * FullSpinGroup.vectorMatrix A * 1 := by simp
        _ = (physFrameMatrix * physFrameInvMatrix) * FullSpinGroup.vectorMatrix A *
              (physFrameMatrix * physFrameInvMatrix) := by rw [hBasic.1.1]
        _ = physFrameMatrix * (physFrameInvMatrix * FullSpinGroup.vectorMatrix A *
              physFrameMatrix) * physFrameInvMatrix := by simp only [Matrix.mul_assoc]
        _ = physFrameMatrix * (1 : Matrix (Fin 4) (Fin 4) ℂ) * physFrameInvMatrix := by rw [hM]
        _ = 1 := by rw [Matrix.mul_one, hBasic.1.1]
    · intro hV
      rw [realLorentzMatrix, hV]
      exact lr4_realFrameOfComplex_one hBasic
  exact ⟨hcast, ⟨hO13, hdet, by linarith⟩, hL00, hker⟩

/-! ### Part 2: Conjugation equivariance of `IsSourceArrow` and `IsLorentzRealRecordPair` -/

private lemma lr4_recordConjFreeLists_eq_listsKappa (U : Spinor.FreeLists ℂ) :
    recordConjFreeLists U = OriginalLorentzInputKappa.listsKappa U := rfl

private lemma lr4_mem_unitStadium_conj {ε : ℝ} {w : ℂ} (hw : w ∈ unitStadium ε) :
    star w ∈ unitStadium ε := by
  rcases hw with ⟨s, hs, hdist⟩
  refine ⟨s, hs, ?_⟩
  have heq : star w - (s : ℂ) = star (w - (s : ℂ)) := by
    simp only [Complex.star_def, map_sub, Complex.conj_ofReal]
  rw [heq, Complex.star_def, Complex.norm_conj]
  exact hdist

private lemma lr4_analyticAt_conj_1d (hConj : T_8_4_conj_holomorphic)
    {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f (star w)) :
    AnalyticAt ℂ (fun z => star (f (star z))) w := by
  let emb : ℂ →L[ℂ] Point := ContinuousLinearMap.pi (fun _ : Index => ContinuousLinearMap.id ℂ ℂ)
  let proj0 : Point →L[ℂ] ℂ := ContinuousLinearMap.proj ((0, 0) : Index)
  have hf_pt : AnalyticAt ℂ (fun x : Point => f (proj0 x)) (emb (star w)) :=
    hf.comp_of_eq (proj0.analyticAt (emb (star w))) rfl
  have hsig_emb : LorentzWavePair.sigma (emb (star w)) = emb w := by
    funext a
    change conj (star w) = w
    rw [Complex.star_def, starRingEnd_self_apply]
  have hconj_pt := hConj.2.2.2.2.1 (fun x : Point => f (proj0 x)) (emb (star w)) hf_pt
  rw [hsig_emb] at hconj_pt
  have hcomp2 : AnalyticAt ℂ
      (fun z : ℂ => star (f (proj0 (LorentzWavePair.sigma (emb z))))) w :=
    hconj_pt.comp_of_eq (emb.analyticAt w) rfl
  have hfun : (fun z : ℂ => star (f (proj0 (LorentzWavePair.sigma (emb z))))) =
      fun z : ℂ => star (f (star z)) := by
    funext z
    simp only [proj0, emb, LorentzWavePair.sigma, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, Complex.star_def]
  rwa [hfun] at hcomp2

private lemma lr4_sourceArrow_conj (hConj : T_8_4_conj_holomorphic)
    (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
    (hArrow : IsSourceArrow Λ U a A V) :
    IsSourceArrow (star Λ) (recordConjFreeLists U)
      (LorentzWavePair.sigma a) (spinConj A) (recordConjFreeLists V) := by
  rcases hArrow with ⟨ε, X, ⟨hε, hAna, hDeriv⟩, hX0, hV⟩
  let Y : ℂ → Spinor.FreeLists ℂ := fun w => recordConjFreeLists (X (star w))
  have hrec_eq : ∀ (r : ℕ) (t : Fin 2) (k : Fin (r + 4 + 1) × Fin (r + 1)) (z : ℂ),
      FiniteCurvature.recordEvaluation (Y z) (star Λ)
        (FiniteCurvature.originalRecordVariable r (t, k)) =
      conj (FiniteCurvature.recordEvaluation (X (conj z)) Λ
        (FiniteCurvature.originalRecordVariable r (if t = 0 then 1 else 0, k))) := by
    intro r t k z
    have hk := OriginalPolynomialInvolution.recordEvaluation_kappa (X (conj z)) Λ
      (MvPolynomial.X (Sum.inr ⟨r, (t, k)⟩))
    rw [OriginalPolynomialInvolution.polynomialKappa_X] at hk
    have hrk : OriginalLorentzInputKappa.recordKappa (Sum.inr ⟨r, (t, k)⟩) =
        Sum.inr ⟨r, (if t = 0 then 1 else 0, k)⟩ := by
      fin_cases t <;> rfl
    rw [hrk] at hk
    change FiniteCurvature.recordEvaluation (OriginalLorentzInputKappa.listsKappa (X (star z)))
        (star Λ) (MvPolynomial.X (Sum.inr ⟨r, (t, k)⟩)) =
      conj (FiniteCurvature.recordEvaluation (X (conj z)) Λ
        (MvPolynomial.X (Sum.inr ⟨r, (if t = 0 then 1 else 0, k)⟩)))
    rw [Complex.star_def]
    exact hk
  refine ⟨ε, Y, ⟨hε, ?_, ?_⟩, ?_, ?_⟩
  · intro r q w hw
    rcases q with ⟨t, k⟩
    let q' : FiniteCurvature.ProjectionRow r := (if t = 0 then 1 else 0, k)
    have hfun : (fun z => FiniteCurvature.recordEvaluation (Y z) (star Λ)
          (FiniteCurvature.originalRecordVariable r (t, k))) =
        (fun z => star (FiniteCurvature.recordEvaluation (X (star z)) Λ
          (FiniteCurvature.originalRecordVariable r q'))) := by
      funext z
      rw [hrec_eq r t k z]
      simp only [q', Complex.star_def]
    rw [hfun]
    exact lr4_analyticAt_conj_1d hConj (hAna r q' (star w) (lr4_mem_unitStadium_conj hw))
  · intro w hw r q
    rcases q with ⟨t, k⟩
    let q' : FiniteCurvature.ProjectionRow r := (if t = 0 then 1 else 0, k)
    have hd : HasDerivAt
        (fun z => FiniteCurvature.recordEvaluation (X z) Λ
          (FiniteCurvature.originalRecordVariable r q'))
        (FiniteCurvature.recordEvaluation (X (conj w)) Λ
          (OriginalRecordPointHorizontal.HPoint a
            (FiniteCurvature.originalRecordVariable r q'))) (conj w) := by
      have hw' : conj w ∈ unitStadium ε := by
        rw [← Complex.star_def]; exact lr4_mem_unitStadium_conj hw
      exact hDeriv (conj w) hw' r q'
    have hdc := lr4_hasDerivAt_conj_conj hd
    have hfun : (fun z => FiniteCurvature.recordEvaluation (Y z) (star Λ)
          (FiniteCurvature.originalRecordVariable r (t, k))) =
        (fun z => conj (FiniteCurvature.recordEvaluation (X (conj z)) Λ
          (FiniteCurvature.originalRecordVariable r q'))) :=
      funext (hrec_eq r t k)
    rw [hfun]
    apply hdc.congr_deriv
    have hH := OriginalHorizontalInvolution.HPoint_generator_kappa a (X (conj w)) Λ
      (Sum.inr ⟨r, (t, k)⟩)
    have hrk : OriginalLorentzInputKappa.recordKappa (Sum.inr ⟨r, (t, k)⟩) =
        Sum.inr ⟨r, q'⟩ := by
      fin_cases t <;> rfl
    rw [hrk] at hH
    change conj (FiniteCurvature.recordEvaluation (X (conj w)) Λ
        (OriginalRecordPointHorizontal.HPoint a (MvPolynomial.X (Sum.inr ⟨r, q'⟩)))) =
      FiniteCurvature.recordEvaluation (OriginalLorentzInputKappa.listsKappa (X (star w)))
        (star Λ) (OriginalRecordPointHorizontal.HPoint (LorentzWavePair.sigma a)
          (MvPolynomial.X (Sum.inr ⟨r, (t, k)⟩)))
    rw [Complex.star_def]
    exact hH.symm
  · change recordConjFreeLists (X (star 0)) = recordConjFreeLists U
    rw [star_zero, hX0]
  · rw [hV]
    funext r
    apply Prod.ext
    · change recordConjPlus r (FiniteSpinCovariantAction.changedFrame A r (r + 4) (X 1 r).2) =
        FiniteSpinCovariantAction.changedFrame (spinConj A) (r + 4) r
          (recordConjPlus r (X (star 1) r).2)
      rw [star_one]
      exact OriginalSpinInvolution.mixedKappa_changedFrame A r (r + 4) (X 1 r).2
    · change recordConjMinus r (FiniteSpinCovariantAction.changedFrame A (r + 4) r (X 1 r).1) =
        FiniteSpinCovariantAction.changedFrame (spinConj A) r (r + 4)
          (recordConjMinus r (X (star 1) r).1)
      rw [star_one]
      exact OriginalSpinInvolution.mixedKappa_changedFrame A (r + 4) r (X 1 r).1

private lemma lr4_sourceArrow_preserves_real (hConj : T_8_4_conj_holomorphic)
    (hRead : T_8_3_record_flow_readout_v1)
    (Λ : ℝ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
    (hU : IsLorentzRealRecordPair (Λ : ℂ) (fun r => (U r).1) (fun r => (U r).2))
    (ha : LorentzWavePair.sigma a = a) (hA : IsRealLorentzSpin A)
    (hArrow : IsSourceArrow (Λ : ℂ) U a A V) :
    IsLorentzRealRecordPair (Λ : ℂ) (fun r => (V r).1) (fun r => (V r).2) := by
  have hUc : recordConjFreeLists U = U := by
    funext r
    have hUr : (U r).2 = recordConjMinus r (U r).1 := hU.2 r
    apply Prod.ext
    · change recordConjPlus r (U r).2 = (U r).1
      rw [hUr, hConj.2.2.2.1 r (U r).1]
    · exact hUr.symm
  have hc := lr4_sourceArrow_conj hConj (Λ : ℂ) U V a A hArrow
  rw [Complex.star_def, Complex.conj_ofReal, hUc, ha,
    (lr4_isRealLorentzSpin_iff_spinConj A).mp hA] at hc
  have hVeq : recordConjFreeLists V = V := hRead.2.1 (Λ : ℂ) U a A _ _ hc hArrow
  refine ⟨by simp, fun r => ?_⟩
  have hr := congrArg Prod.snd (congrFun hVeq r)
  exact hr.symm

/-! ### Part 3: Conjugation of metrics, connections, radial frames, and double shifts -/

private lemma lr4_ball_sigma_metric (hConj : T_8_4_conj_holomorphic)
    {Λ : ℝ} {h : MetricField} {ρ : ℝ}
    (hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) h ρ) (hReal : IsLorentzRealGerm h) :
    ∀ x ∈ Metric.ball (0 : Point) ρ,
      h (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (h x) := by
  have hconv : IsPreconnected (Metric.ball (0 : Point) ρ) :=
    (convex_ball (0 : Point) ρ).isPreconnected
  have h0mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hNorm.1
  intro x hx
  ext i j
  have ha1 : AnalyticOnNhd ℂ (fun y => conjMetric h y i j) (Metric.ball (0 : Point) ρ) := by
    intro y hy
    have hsy := hConj.2.2.2.2.2.1 h (LorentzWavePair.sigma y)
      (hNorm.2.2 (LorentzWavePair.sigma y) (lr4_sigma_mem_ball hy)).1 i j
    simpa only [LorentzWavePair.sigma_sigma] using hsy
  have ha2 : AnalyticOnNhd ℂ (fun y => h y i j) (Metric.ball (0 : Point) ρ) :=
    fun y hy => (hNorm.2.2 y hy).1 i j
  have hev : (fun y => conjMetric h y i j) =ᶠ[𝓝 (0 : Point)] (fun y => h y i j) := by
    filter_upwards [(hConj.2.1 h).mp hReal] with y hy
    exact congrFun (congrFun hy i) j
  have heqs := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconv h0mem hev (lr4_sigma_mem_ball hx)
  change LorentzWavePair.sigmaMatrix (h (LorentzWavePair.sigma (LorentzWavePair.sigma x))) i j =
    h (LorentzWavePair.sigma x) i j at heqs
  rw [LorentzWavePair.sigma_sigma] at heqs
  exact heqs.symm

private lemma lr4_connection_sigma_on_ball {Λ : ℝ} {h : MetricField} {ρ : ℝ}
    (hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) h ρ)
    (hBall : ∀ x ∈ Metric.ball (0 : Point) ρ,
      h (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (h x))
    {x : Point} (hx : x ∈ Metric.ball (0 : Point) ρ) (a b m : Index) :
    connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
      (LorentzWavePair.sigma x) a.swap b.swap m.swap =
    conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x a b m) := by
  have hmf : ∀ c d e : Index,
      metricFirst h (LorentzWavePair.sigma x) c.swap d.swap e.swap =
        conj (metricFirst h x c d e) := by
    intro c d e
    have hshift : ∀ y : Point, ∀ p q r : Index, AnalyticAt ℂ (fun z => h z q r) y →
        metricFirst h y p q r = fderiv ℂ (fun z => h z q r) y (Pi.single p 1) := by
      intro y p q r ha
      have hl : HasDerivAt (fun t : ℂ => shift y p t) (Pi.single p (1 : ℂ)) 0 := by
        have hfun : (fun t : ℂ => shift y p t) = (fun t : ℂ => y + t • Pi.single p 1) := by
          funext t k
          by_cases hk : k = p
          · subst hk; simp [shift]
          · simp [shift, hk]
        rw [hfun]
        exact lr4_hasDerivAt_line y (Pi.single p (1 : ℂ))
      have h0 : shift y p 0 = y := shift_zero y p
      have hfd : HasFDerivAt (fun z => h z q r) (fderiv ℂ (fun z => h z q r) y) (shift y p 0) := by
        rw [h0]; exact ha.differentiableAt.hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hl).deriv
    rw [hshift (LorentzWavePair.sigma x) c.swap d.swap e.swap
          ((hNorm.2.2 (LorentzWavePair.sigma x) (lr4_sigma_mem_ball hx)).1 d.swap e.swap),
        hshift x c d e ((hNorm.2.2 x hx).1 d e), ← lr4_sigma_single c]
    apply lr4_fderiv_conj ((hNorm.2.2 x hx).1 d e)
      ((hNorm.2.2 (LorentzWavePair.sigma x) (lr4_sigma_mem_ball hx)).1 d.swap e.swap)
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have hby := congrFun (congrFun (hBall y hy) d.swap) e.swap
    simpa only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] using hby
  have hlc : ∀ c d e : Index,
      CoordinateCurvature.lowerConnection (metricFirst h (LorentzWavePair.sigma x))
        c.swap d.swap e.swap =
      conj (CoordinateCurvature.lowerConnection (metricFirst h x) c d e) := by
    intro c d e
    unfold CoordinateCurvature.lowerConnection
    rw [hmf c d e, hmf d c e, hmf e c d]
    simp only [map_div₀, map_add, map_sub, map_ofNat]
  have hinv :
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (LorentzWavePair.sigma x) =
      LorentzWavePair.sigmaMatrix
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h x) := by
    unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hBall x hx, lr4_sigmaMatrix_inv (hNorm.2.2 x hx).2.1]
  have hi : ∀ n : Index,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (LorentzWavePair.sigma x)
        m.swap n.swap =
      conj (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h x m n) := by
    intro n
    have hmn := congrFun (congrFun hinv m.swap) n.swap
    simpa only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] using hmn
  unfold connection Matrix.mulVec dotProduct
  calc
    (∑ n : Index,
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (LorentzWavePair.sigma x)
          m.swap n *
        CoordinateCurvature.lowerConnection (metricFirst h (LorentzWavePair.sigma x))
          a.swap b.swap n)
      = ∑ n : Index,
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (LorentzWavePair.sigma x)
            m.swap n.swap *
          CoordinateCurvature.lowerConnection (metricFirst h (LorentzWavePair.sigma x))
            a.swap b.swap n.swap :=
        (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm
    _ = conj (∑ n : Index,
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h x m n *
          CoordinateCurvature.lowerConnection (metricFirst h x) a b n) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [hi n, hlc a b n, map_mul]

private lemma lr4_radialFrame_sigma (hConj : T_8_4_conj_holomorphic)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℝ} {h : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) h ρ)
    (hReal : IsLorentzRealGerm h)
    (hRad : IsRadialFrameOn h ρ E) :
    ∀ x ∈ Metric.ball (0 : Point) ρ,
      E (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (E x) := by
  have hBall := lr4_ball_sigma_metric hConj hNorm hReal
  let E_conj : Point → Matrix Index Index ℂ :=
    fun x => LorentzWavePair.sigmaMatrix (E (LorentzWavePair.sigma x))
  have hRad_conj : IsRadialFrameOn h ρ E_conj := by
    refine ⟨?_, ?_⟩
    · simp only [E_conj, lr4_sigma_zero, hRad.1, LorentzWavePair.sigmaMatrix_one]
    · intro x hx
      have hsx := lr4_sigma_mem_ball hx
      have hana : ∀ i k, AnalyticAt ℂ (fun y => E_conj y i k) x := by
        intro i k
        have ha := hConj.2.2.2.2.1 (fun y => E y i.swap k.swap) (LorentzWavePair.sigma x)
          ((hRad.2 (LorentzWavePair.sigma x) hsx).1 i.swap k.swap)
        rw [LorentzWavePair.sigma_sigma] at ha
        have hfun : (fun y => star (E (LorentzWavePair.sigma y) i.swap k.swap)) =
            fun y => E_conj y i k := by
          funext y
          simp only [E_conj, LorentzWavePair.sigmaMatrix, Complex.star_def]
        rwa [hfun] at ha
      refine ⟨hana, ?_, ?_⟩
      · have horth := (hRad.2 (LorentzWavePair.sigma x) hsx).2.1
        have hsig := congrArg LorentzWavePair.sigmaMatrix horth
        rw [LorentzWavePair.sigmaMatrix_mul, LorentzWavePair.sigmaMatrix_mul,
          lr4_sigmaMatrix_transpose, LorentzWavePair.sigmaMatrix_metric,
          hBall x hx, LorentzWavePair.sigmaMatrix_sigmaMatrix] at hsig
        exact hsig
      · intro m k
        have hfd : fderiv ℂ (fun y => E_conj y m k) x x =
            conj (fderiv ℂ (fun y => E y m.swap k.swap) (LorentzWavePair.sigma x)
              (LorentzWavePair.sigma x)) := by
          have h1 := lr4_fderiv_conj ((hRad.2 (LorentzWavePair.sigma x) hsx).1 m.swap k.swap)
            (by simpa only [LorentzWavePair.sigma_sigma] using hana m k)
            (Eventually.of_forall (fun y => by
              simp only [E_conj, LorentzWavePair.sigmaMatrix, LorentzWavePair.sigma_sigma]))
            (LorentzWavePair.sigma x)
          simpa only [LorentzWavePair.sigma_sigma] using h1
        have hrad_s := (hRad.2 (LorentzWavePair.sigma x) hsx).2.2 m.swap k.swap
        have hstar := congrArg conj hrad_s
        rw [map_zero, map_add, map_sum] at hstar
        rw [← hstar, hfd]
        congr 1
        have hsum1 :
            (∑ a : Index, ∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x a b m *
                x a * E_conj x b k) =
            ∑ a : Index, ∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x
                a.swap b.swap m * x a.swap * E_conj x b.swap k := by
          refine (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm.trans ?_
          apply Finset.sum_congr rfl
          intro a _
          exact (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm
        rw [hsum1]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro b _
        have hconn := lr4_connection_sigma_on_ball hNorm hBall hsx a b m.swap
        simp only [LorentzWavePair.sigma_sigma, Prod.swap_swap] at hconn
        rw [hconn]
        change conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (LorentzWavePair.sigma x) a b m.swap) *
            x a.swap * conj (E (LorentzWavePair.sigma x) b k.swap) =
          conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (LorentzWavePair.sigma x) a b m.swap *
            LorentzWavePair.sigma x a * E (LorentzWavePair.sigma x) b k.swap)
        have hxa : conj (LorentzWavePair.sigma x a) = x a.swap :=
          starRingEnd_self_apply (x a.swap)
        rw [map_mul, map_mul, hxa]
  have huniq := (hGen.1 (Λ : ℂ) h (lr4_mark_of_normal hNorm)).2 h h ρ ρ E E_conj id id id id
    hNorm hRad hNorm hRad_conj
    analyticAt_id rfl (hasFDerivAt_id 0) (lr4_pullback_id h 0)
    analyticAt_id rfl (hasFDerivAt_id 0) (lr4_pullback_id h 0)
    analyticAt_id rfl (hasFDerivAt_id 0) (lr4_pullback_id h 0)
    analyticAt_id rfl (hasFDerivAt_id 0) (lr4_pullback_id h 0)
  have hEev : E =ᶠ[𝓝 (0 : Point)] E_conj := huniq.2.2.2
  have hconv : IsPreconnected (Metric.ball (0 : Point) ρ) :=
    (convex_ball (0 : Point) ρ).isPreconnected
  have h0mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hNorm.1
  intro x hx
  ext i k
  have ha1 : AnalyticOnNhd ℂ (fun y => E y i k) (Metric.ball (0 : Point) ρ) :=
    fun y hy => (hRad.2 y hy).1 i k
  have ha2 : AnalyticOnNhd ℂ (fun y => E_conj y i k) (Metric.ball (0 : Point) ρ) :=
    fun y hy => (hRad_conj.2 y hy).1 i k
  have hev : (fun y => E y i k) =ᶠ[𝓝 (0 : Point)] (fun y => E_conj y i k) := by
    filter_upwards [hEev] with y hy
    exact congrFun (congrFun hy i) k
  have heqs := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconv h0mem hev (lr4_sigma_mem_ball hx)
  simpa only [E_conj, LorentzWavePair.sigma_sigma] using heqs

private lemma lr4_doubleShift_conj (hConj : T_8_4_conj_holomorphic)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℝ} {h : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) h ρ)
    (hReal : IsLorentzRealGerm h)
    (hRad : IsRadialFrameOn h ρ E)
    {a c h_end : Point} {K : FullSpinGroup.Spin}
    (hDS : IsDoubleShift h ρ E a c h_end K) :
    IsDoubleShift h ρ E (LorentzWavePair.sigma a) (LorentzWavePair.sigma c)
      (LorentzWavePair.sigma h_end) (spinConj K) := by
  have hBall := lr4_ball_sigma_metric hConj hNorm hReal
  have hEBall := lr4_radialFrame_sigma hConj hGen hNorm hReal hRad
  rcases hDS with ⟨ha_ball, γ, vel, S, hGeo, hTrans, hh_end, hK⟩
  refine ⟨lr4_sigma_mem_ball ha_ball,
    fun t => LorentzWavePair.sigma (γ t),
    fun t => LorentzWavePair.sigma (vel t),
    fun t => spinConj (S t), ?_, ?_, by dsimp only; rw [hh_end], by dsimp only; rw [hK]⟩
  · refine ⟨by dsimp only; rw [hGeo.1], ?_, ?_⟩
    · dsimp only
      rw [hGeo.2.1, lr4_sigma_mulVec, hEBall a ha_ball]
    · intro t ht
      rcases hGeo.2.2 t ht with ⟨hγ_ball, hγ_d, hvel_d⟩
      refine ⟨lr4_sigma_mem_ball hγ_ball, ?_, ?_⟩
      · exact LorentzWavePair.sigmaCLM.hasFDerivAt.comp_hasDerivWithinAt t hγ_d
      · have hd := LorentzWavePair.sigmaCLM.hasFDerivAt.comp_hasDerivWithinAt t hvel_d
        apply hd.congr_deriv
        funext m
        change conj (-(∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (γ t) p q m.swap * vel t p * vel t q)) =
          -(∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (LorentzWavePair.sigma (γ t)) p q m *
              LorentzWavePair.sigma (vel t) p * LorentzWavePair.sigma (vel t) q)
        rw [map_neg, map_sum]
        congr 1
        have hswap :
            (∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (LorentzWavePair.sigma (γ t)) p q m *
                LorentzWavePair.sigma (vel t) p * LorentzWavePair.sigma (vel t) q) =
            ∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (LorentzWavePair.sigma (γ t)) p.swap q.swap m *
                LorentzWavePair.sigma (vel t) p.swap * LorentzWavePair.sigma (vel t) q.swap := by
          refine (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm.trans ?_
          apply Finset.sum_congr rfl
          intro p _
          exact (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm
        rw [hswap]
        apply Finset.sum_congr rfl
        intro p _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro q _
        have hconn := lr4_connection_sigma_on_ball hNorm hBall hγ_ball p q m.swap
        simp only [Prod.swap_swap] at hconn
        rw [hconn]
        change conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (γ t) p q m.swap * vel t p * vel t q) =
          conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (γ t) p q m.swap) * conj (vel t p) * conj (vel t q)
        rw [map_mul, map_mul]
  · have hω_conj : ∀ (x : Point) (v : Point), x ∈ Metric.ball (0 : Point) ρ →
        orthonormalFrameConnection h E (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) =
          LorentzWavePair.sigmaMatrix (orthonormalFrameConnection h E x v) := by
      intro x v hx
      have hsx := lr4_sigma_mem_ball hx
      have hdetE : (E x).det ≠ 0 := by
        have h1 := hSpin.1 h E x v (hNorm.2.2 x hx).1
          (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact (hNorm.2.2 y hy).2.2.1)
          (hNorm.2.2 x hx).2.1 (hRad.2 x hx).1
          (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact (hRad.2 y hy).2.1)
        exact h1.1
      have hfc : frameCovariantDeriv h E (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) =
          LorentzWavePair.sigmaMatrix (frameCovariantDeriv h E x v) := by
        ext m k
        unfold frameCovariantDeriv LorentzWavePair.sigmaMatrix
        have hfd : fderiv ℂ (fun y => E y m k) (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) =
            conj (fderiv ℂ (fun y => E y m.swap k.swap) x v) := by
          apply lr4_fderiv_conj ((hRad.2 x hx).1 m.swap k.swap) ((hRad.2 _ hsx).1 m k)
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          exact congrFun (congrFun (hEBall y hy) m) k
        rw [hfd, map_add, map_sum]
        congr 1
        have hswap :
            (∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (LorentzWavePair.sigma x) p q m * LorentzWavePair.sigma v p *
                E (LorentzWavePair.sigma x) q k) =
            ∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (LorentzWavePair.sigma x) p.swap q.swap m * LorentzWavePair.sigma v p.swap *
                E (LorentzWavePair.sigma x) q.swap k := by
          refine (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm.trans ?_
          apply Finset.sum_congr rfl
          intro p _
          exact (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) _).symm
        rw [hswap]
        apply Finset.sum_congr rfl
        intro p _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro q _
        have hconn := lr4_connection_sigma_on_ball hNorm hBall hx p q m.swap
        simp only [Prod.swap_swap] at hconn
        have hEqk : E (LorentzWavePair.sigma x) q.swap k = conj (E x q k.swap) := by
          have hey := congrFun (congrFun (hEBall x hx) q.swap) k
          simpa only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] using hey
        rw [hconn, hEqk]
        change conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              x p q m.swap) * conj (v p) * conj (E x q k.swap) =
          conj (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              x p q m.swap * v p * E x q k.swap)
        rw [map_mul, map_mul]
      unfold orthonormalFrameConnection
      rw [hEBall x hx, ← lr4_sigmaMatrix_inv hdetE, hfc, ← LorentzWavePair.sigmaMatrix_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hTrans.1]
      apply Prod.ext <;> exact FullSpinLorentz.conjugateFactor_one
    · intro t ht
      exact LorentzWavePair.sigmaCLM.hasFDerivAt.comp_hasDerivWithinAt t (hTrans.2.1 t ht)
    · intro t ht i j
      have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hTrans.2.2.2 t ht i j)
      apply hd.congr_deriv
      have hγ_ball := (hGeo.2.2 t ht).1
      change conj (-((spinConnectionMinus h E (γ t) (vel t) * (S t).2.val) i j)) =
        -((spinConnectionPlus h E (LorentzWavePair.sigma (γ t))
          (LorentzWavePair.sigma (vel t)) * (spinConj (S t)).1.val) i j)
      rw [map_neg]
      congr 1
      simp only [Matrix.mul_apply, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hα : spinConnectionPlus h E (LorentzWavePair.sigma (γ t))
          (LorentzWavePair.sigma (vel t)) i k =
          conj (spinConnectionMinus h E (γ t) (vel t) i k) := by
        unfold spinConnectionPlus spinConnectionMinus
        rw [hω_conj (γ t) (vel t) hγ_ball]
        exact lr4_alpha_sigmaMatrix _ i k
      rw [hα]
      rfl
    · intro t ht i j
      have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hTrans.2.2.1 t ht i j)
      apply hd.congr_deriv
      have hγ_ball := (hGeo.2.2 t ht).1
      change conj (-((spinConnectionPlus h E (γ t) (vel t) * (S t).1.val) i j)) =
        -((spinConnectionMinus h E (LorentzWavePair.sigma (γ t))
          (LorentzWavePair.sigma (vel t)) * (spinConj (S t)).2.val) i j)
      rw [map_neg]
      congr 1
      simp only [Matrix.mul_apply, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hβ : spinConnectionMinus h E (LorentzWavePair.sigma (γ t))
          (LorentzWavePair.sigma (vel t)) i k =
          conj (spinConnectionPlus h E (γ t) (vel t) i k) := by
        unfold spinConnectionPlus spinConnectionMinus
        rw [hω_conj (γ t) (vel t) hγ_ball]
        exact lr4_beta_sigmaMatrix _ i k
      rw [hβ]
      rfl


/-! ### Part 4: Complexification and real restriction of maps and physical spin-isometries -/

private lemma lr4_realToPoint_continuous : Continuous realToPoint := by
  unfold realToPoint
  apply continuous_pi
  intro a
  simp only [PhysicalFrame.coordinatesToPoint, ofRealVec]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private lemma lr4_pointToReal_continuous : Continuous pointToReal := by
  unfold pointToReal
  apply continuous_pi
  intro j
  have hlin : Continuous (fun x : Point => PhysicalFrame.pointToCoordinates x j) :=
    (continuous_apply j).comp lr4_pointToCoordCLM.continuous
  exact Complex.continuous_re.comp hlin

private lemma lr4_hasFDerivAt_realify (hBasic : T_8_4_real_complexify_basic)
    {F : Point → Point} {u₀ : RealPoint}
    (hAna : AnalyticAt ℂ F (realToPoint u₀))
    (hSig : ∀ᶠ x in 𝓝 (realToPoint u₀),
      F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) :
    AnalyticAt ℝ (realifyMap F) u₀ ∧
    (∀ᶠ u in 𝓝 u₀, F (realToPoint u) = realToPoint (realifyMap F u)) ∧
    HasFDerivAt (realifyMap F)
      (Matrix.toLin' (realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F
        (realToPoint u₀)))).toContinuousLinearMap u₀ ∧
    LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian F (realToPoint u₀)) =
      ActualNonlinearMetricPullback.jacobian F (realToPoint u₀) := by
  let x₀ : Point := realToPoint u₀
  have hx₀_sig : LorentzWavePair.sigma x₀ = x₀ := lr4_realToPoint_sigma u₀
  have hJsig : LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian F x₀) =
      ActualNonlinearMetricPullback.jacobian F x₀ := by
    have h1 := lr4_jacobian_sigma hAna (by rw [hx₀_sig]; exact hAna) hSig
    rw [hx₀_sig] at h1
    exact h1.symm
  let G : PhysPoint → PhysPoint := fun y =>
    PhysicalFrame.pointToCoordinates (F (PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀)))
  have hG_ana : ∀ i : Fin 4, AnalyticAt ℂ (fun y => G y i) 0 := by
    intro i
    have hlin1 : AnalyticAt ℂ (fun y : PhysPoint =>
        PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀)) 0 :=
      (lr4_coordToPointCLM.analyticAt _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    have hF0 : AnalyticAt ℂ (fun y : PhysPoint =>
        F (PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀))) 0 :=
      hAna.comp_of_eq hlin1 (by simp only [zero_add, realToPoint])
    have hGfull : AnalyticAt ℂ G 0 :=
      (lr4_pointToCoordCLM.analyticAt _).comp_of_eq hF0 rfl
    exact ((ContinuousLinearMap.proj i : PhysPoint →L[ℂ] ℂ).analyticAt _).comp (f := G) hGfull
  have hG_conj : ∀ i : Fin 4, ∀ᶠ y in 𝓝 (0 : PhysPoint),
      G (conjVec y) i = star (G y i) := by
    intro i
    have hcont : ContinuousAt (fun y : PhysPoint =>
        PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀)) 0 :=
      lr4_coordToPointCLM.continuous.continuousAt.comp
        (continuousAt_id.add continuousAt_const)
    have h0 : PhysicalFrame.coordinatesToPoint ((0 : PhysPoint) + ofRealVec u₀) = x₀ := by
      simp only [zero_add, x₀, realToPoint]
    have hev : ∀ᶠ y in 𝓝 (0 : PhysPoint),
        F (LorentzWavePair.sigma (PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀))) =
          LorentzWavePair.sigma (F (PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀))) :=
      hcont.tendsto.eventually (by rw [h0]; exact hSig)
    filter_upwards [hev] with y hy
    have harg : PhysicalFrame.coordinatesToPoint (conjVec y + ofRealVec u₀) =
        LorentzWavePair.sigma (PhysicalFrame.coordinatesToPoint (y + ofRealVec u₀)) := by
      rw [PhysicalFrame.coordinates_sigma]
      congr 1
      funext j
      simp only [Pi.add_apply, conjVec, ofRealVec, map_add, Complex.star_def, Complex.conj_ofReal]
    change PhysicalFrame.pointToCoordinates
        (F (PhysicalFrame.coordinatesToPoint (conjVec y + ofRealVec u₀))) i = _
    rw [harg, hy, PhysicalFrame.pointToCoordinates_sigma]
    simp only [Complex.star_def]
    rfl
  have hR_ana : AnalyticAt ℝ (realifyMap F) u₀ := by
    have hshift_ana : AnalyticAt ℝ (fun v : RealPoint => realifyMap F (v + u₀)) 0 := by
      apply AnalyticAt.pi
      intro i
      have hi := (hBasic.2.2.2.2.2.2 4 (fun y => G y i) (hG_ana i) (hG_conj i)).1
      have heq : (fun v : RealPoint => realifyMap F (v + u₀) i) =
          fun v => (G (ofRealVec v) i).re := by
        funext v
        have hsum : ofRealVec (v + u₀) = ofRealVec v + ofRealVec u₀ := by
          funext j; simp [ofRealVec]
        simp only [realifyMap, pointToReal, realToPoint, G, hsum]
      rw [heq]
      exact hi
    have hcomp : AnalyticAt ℝ (fun u : RealPoint => realifyMap F ((u - u₀) + u₀)) u₀ :=
      hshift_ana.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self u₀)
    simpa only [sub_add_cancel] using hcomp
  have hF_real_ev : ∀ᶠ u in 𝓝 u₀, F (realToPoint u) = realToPoint (realifyMap F u) := by
    have hcont : ContinuousAt realToPoint u₀ := lr4_realToPoint_continuous.continuousAt
    have hev : ∀ᶠ u in 𝓝 u₀,
        F (LorentzWavePair.sigma (realToPoint u)) = LorentzWavePair.sigma (F (realToPoint u)) :=
      hcont.tendsto.eventually hSig
    filter_upwards [hev] with u hu
    rw [lr4_realToPoint_sigma] at hu
    exact (lr4_realToPoint_pointToReal hu.symm).symm
  have hfd_real : HasFDerivAt (realifyMap F)
      (Matrix.toLin' (realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F x₀))).toContinuousLinearMap u₀ := by
    have hFphys : HasFDerivAt
        (fun y : PhysPoint => PhysicalFrame.pointToCoordinates (F (PhysicalFrame.coordinatesToPoint y)))
        (Matrix.toLin' (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F x₀ *
          physFrameMatrix)).toContinuousLinearMap (ofRealVec u₀) := by
      have hc1 : HasFDerivAt (fun y : PhysPoint => PhysicalFrame.coordinatesToPoint y)
          lr4_coordToPointCLM (ofRealVec u₀) := lr4_coordToPointCLM.hasFDerivAt
      have hc2 : HasFDerivAt F (fderiv ℂ F x₀) (PhysicalFrame.coordinatesToPoint (ofRealVec u₀)) :=
        hAna.differentiableAt.hasFDerivAt
      have hc21 : HasFDerivAt (fun y : PhysPoint => F (PhysicalFrame.coordinatesToPoint y))
          ((fderiv ℂ F x₀).comp lr4_coordToPointCLM) (ofRealVec u₀) :=
        hc2.comp (ofRealVec u₀) hc1
      have hc3 : HasFDerivAt PhysicalFrame.pointToCoordinates
          lr4_pointToCoordCLM (F (PhysicalFrame.coordinatesToPoint (ofRealVec u₀))) :=
        lr4_pointToCoordCLM.hasFDerivAt
      have hcomp : HasFDerivAt
          (fun y : PhysPoint => PhysicalFrame.pointToCoordinates (F (PhysicalFrame.coordinatesToPoint y)))
          (lr4_pointToCoordCLM.comp ((fderiv ℂ F x₀).comp lr4_coordToPointCLM)) (ofRealVec u₀) := by
        have h := HasFDerivAt.comp (ofRealVec u₀) hc3 hc21
        exact h
      have hL : lr4_pointToCoordCLM.comp ((fderiv ℂ F x₀).comp lr4_coordToPointCLM) =
          (Matrix.toLin' (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F x₀ *
            physFrameMatrix)).toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro y
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          lr4_physFrameMatrix_mulVec, lr4_physFrameInvMatrix_mulVec]
        have hJ : (ActualNonlinearMetricPullback.jacobian F x₀).mulVec
            (PhysicalFrame.coordinatesToPoint y) =
            fderiv ℂ F x₀ (PhysicalFrame.coordinatesToPoint y) :=
          LinearMap.toMatrix'_mulVec (fderiv ℂ F x₀).toLinearMap _
        rw [hJ]
        rfl
      rwa [hL] at hcomp
    let ofR : RealPoint →L[ℝ] PhysPoint :=
      ContinuousLinearMap.pi fun j =>
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : RealPoint →L[ℝ] ℝ)
    let reCLM : PhysPoint →L[ℝ] RealPoint :=
      ContinuousLinearMap.pi fun j =>
        Complex.reCLM.comp (ContinuousLinearMap.proj j : PhysPoint →L[ℝ] ℂ)
    have hcompR : HasFDerivAt (realifyMap F)
        (reCLM.comp (((Matrix.toLin' (physFrameInvMatrix *
          ActualNonlinearMetricPullback.jacobian F x₀ *
          physFrameMatrix)).toContinuousLinearMap.restrictScalars ℝ).comp ofR)) u₀ :=
      reCLM.hasFDerivAt.comp u₀ ((hFphys.restrictScalars ℝ).comp u₀ ofR.hasFDerivAt)
    have hLR : reCLM.comp (((Matrix.toLin' (physFrameInvMatrix *
        ActualNonlinearMetricPullback.jacobian F x₀ *
        physFrameMatrix)).toContinuousLinearMap.restrictScalars ℝ).comp ofR) =
        (Matrix.toLin' (realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F x₀))).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      funext i
      simp only [reCLM, ofR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        Complex.reCLM_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_restrictScalars',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [lr4_ofReal_realFrameOfComplex hJsig]
      simp only [lr4_ofRealMat, Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.ofReal_re]
    rwa [hLR] at hcompR
  exact ⟨hR_ana, hF_real_ev, hfd_real, hJsig⟩

private lemma lr4_hasFDerivAt_realify_zero (hBasic : T_8_4_real_complexify_basic)
    {F : Point → Point} (hAna : AnalyticAt ℂ F 0)
    (hSig : ∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) :
    AnalyticAt ℝ (realifyMap F) 0 ∧
    (∀ᶠ u in 𝓝 (0 : RealPoint), F (realToPoint u) = realToPoint (realifyMap F u)) ∧
    HasFDerivAt (realifyMap F)
      (Matrix.toLin' (realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F 0))).toContinuousLinearMap 0 ∧
    LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian F 0) =
      ActualNonlinearMetricPullback.jacobian F 0 := by
  have h := lr4_hasFDerivAt_realify hBasic (u₀ := (0 : RealPoint))
    (by rw [lr4_realToPoint_zero]; exact hAna)
    (by rw [lr4_realToPoint_zero]; exact hSig)
  simpa only [lr4_realToPoint_zero] using h

private lemma lr4_complexify_real_map (hBasic : T_8_4_real_complexify_basic)
    (FR : RealPoint → RealPoint) (hFR : AnalyticAt ℝ FR 0) :
    ∃ F : Point → Point,
      AnalyticAt ℂ F 0 ∧
      (∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) ∧
      (∀ᶠ u in 𝓝 (0 : RealPoint), F (realToPoint u) = realToPoint (FR u)) ∧
      realifyMap F =ᶠ[𝓝 (0 : RealPoint)] FR := by
  have hcomp : ∀ i : Fin 4, ∃ Gi : PhysPoint → ℂ,
      AnalyticAt ℂ Gi 0 ∧
      (∀ᶠ y in 𝓝 (0 : PhysPoint), Gi (conjVec y) = star (Gi y)) ∧
      (∀ᶠ u in 𝓝 (0 : RealPoint), Gi (ofRealVec u) = (FR u i : ℂ)) := by
    intro i
    exact hBasic.2.2.2.2.1 4 (fun u => FR u i)
      (((ContinuousLinearMap.proj i : RealPoint →L[ℝ] ℝ).analyticAt (FR 0)).comp (f := FR) hFR)
  choose G hG_ana hG_conj hG_real using hcomp
  let F : Point → Point := fun x =>
    PhysicalFrame.coordinatesToPoint (fun i => G i (PhysicalFrame.pointToCoordinates x))
  have hF_ana : AnalyticAt ℂ F 0 := by
    have hGpi : AnalyticAt ℂ (fun y : PhysPoint => fun i => G i y) 0 :=
      AnalyticAt.pi fun i => hG_ana i
    have hcomp1 : AnalyticAt ℂ
        (fun x : Point => fun i => G i (PhysicalFrame.pointToCoordinates x)) 0 :=
      hGpi.comp_of_eq (lr4_pointToCoordCLM.analyticAt 0) lr4_pointToCoord_zero
    exact (lr4_coordToPointCLM.analyticAt _).comp_of_eq hcomp1 rfl
  have hF_sig : ∀ᶠ x in 𝓝 (0 : Point),
      F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x) := by
    have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i : Fin 4, G i (conjVec y) = star (G i y) :=
      eventually_all.mpr hG_conj
    have hev := lr4_pointToCoordCLM.continuous.continuousAt.tendsto.eventually
      (by rw [lr4_pointToCoordCLM_zero]; exact hall)
    filter_upwards [hev] with x hx
    change PhysicalFrame.coordinatesToPoint
        (fun i => G i (PhysicalFrame.pointToCoordinates (LorentzWavePair.sigma x))) =
      LorentzWavePair.sigma (PhysicalFrame.coordinatesToPoint
        (fun i => G i (PhysicalFrame.pointToCoordinates x)))
    rw [PhysicalFrame.pointToCoordinates_sigma, PhysicalFrame.coordinates_sigma]
    congr 1
    funext i
    have harg : (fun j => conj (PhysicalFrame.pointToCoordinates x j)) =
        conjVec (PhysicalFrame.pointToCoordinates x) := by
      funext j; simp only [conjVec, Complex.star_def]
    rw [harg]
    exact (hx i).trans (by simp only [Complex.star_def]; rfl)
  have hF_real : ∀ᶠ u in 𝓝 (0 : RealPoint), F (realToPoint u) = realToPoint (FR u) := by
    have hall : ∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i : Fin 4, G i (ofRealVec u) = (FR u i : ℂ) :=
      eventually_all.mpr hG_real
    filter_upwards [hall] with u hu
    change PhysicalFrame.coordinatesToPoint
        (fun i => G i (PhysicalFrame.pointToCoordinates
          (PhysicalFrame.coordinatesToPoint (ofRealVec u)))) =
      PhysicalFrame.coordinatesToPoint (ofRealVec (FR u))
    rw [PhysicalFrame.coordinates_left_inverse]
    congr 1
    funext i
    exact hu i
  have hrealify : realifyMap F =ᶠ[𝓝 (0 : RealPoint)] FR := by
    filter_upwards [hF_real] with u hu
    change pointToReal (F (realToPoint u)) = FR u
    rw [hu, lr4_pointToReal_realToPoint]
  exact ⟨F, hF_ana, hF_sig, hF_real, hrealify⟩

private lemma lr4_pullback_real_iff (hBasic : T_8_4_real_complexify_basic)
    {gR hR : RealMetricField} {g h : MetricField}
    (hgC : IsComplexificationOf g gR)
    {F : Point → Point} {FR : RealPoint → RealPoint}
    (hF_ana : AnalyticAt ℂ F 0)
    (hF_sig : ∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x))
    (hFR_eq : FR =ᶠ[𝓝 (0 : RealPoint)] realifyMap F)
    (hH_ana : ∀ i j, AnalyticAt ℂ (fun y => h y i j) (F 0))
    (hH_comp : ∀ᶠ v in 𝓝 (FR 0), ∀ i j, toPhysMetric h (ofRealVec v) i j = (hR v i j : ℂ)) :
    realPullback FR hR =ᶠ[𝓝 (0 : RealPoint)] gR ↔
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g := by
  have hF_ana_ev : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ F x := hF_ana.eventually_analyticAt
  have hF_sig_ev : ∀ᶠ x in 𝓝 (0 : Point),
      ∀ᶠ y in 𝓝 x, F (LorentzWavePair.sigma y) = LorentzWavePair.sigma (F y) :=
    eventually_eventually_nhds.mpr hF_sig
  have hFR_ana : AnalyticAt ℝ FR 0 :=
    (lr4_hasFDerivAt_realify_zero hBasic hF_ana hF_sig).1.congr hFR_eq.symm
  have hreal_ev : ∀ᶠ u in 𝓝 (0 : RealPoint),
      toPhysMetric (ActualNonlinearMetricPullback.pullback F h) (ofRealVec u) =
        lr4_ofRealMat (realPullback FR hR u) := by
    have hcontR : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
    have hFR_cont : ContinuousAt FR 0 := hFR_ana.continuousAt
    have hF_ev1 : ∀ᶠ u in 𝓝 (0 : RealPoint), AnalyticAt ℂ F (realToPoint u) :=
      hcontR.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hF_ana_ev)
    have hF_ev2 : ∀ᶠ u in 𝓝 (0 : RealPoint),
        ∀ᶠ y in 𝓝 (realToPoint u), F (LorentzWavePair.sigma y) = LorentzWavePair.sigma (F y) :=
      hcontR.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hF_sig_ev)
    have hFR_eq_nhds : ∀ᶠ u in 𝓝 (0 : RealPoint), FR =ᶠ[𝓝 u] realifyMap F :=
      eventually_eventually_nhds.mpr hFR_eq
    have hH_ev : ∀ᶠ u in 𝓝 (0 : RealPoint),
        ∀ i j, toPhysMetric h (ofRealVec (FR u)) i j = (hR (FR u) i j : ℂ) :=
      hFR_cont.tendsto.eventually hH_comp
    filter_upwards [hF_ev1, hF_ev2, hFR_eq_nhds, hH_ev] with u huAna huSig huEq huH
    have hrf := lr4_hasFDerivAt_realify hBasic huAna huSig
    have hJeq : realJacobian FR u =
        realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F (realToPoint u)) := by
      have hfd1 : HasFDerivAt FR
          (Matrix.toLin' (realFrameOfComplex
            (ActualNonlinearMetricPullback.jacobian F (realToPoint u)))).toContinuousLinearMap u :=
        hrf.2.2.1.congr_of_eventuallyEq huEq
      unfold realJacobian
      rw [hfd1.fderiv]
      exact lr4_toMatrix'_toLin' _
    have hJcast : physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
        physFrameMatrix = lr4_ofRealMat (realJacobian FR u) := by
      rw [hJeq]
      exact lr4_ofReal_realFrameOfComplex hrf.2.2.2
    have hHcast : toPhysMetric h (ofRealVec (FR u)) = lr4_ofRealMat (hR (FR u)) := by
      ext i j; exact huH i j
    have hFu : F (realToPoint u) = realToPoint (FR u) := by
      rw [huEq.self_of_nhds]
      exact hrf.2.1.self_of_nhds
    have htoPhys :
        toPhysMetric (ActualNonlinearMetricPullback.pullback F h) (ofRealVec u) =
        (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
          physFrameMatrix)ᵀ *
          toPhysMetric h (ofRealVec (FR u)) *
        (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
          physFrameMatrix) := by
      unfold toPhysMetric ActualNonlinearMetricPullback.pullback
      change physFrameMatrixᵀ *
          ((ActualNonlinearMetricPullback.jacobian F (realToPoint u))ᵀ *
            h (F (realToPoint u)) *
            ActualNonlinearMetricPullback.jacobian F (realToPoint u)) *
          physFrameMatrix = _
      rw [hFu]
      unfold realToPoint
      calc
        physFrameMatrixᵀ *
            ((ActualNonlinearMetricPullback.jacobian F (realToPoint u))ᵀ *
              h (PhysicalFrame.coordinatesToPoint (ofRealVec (FR u))) *
              ActualNonlinearMetricPullback.jacobian F (realToPoint u)) *
            physFrameMatrix
          = physFrameMatrixᵀ * (ActualNonlinearMetricPullback.jacobian F (realToPoint u))ᵀ *
              (physFrameMatrix * physFrameInvMatrix)ᵀ *
              h (PhysicalFrame.coordinatesToPoint (ofRealVec (FR u))) *
              (physFrameMatrix * physFrameInvMatrix) *
              ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
              physFrameMatrix := by
            rw [hBasic.1.1, Matrix.transpose_one]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
              physFrameMatrix)ᵀ *
              (physFrameMatrixᵀ * h (PhysicalFrame.coordinatesToPoint (ofRealVec (FR u))) *
                physFrameMatrix) *
            (physFrameInvMatrix * ActualNonlinearMetricPullback.jacobian F (realToPoint u) *
              physFrameMatrix) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htoPhys, hJcast, hHcast, lr4_ofRealMat_transpose, ← lr4_ofRealMat_mul, ← lr4_ofRealMat_mul]
    rfl
  constructor
  · intro hpbR
    have hpb_ana : ∀ i j, AnalyticAt ℂ
        (fun y => toPhysMetric (ActualNonlinearMetricPullback.pullback F h) y i j) 0 := by
      have hpb_x : ∀ a b, AnalyticAt ℂ
          (fun x => ActualNonlinearMetricPullback.pullback F h x a b) 0 :=
        lr4_pullback_analyticAt hF_ana hH_ana
      intro i j
      change AnalyticAt ℂ (fun y => ∑ p : Index,
        (∑ q : Index, physFrameMatrix q i *
          ActualNonlinearMetricPullback.pullback F h (PhysicalFrame.coordinatesToPoint y) q p) *
          physFrameMatrix p j) 0
      refine Finset.analyticAt_fun_sum Finset.univ fun p _ => ?_
      refine AnalyticAt.fun_mul ?_ analyticAt_const
      refine Finset.analyticAt_fun_sum Finset.univ fun q _ => ?_
      exact analyticAt_const.fun_mul
        ((hpb_x q p).comp_of_eq (lr4_coordToPointCLM.analyticAt 0) lr4_coordToPoint_zero)
    have hg_ana : ∀ i j, AnalyticAt ℂ (fun y => toPhysMetric g y i j) 0 := by
      intro i j
      change AnalyticAt ℂ (fun y => ∑ p : Index,
        (∑ q : Index, physFrameMatrix q i * g (PhysicalFrame.coordinatesToPoint y) q p) *
          physFrameMatrix p j) 0
      refine Finset.analyticAt_fun_sum Finset.univ fun p _ => ?_
      refine AnalyticAt.fun_mul ?_ analyticAt_const
      refine Finset.analyticAt_fun_sum Finset.univ fun q _ => ?_
      exact analyticAt_const.fun_mul
        ((hgC.1 q p).comp_of_eq (lr4_coordToPointCLM.analyticAt 0) lr4_coordToPoint_zero)
    have hphys_eq : ∀ i j,
        (fun y => toPhysMetric (ActualNonlinearMetricPullback.pullback F h) y i j) =ᶠ[𝓝 (0 : PhysPoint)]
        (fun y => toPhysMetric g y i j) := by
      intro i j
      apply hBasic.2.2.2.2.2.1 4 _ _ (hpb_ana i j) (hg_ana i j)
      filter_upwards [hreal_ev, hpbR, hgC.2.2] with u hu1 hu2 hu3
      rw [congrFun (congrFun hu1 i) j]
      change (realPullback FR hR u i j : ℂ) = toPhysMetric g (ofRealVec u) i j
      rw [congrFun (congrFun hu2 i) j, hu3 i j]
    have hall : ∀ᶠ y in 𝓝 (0 : PhysPoint),
        toPhysMetric (ActualNonlinearMetricPullback.pullback F h) y = toPhysMetric g y := by
      have h1 : ∀ᶠ y in 𝓝 (0 : PhysPoint), ∀ i j,
          toPhysMetric (ActualNonlinearMetricPullback.pullback F h) y i j = toPhysMetric g y i j :=
        eventually_all.mpr fun i => eventually_all.mpr fun j => hphys_eq i j
      filter_upwards [h1] with y hy
      ext i j
      exact hy i j
    have hev := lr4_pointToCoordCLM.continuous.continuousAt.tendsto.eventually
      (by rw [lr4_pointToCoordCLM_zero]; exact hall)
    filter_upwards [hev] with x hx
    change toPhysMetric (ActualNonlinearMetricPullback.pullback F h)
        (PhysicalFrame.pointToCoordinates x) =
      toPhysMetric g (PhysicalFrame.pointToCoordinates x) at hx
    have hfrom := congrArg (fun M => physFrameInvMatrixᵀ * M * physFrameInvMatrix) hx
    unfold toPhysMetric at hfrom
    rw [PhysicalFrame.coordinates_right_inverse] at hfrom
    have hsimp : ∀ M : Matrix Index Index ℂ,
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix = M := by
      intro M
      calc
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix
          = (physFrameMatrix * physFrameInvMatrix)ᵀ * M *
              (physFrameMatrix * physFrameInvMatrix) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M := by rw [hBasic.1.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp, hsimp] at hfrom
  · intro hpbC
    have hcont : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
    have hev := hcont.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hpbC)
    filter_upwards [hreal_ev, hev, hgC.2.2] with u hu1 hu2 hu3
    ext i j
    have h1 := congrFun (congrFun hu1 i) j
    have h2 : toPhysMetric (ActualNonlinearMetricPullback.pullback F h) (ofRealVec u) i j =
        toPhysMetric g (ofRealVec u) i j := by
      unfold toPhysMetric
      change (physFrameMatrixᵀ * ActualNonlinearMetricPullback.pullback F h (realToPoint u) *
        physFrameMatrix) i j = (physFrameMatrixᵀ * g (realToPoint u) * physFrameMatrix) i j
      rw [hu2]
    rw [h2, hu3 i j] at h1
    exact Complex.ofReal_injective h1.symm

private lemma lr4_sigma_equiv_of_real_isometry
    (hConj : T_8_4_conj_holomorphic)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℝ} {g h : MetricField}
    (hg : IsMarkedEinsteinGerm (Λ : ℂ) g) (hh : IsMarkedEinsteinGerm (Λ : ℂ) h)
    (hgR : IsLorentzRealGerm g) (hhR : IsLorentzRealGerm h)
    {hN : MetricField} {ρh : ℝ} {Eh : Point → Matrix Index Index ℂ} {φh ψh : Point → Point}
    (hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) hN ρh)
    (hRad : IsRadialFrameOn hN ρh Eh)
    (hφ_ana : AnalyticAt ℂ φh 0) (hφ_0 : φh 0 = 0)
    (hφ_d : HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0)
    (hψ_ana : AnalyticAt ℂ ψh 0) (hψ_0 : ψh 0 = 0)
    (hψ_d : HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0)
    (hψφ : (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id)
    (hφψ : (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id)
    (hball : ∀ x ∈ Metric.ball (0 : Point) ρh,
      AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
      ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
      ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h ∧
      φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) ∧
      Eh (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (Eh x))
    {F : Point → Point} {A : FullSpinGroup.Spin}
    (hF_ana : AnalyticAt ℂ F 0)
    (hF_ball : ψh (F 0) ∈ Metric.ball (0 : Point) ρh)
    (hF_inv : φh (ψh (F 0)) = F 0)
    (hF_d : HasFDerivAt F
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0)
    (hF_pb : ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g)
    (hF0_sig : LorentzWavePair.sigma (F 0) = F 0)
    (hA_real : IsRealLorentzSpin A) :
    ∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x) := by
  let Fσ : Point → Point := fun x => LorentzWavePair.sigma (F (LorentzWavePair.sigma x))
  have hFσ_ana : AnalyticAt ℂ Fσ 0 := by
    apply AnalyticAt.pi
    intro a
    have ha := hConj.2.2.2.2.1 (fun y => F y a.swap) 0 (lr4_analyticAt_proj a.swap hF_ana)
    rw [lr4_sigma_zero] at ha
    have hfun : (fun y => star (F (LorentzWavePair.sigma y) a.swap)) = fun y => Fσ y a := by
      funext y; simp only [Fσ, LorentzWavePair.sigma, Complex.star_def]
    rwa [hfun] at ha
  have hFσ_0 : Fσ 0 = F 0 := by
    simp only [Fσ, lr4_sigma_zero, hF0_sig]
  have hψ0_sig : LorentzWavePair.sigma (ψh (F 0)) = ψh (F 0) := by
    have hs := lr4_sigma_mem_ball hF_ball
    have h1 := (hball (ψh (F 0)) hF_ball).2.2.2.2.2.1
    rw [hF_inv, hF0_sig] at h1
    have h2 := (hball (LorentzWavePair.sigma (ψh (F 0))) hs).2.2.1
    rw [h1, ← hF_inv, (hball (ψh (F 0)) hF_ball).2.2.1] at h2
    exact h2.symm
  have hJφ_sig : LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0))) =
      ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) := by
    have h1 := lr4_jacobian_sigma (hball (ψh (F 0)) hF_ball).1
      (by rw [hψ0_sig]; exact (hball (ψh (F 0)) hF_ball).1)
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds hF_ball] with y hy
        exact (hball y hy).2.2.2.2.2.1)
    rw [hψ0_sig] at h1
    exact h1.symm
  have hM_sig : LorentzWavePair.sigmaMatrix
      ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
        FullSpinGroup.vectorMatrix A) =
      (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
        FullSpinGroup.vectorMatrix A := by
    rw [LorentzWavePair.sigmaMatrix_mul, LorentzWavePair.sigmaMatrix_mul,
      hJφ_sig, ← (hball (ψh (F 0)) hF_ball).2.2.2.2.2.2, hψ0_sig,
      lr4_vectorMatrix_sigmaMatrix_of_real hA_real]
  have hFσ_d : HasFDerivAt Fσ
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (Fσ 0)) * Eh (ψh (Fσ 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    rw [hFσ_0]
    have hJF0 : ActualNonlinearMetricPullback.jacobian F 0 =
        (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
          FullSpinGroup.vectorMatrix A := by
      unfold ActualNonlinearMetricPullback.jacobian
      rw [hF_d.fderiv]
      exact lr4_toMatrix'_toLin' _
    have hJFσ0 : ActualNonlinearMetricPullback.jacobian Fσ 0 =
        (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
          FullSpinGroup.vectorMatrix A := by
      have hc := lr4_jacobian_sigma_comp (by rw [lr4_sigma_zero]; exact hF_ana) hFσ_ana
      rw [lr4_sigma_zero, hJF0, hM_sig] at hc
      exact hc
    have hfd_eq : fderiv ℂ Fσ 0 =
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
          FullSpinGroup.vectorMatrix A)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      rw [← hJFσ0]
      exact (LinearMap.toMatrix'_mulVec (fderiv ℂ Fσ 0).toLinearMap v).symm
    rw [← hfd_eq]
    exact hFσ_ana.differentiableAt.hasFDerivAt
  have hFσ_pb : ActualNonlinearMetricPullback.pullback Fσ h =ᶠ[𝓝 (0 : Point)] g := by
    have hH_sig_at : ∀ᶠ y in 𝓝 (F 0), h (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (h y) := by
      have hN_real : IsLorentzRealGerm hN := by
        have hph := (hball 0 (Metric.mem_ball_self hNorm.1)).2.2.2.1
        have hph_s : ∀ᶠ x in 𝓝 (0 : Point), φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with x hx
          exact (hball x hx).2.2.2.2.2.1
        have hJ_s : ∀ᶠ x in 𝓝 (0 : Point),
            ActualNonlinearMetricPullback.jacobian φh (LorentzWavePair.sigma x) =
              LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian φh x) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with x hx
          exact lr4_jacobian_sigma (hball x hx).1 (hball _ (lr4_sigma_mem_ball hx)).1
            (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact (hball y hy).2.2.2.2.2.1)
        have hh_ev := hφ_ana.continuousAt.tendsto.eventually (by rw [hφ_0]; exact hhR)
        have hph_sig : ∀ᶠ x in 𝓝 (0 : Point),
            ActualNonlinearMetricPullback.pullback φh h (LorentzWavePair.sigma x) = hN (LorentzWavePair.sigma x) := by
          have hs0 : ContinuousAt LorentzWavePair.sigma 0 := LorentzWavePair.sigmaCLM.continuous.continuousAt
          exact hs0.tendsto.eventually (by rw [lr4_sigma_zero]; exact hph)
        filter_upwards [hph, hph_sig, hph_s, hJ_s, hh_ev] with x hx1 hx2 hx3 hx4 hx5
        rw [← hx2, ← hx1]
        unfold ActualNonlinearMetricPullback.pullback
        rw [hx4, hx3, hx5, ← lr4_sigmaMatrix_transpose, ← LorentzWavePair.sigmaMatrix_mul,
          ← LorentzWavePair.sigmaMatrix_mul]
      have hN_ball := lr4_ball_sigma_metric hConj hNorm hN_real
      have hψ_open : ∀ᶠ y in 𝓝 (F 0), ψh y ∈ Metric.ball (0 : Point) ρh ∧
          AnalyticAt ℂ ψh y ∧
          ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 y] h ∧
          ψh (LorentzWavePair.sigma y) = LorentzWavePair.sigma (ψh y) := by
        have hψ_ana_at : AnalyticAt ℂ ψh (F 0) := by
          rw [← hF_inv]; exact (hball (ψh (F 0)) hF_ball).2.1
        have hψ_cont := hψ_ana_at.continuousAt
        have h1 : ∀ᶠ y in 𝓝 (F 0), ψh y ∈ Metric.ball (0 : Point) ρh :=
          hψ_cont.tendsto.eventually (Metric.isOpen_ball.mem_nhds hF_ball)
        have h2 : ∀ᶠ y in 𝓝 (F 0), AnalyticAt ℂ ψh y := hψ_ana_at.eventually_analyticAt
        have h3 : ∀ᶠ y in 𝓝 (F 0), ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 y] h :=
          eventually_eventually_nhds.mpr
            (by rw [← hF_inv]; exact (hball (ψh (F 0)) hF_ball).2.2.2.2.1)
        have h4 : ∀ᶠ y in 𝓝 (F 0), φh (ψh y) = y := by
          have hcomp_id : (fun x => ψh (φh x)) =ᶠ[𝓝 (ψh (F 0))] id := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hF_ball] with x hx
            exact (hball x hx).2.2.1
          have hri := lr4_right_inv_of_left_inv φh ψh (ψh (F 0))
            (hball (ψh (F 0)) hF_ball).1 (hball (ψh (F 0)) hF_ball).2.1 hcomp_id
          rwa [hF_inv] at hri
        have h4s : ∀ᶠ y in 𝓝 (F 0), φh (ψh (LorentzWavePair.sigma y)) = LorentzWavePair.sigma y ∧
            ψh (LorentzWavePair.sigma y) ∈ Metric.ball (0 : Point) ρh := by
          have hs : ContinuousAt LorentzWavePair.sigma (F 0) :=
            LorentzWavePair.sigmaCLM.continuous.continuousAt
          exact hs.tendsto.eventually (by rw [hF0_sig]; exact h4.and h1)
        filter_upwards [h1, h2, h3, h4, h4s] with y hy1 hy2 hy3 hy4 _
        refine ⟨hy1, hy2, hy3, ?_⟩
        have hφeq : φh (LorentzWavePair.sigma (ψh y)) = LorentzWavePair.sigma y := by
          rw [(hball (ψh y) hy1).2.2.2.2.2.1, hy4]
        have hpsi := (hball (LorentzWavePair.sigma (ψh y)) (lr4_sigma_mem_ball hy1)).2.2.1
        rw [hφeq] at hpsi
        exact hpsi
      have hψ_open_s : ∀ᶠ y in 𝓝 (F 0),
          ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (LorentzWavePair.sigma y)] h ∧
          AnalyticAt ℂ ψh (LorentzWavePair.sigma y) ∧
          ψh (LorentzWavePair.sigma y) ∈ Metric.ball (0 : Point) ρh := by
        have hs : ContinuousAt LorentzWavePair.sigma (F 0) :=
          LorentzWavePair.sigmaCLM.continuous.continuousAt
        have htmp := hs.tendsto.eventually (by rw [hF0_sig]; exact hψ_open)
        filter_upwards [htmp] with y ⟨h1, h2, h3, _⟩
        exact ⟨h3, h2, h1⟩
      have hψ_sig_nhds : ∀ᶠ y in 𝓝 (F 0),
          ∀ᶠ z in 𝓝 y, ψh (LorentzWavePair.sigma z) = LorentzWavePair.sigma (ψh z) :=
        eventually_eventually_nhds.mpr (hψ_open.mono fun _ h => h.2.2.2)
      filter_upwards [hψ_open, hψ_open_s, hψ_sig_nhds] with y ⟨hy1, hy2, hy3, hy4⟩ ⟨hy3s, hy2s, _⟩ hy4nhds
      have hJψ := lr4_jacobian_sigma hy2 hy2s hy4nhds
      rw [← hy3s.self_of_nhds, ← hy3.self_of_nhds]
      unfold ActualNonlinearMetricPullback.pullback
      rw [hJψ, hy4, hN_ball (ψh y) hy1, ← lr4_sigmaMatrix_transpose,
        ← LorentzWavePair.sigmaMatrix_mul, ← LorentzWavePair.sigmaMatrix_mul]
    have hF_ana_ev : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ F x := hF_ana.eventually_analyticAt
    have hFσ_ana_ev : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ Fσ x := hFσ_ana.eventually_analyticAt
    have hs0 : ContinuousAt LorentzWavePair.sigma (0 : Point) :=
      LorentzWavePair.sigmaCLM.continuous.continuousAt
    have hF_ana_s : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ F (LorentzWavePair.sigma x) :=
      hs0.tendsto.eventually (by rw [lr4_sigma_zero]; exact hF_ana_ev)
    have hF_pb_s : ∀ᶠ x in 𝓝 (0 : Point),
        ActualNonlinearMetricPullback.pullback F h (LorentzWavePair.sigma x) =
          g (LorentzWavePair.sigma x) :=
      hs0.tendsto.eventually (by rw [lr4_sigma_zero]; exact hF_pb)
    have hH_at_Fs : ∀ᶠ x in 𝓝 (0 : Point),
        h (LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) =
          LorentzWavePair.sigmaMatrix (h (F (LorentzWavePair.sigma x))) := by
      have hc : ContinuousAt (fun x => F (LorentzWavePair.sigma x)) 0 :=
        (by rw [lr4_sigma_zero]; exact hF_ana.continuousAt :
          ContinuousAt F (LorentzWavePair.sigma 0)).comp hs0
      exact hc.tendsto.eventually (by rw [lr4_sigma_zero]; exact hH_sig_at)
    filter_upwards [hFσ_ana_ev, hF_ana_s, hF_pb_s, hH_at_Fs, hgR] with x hx1 hx2 hx3 hx4 hx5
    have hJFσ := lr4_jacobian_sigma_comp hx2 hx1
    unfold ActualNonlinearMetricPullback.pullback
    rw [hJFσ]
    change (LorentzWavePair.sigmaMatrix
        (ActualNonlinearMetricPullback.jacobian F (LorentzWavePair.sigma x)))ᵀ *
      h (LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) *
      LorentzWavePair.sigmaMatrix
        (ActualNonlinearMetricPullback.jacobian F (LorentzWavePair.sigma x)) = g x
    rw [hx4, ← lr4_sigmaMatrix_transpose, ← LorentzWavePair.sigmaMatrix_mul,
      ← LorentzWavePair.sigmaMatrix_mul]
    change LorentzWavePair.sigmaMatrix
      (ActualNonlinearMetricPullback.pullback F h (LorentzWavePair.sigma x)) = g x
    rw [hx3, hx5, LorentzWavePair.sigmaMatrix_sigmaMatrix]
  have hGen2 := hGen.2.1 (Λ : ℂ) g h hg hh hN ρh Eh φh ψh hNorm hRad
    hφ_ana hφ_0 hφ_d hψ_ana hψ_0 hψ_d hψφ hφψ
    (fun x hx => let h' := hball x hx; ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩)
  have hsrc : IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) (ψh (F 0)) A
      (germRecordPair (Λ : ℂ) g) := by
    rcases hGen2.2.1 F A hF_ana hF_ball hF_inv hF_d hF_pb with ⟨p, ⟨hp1, hp2, hp3, hp4⟩, _⟩
    have hpeq : p.1 = ψh (F 0) := by
      rw [hp3, (hball p.1 hp1).2.2.1]
    rw [← hpeq, ← hp4]
    exact hp2
  obtain ⟨F₀, _, _, hF₀_uniq⟩ := hGen2.1 (ψh (F 0), A) hF_ball hsrc
  have h1 := hF₀_uniq F hF_ana hF_ball hF_inv hF_d hF_pb hF_inv.symm
  have h2 := hF₀_uniq Fσ hFσ_ana (by rw [hFσ_0]; exact hF_ball) (by rw [hFσ_0]; exact hF_inv)
    hFσ_d hFσ_pb (by rw [hFσ_0]; exact hF_inv.symm)
  have hEq : Fσ =ᶠ[𝓝 (0 : Point)] F := h2.1.trans h1.1.symm
  filter_upwards [hEq] with x hx
  have hx' := congrArg LorentzWavePair.sigma hx
  change LorentzWavePair.sigma (LorentzWavePair.sigma (F (LorentzWavePair.sigma x))) =
    LorentzWavePair.sigma (F x) at hx'
  rw [LorentzWavePair.sigma_sigma] at hx'
  exact hx'

/-! ### Main Theorem -/

theorem S_8_4_real_spin_arrows_v1_v1
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    (hRead : T_8_3_record_flow_readout_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hBasic : T_8_4_real_complexify_basic)
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hRecEq : T_8_4_record_reality_equiv) :
    T_8_4_real_spin_arrows_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Part (1): Real Lorentz spin subgroup, spinConj, central kernel, and SO⁺(1, 3) representation
  · refine ⟨fun A => ⟨lr4_isRealLorentzSpin_iff_conjMat A,
        lr4_isRealLorentzSpin_iff_spinConj A, lr4_isRealLorentzSpin_iff_lorentz A⟩,
      FullSpinLorentz.conjugateFactor_one.symm,
      FullSpinLorentz.conjugateFactor_minusIdentity.symm,
      FullSpinGroup.central_ne_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      change A.2 * B.2 = FullSpinLorentz.conjugateFactor (A.1 * B.1)
      rw [FullSpinLorentz.conjugateFactor_mul, hA, hB]
    · intro A hA
      change A.2⁻¹ = FullSpinLorentz.conjugateFactor A.1⁻¹
      rw [OriginalSpinInvolution.conjugateFactor_inv, hA]
    · exact OriginalSpinInvolution.barSwap_involutive
    · exact OriginalSpinInvolution.barSwap_mul
    · exact OriginalSpinInvolution.barSwap_inv
    · apply Prod.ext <;> exact FullSpinLorentz.conjugateFactor_one
    · apply Prod.ext <;> exact FullSpinLorentz.conjugateFactor_minusIdentity
    · intro A hA
      exact lr4_realLorentzMatrix_props hBasic hA
    · unfold realLorentzMatrix
      rw [FullSpinGroup.vectorMatrix_one]
      exact lr4_realFrameOfComplex_one hBasic
    · unfold realLorentzMatrix
      rw [FullSpinGroup.vectorMatrix_central]
      exact lr4_realFrameOfComplex_one hBasic
    · intro A B hA hB
      have hmul : realLorentzMatrix (A * B) = realLorentzMatrix A * realLorentzMatrix B := by
        unfold realLorentzMatrix
        rw [FullSpinGroup.vectorMatrix_mul]
        exact lr4_realFrameOfComplex_mul hBasic
          (lr4_vectorMatrix_sigmaMatrix_of_real hA) (lr4_vectorMatrix_sigmaMatrix_of_real hB)
      refine ⟨hmul, ?_⟩
      have hAinv : IsRealLorentzSpin A⁻¹ := by
        change A.2⁻¹ = FullSpinLorentz.conjugateFactor A.1⁻¹
        rw [OriginalSpinInvolution.conjugateFactor_inv, hA]
      have hLmul : realLorentzMatrix A * realLorentzMatrix A⁻¹ = 1 := by
        have h1 : realLorentzMatrix (A * A⁻¹) = realLorentzMatrix A * realLorentzMatrix A⁻¹ := by
          unfold realLorentzMatrix
          rw [FullSpinGroup.vectorMatrix_mul]
          exact lr4_realFrameOfComplex_mul hBasic
            (lr4_vectorMatrix_sigmaMatrix_of_real hA) (lr4_vectorMatrix_sigmaMatrix_of_real hAinv)
        rw [mul_inv_cancel] at h1
        rw [← h1]
        unfold realLorentzMatrix
        rw [FullSpinGroup.vectorMatrix_one]
        exact lr4_realFrameOfComplex_one hBasic
      have hdet : (realLorentzMatrix A).det = 1 := (lr4_realLorentzMatrix_props hBasic hA).2.1.2.1
      have hinvL := Matrix.nonsing_inv_mul (realLorentzMatrix A) (by rw [hdet]; exact isUnit_one)
      calc
        realLorentzMatrix A⁻¹ = 1 * realLorentzMatrix A⁻¹ := (Matrix.one_mul _).symm
        _ = ((realLorentzMatrix A)⁻¹ * realLorentzMatrix A) * realLorentzMatrix A⁻¹ := by rw [hinvL]
        _ = (realLorentzMatrix A)⁻¹ * (realLorentzMatrix A * realLorentzMatrix A⁻¹) :=
            Matrix.mul_assoc _ _ _
        _ = (realLorentzMatrix A)⁻¹ := by rw [hLmul, Matrix.mul_one]
  -- Part (2): Conjugation equivariance of IsSourceArrow and preservation of IsLorentzRealRecordPair
  · refine ⟨lr4_sourceArrow_conj hConj, lr4_sourceArrow_preserves_real hConj hRead, ?_⟩
    intro a A ha hA
    have hAinv : IsRealLorentzSpin A⁻¹ := by
      change A.2⁻¹ = FullSpinLorentz.conjugateFactor A.1⁻¹
      rw [OriginalSpinInvolution.conjugateFactor_inv, hA]
    refine ⟨?_, hAinv⟩
    change LorentzWavePair.sigma (-(FullSpinGroup.vectorAction A⁻¹ a)) =
      -(FullSpinGroup.vectorAction A⁻¹ a)
    rw [lr4_sigma_neg]
    congr 1
    rcases (lr4_isRealLorentzSpin_iff_lorentz A⁻¹).mp hAinv with ⟨u, hu⟩
    rw [hu, FullSpinLorentz.lorentz_sigma, ha]
  -- Part (3): Real closure of radial frames, double shifts, and source-dependent composition
  · intro Λ h ρ E hNorm hReal hRad
    have hBall := lr4_ball_sigma_metric hConj hNorm hReal
    have hEBall := lr4_radialFrame_sigma hConj hGen hNorm hReal hRad
    have hDS_conj : ∀ a c h_end K, IsDoubleShift h ρ E a c h_end K →
        IsDoubleShift h ρ E (LorentzWavePair.sigma a) (LorentzWavePair.sigma c)
          (LorentzWavePair.sigma h_end) (spinConj K) :=
      fun _ _ _ _ hDS => lr4_doubleShift_conj hConj hGen hSpin hNorm hReal hRad hDS
    have hDS_real : ∀ a c h_end K,
        LorentzWavePair.sigma a = a → LorentzWavePair.sigma c = c →
        IsDoubleShift h ρ E a c h_end K →
        LorentzWavePair.sigma h_end = h_end ∧ IsRealLorentzSpin K := by
      intro a c h_end K ha hc hDS
      have hDS' := hDS_conj a c h_end K hDS
      rw [ha, hc] at hDS'
      have huniq := (hSpin.2.2.2.2.2.1 (Λ : ℂ) h ρ E hNorm hRad).1 a c _ _ _ _ hDS' hDS
      exact ⟨huniq.1, (lr4_isRealLorentzSpin_iff_spinConj K).mpr huniq.2⟩
    refine ⟨fun x hx => ⟨hBall x hx, hEBall x hx⟩, ?_, ?_, hDS_conj, hDS_real, ?_⟩
    · rw [lr4_realToPoint_zero, hRad.1]
      exact lr4_realFrameOfComplex_one hBasic
    · intro u hu
      have hEu_sig : LorentzWavePair.sigmaMatrix (E (realToPoint u)) = E (realToPoint u) := by
        rw [← hEBall (realToPoint u) hu, lr4_realToPoint_sigma]
      have hhu_sig : LorentzWavePair.sigmaMatrix (h (realToPoint u)) = h (realToPoint u) := by
        rw [← hBall (realToPoint u) hu, lr4_realToPoint_sigma]
      have hEcast := lr4_ofReal_realFrameOfComplex hEu_sig
      have hHcast := lr4_toPhysMetric_of_sigma_real hBasic hhu_sig
      have horth := (hRad.2 (realToPoint u) hu).2.1
      have hC :
          (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix)ᵀ *
            toPhysMetric h (ofRealVec u) *
            (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix) =
          physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix := by
        unfold toPhysMetric
        change (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix)ᵀ *
            (physFrameMatrixᵀ * h (realToPoint u) * physFrameMatrix) *
            (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix) = _
        calc
          (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix)ᵀ *
              (physFrameMatrixᵀ * h (realToPoint u) * physFrameMatrix) *
              (physFrameInvMatrix * E (realToPoint u) * physFrameMatrix)
            = physFrameMatrixᵀ * (E (realToPoint u))ᵀ *
                (physFrameMatrix * physFrameInvMatrix)ᵀ * h (realToPoint u) *
                (physFrameMatrix * physFrameInvMatrix) * E (realToPoint u) * physFrameMatrix := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = physFrameMatrixᵀ * ((E (realToPoint u))ᵀ * h (realToPoint u) * E (realToPoint u)) *
                physFrameMatrix := by
              rw [hBasic.1.1, Matrix.transpose_one]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix := by rw [horth]
      have hmink : physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix =
          lr4_ofRealMat minkowskiMatrix := hBasic.2.1.2.2
      rw [hEcast, hHcast, hmink, lr4_ofRealMat_transpose, ← lr4_ofRealMat_mul,
        ← lr4_ofRealMat_mul] at hC
      exact lr4_ofRealMat_inj hC
    · intro a A b B c C ha hA hb hB hComp
      rcases hComp with ⟨K, hDS, rfl⟩
      have hAb : LorentzWavePair.sigma (FullSpinGroup.vectorAction A b) =
          FullSpinGroup.vectorAction A b := by
        rcases (lr4_isRealLorentzSpin_iff_lorentz A).mp hA with ⟨u, rfl⟩
        rw [FullSpinLorentz.lorentz_sigma, hb]
      rcases hDS_real a (FullSpinGroup.vectorAction A b) c K ha hAb hDS with ⟨hc, hK⟩
      refine ⟨hc, ?_⟩
      change (K.2 * A.2) * B.2 = FullSpinLorentz.conjugateFactor ((K.1 * A.1) * B.1)
      rw [FullSpinLorentz.conjugateFactor_mul, FullSpinLorentz.conjugateFactor_mul, hK, hA, hB]
  -- Part (4): Canonical real normal chart & real physical spin-isometry Hom bijection (general germs)
  · refine ⟨?_, ?_, ?_⟩
    -- (4a) Canonical real normal chart
    · intro Λ hR h hhR hhC
      have hh : IsMarkedEinsteinGerm (Λ : ℂ) h := hBridge.2.2.2.1 Λ h hR hhR hhC
      obtain ⟨hN, ρ₀, Eh, φh, ψh, hNorm₀, hRad₀, hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d,
          hψφ, hφψ, hball₀, _, _⟩ := (hGen.1 (Λ : ℂ) h hh).1
      have hMarkN : IsMarkedEinsteinGerm (Λ : ℂ) hN := lr4_mark_of_normal hNorm₀
      have hφ_iso : IsFixedMarkIsometryVia φh hN h :=
        ⟨hφ_ana, hφ_0, hφ_d, (hball₀ 0 (Metric.mem_ball_self hNorm₀.1)).2.2.2.1⟩
      have hψ_iso : IsFixedMarkIsometryVia ψh h hN :=
        ⟨hψ_ana, hψ_0, hψ_d, by
          have h := (hball₀ 0 (Metric.mem_ball_self hNorm₀.1)).2.2.2.2
          rwa [hφ_0] at h⟩
      have hN_real : IsLorentzRealGerm hN := by
        have hrec_h := hRecEq.2.2.2.2.2.2.2.1 (Λ : ℂ) h hh hhC.2.1
        have hrec_pair : germRecordPair (Λ : ℂ) hN = germRecordPair (Λ : ℂ) h := by
          have h3 := (hRead.2.2.2.2.2.2.2.2.1 (Λ : ℂ) hN ρ₀ Eh hNorm₀ hRad₀).2.2 0 1 ψh
            (Metric.mem_ball_self hNorm₀.1) hψ_ana hψ_0
            (by
              rw [hRad₀.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one, lr4_toCLM_one]
              exact hψ_d)
          rw [(hRead.2.2.2.2.2.2.2.2.1 (Λ : ℂ) hN ρ₀ Eh hNorm₀ hRad₀).1] at h3
          have h4 := hRead.2.2.2.2.2.2.2.1 (Λ : ℂ) _ _ hψ_iso.2.2.2
          exact h3.symm.trans h4
        have hrec_N : IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) hN)
            (germMinusRecord (Λ : ℂ) hN) := by
          refine ⟨hrec_h.1, fun r => ?_⟩
          have hr := congrFun hrec_pair r
          change (germRecordPair (Λ : ℂ) hN r).2 = recordConjMinus r (germRecordPair (Λ : ℂ) hN r).1
          rw [congrArg Prod.snd hr, congrArg Prod.fst hr]
          exact hrec_h.2 r
        exact (hRecEq.2.2.2.2.2.2.1 (Λ : ℂ) hN ρ₀ hNorm₀).mpr hrec_N
      have hφ_sig_ev : ∀ᶠ x in 𝓝 (0 : Point), φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) :=
        hBridge.2.2.2.2.2.1 (Λ : ℂ) hN h φh hMarkN hh hN_real hhC.2.1 hφ_iso
      have hψ_sig_ev : ∀ᶠ x in 𝓝 (0 : Point), ψh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (ψh x) :=
        hBridge.2.2.2.2.2.1 (Λ : ℂ) h hN ψh hh hMarkN hhC.2.1 hN_real hψ_iso
      have hφ_sig_ball : ∀ x ∈ Metric.ball (0 : Point) ρ₀,
          φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) := by
        have hconv := (convex_ball (0 : Point) ρ₀).isPreconnected
        have h0mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ₀ := Metric.mem_ball_self hNorm₀.1
        intro x hx
        funext a
        have ha1 : AnalyticOnNhd ℂ (fun y => φh y a) (Metric.ball (0 : Point) ρ₀) :=
          fun y hy => lr4_analyticAt_proj a (hball₀ y hy).1
        have ha2 : AnalyticOnNhd ℂ (fun y => LorentzWavePair.sigma (φh (LorentzWavePair.sigma y)) a)
            (Metric.ball (0 : Point) ρ₀) := by
          intro y hy
          have hs := hConj.2.2.2.2.1 (fun z => φh z a.swap) (LorentzWavePair.sigma y)
            (lr4_analyticAt_proj a.swap (hball₀ (LorentzWavePair.sigma y) (lr4_sigma_mem_ball hy)).1)
          rw [LorentzWavePair.sigma_sigma] at hs
          have hfun : (fun z => star (φh (LorentzWavePair.sigma z) a.swap)) =
              fun z => LorentzWavePair.sigma (φh (LorentzWavePair.sigma z)) a := by
            funext z; simp only [LorentzWavePair.sigma, Complex.star_def]
          rwa [hfun] at hs
        have hev : (fun y => φh y a) =ᶠ[𝓝 (0 : Point)]
            (fun y => LorentzWavePair.sigma (φh (LorentzWavePair.sigma y)) a) := by
          filter_upwards [hφ_sig_ev] with y hy
          have hya := congrArg (fun p => LorentzWavePair.sigma p a) hy
          change LorentzWavePair.sigma (φh (LorentzWavePair.sigma y)) a =
            LorentzWavePair.sigma (LorentzWavePair.sigma (φh y)) a at hya
          rw [LorentzWavePair.sigma_sigma] at hya
          exact hya.symm
        have heqs := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconv h0mem hev
          (lr4_sigma_mem_ball hx)
        simpa only [LorentzWavePair.sigma_sigma] using heqs
      have hEh_sig_ball := lr4_radialFrame_sigma hConj hGen hNorm₀ hN_real hRad₀
      obtain ⟨W, hW_sub, hW_open, h0_W⟩ := eventually_nhds_iff.mp hhC.2.2
      have hφR_cont : ContinuousAt (realifyMap φh) 0 :=
        lr4_pointToReal_continuous.continuousAt.comp
          ((by rw [lr4_realToPoint_zero]; exact hφ_ana.continuousAt :
            ContinuousAt φh (realToPoint 0)).comp lr4_realToPoint_continuous.continuousAt)
      have hφR_0 : realifyMap φh 0 = 0 := by
        rw [realifyMap, lr4_realToPoint_zero, hφ_0, lr4_pointToReal_zero]
      have hW_pre : (realifyMap φh) ⁻¹' W ∈ 𝓝 (0 : RealPoint) :=
        hφR_cont.tendsto.eventually (by rw [hφR_0]; exact hW_open.mem_nhds h0_W)
      have hP_pre : (pointToReal ⁻¹' ((realifyMap φh) ⁻¹' W)) ∈ 𝓝 (0 : Point) :=
        lr4_pointToReal_continuous.continuousAt.tendsto.eventually
          (by rw [lr4_pointToReal_zero]; exact hW_pre)
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hP_pre
      let ρh : ℝ := min ρ₀ r₁
      have hρh_pos : 0 < ρh := lt_min hNorm₀.1 hr₁_pos
      have hρh_le : ρh ≤ ρ₀ := min_le_left _ _
      have hNorm : IsMarkedNormalEinsteinOn (Λ : ℂ) hN ρh :=
        ⟨hρh_pos, hNorm₀.2.1, fun x hx => hNorm₀.2.2 x (Metric.ball_subset_ball hρh_le hx)⟩
      have hRad : IsRadialFrameOn hN ρh Eh :=
        ⟨hRad₀.1, fun x hx => hRad₀.2 x (Metric.ball_subset_ball hρh_le hx)⟩
      have hN_real_bridge := hBridge.2.1 Λ hN hMarkN hN_real
      have hφR_iso : IsRealFixedMarkIsometryVia (realifyMap φh) (restrictToRealMetric hN) hR := by
        have hrf := lr4_hasFDerivAt_realify_zero hBasic hφ_ana hφ_sig_ev
        have hJ0 : ActualNonlinearMetricPullback.jacobian φh 0 = 1 := by
          unfold ActualNonlinearMetricPullback.jacobian
          rw [hφ_d.fderiv]
          exact LinearMap.toMatrix'_id
        have hfd0 : HasFDerivAt (realifyMap φh) (ContinuousLinearMap.id ℝ RealPoint) 0 := by
          have h1 := hrf.2.2.1
          rw [hJ0, lr4_realFrameOfComplex_one hBasic, lr4_toCLM_one] at h1
          exact h1
        have hpb := (lr4_pullback_real_iff hBasic hN_real_bridge.2
          hφ_ana hφ_sig_ev EventuallyEq.rfl (by rw [hφ_0]; exact hh.1)
          (by rw [hφR_0]; exact hhC.2.2)).mpr hφ_iso.2.2.2
        exact ⟨hrf.1, hφR_0, hfd0, hpb⟩
      have hψR_iso : IsRealFixedMarkIsometryVia (realifyMap ψh) hR (restrictToRealMetric hN) := by
        have hrf := lr4_hasFDerivAt_realify_zero hBasic hψ_ana hψ_sig_ev
        have hJ0 : ActualNonlinearMetricPullback.jacobian ψh 0 = 1 := by
          unfold ActualNonlinearMetricPullback.jacobian
          rw [hψ_d.fderiv]
          exact LinearMap.toMatrix'_id
        have hfd0 : HasFDerivAt (realifyMap ψh) (ContinuousLinearMap.id ℝ RealPoint) 0 := by
          have h1 := hrf.2.2.1
          rw [hJ0, lr4_realFrameOfComplex_one hBasic, lr4_toCLM_one] at h1
          exact h1
        have hψR_0 : realifyMap ψh 0 = 0 := by
          rw [realifyMap, lr4_realToPoint_zero, hψ_0, lr4_pointToReal_zero]
        have hpb := (lr4_pullback_real_iff hBasic hhC
          hψ_ana hψ_sig_ev EventuallyEq.rfl (by rw [hψ_0]; exact hMarkN.1)
          (by rw [hψR_0]; exact hN_real_bridge.2.2.2)).mpr hψ_iso.2.2.2
        exact ⟨hrf.1, hψR_0, hfd0, hpb⟩
      refine ⟨hN, ρh, Eh, φh, ψh, hNorm, hN_real, hRad,
        hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d, hψφ, hφψ, ?_, ?_,
        hN_real_bridge.1, hφR_iso, hψR_iso⟩
      · intro x hx
        have hx0 := Metric.ball_subset_ball hρh_le hx
        rcases hball₀ x hx0 with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, h5, hφ_sig_ball x hx0, hEh_sig_ball x hx0⟩
      · intro u hu
        have hu1 : realToPoint u ∈ Metric.ball (0 : Point) r₁ :=
          Metric.ball_subset_ball (min_le_right _ _) hu
        have hmem : realifyMap φh u ∈ W := by
          have hm := hr₁_sub hu1
          change realifyMap φh (pointToReal (realToPoint u)) ∈ W at hm
          rwa [lr4_pointToReal_realToPoint] at hm
        filter_upwards [hW_open.mem_nhds hmem] with v hv
        exact hW_sub v hv
    -- (4b) Real physical spin-isometry Hom bijection (∃! and canonical Equiv)
    · intro Λ gR hR g h hgR hhR hgC hhC hN ρh Eh φh ψh hNorm _ hRad
        hφ_ana hφ_0 hφ_d hψ_ana hψ_0 hψ_d hψφ hφψ hball hcomp_ball
      dsimp only
      have hg : IsMarkedEinsteinGerm (Λ : ℂ) g := hBridge.2.2.2.1 Λ g gR hgR hgC
      have hh : IsMarkedEinsteinGerm (Λ : ℂ) h := hBridge.2.2.2.1 Λ h hR hhR hhC
      let U_hR : Set RealPoint :=
        {u : RealPoint | realifyMap ψh u ∈ realBall ρh ∧ realifyMap φh (realifyMap ψh u) = u}
      let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
        fun u => realJacobian (realifyMap φh) (realifyMap ψh u) *
          realFrameOfComplex (Eh (realToPoint (realifyMap ψh u)))
      have hU_iff : ∀ u : RealPoint, u ∈ U_hR ↔
          ψh (realToPoint u) ∈ Metric.ball (0 : Point) ρh ∧
          φh (ψh (realToPoint u)) = realToPoint u := by
        intro u
        constructor
        · rintro ⟨hu1, hu2⟩
          let x : Point := realToPoint (realifyMap ψh u)
          have hx_ball : x ∈ Metric.ball (0 : Point) ρh := hu1
          have hφx_sig : LorentzWavePair.sigma (φh x) = φh x := by
            rw [← (hball x hx_ball).2.2.2.2.2.1, lr4_realToPoint_sigma]
          have hφx_eq : φh x = realToPoint u := by
            have h1 : realToPoint (pointToReal (φh x)) = realToPoint u :=
              congrArg realToPoint hu2
            rwa [lr4_realToPoint_pointToReal hφx_sig] at h1
          have hψφx : ψh (realToPoint u) = x := by
            rw [← hφx_eq]
            exact (hball x hx_ball).2.2.1
          rw [hψφx]
          exact ⟨hx_ball, hφx_eq⟩
        · rintro ⟨h1, h2⟩
          let x := ψh (realToPoint u)
          have hx_sig : LorentzWavePair.sigma x = x := by
            have hsx := lr4_sigma_mem_ball h1
            have hφs : φh (LorentzWavePair.sigma x) = realToPoint u := by
              rw [(hball x h1).2.2.2.2.2.1, h2, lr4_realToPoint_sigma]
            have hpsi := (hball (LorentzWavePair.sigma x) hsx).2.2.1
            rw [hφs] at hpsi
            exact hpsi.symm
          have hψR : realToPoint (realifyMap ψh u) = x := by
            change realToPoint (pointToReal x) = x
            exact lr4_realToPoint_pointToReal hx_sig
          refine ⟨by change realToPoint (realifyMap ψh u) ∈ Metric.ball (0 : Point) ρh; rw [hψR]; exact h1, ?_⟩
          change pointToReal (φh (realToPoint (realifyMap ψh u))) = u
          rw [hψR, h2, lr4_pointToReal_realToPoint]
      have hEhR_eq : ∀ u : RealPoint, u ∈ U_hR →
          EhR u = realFrameOfComplex
            (ActualNonlinearMetricPullback.jacobian φh (ψh (realToPoint u)) *
              Eh (ψh (realToPoint u))) := by
        intro u hu
        rcases (hU_iff u).mp hu with ⟨h1, h2⟩
        let x := ψh (realToPoint u)
        have hx_sig : LorentzWavePair.sigma x = x := by
          have hsx := lr4_sigma_mem_ball h1
          have hφs : φh (LorentzWavePair.sigma x) = realToPoint u := by
            rw [(hball x h1).2.2.2.2.2.1, h2, lr4_realToPoint_sigma]
          have hpsi := (hball (LorentzWavePair.sigma x) hsx).2.2.1
          rw [hφs] at hpsi
          exact hpsi.symm
        have hψR : realToPoint (realifyMap ψh u) = x := by
          change realToPoint (pointToReal x) = x
          exact lr4_realToPoint_pointToReal hx_sig
        have hrf := lr4_hasFDerivAt_realify hBasic
          (by rw [hψR]; exact (hball x h1).1)
          (by
            rw [hψR]
            filter_upwards [Metric.isOpen_ball.mem_nhds h1] with y hy
            exact (hball y hy).2.2.2.2.2.1)
        have hJφR : realJacobian (realifyMap φh) (realifyMap ψh u) =
            realFrameOfComplex (ActualNonlinearMetricPullback.jacobian φh x) := by
          unfold realJacobian
          rw [hrf.2.2.1.fderiv, hψR]
          exact lr4_toMatrix'_toLin' _
        have hEh_sig : LorentzWavePair.sigmaMatrix (Eh x) = Eh x := by
          rw [← (hball x h1).2.2.2.2.2.2, hx_sig]
        have hJφ_sig : LorentzWavePair.sigmaMatrix (ActualNonlinearMetricPullback.jacobian φh x) =
            ActualNonlinearMetricPullback.jacobian φh x := by
          simpa only [hψR] using hrf.2.2.2
        change realJacobian (realifyMap φh) (realifyMap ψh u) *
            realFrameOfComplex (Eh (realToPoint (realifyMap ψh u))) = _
        rw [hJφR, hψR]
        exact (lr4_realFrameOfComplex_mul hBasic hJφ_sig hEh_sig).symm
      have hH_ana_of_ball : ∀ y : Point, ψh y ∈ Metric.ball (0 : Point) ρh → φh (ψh y) = y →
          ∀ i j, AnalyticAt ℂ (fun z => h z i j) y := by
        intro y hy_ball hy_inv i j
        have hpb := (hball (ψh y) hy_ball).2.2.2.2.1
        rw [hy_inv] at hpb
        have hψ_at : AnalyticAt ℂ ψh y := by
          have h2 := (hball (ψh y) hy_ball).2.1
          rwa [hy_inv] at h2
        have ha_pb := lr4_pullback_analyticAt hψ_at (hNorm.2.2 (ψh y) hy_ball).1 i j
        exact ha_pb.congr (by filter_upwards [hpb] with z hz; exact congrFun (congrFun hz i) j)
      let GenPred : (Point → Point) × FullSpinGroup.Spin → Prop := fun q =>
        AnalyticAt ℂ q.1 0 ∧
        ψh (q.1 0) ∈ Metric.ball (0 : Point) ρh ∧
        φh (ψh (q.1 0)) = q.1 0 ∧
        HasFDerivAt q.1
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (q.1 0)) *
            Eh (ψh (q.1 0))) * FullSpinGroup.vectorMatrix q.2)).toContinuousLinearMap 0 ∧
        ActualNonlinearMetricPullback.pullback q.1 h =ᶠ[𝓝 (0 : Point)] g
      have hGen2 := hGen.2.1 (Λ : ℂ) g h hg hh hN ρh Eh φh ψh hNorm hRad
        hφ_ana hφ_0 hφ_d hψ_ana hψ_0 hψ_d hψφ hφψ
        (fun x hx => let h' := hball x hx; ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩)
      have hC_to_R : ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
          GenPred (F, A) → LorentzWavePair.sigma (F 0) = F 0 → IsRealLorentzSpin A →
          IsRealPhysicalSpinIsometry gR hR U_hR EhR (realifyMap F) A := by
        intro F A hGA hF0_sig hA
        have hF_sig := lr4_sigma_equiv_of_real_isometry hConj hGen hg hh hgC.2.1 hhC.2.1
          hNorm hRad hφ_ana hφ_0 hφ_d hψ_ana hψ_0 hψ_d hψφ hφψ hball
          hGA.1 hGA.2.1 hGA.2.2.1 hGA.2.2.2.1 hGA.2.2.2.2 hF0_sig hA
        have hrf := lr4_hasFDerivAt_realify_zero hBasic hGA.1 hF_sig
        have hFR0_pt : realToPoint (realifyMap F 0) = F 0 := by
          change realToPoint (pointToReal (F (realToPoint 0))) = F 0
          rw [lr4_realToPoint_zero]
          exact lr4_realToPoint_pointToReal hF0_sig
        have hFR0_U : realifyMap F 0 ∈ U_hR := by
          rw [hU_iff, hFR0_pt]
          exact ⟨hGA.2.1, hGA.2.2.1⟩
        have hJ_eq : ActualNonlinearMetricPullback.jacobian F 0 =
            (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix A := by
          unfold ActualNonlinearMetricPullback.jacobian
          rw [hGA.2.2.2.1.fderiv]
          exact lr4_toMatrix'_toLin' _
        have hfdR : HasFDerivAt (realifyMap F)
            (Matrix.toLin' (EhR (realifyMap F 0) * realLorentzMatrix A)).toContinuousLinearMap 0 := by
          have h1 := hrf.2.2.1
          rw [hJ_eq] at h1
          have hM_sig : LorentzWavePair.sigmaMatrix
              (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) =
              ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0)) := by
            let x := ψh (F 0)
            have hx_sig : LorentzWavePair.sigma x = x := by
              have hsx := lr4_sigma_mem_ball hGA.2.1
              have hφs : φh (LorentzWavePair.sigma x) = F 0 := by
                rw [(hball x hGA.2.1).2.2.2.2.2.1, hGA.2.2.1, hF0_sig]
              have hpsi := (hball (LorentzWavePair.sigma x) hsx).2.2.1
              rw [hφs] at hpsi
              exact hpsi.symm
            have hJφ_s := lr4_jacobian_sigma (hball x hGA.2.1).1
              (by rw [hx_sig]; exact (hball x hGA.2.1).1)
              (by
                filter_upwards [Metric.isOpen_ball.mem_nhds hGA.2.1] with y hy
                exact (hball y hy).2.2.2.2.2.1)
            rw [hx_sig] at hJφ_s
            rw [LorentzWavePair.sigmaMatrix_mul, hJφ_s.symm,
              ← (hball x hGA.2.1).2.2.2.2.2.2, hx_sig]
          rw [lr4_realFrameOfComplex_mul hBasic hM_sig
            (lr4_vectorMatrix_sigmaMatrix_of_real hA)] at h1
          rw [hEhR_eq (realifyMap F 0) hFR0_U, hFR0_pt]
          exact h1
        have hH_comp_F0 : ∀ᶠ v in 𝓝 (realifyMap F 0), ∀ i j,
            toPhysMetric h (ofRealVec v) i j = (hR v i j : ℂ) := by
          have hc := hcomp_ball (realifyMap ψh (realifyMap F 0)) hFR0_U.1
          rwa [hFR0_U.2] at hc
        have hpbR := (lr4_pullback_real_iff hBasic hgC
          hGA.1 hF_sig EventuallyEq.rfl (hH_ana_of_ball (F 0) hGA.2.1 hGA.2.2.1)
          hH_comp_F0).mpr hGA.2.2.2.2
        exact ⟨hA, hrf.1, hFR0_U, hfdR, hpbR⟩
      have hR_to_C : ∀ (FR : RealPoint → RealPoint) (A : FullSpinGroup.Spin),
          IsRealPhysicalSpinIsometry gR hR U_hR EhR FR A →
          ∃ F : Point → Point,
            GenPred (F, A) ∧
            (∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) ∧
            F 0 = realToPoint (FR 0) ∧
            realifyMap F =ᶠ[𝓝 (0 : RealPoint)] FR := by
        intro FR A hRiso
        rcases hRiso with ⟨hA, hFR_ana, hFR0_U, hFR_d, hFR_pb⟩
        obtain ⟨F, hF_ana, hF_sig, hF_real, hF_rf⟩ := lr4_complexify_real_map hBasic FR hFR_ana
        have hF0 : F 0 = realToPoint (FR 0) := by
          have h0 := hF_real.self_of_nhds
          rwa [lr4_realToPoint_zero] at h0
        rcases (hU_iff (FR 0)).mp hFR0_U with ⟨hball0, hinv0⟩
        rw [← hF0] at hball0 hinv0
        have hrf := lr4_hasFDerivAt_realify_zero hBasic hF_ana hF_sig
        have hJ_real_eq : realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F 0) =
            EhR (FR 0) * realLorentzMatrix A := by
          have h1 : HasFDerivAt FR
              (Matrix.toLin' (realFrameOfComplex
                (ActualNonlinearMetricPullback.jacobian F 0))).toContinuousLinearMap 0 :=
            hrf.2.2.1.congr_of_eventuallyEq hF_rf.symm
          have hlin := h1.unique hFR_d
          ext i j
          have he := congrArg (fun L : RealPoint →L[ℝ] RealPoint => L (Pi.single j 1) i) hlin
          change (realFrameOfComplex (ActualNonlinearMetricPullback.jacobian F 0)).mulVec
              (Pi.single j 1) i =
            (EhR (FR 0) * realLorentzMatrix A).mulVec (Pi.single j 1) i at he
          rwa [lr4_mulVec_single_one, lr4_mulVec_single_one] at he
        have hM1_sig : LorentzWavePair.sigmaMatrix
            (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) =
            ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0)) := by
          let x := ψh (F 0)
          have hF0_sig : LorentzWavePair.sigma (F 0) = F 0 := by
            rw [hF0]; exact lr4_realToPoint_sigma _
          have hx_sig : LorentzWavePair.sigma x = x := by
            have hsx := lr4_sigma_mem_ball hball0
            have hφs : φh (LorentzWavePair.sigma x) = F 0 := by
              rw [(hball x hball0).2.2.2.2.2.1, hinv0, hF0_sig]
            have hpsi := (hball (LorentzWavePair.sigma x) hsx).2.2.1
            rw [hφs] at hpsi
            exact hpsi.symm
          have hJφ_s := lr4_jacobian_sigma (hball x hball0).1
            (by rw [hx_sig]; exact (hball x hball0).1)
            (by
              filter_upwards [Metric.isOpen_ball.mem_nhds hball0] with y hy
              exact (hball y hy).2.2.2.2.2.1)
          rw [hx_sig] at hJφ_s
          rw [LorentzWavePair.sigmaMatrix_mul, hJφ_s.symm,
            ← (hball x hball0).2.2.2.2.2.2, hx_sig]
        have hM_sig : LorentzWavePair.sigmaMatrix
            ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix A) =
            (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix A := by
          rw [LorentzWavePair.sigmaMatrix_mul, hM1_sig, lr4_vectorMatrix_sigmaMatrix_of_real hA]
        have hM_rf : realFrameOfComplex
            ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix A) = EhR (FR 0) * realLorentzMatrix A := by
          rw [lr4_realFrameOfComplex_mul hBasic hM1_sig (lr4_vectorMatrix_sigmaMatrix_of_real hA),
            hEhR_eq (FR 0) hFR0_U, ← hF0]
          rfl
        have hJ_C_eq : ActualNonlinearMetricPullback.jacobian F 0 =
            (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
              FullSpinGroup.vectorMatrix A := by
          have h1 := lr4_ofReal_realFrameOfComplex hrf.2.2.2
          have h2 := lr4_ofReal_realFrameOfComplex hM_sig
          rw [hJ_real_eq, ← hM_rf, ← h2] at h1
          calc
            ActualNonlinearMetricPullback.jacobian F 0
              = (physFrameMatrix * physFrameInvMatrix) *
                  ActualNonlinearMetricPullback.jacobian F 0 *
                  (physFrameMatrix * physFrameInvMatrix) := by rw [hBasic.1.1]; simp
            _ = physFrameMatrix * (physFrameInvMatrix *
                  ActualNonlinearMetricPullback.jacobian F 0 * physFrameMatrix) *
                  physFrameInvMatrix := by simp only [Matrix.mul_assoc]
            _ = physFrameMatrix * (physFrameInvMatrix *
                  ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
                    FullSpinGroup.vectorMatrix A) * physFrameMatrix) * physFrameInvMatrix := by
                  rw [h1]
            _ = (physFrameMatrix * physFrameInvMatrix) *
                  ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
                    FullSpinGroup.vectorMatrix A) * (physFrameMatrix * physFrameInvMatrix) := by
                  simp only [Matrix.mul_assoc]
            _ = (ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
                  FullSpinGroup.vectorMatrix A := by rw [hBasic.1.1]; simp
        have hF_d : HasFDerivAt F
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) *
              Eh (ψh (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
          rw [← hJ_C_eq]
          have hlin : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F 0)).toContinuousLinearMap =
              fderiv ℂ F 0 := by
            apply ContinuousLinearMap.ext
            intro v
            exact LinearMap.toMatrix'_mulVec (fderiv ℂ F 0).toLinearMap v
          rw [hlin]
          exact hF_ana.differentiableAt.hasFDerivAt
        have hH_comp_F0 : ∀ᶠ v in 𝓝 (FR 0), ∀ i j,
            toPhysMetric h (ofRealVec v) i j = (hR v i j : ℂ) := by
          have hc := hcomp_ball (realifyMap ψh (FR 0)) hFR0_U.1
          rwa [hFR0_U.2] at hc
        have hF_pb := (lr4_pullback_real_iff hBasic hgC
          hF_ana hF_sig hF_rf.symm (hH_ana_of_ball (F 0) hball0 hinv0) hH_comp_F0).mp hFR_pb
        exact ⟨F, ⟨hF_ana, hball0, hinv0, hF_d, hF_pb⟩, hF_sig, hF0, hF_rf⟩
      have hfwd : ∀ p : Point × FullSpinGroup.Spin,
          p.1 ∈ Metric.ball (0 : Point) ρh →
          LorentzWavePair.sigma p.1 = p.1 →
          IsRealLorentzSpin p.2 →
          IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g) →
          ∃ FR : RealPoint → RealPoint,
            IsRealPhysicalSpinIsometry gR hR U_hR EhR FR p.2 ∧
            FR 0 = realifyMap φh (pointToReal p.1) ∧
            ∀ FR' : RealPoint → RealPoint,
              IsRealPhysicalSpinIsometry gR hR U_hR EhR FR' p.2 →
              FR' 0 = realifyMap φh (pointToReal p.1) →
              RealPhysicalSpinArrowGermEq (FR', p.2) (FR, p.2) := by
        intro p hp1 hp_sig hpA hsrc
        obtain ⟨F, hGF, hF0, hF_uniq⟩ := hGen2.1 p hp1 hsrc
        have hF0_sig : LorentzWavePair.sigma (F 0) = F 0 := by
          rw [hF0, ← (hball p.1 hp1).2.2.2.2.2.1, hp_sig]
        have hFR := hC_to_R F p.2 hGF hF0_sig hpA
        have hFR0 : realifyMap F 0 = realifyMap φh (pointToReal p.1) := by
          change pointToReal (F (realToPoint 0)) = pointToReal (φh (realToPoint (pointToReal p.1)))
          rw [lr4_realToPoint_zero, hF0, lr4_realToPoint_pointToReal hp_sig]
        refine ⟨realifyMap F, hFR, hFR0, ?_⟩
        intro FR' hFR' hFR'0
        obtain ⟨F', hGF', _, hF'0, hF'rf⟩ := hR_to_C FR' p.2 hFR'
        have hF'0_eq : F' 0 = φh p.1 := by
          rw [hF'0, hFR'0]
          change realToPoint (pointToReal (φh (realToPoint (pointToReal p.1)))) = φh p.1
          rw [lr4_realToPoint_pointToReal hp_sig]
          have hφ_sig : LorentzWavePair.sigma (φh p.1) = φh p.1 := by
            rw [← (hball p.1 hp1).2.2.2.2.2.1, hp_sig]
          exact lr4_realToPoint_pointToReal hφ_sig
        have hgerm := hF_uniq F' hGF'.1 hGF'.2.1 hGF'.2.2.1 hGF'.2.2.2.1 hGF'.2.2.2.2 hF'0_eq
        refine ⟨?_, rfl⟩
        have hrf_eq : realifyMap F' =ᶠ[𝓝 (0 : RealPoint)] realifyMap F := by
          have hcont : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
          have hev := hcont.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hgerm.1)
          filter_upwards [hev] with u hu
          change pointToReal (F' (realToPoint u)) = pointToReal (F (realToPoint u))
          rw [hu]
        exact hF'rf.symm.trans hrf_eq
      have hbwd : ∀ (FR : RealPoint → RealPoint) (A : FullSpinGroup.Spin),
          IsRealPhysicalSpinIsometry gR hR U_hR EhR FR A →
          ∃! p : Point × FullSpinGroup.Spin,
            p.1 ∈ Metric.ball (0 : Point) ρh ∧
            LorentzWavePair.sigma p.1 = p.1 ∧
            IsRealLorentzSpin p.2 ∧
            IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g) ∧
            FR 0 = realifyMap φh (pointToReal p.1) ∧ p.2 = A := by
        intro FR A hRiso
        obtain ⟨F, hGF, _, hF0, _⟩ := hR_to_C FR A hRiso
        have hF0_sig : LorentzWavePair.sigma (F 0) = F 0 := by
          rw [hF0]; exact lr4_realToPoint_sigma _
        obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hp_uniq⟩ :=
          hGen2.2.1 F A hGF.1 hGF.2.1 hGF.2.2.1 hGF.2.2.2.1 hGF.2.2.2.2
        have hp_sig : LorentzWavePair.sigma p.1 = p.1 := by
          have hφs : φh (LorentzWavePair.sigma p.1) = F 0 := by
            rw [(hball p.1 hp1).2.2.2.2.2.1, ← hp3, hF0_sig]
          have hpsi := (hball (LorentzWavePair.sigma p.1) (lr4_sigma_mem_ball hp1)).2.2.1
          rw [hφs, hp3, (hball p.1 hp1).2.2.1] at hpsi
          exact hpsi.symm
        have hFR0 : FR 0 = realifyMap φh (pointToReal p.1) := by
          change FR 0 = pointToReal (φh (realToPoint (pointToReal p.1)))
          rw [lr4_realToPoint_pointToReal hp_sig, ← hp3, hF0, lr4_pointToReal_realToPoint]
        refine ⟨p, ⟨hp1, hp_sig, by rw [hp4]; exact hRiso.1, hp2, hFR0, hp4⟩, ?_⟩
        intro p' ⟨hp'1, hp'_sig, _, hp'2, hp'3, hp'4⟩
        apply hp_uniq p'
        refine ⟨hp'1, hp'2, ?_, hp'4⟩
        rw [hF0, hp'3]
        change realToPoint (pointToReal (φh (realToPoint (pointToReal p'.1)))) = φh p'.1
        rw [lr4_realToPoint_pointToReal hp'_sig]
        have hφ_sig : LorentzWavePair.sigma (φh p'.1) = φh p'.1 := by
          rw [← (hball p'.1 hp'1).2.2.2.2.2.1, hp'_sig]
        exact lr4_realToPoint_pointToReal hφ_sig
      refine ⟨hfwd, hbwd, ?_⟩
      let SrcR := {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρh ∧
        LorentzWavePair.sigma p.1 = p.1 ∧
        IsRealLorentzSpin p.2 ∧
        IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g)}
      let HomR := {q : (RealPoint → RealPoint) × FullSpinGroup.Spin //
        IsRealPhysicalSpinIsometry gR hR U_hR EhR q.1 q.2}
      let QHomR := Quot (fun q₁ q₂ : HomR => RealPhysicalSpinArrowGermEq q₁.1 q₂.1)
      let toFun : SrcR → QHomR := fun p =>
        let h := hfwd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        Quot.mk _ ⟨(Classical.choose h, p.1.2), (Classical.choose_spec h).1⟩
      let invFunRaw : HomR → SrcR := fun q =>
        ⟨(realToPoint (realifyMap ψh (q.1.1 0)), q.1.2), by
          obtain ⟨p, hp, _⟩ := hbwd q.1.1 q.1.2 q.2
          have h1 : realToPoint (realifyMap ψh (q.1.1 0)) = p.1 := by
            rw [hp.2.2.2.2.1]
            have hφp : realToPoint (realifyMap φh (pointToReal p.1)) = φh p.1 := by
              change realToPoint (pointToReal (φh (realToPoint (pointToReal p.1)))) = φh p.1
              rw [lr4_realToPoint_pointToReal hp.2.1]
              have hφs : LorentzWavePair.sigma (φh p.1) = φh p.1 := by
                rw [← (hball p.1 hp.1).2.2.2.2.2.1, hp.2.1]
              exact lr4_realToPoint_pointToReal hφs
            change realToPoint (pointToReal (ψh (realToPoint (realifyMap φh (pointToReal p.1))))) = p.1
            rw [hφp, (hball p.1 hp.1).2.2.1, lr4_realToPoint_pointToReal hp.2.1]
          rw [h1, ← hp.2.2.2.2.2]
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩⟩
      let invFun : QHomR → SrcR :=
        Quot.lift invFunRaw (fun q₁ q₂ hrel => by
          apply Subtype.ext
          apply Prod.ext
          · change realToPoint (realifyMap ψh (q₁.1.1 0)) = realToPoint (realifyMap ψh (q₂.1.1 0))
            rw [hrel.1.self_of_nhds]
          · exact hrel.2)
      refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }, fun _ => rfl⟩
      · intro p
        apply Subtype.ext
        apply Prod.ext
        · change realToPoint (realifyMap ψh
              ((Classical.choose (hfwd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) 0)) = p.1.1
          rw [(Classical.choose_spec (hfwd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)).2.1]
          have hφp : realToPoint (realifyMap φh (pointToReal p.1.1)) = φh p.1.1 := by
            change realToPoint (pointToReal (φh (realToPoint (pointToReal p.1.1)))) = φh p.1.1
            rw [lr4_realToPoint_pointToReal p.2.2.1]
            have hφs : LorentzWavePair.sigma (φh p.1.1) = φh p.1.1 := by
              rw [← (hball p.1.1 p.2.1).2.2.2.2.2.1, p.2.2.1]
            exact lr4_realToPoint_pointToReal hφs
          change realToPoint (pointToReal (ψh (realToPoint (realifyMap φh (pointToReal p.1.1))))) =
            p.1.1
          rw [hφp, (hball p.1.1 p.2.1).2.2.1, lr4_realToPoint_pointToReal p.2.2.1]
        · rfl
      · intro q
        refine Quot.inductionOn q fun q₀ => ?_
        apply Quot.sound
        let p := invFunRaw q₀
        have hspec := Classical.choose_spec (hfwd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        have hq0_eq : q₀.1.1 0 = realifyMap φh (pointToReal p.1.1) := by
          change q₀.1.1 0 = realifyMap φh (pointToReal (realToPoint (realifyMap ψh (q₀.1.1 0))))
          rw [lr4_pointToReal_realToPoint, q₀.2.2.2.1.2]
        have hrel := hspec.2.2 q₀.1.1 q₀.2 hq0_eq
        exact ⟨hrel.1.symm, hrel.2.symm⟩
    -- (4c) Nontrivial central real spin arrow on arbitrary real Lorentz Einstein germ
    · intro Λ hR h _ _ hN ρh Eh φh ψh hNorm _ hRad
        hφ_ana hφ_0 hφ_d _ hψ_0 _ hball_sig
      dsimp only
      let U_hR : Set RealPoint :=
        {u : RealPoint | realifyMap ψh u ∈ realBall ρh ∧ realifyMap φh (realifyMap ψh u) = u}
      let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
        fun u => realJacobian (realifyMap φh) (realifyMap ψh u) *
          realFrameOfComplex (Eh (realToPoint (realifyMap ψh u)))
      have h0_U : (0 : RealPoint) ∈ U_hR := by
        have hψ0 : realifyMap ψh 0 = 0 := by
          rw [realifyMap, lr4_realToPoint_zero, hψ_0, lr4_pointToReal_zero]
        have hφ0 : realifyMap φh 0 = 0 := by
          rw [realifyMap, lr4_realToPoint_zero, hφ_0, lr4_pointToReal_zero]
        refine ⟨?_, by rw [hψ0, hφ0]⟩
        change realToPoint (realifyMap ψh 0) ∈ Metric.ball (0 : Point) ρh
        rw [hψ0, lr4_realToPoint_zero]
        exact Metric.mem_ball_self hNorm.1
      have hEhR0 : EhR 0 = 1 := by
        have hψ0 : realifyMap ψh 0 = 0 := by
          rw [realifyMap, lr4_realToPoint_zero, hψ_0, lr4_pointToReal_zero]
        have hrf := lr4_hasFDerivAt_realify_zero hBasic hφ_ana
          (by
            filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with y hy
            exact (hball_sig y hy).1)
        have hJ0 : ActualNonlinearMetricPullback.jacobian φh 0 = 1 := by
          unfold ActualNonlinearMetricPullback.jacobian
          rw [hφ_d.fderiv]
          exact LinearMap.toMatrix'_id
        have hJφR : realJacobian (realifyMap φh) 0 = 1 := by
          unfold realJacobian
          rw [hrf.2.2.1.fderiv, hJ0, lr4_realFrameOfComplex_one hBasic]
          exact lr4_toMatrix'_toLin' _
        change realJacobian (realifyMap φh) (realifyMap ψh 0) *
            realFrameOfComplex (Eh (realToPoint (realifyMap ψh 0))) = 1
        rw [hψ0, hJφR, lr4_realToPoint_zero, hRad.1, lr4_realFrameOfComplex_one hBasic, Matrix.mul_one]
      have hpb_id : realPullback id hR =ᶠ[𝓝 (0 : RealPoint)] hR := by
        refine Eventually.of_forall fun u => ?_
        unfold realPullback realJacobian
        rw [fderiv_id]
        change (LinearMap.toMatrix' (LinearMap.id : RealPoint →ₗ[ℝ] RealPoint))ᵀ *
            hR u * LinearMap.toMatrix' (LinearMap.id : RealPoint →ₗ[ℝ] RealPoint) = hR u
        rw [LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hL1 : realLorentzMatrix 1 = 1 := by
        unfold realLorentzMatrix; rw [FullSpinGroup.vectorMatrix_one]
        exact lr4_realFrameOfComplex_one hBasic
      have hLc : realLorentzMatrix FullSpinGroup.central = 1 := by
        unfold realLorentzMatrix; rw [FullSpinGroup.vectorMatrix_central]
        exact lr4_realFrameOfComplex_one hBasic
      refine ⟨⟨FullSpinLorentz.conjugateFactor_one.symm, analyticAt_id, h0_U, ?_, hpb_id⟩,
        ⟨FullSpinLorentz.conjugateFactor_minusIdentity.symm, analyticAt_id, h0_U, ?_, hpb_id⟩,
        (hRead.2.2.2.1 (Λ : ℂ) (germRecordPair (Λ : ℂ) h)).2, ?_⟩
      · change HasFDerivAt id (Matrix.toLin' (EhR 0 * realLorentzMatrix 1)).toContinuousLinearMap 0
        rw [hEhR0, hL1, Matrix.mul_one, lr4_toCLM_one]
        exact hasFDerivAt_id (0 : RealPoint)
      · change HasFDerivAt id
          (Matrix.toLin' (EhR 0 * realLorentzMatrix FullSpinGroup.central)).toContinuousLinearMap 0
        rw [hEhR0, hLc, Matrix.mul_one, lr4_toCLM_one]
        exact hasFDerivAt_id (0 : RealPoint)
      · intro hEq
        exact FullSpinGroup.central_ne_one hEq.2
  -- Part (5a): Real small-ball composition in normal charts
  · intro Λ h g₁ ρh ρ₁ Eh E₁ Ξ₁ A hNormH hRealH hRadH hNorm1 hReal1 hRad1 hA hΞ₁0_sig hΞ₁
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hComp₀⟩ :=
      hGrp.2.2.1 (Λ : ℂ) h g₁ ρh ρ₁ Eh E₁ Ξ₁ A hNormH hRadH hNorm1 hRad1 hΞ₁
    have hEh_ball := lr4_radialFrame_sigma hConj hGen hNormH hRealH hRadH
    have hH_ball := lr4_ball_sigma_metric hConj hNormH hRealH
    have hMarkH : IsMarkedEinsteinGerm (Λ : ℂ) h := lr4_mark_of_normal hNormH
    have hMark1 : IsMarkedEinsteinGerm (Λ : ℂ) g₁ := lr4_mark_of_normal hNorm1
    have hΞ₁_sig_ev : ∀ᶠ x in 𝓝 (0 : Point),
        Ξ₁ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (Ξ₁ x) := by
      refine lr4_sigma_equiv_of_real_isometry hConj hGen hMark1 hMarkH hReal1 hRealH
        hNormH hRadH analyticAt_id rfl (hasFDerivAt_id 0) analyticAt_id rfl (hasFDerivAt_id 0)
        EventuallyEq.rfl EventuallyEq.rfl ?_ hΞ₁.1 hΞ₁.2.1 rfl ?_ hΞ₁.2.2.2 hΞ₁0_sig hA
      · intro x hx
        exact ⟨analyticAt_id, analyticAt_id, rfl, lr4_pullback_id h x, lr4_pullback_id h x,
          rfl, hEh_ball x hx⟩
      · rw [lr4_jacobian_id, Matrix.one_mul]; exact hΞ₁.2.2.1
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hΞ₁_sig_ev
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    refine ⟨δ, hδ_pos, (min_le_left _ _).trans hδ₀_le, ?_⟩
    intro g₂ ρ₂ Ξ₂ B hNorm2 hReal2 hB hΞ₂0_sig hΞ₂ hΞ₂0_ball
    obtain ⟨p, ⟨hpComp, hp1, hpIso, hpSrc⟩, _⟩ :=
      hComp₀ g₂ ρ₂ Ξ₂ B hNorm2 hΞ₂ (Metric.ball_subset_ball (min_le_left _ _) hΞ₂0_ball)
    have hDS_real : LorentzWavePair.sigma p.1 = p.1 ∧ IsRealLorentzSpin p.2 := by
      rcases hpComp with ⟨K, hDS, hp2⟩
      have hAb : LorentzWavePair.sigma (FullSpinGroup.vectorAction A (Ξ₂ 0)) =
          FullSpinGroup.vectorAction A (Ξ₂ 0) := by
        rcases (lr4_isRealLorentzSpin_iff_lorentz A).mp hA with ⟨u, rfl⟩
        rw [FullSpinLorentz.lorentz_sigma, hΞ₂0_sig]
      have hDS' := lr4_doubleShift_conj hConj hGen hSpin hNormH hRealH hRadH hDS
      rw [hΞ₁0_sig, hAb] at hDS'
      have hu := (hSpin.2.2.2.2.2.1 (Λ : ℂ) h ρh Eh hNormH hRadH).1 _ _ _ _ _ _ hDS' hDS
      have hK : IsRealLorentzSpin K := (lr4_isRealLorentzSpin_iff_spinConj K).mpr hu.2
      refine ⟨hu.1, ?_⟩
      rw [hp2]
      change (K.2 * A.2) * B.2 = FullSpinLorentz.conjugateFactor ((K.1 * A.1) * B.1)
      rw [FullSpinLorentz.conjugateFactor_mul, FullSpinLorentz.conjugateFactor_mul, hK, hA, hB]
    have hMark2 : IsMarkedEinsteinGerm (Λ : ℂ) g₂ := lr4_mark_of_normal hNorm2
    have hE1_ball := lr4_radialFrame_sigma hConj hGen hNorm1 hReal1 hRad1
    have hΞ₂_sig_ev : ∀ᶠ x in 𝓝 (0 : Point),
        Ξ₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (Ξ₂ x) := by
      refine lr4_sigma_equiv_of_real_isometry hConj hGen hMark2 hMark1 hReal2 hReal1
        hNorm1 hRad1 analyticAt_id rfl (hasFDerivAt_id 0) analyticAt_id rfl (hasFDerivAt_id 0)
        EventuallyEq.rfl EventuallyEq.rfl ?_ hΞ₂.1 hΞ₂.2.1 rfl ?_ hΞ₂.2.2.2 hΞ₂0_sig hB
      · intro x hx
        exact ⟨analyticAt_id, analyticAt_id, rfl, lr4_pullback_id g₁ x, lr4_pullback_id g₁ x,
          rfl, hE1_ball x hx⟩
      · rw [lr4_jacobian_id, Matrix.one_mul]; exact hΞ₂.2.2.1
    have hcomp_sig_ev : ∀ᶠ x in 𝓝 (0 : Point),
        Ξ₁ (Ξ₂ (LorentzWavePair.sigma x)) = LorentzWavePair.sigma (Ξ₁ (Ξ₂ x)) := by
      have hΞ₂_in : ∀ᶠ x in 𝓝 (0 : Point), Ξ₂ x ∈ Metric.ball (0 : Point) δ₁ :=
        hΞ₂.1.continuousAt.tendsto.eventually
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right _ _) hΞ₂0_ball))
      filter_upwards [hΞ₂_sig_ev, hΞ₂_in] with x hx1 hx2
      rw [hx1]
      exact hδ₁_sub hx2
    have hrf := lr4_hasFDerivAt_realify_zero hBasic hpIso.1 hcomp_sig_ev
    have hrf_comp_eq : (fun u => realifyMap Ξ₁ (realifyMap Ξ₂ u)) =ᶠ[𝓝 (0 : RealPoint)]
        realifyMap (fun y => Ξ₁ (Ξ₂ y)) := by
      have hrf2 := lr4_hasFDerivAt_realify_zero hBasic hΞ₂.1 hΞ₂_sig_ev
      filter_upwards [hrf2.2.1] with u hu
      change pointToReal (Ξ₁ (realToPoint (realifyMap Ξ₂ u))) =
        pointToReal (Ξ₁ (Ξ₂ (realToPoint u)))
      rw [← hu]
    have hcomp0 : realToPoint (realifyMap Ξ₁ (realifyMap Ξ₂ 0)) = Ξ₁ (Ξ₂ 0) := by
      have h0 : realifyMap Ξ₁ (realifyMap Ξ₂ 0) = realifyMap (fun y => Ξ₁ (Ξ₂ y)) 0 :=
        hrf_comp_eq.self_of_nhds
      rw [h0]
      change realToPoint (pointToReal (Ξ₁ (Ξ₂ (realToPoint 0)))) = Ξ₁ (Ξ₂ 0)
      rw [lr4_realToPoint_zero, ← hp1]
      exact lr4_realToPoint_pointToReal hDS_real.1
    have hH_comp_ball : ∀ᶠ v in 𝓝 (realifyMap Ξ₁ (realifyMap Ξ₂ 0)), ∀ i j,
        toPhysMetric h (ofRealVec v) i j = (restrictToRealMetric h v i j : ℂ) := by
      have hv0 : realToPoint (realifyMap Ξ₁ (realifyMap Ξ₂ 0)) ∈ Metric.ball (0 : Point) ρh := by
        rw [hcomp0]; exact hpIso.2.1
      have hopen : IsOpen (realBall ρh) :=
        Metric.isOpen_ball.preimage lr4_realToPoint_continuous
      filter_upwards [hopen.mem_nhds hv0] with v hv i j
      have hhv_sig : LorentzWavePair.sigmaMatrix (h (realToPoint v)) = h (realToPoint v) := by
        rw [← hH_ball (realToPoint v) hv, lr4_realToPoint_sigma]
      exact congrFun (congrFun (lr4_toPhysMetric_of_sigma_real hBasic hhv_sig) i) j
    have hJcomp : ActualNonlinearMetricPullback.jacobian (fun y => Ξ₁ (Ξ₂ y)) 0 =
        Eh (Ξ₁ (Ξ₂ 0)) * FullSpinGroup.vectorMatrix p.2 := by
      unfold ActualNonlinearMetricPullback.jacobian
      rw [hpIso.2.2.1.fderiv]
      exact lr4_toMatrix'_toLin' _
    have hRealIso : IsRealPhysicalSpinIsometry (restrictToRealMetric g₂) (restrictToRealMetric h)
        (realBall ρh) (fun u => realFrameOfComplex (Eh (realToPoint u)))
        (fun u => realifyMap Ξ₁ (realifyMap Ξ₂ u)) p.2 := by
      refine ⟨hDS_real.2, hrf.1.congr hrf_comp_eq.symm, ?_, ?_, ?_⟩
      · change realToPoint (realifyMap Ξ₁ (realifyMap Ξ₂ 0)) ∈ Metric.ball (0 : Point) ρh
        rw [hcomp0]; exact hpIso.2.1
      · have hfd := hrf.2.2.1.congr_of_eventuallyEq hrf_comp_eq
        rw [hJcomp] at hfd
        have hEh_sig : LorentzWavePair.sigmaMatrix (Eh (Ξ₁ (Ξ₂ 0))) = Eh (Ξ₁ (Ξ₂ 0)) := by
          rw [← hEh_ball (Ξ₁ (Ξ₂ 0)) hpIso.2.1, ← hp1, hDS_real.1]
        rw [lr4_realFrameOfComplex_mul hBasic hEh_sig
          (lr4_vectorMatrix_sigmaMatrix_of_real hDS_real.2)] at hfd
        dsimp only
        unfold realLorentzMatrix
        rw [hcomp0]
        exact hfd
      · exact (lr4_pullback_real_iff hBasic (hBridge.2.1 Λ g₂ hMark2 hReal2).2
          hpIso.1 hcomp_sig_ev hrf_comp_eq (hNormH.2.2 (Ξ₁ (Ξ₂ 0)) hpIso.2.1).1
          hH_comp_ball).mpr hpIso.2.2.2
    refine ⟨p, ⟨hpComp, hDS_real.1, hDS_real.2, hp1, hRealIso, hpSrc⟩, ?_⟩
    intro p' ⟨h1, _, _, _, _, _⟩
    have hu := (hGrp.1 (Λ : ℂ) h ρh Eh hNormH hRadH).1 _ _ _ _ p'.1 p'.2 p.1 p.2 h1 hpComp
    exact Prod.ext hu.1 hu.2
  -- Part (5b): Unconditional small-ball real metric inverse in normal charts
  · intro Λ h ρh Eh A hNormH hRealH hRadH hA
    obtain ⟨δ, hδ_pos, hδ_le, _, hInv⟩ := hGen.2.2.2 (Λ : ℂ) h ρh Eh A hNormH hRadH
    have hEh_ball := lr4_radialFrame_sigma hConj hGen hNormH hRealH hRadH
    have hMarkH : IsMarkedEinsteinGerm (Λ : ℂ) h := lr4_mark_of_normal hNormH
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    intro g ρg Eg Ξ hNormG hRealG hRadG hΞ hΞ0_sig hΞ0_δ hinv_ball
    obtain ⟨Ξ₀, Ψ, hGerm, hΞ₀_iso, _, hΨ_iso, _, hΨ0, hΞ₀Ψ, hΨΞ₀, _, _⟩ :=
      hInv g ρg Eg Ξ hNormG hRadG hΞ hΞ0_δ hinv_ball
    have hMarkG : IsMarkedEinsteinGerm (Λ : ℂ) g := lr4_mark_of_normal hNormG
    have hEg_ball := lr4_radialFrame_sigma hConj hGen hNormG hRealG hRadG
    have hΞ₀0_sig : LorentzWavePair.sigma (Ξ₀ 0) = Ξ₀ 0 := by
      have h0 : Ξ 0 = Ξ₀ 0 := hGerm.1.self_of_nhds
      rw [← h0]; exact hΞ0_sig
    have hAinv : IsRealLorentzSpin A⁻¹ := by
      change A.2⁻¹ = FullSpinLorentz.conjugateFactor A.1⁻¹
      rw [OriginalSpinInvolution.conjugateFactor_inv, hA]
    have hΨ0_sig : LorentzWavePair.sigma (Ψ 0) = Ψ 0 := by
      rw [hΨ0]
      change LorentzWavePair.sigma (-(FullSpinGroup.vectorAction A⁻¹ (Ξ 0))) =
        -(FullSpinGroup.vectorAction A⁻¹ (Ξ 0))
      rw [lr4_sigma_neg]
      congr 1
      rcases (lr4_isRealLorentzSpin_iff_lorentz A⁻¹).mp hAinv with ⟨u, hu⟩
      rw [hu, FullSpinLorentz.lorentz_sigma, hΞ0_sig]
    have hΞ₀_sig : ∀ᶠ x in 𝓝 (0 : Point),
        Ξ₀ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (Ξ₀ x) := by
      refine lr4_sigma_equiv_of_real_isometry hConj hGen hMarkG hMarkH hRealG hRealH
        hNormH hRadH analyticAt_id rfl (hasFDerivAt_id 0) analyticAt_id rfl (hasFDerivAt_id 0)
        EventuallyEq.rfl EventuallyEq.rfl ?_ hΞ₀_iso.1 hΞ₀_iso.2.1 rfl ?_ hΞ₀_iso.2.2.2 hΞ₀0_sig hA
      · intro x hx
        exact ⟨analyticAt_id, analyticAt_id, rfl, lr4_pullback_id h x, lr4_pullback_id h x,
          rfl, hEh_ball x hx⟩
      · rw [lr4_jacobian_id, Matrix.one_mul]; exact hΞ₀_iso.2.2.1
    have hΨ_sig : ∀ᶠ x in 𝓝 (0 : Point),
        Ψ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (Ψ x) := by
      refine lr4_sigma_equiv_of_real_isometry hConj hGen hMarkH hMarkG hRealH hRealG
        hNormG hRadG analyticAt_id rfl (hasFDerivAt_id 0) analyticAt_id rfl (hasFDerivAt_id 0)
        EventuallyEq.rfl EventuallyEq.rfl ?_ hΨ_iso.1 hΨ_iso.2.1 rfl ?_ hΨ_iso.2.2.2 hΨ0_sig hAinv
      · intro x hx
        exact ⟨analyticAt_id, analyticAt_id, rfl, lr4_pullback_id g x, lr4_pullback_id g x,
          rfl, hEg_ball x hx⟩
      · rw [lr4_jacobian_id, Matrix.one_mul]; exact hΨ_iso.2.2.1
    have hrfΞ₀ := lr4_hasFDerivAt_realify_zero hBasic hΞ₀_iso.1 hΞ₀_sig
    have hrfΨ := lr4_hasFDerivAt_realify_zero hBasic hΨ_iso.1 hΨ_sig
    have htoRealIso : ∀ (m₁ m₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ)
        (F : Point → Point) (B : FullSpinGroup.Spin),
        IsMarkedEinsteinGerm (Λ : ℂ) m₁ → IsLorentzRealGerm m₁ →
        IsMarkedNormalEinsteinOn (Λ : ℂ) m₂ ρ₂ → IsLorentzRealGerm m₂ → IsRadialFrameOn m₂ ρ₂ E₂ →
        IsRealLorentzSpin B →
        IsPhysicalSpinIsometry m₁ m₂ ρ₂ E₂ F B →
        (∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) →
        IsRealPhysicalSpinIsometry (restrictToRealMetric m₁) (restrictToRealMetric m₂)
          (realBall ρ₂) (fun u => realFrameOfComplex (E₂ (realToPoint u))) (realifyMap F) B := by
      intro m₁ m₂ ρ₂ E₂ F B hm1 hm1R hm2N hm2R hm2Rad hB' hFiso hFsig
      have hrfF := lr4_hasFDerivAt_realify_zero hBasic hFiso.1 hFsig
      have hF0s : LorentzWavePair.sigma (F 0) = F 0 := by
        have hs := hFsig.self_of_nhds; rw [lr4_sigma_zero] at hs; exact hs.symm
      have hF0pt : realToPoint (realifyMap F 0) = F 0 := by
        change realToPoint (pointToReal (F (realToPoint 0))) = F 0
        rw [lr4_realToPoint_zero]; exact lr4_realToPoint_pointToReal hF0s
      have hE2_ball := lr4_radialFrame_sigma hConj hGen hm2N hm2R hm2Rad
      have hm2_ball := lr4_ball_sigma_metric hConj hm2N hm2R
      have hJF : ActualNonlinearMetricPullback.jacobian F 0 =
          E₂ (F 0) * FullSpinGroup.vectorMatrix B := by
        unfold ActualNonlinearMetricPullback.jacobian
        rw [hFiso.2.2.1.fderiv]
        exact lr4_toMatrix'_toLin' _
      have hE2s : LorentzWavePair.sigmaMatrix (E₂ (F 0)) = E₂ (F 0) := by
        rw [← hE2_ball (F 0) hFiso.2.1, hF0s]
      have hcomp_m2 : ∀ᶠ v in 𝓝 (realifyMap F 0), ∀ i j,
          toPhysMetric m₂ (ofRealVec v) i j = (restrictToRealMetric m₂ v i j : ℂ) := by
        have hv0 : realToPoint (realifyMap F 0) ∈ Metric.ball (0 : Point) ρ₂ := by
          rw [hF0pt]; exact hFiso.2.1
        have hopen : IsOpen (realBall ρ₂) := Metric.isOpen_ball.preimage lr4_realToPoint_continuous
        filter_upwards [hopen.mem_nhds hv0] with v hv i j
        have hms : LorentzWavePair.sigmaMatrix (m₂ (realToPoint v)) = m₂ (realToPoint v) := by
          rw [← hm2_ball (realToPoint v) hv, lr4_realToPoint_sigma]
        exact congrFun (congrFun (lr4_toPhysMetric_of_sigma_real hBasic hms) i) j
      refine ⟨hB', hrfF.1,
        by change realToPoint (realifyMap F 0) ∈ Metric.ball (0 : Point) ρ₂; rw [hF0pt]; exact hFiso.2.1,
        ?_, ?_⟩
      · have hfd := hrfF.2.2.1
        rw [hJF, lr4_realFrameOfComplex_mul hBasic hE2s
          (lr4_vectorMatrix_sigmaMatrix_of_real hB')] at hfd
        dsimp only
        unfold realLorentzMatrix
        rw [hF0pt]
        exact hfd
      · exact (lr4_pullback_real_iff hBasic (hBridge.2.1 Λ m₁ hm1 hm1R).2
          hFiso.1 hFsig EventuallyEq.rfl (hm2N.2.2 (F 0) hFiso.2.1).1 hcomp_m2).mpr hFiso.2.2.2
    refine ⟨realifyMap Ξ₀, realifyMap Ψ, ?_,
      htoRealIso g h ρh Eh Ξ₀ A hMarkG hRealG hNormH hRealH hRadH hA hΞ₀_iso hΞ₀_sig,
      htoRealIso h g ρg Eg Ψ A⁻¹ hMarkH hRealH hNormG hRealG hRadG hAinv hΨ_iso hΨ_sig,
      by rw [realifyMap, lr4_realToPoint_zero, hΨ0], ?_, ?_⟩
    · refine ⟨?_, rfl⟩
      have hcont : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
      have hev := hcont.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hGerm.1)
      filter_upwards [hev] with u hu
      change pointToReal (Ξ (realToPoint u)) = pointToReal (Ξ₀ (realToPoint u))
      rw [hu]
    · have hcont : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
      have hev := hcont.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hΞ₀Ψ)
      filter_upwards [hrfΨ.2.1, hev] with u hu1 hu2
      change pointToReal (Ξ₀ (realToPoint (realifyMap Ψ u))) = u
      have hu2' : Ξ₀ (Ψ (realToPoint u)) = realToPoint u := hu2
      rw [← hu1, hu2', lr4_pointToReal_realToPoint]
    · have hcont : ContinuousAt realToPoint 0 := lr4_realToPoint_continuous.continuousAt
      have hev := hcont.tendsto.eventually (by rw [lr4_realToPoint_zero]; exact hΨΞ₀)
      filter_upwards [hrfΞ₀.2.1, hev] with u hu1 hu2
      change pointToReal (Ψ (realToPoint (realifyMap Ξ₀ u))) = u
      have hu2' : Ψ (Ξ₀ (realToPoint u)) = realToPoint u := hu2
      rw [← hu1, hu2', lr4_pointToReal_realToPoint]

end ProjectiveTwistorEinsteinGerms.Cards
