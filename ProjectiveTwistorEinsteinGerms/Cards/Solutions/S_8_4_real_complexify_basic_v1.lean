module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_complexify_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorGerm
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix ENNReal NNReal ComplexConjugate

private theorem physFrameMatrix_eq_toMatrix :
    physFrameMatrix = LinearMap.toMatrix' PhysicalFrame.complexFrameEquiv.toLinearMap := by
  ext a j
  change PhysicalFrame.frame j a = PhysicalFrame.coordinatesToPoint (Pi.single j (1 : ℂ)) a
  unfold PhysicalFrame.coordinatesToPoint
  simp [Pi.single_apply]

private theorem physFrame_inverses :
    physFrameMatrix * physFrameInvMatrix = 1 ∧ physFrameInvMatrix * physFrameMatrix = 1 := by
  rw [physFrameMatrix_eq_toMatrix, physFrameInvMatrix]
  constructor
  · rw [← LinearMap.toMatrix'_comp]
    have h : PhysicalFrame.complexFrameEquiv.toLinearMap.comp
        PhysicalFrame.complexFrameEquiv.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => PhysicalFrame.complexFrameEquiv.apply_symm_apply v
    rw [h, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have h : PhysicalFrame.complexFrameEquiv.symm.toLinearMap.comp
        PhysicalFrame.complexFrameEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => PhysicalFrame.complexFrameEquiv.symm_apply_apply v
    rw [h, LinearMap.toMatrix'_id]

private theorem minkowskiMatrix_eq_diagonal :
    minkowskiMatrix = Matrix.diagonal (![(1 : ℝ), -1, -1, -1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [minkowskiMatrix, Matrix.diagonal]

private theorem minkowskiMatrix_det : minkowskiMatrix.det = -1 := by
  rw [minkowskiMatrix_eq_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_four]

private theorem minkowskiMatrix_quad (v : RealPoint) :
    (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMatrix i j * v i * v j) =
      v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp only [Fin.sum_univ_four, minkowskiMatrix]
  norm_num
  ring

private theorem toPhysMetric_fixedTangent :
    physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix =
      fun i j => (minkowskiMatrix i j : ℂ) := by
  ext i j
  have hgram := PhysicalFrame.frame_gram i j
  change (∑ b : Index, (∑ a : Index, PhysicalFrame.frame i a * FixedTangent.metric a b) *
      PhysicalFrame.frame j b) = (minkowskiMatrix i j : ℂ)
  have hrew : (∑ b : Index, (∑ a : Index, PhysicalFrame.frame i a * FixedTangent.metric a b) *
      PhysicalFrame.frame j b) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * PhysicalFrame.frame i a * PhysicalFrame.frame j b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hrew]
  change PhysicalFrame.etaPair (PhysicalFrame.frame i) (PhysicalFrame.frame j) = _
  rw [hgram]
  fin_cases i <;> fin_cases j <;> norm_num [minkowskiMatrix]

private theorem toPhysMetric_sigmaMatrix (M : Matrix Index Index ℂ) :
    physFrameMatrixᵀ * LorentzWavePair.sigmaMatrix M * physFrameMatrix =
      conjMat (physFrameMatrixᵀ * M * physFrameMatrix) := by
  have hf (j : Fin 4) (a : Index) : conj (PhysicalFrame.frame j a.swap) = PhysicalFrame.frame j a :=
    congrFun (PhysicalFrame.frame_sigma j) a
  ext i j
  simp only [conjMat, Complex.star_def]
  change (∑ b : Index, (∑ a : Index, PhysicalFrame.frame i a *
      conj (M a.swap b.swap)) * PhysicalFrame.frame j b) =
    conj (∑ b : Index, (∑ a : Index, PhysicalFrame.frame i a * M a b) *
      PhysicalFrame.frame j b)
  rw [map_sum]
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_sum]
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp]
  have h1 : (∑ a : Index, PhysicalFrame.frame i a.swap * conj (M a b)) =
      ∑ a : Index, conj (PhysicalFrame.frame i a * M a b) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, ← hf i a.swap, Prod.swap_swap]
  have h2 : PhysicalFrame.frame j b.swap = conj (PhysicalFrame.frame j b) := by
    simpa only [Prod.swap_swap] using (hf j b.swap).symm
  change (∑ a : Index, PhysicalFrame.frame i a.swap * conj (M a.swap.swap b.swap.swap)) *
      PhysicalFrame.frame j b.swap = _
  simp only [Prod.swap_swap]
  rw [h1, h2]

private theorem isLorentzRealGerm_iff_phys (g : MetricField) :
    IsLorentzRealGerm g ↔
      ∀ᶠ y in 𝓝 (0 : PhysPoint), toPhysMetric g (conjVec y) = conjMat (toPhysMetric g y) := by
  have hP := physFrame_inverses
  have hc1 : Continuous PhysicalFrame.coordinatesToPoint :=
    PhysicalFrame.complexFrameEquiv.toLinearMap.continuous_of_finiteDimensional
  have h01 : PhysicalFrame.coordinatesToPoint 0 = 0 := map_zero PhysicalFrame.complexFrameEquiv
  have hT1 : Tendsto PhysicalFrame.coordinatesToPoint (𝓝 (0 : PhysPoint)) (𝓝 (0 : Point)) := by
    simpa only [h01] using (hc1.continuousAt (x := (0 : PhysPoint))).tendsto
  have hc2 : Continuous PhysicalFrame.pointToCoordinates :=
    PhysicalFrame.complexFrameEquiv.symm.toLinearMap.continuous_of_finiteDimensional
  have h02 : PhysicalFrame.pointToCoordinates 0 = 0 := map_zero PhysicalFrame.complexFrameEquiv.symm
  have hT2 : Tendsto PhysicalFrame.pointToCoordinates (𝓝 (0 : Point)) (𝓝 (0 : PhysPoint)) := by
    simpa only [h02] using (hc2.continuousAt (x := (0 : Point))).tendsto
  have hcv (y : PhysPoint) : conjVec y = fun j => conj (y j) := by
    funext j
    exact congrFun Complex.star_def (y j)
  constructor
  · intro hg
    filter_upwards [hT1.eventually hg] with y hy
    unfold toPhysMetric
    have hsig : PhysicalFrame.coordinatesToPoint (conjVec y) =
        LorentzWavePair.sigma (PhysicalFrame.coordinatesToPoint y) := by
      rw [hcv y, PhysicalFrame.coordinates_sigma]
    rw [hsig, hy, toPhysMetric_sigmaMatrix]
  · intro hG
    filter_upwards [hT2.eventually hG] with x hx
    have hinv : PhysicalFrame.coordinatesToPoint (PhysicalFrame.pointToCoordinates x) = x :=
      PhysicalFrame.coordinates_right_inverse x
    have hsig : PhysicalFrame.coordinatesToPoint (conjVec (PhysicalFrame.pointToCoordinates x)) =
        LorentzWavePair.sigma x := by
      rw [hcv, ← PhysicalFrame.coordinates_sigma, hinv]
    unfold toPhysMetric at hx
    rw [hsig, hinv, ← toPhysMetric_sigmaMatrix] at hx
    have hleft := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
      physFrameInvMatrixᵀ * M * physFrameInvMatrix) hx
    have hQT : physFrameInvMatrixᵀ * physFrameMatrixᵀ = 1 := by
      rw [← Matrix.transpose_mul, hP.1, Matrix.transpose_one]
    have hsimp (M : Matrix Index Index ℂ) :
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix = M := by
      calc
        physFrameInvMatrixᵀ * (physFrameMatrixᵀ * M * physFrameMatrix) * physFrameInvMatrix =
            (physFrameInvMatrixᵀ * physFrameMatrixᵀ) * M * (physFrameMatrix * physFrameInvMatrix) := by
          simp only [Matrix.mul_assoc]
        _ = M := by rw [hQT, hP.1, Matrix.one_mul, Matrix.mul_one]
    simpa only [hsimp] using hleft

/-! ### Part 2: Complexification of real-analytic functions `ℝ^N → ℝ` -/

private def wordMapC {N n : ℕ} (w : Fin n → Fin N) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin N → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (w j))

private theorem wordMapC_apply {N n : ℕ} (w : Fin n → Fin N)
    (v : Fin n → Fin N → ℂ) : wordMapC w v = ∏ j : Fin n, v j (w j) := by
  simp only [wordMapC, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]

private theorem wordMapC_norm_le {N n : ℕ} (w : Fin n → Fin N) : ‖wordMapC w‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [wordMapC_apply, one_mul, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  exact norm_le_pi_norm (v j) (w j)

private def realBasisWord {N n : ℕ} (w : Fin n → Fin N) : Fin n → Fin N → ℝ :=
  fun j => Pi.single (w j) (1 : ℝ)

private def complexifyFMS {N : ℕ} (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) :
    FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ :=
  fun n => ∑ w : Fin n → Fin N, ((p n (realBasisWord w) : ℝ) : ℂ) • wordMapC w

private theorem norm_realBasisWord_le {N n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) (w : Fin n → Fin N) :
    ‖p n (realBasisWord w)‖ ≤ ‖p n‖ := by
  have h := (p n).le_opNorm (realBasisWord w)
  simpa only [realBasisWord, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using h

private theorem complexifyFMS_norm_le {N : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) (n : ℕ) :
    ‖complexifyFMS p n‖ ≤ ‖p n‖ * (N : ℝ) ^ n := by
  calc
    ‖complexifyFMS p n‖ ≤
        ∑ w : Fin n → Fin N, ‖((p n (realBasisWord w) : ℝ) : ℂ) • wordMapC w‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin n → Fin N, ‖p n‖ := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul, Complex.norm_real]
      calc
        ‖p n (realBasisWord w)‖ * ‖wordMapC w‖ ≤ ‖p n (realBasisWord w)‖ * 1 :=
          mul_le_mul_of_nonneg_left (wordMapC_norm_le w) (norm_nonneg _)
        _ ≤ ‖p n‖ := by simpa only [mul_one] using norm_realBasisWord_le p w
    _ = ‖p n‖ * (N : ℝ) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

private theorem real_diagonal_expansion {N : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) (n : ℕ) (u : Fin N → ℝ) :
    p n (fun _ => u) =
      ∑ w : Fin n → Fin N, p n (realBasisWord w) * (∏ j : Fin n, u (w j)) := by
  classical
  have hu : (∑ i : Fin N, u i • Pi.single i (1 : ℝ)) = u := by
    ext j
    simp [Pi.single_apply, smul_eq_mul]
  calc
    p n (fun _ => u) = p n (fun _ : Fin n => ∑ i : Fin N, u i • Pi.single i (1 : ℝ)) :=
      congrArg (fun z : Fin N → ℝ => p n (fun _ => z)) hu.symm
    _ = ∑ w : Fin n → Fin N, p n (fun j => u (w j) • Pi.single (w j) (1 : ℝ)) :=
      (p n).toMultilinearMap.map_sum
        (fun (_ : Fin n) (i : Fin N) => u i • Pi.single i (1 : ℝ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have h := (p n).toMultilinearMap.map_smul_univ (fun j : Fin n => u (w j)) (realBasisWord w)
      exact h.trans (mul_comm _ _)

private theorem complexifyFMS_apply_ofReal {N : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) (n : ℕ) (u : Fin N → ℝ) :
    complexifyFMS p n (fun _ => ofRealVec u) = ((p n (fun _ => u) : ℝ) : ℂ) := by
  rw [real_diagonal_expansion p n u]
  simp only [complexifyFMS, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    wordMapC_apply, ofRealVec, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]

private theorem complexifyFMS_apply_conj {N : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin N → ℝ) ℝ) (n : ℕ) (z : Fin N → ℂ) :
    complexifyFMS p n (fun _ => conjVec z) = star (complexifyFMS p n (fun _ => z)) := by
  simp only [complexifyFMS, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    wordMapC_apply, conjVec, star_sum, star_mul', star_prod, Complex.star_def,
    Complex.conj_ofReal]

private theorem norm_ofRealVec {N : ℕ} (u : Fin N → ℝ) : ‖ofRealVec u‖ = ‖u‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  simp [ofRealVec]

private theorem norm_conjVec {N : ℕ} (z : Fin N → ℂ) : ‖conjVec z‖ = ‖z‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  simp [conjVec]

private theorem exists_complexification_scalar (N : ℕ) (f : (Fin N → ℝ) → ℝ)
    (hf : AnalyticAt ℝ f 0) :
    ∃ F : (Fin N → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin N → ℂ), F (conjVec z) = star (F z)) ∧
      (∀ᶠ u in 𝓝 (0 : Fin N → ℝ), F (ofRealVec u) = (f u : ℂ)) := by
  rcases hf with ⟨p, r, hp⟩
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs : 0 < (s : ℝ) := by simpa using ENNReal.coe_pos.mp hs0
  have hspr : (s : ℝ≥0∞) < p.radius := hsr.trans_le hp.r_le
  obtain ⟨M, hM, hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs hspr
  let q := complexifyFMS p
  let t : ℝ := (s : ℝ) / ((N : ℝ) + 1)
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ht : 0 < t := div_pos hs hNp
  let tn : ℝ≥0 := ⟨t, ht.le⟩
  have hts : t ≤ (s : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact div_le_self hs.le h1
  have hratio0 : 0 ≤ (N : ℝ) * t / (s : ℝ) := by positivity
  have hratio : (N : ℝ) * t / (s : ℝ) ≤ 1 := by
    apply (div_le_one hs).mpr
    have hh : ((N : ℝ) + 1) * t = (s : ℝ) := by
      dsimp only [t]
      field_simp [ne_of_gt hNp]
    calc
      (N : ℝ) * t ≤ ((N : ℝ) + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ = (s : ℝ) := hh
  have hqbound (n : ℕ) : ‖q n‖ * (tn : ℝ) ^ n ≤ M := by
    calc
      ‖q n‖ * t ^ n ≤ (‖p n‖ * (N : ℝ) ^ n) * t ^ n :=
        mul_le_mul_of_nonneg_right (complexifyFMS_norm_le p n) (pow_nonneg ht.le n)
      _ ≤ ((M / (s : ℝ) ^ n) * (N : ℝ) ^ n) * t ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (Nat.cast_nonneg N) n))
          (pow_nonneg ht.le n)
      _ = M * ((N : ℝ) * t / (s : ℝ)) ^ n := by
        simp only [mul_pow, div_pow]
        ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio) hM.le
      _ = M := mul_one M
  have hrad : (tn : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound M hqbound
  have htpos : (0 : ℝ≥0∞) < (tn : ℝ≥0∞) := ENNReal.coe_pos.mpr ht
  have hqball : HasFPowerSeriesOnBall q.sum q 0 (tn : ℝ≥0∞) :=
    (q.hasFPowerSeriesOnBall (htpos.trans_le hrad)).mono htpos hrad
  refine ⟨q.sum, hqball.analyticAt, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℂ) ht] with z hz
    have hzn : ‖z‖ < t := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hze : z ∈ Metric.eball (0 : Fin N → ℂ) (tn : ℝ≥0∞) := by
      rw [mem_eball_zero_iff]
      exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hzn)
    have hzc : conjVec z ∈ Metric.eball (0 : Fin N → ℂ) (tn : ℝ≥0∞) := by
      rw [mem_eball_zero_iff]
      have hnc : ‖conjVec z‖ < t := by rw [norm_conjVec]; exact hzn
      exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hnc)
    have hsum1 : HasSum (fun n => q n (fun _ => z)) (q.sum z) := by
      simpa only [zero_add] using hqball.hasSum hze
    have hsum2 : HasSum (fun n => q n (fun _ => conjVec z)) (q.sum (conjVec z)) := by
      simpa only [zero_add] using hqball.hasSum hzc
    have hsum1c : HasSum (fun n => star (q n (fun _ => z))) (star (q.sum z)) :=
      Complex.conjCLE.toContinuousLinearMap.hasSum hsum1
    have hfun : (fun n => q n (fun _ => conjVec z)) = (fun n => star (q n (fun _ => z))) := by
      funext n
      exact complexifyFMS_apply_conj p n z
    rw [hfun] at hsum2
    exact hsum2.unique hsum1c
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℝ) ht] with u hu
    have hun : ‖u‖ < t := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    have hueR : u ∈ Metric.eball (0 : Fin N → ℝ) r := by
      rw [mem_eball_zero_iff]
      have h1 : (‖u‖₊ : ℝ≥0∞) < (s : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (lt_of_lt_of_le hun hts))
      exact h1.trans hsr
    have hueC : ofRealVec u ∈ Metric.eball (0 : Fin N → ℂ) (tn : ℝ≥0∞) := by
      rw [mem_eball_zero_iff]
      have hnu : ‖ofRealVec u‖ < t := by rw [norm_ofRealVec]; exact hun
      exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hnu)
    have hsumR : HasSum (fun n => p n (fun _ => u)) (f u) := by
      simpa only [zero_add] using hp.hasSum hueR
    have hsumRC : HasSum (fun n => ((p n (fun _ => u) : ℝ) : ℂ)) (f u : ℂ) :=
      Complex.ofRealCLM.hasSum hsumR
    have hsumC : HasSum (fun n => q n (fun _ => ofRealVec u)) (q.sum (ofRealVec u)) := by
      simpa only [zero_add] using hqball.hasSum hueC
    have hfun : (fun n => q n (fun _ => ofRealVec u)) =
        (fun n => ((p n (fun _ => u) : ℝ) : ℂ)) := by
      funext n
      exact complexifyFMS_apply_ofReal p n u
    rw [hfun] at hsumC
    exact hsumC.unique hsumRC

/-! ### Part 3: Real-slice identity theorem on `ℂ^N` -/

private def ofRealVecCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private theorem ofRealVec_zero (N : ℕ) : ofRealVec (0 : Fin N → ℝ) = 0 := by
  funext i
  simp [ofRealVec]

private theorem tendsto_ofRealVec_zero (N : ℕ) :
    Tendsto (ofRealVec (N := N)) (𝓝 (0 : Fin N → ℝ)) (𝓝 (0 : Fin N → ℂ)) := by
  have hc : Continuous (ofRealVec (N := N)) := (ofRealVecCLM N).continuous
  simpa only [ofRealVec_zero N] using (hc.continuousAt (x := (0 : Fin N → ℝ))).tendsto

private theorem real_slice_deriv_vanishes {N : ℕ} (H : (Fin N → ℂ) → ℂ)
    (hH : AnalyticAt ℂ H 0) (h0 : ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), H (ofRealVec u) = 0) (i : Fin N) :
    ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), fderiv ℂ H (ofRealVec u) (Pi.single i (1 : ℂ)) = 0 := by
  have hT := tendsto_ofRealVec_zero N
  filter_upwards [hT.eventually hH.eventually_analyticAt, h0.eventually_nhds] with u hHu hu0
  have hlineC : HasDerivAt (fun t : ℂ => ofRealVec u + t • Pi.single i (1 : ℂ))
      (Pi.single i (1 : ℂ)) 0 :=
    DirectionalDerivatives.hasDerivAt_affine_line (ofRealVec u) (Pi.single i (1 : ℂ))
  have hdC : HasDerivAt (fun t : ℂ => H (ofRealVec u + t • Pi.single i (1 : ℂ)))
      (fderiv ℂ H (ofRealVec u) (Pi.single i (1 : ℂ))) 0 :=
    hHu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hlineC (by simp)
  have hdR : HasDerivAt (fun t : ℝ => H (ofRealVec u + (t : ℂ) • Pi.single i (1 : ℂ)))
      (fderiv ℂ H (ofRealVec u) (Pi.single i (1 : ℂ))) 0 :=
    hdC.comp_ofReal (z := 0)
  have hshift : Tendsto (fun t : ℝ => u + t • Pi.single i (1 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 u) := by
    have hc : ContinuousAt (fun t : ℝ => u + t • Pi.single i (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul, add_zero] using hc.tendsto
  have hev : (fun t : ℝ => H (ofRealVec u + (t : ℂ) • Pi.single i (1 : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [hshift.eventually hu0] with t ht
    have hvec : ofRealVec u + (t : ℂ) • Pi.single i (1 : ℂ) =
        ofRealVec (u + t • Pi.single i (1 : ℝ)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [ofRealVec]
      · simp [ofRealVec, hj]
    rw [hvec, ht]
  exact (hdR.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

private theorem taylor_coeff_zero_of_real_slice {N : ℕ} :
    ∀ (k : ℕ) (H : (Fin N → ℂ) → ℂ) (hH : AnalyticAt ℂ H 0),
      (∀ᶠ u in 𝓝 (0 : Fin N → ℝ), H (ofRealVec u) = 0) →
      ∀ a : Fin N →₀ ℕ, a.sum (fun _ m => m) = k →
        MvPowerSeries.coeff a (ActualFiniteTaylor.taylor H hH) = 0
  | 0, H, hH, h0, a, ha => by
    have ha0 : a = 0 := by
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      have hle : a i ≤ a.sum (fun _ m => m) := by
        rw [Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
        exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    subst ha0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ActualFiniteTaylor.taylor_value]
    simpa only [ofRealVec_zero N] using h0.self_of_nhds
  | k + 1, H, hH, h0, a, ha => by
    have hane : a ≠ 0 := by
      intro hz
      subst hz
      simp at ha
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hane
    have hle : Finsupp.single i 1 ≤ a := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa using Nat.one_le_iff_ne_zero.mpr hi
      · simp [hj]
    let b : Fin N →₀ ℕ := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a := tsub_add_cancel_of_le hle
    have hbsum : b.sum (fun _ m => m) = k := by
      have hadd : (b + Finsupp.single i 1).sum (fun _ m => m) =
          b.sum (fun _ m => m) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hba, ha] at hadd
      omega
    let H' : (Fin N → ℂ) → ℂ := fun x => fderiv ℂ H x (Pi.single i (1 : ℂ))
    have hH' : AnalyticAt ℂ H' 0 := ActualFiniteTaylor.analytic_direction H hH (Pi.single i 1)
    have h0' := real_slice_deriv_vanishes H hH h0 i
    have ih := taylor_coeff_zero_of_real_slice k H' hH' h0' b hbsum
    rw [ActualFiniteTaylor.taylor_pderiv H hH i, MvPowerSeries.coeff_pderiv, hba] at ih
    have hne : ((b i : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (b i)
    exact (mul_eq_zero.mp (by simpa only [mul_comm] using ih)).resolve_left hne

private theorem analyticAt_eq_of_real_slice (N : ℕ) (F G : (Fin N → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hEq : ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), F (ofRealVec u) = G (ofRealVec u)) :
    F =ᶠ[𝓝 (0 : Fin N → ℂ)] G := by
  have hH : AnalyticAt ℂ (F - G) 0 := hF.sub hG
  have h0 : ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), (F - G) (ofRealVec u) = 0 :=
    hEq.mono fun u hu => sub_eq_zero.mpr hu
  have htay : ActualFiniteTaylor.taylor (F - G) hH =
      ActualFiniteTaylor.taylor (fun _ : Fin N → ℂ => (0 : ℂ)) analyticAt_const := by
    rw [ActualFiniteTaylor.taylor_constant, map_zero]
    apply MvPowerSeries.ext
    intro a
    rw [map_zero]
    exact taylor_coeff_zero_of_real_slice (a.sum (fun _ m => m)) (F - G) hH h0 a rfl
  have hev := ActualTaylorGerm.finite_eventuallyEq (F - G) (fun _ => 0) hH analyticAt_const htay
  exact hev.mono fun x hx => sub_eq_zero.mp hx

/-! ### Part 4: Real-slice restriction of `conj`-equivariant complex-analytic germs -/

private theorem restrict_conj_equivariant (N : ℕ) (F : (Fin N → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F 0)
    (hconj : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), F (conjVec z) = star (F z)) :
    AnalyticAt ℝ (fun u : Fin N → ℝ => (F (ofRealVec u)).re) 0 ∧
    (∀ᶠ u in 𝓝 (0 : Fin N → ℝ),
      F (ofRealVec u) = (((F (ofRealVec u)).re : ℝ) : ℂ)) := by
  have hFreal : AnalyticAt ℝ (fun u : Fin N → ℝ => F (ofRealVec u)) 0 := by
    have hcomp : AnalyticAt ℝ (F ∘ ofRealVecCLM N) 0 :=
      (hF.restrictScalars).comp_of_eq ((ofRealVecCLM N).analyticAt 0) (map_zero _)
    exact hcomp
  have hre : AnalyticAt ℝ (fun u : Fin N → ℝ => (F (ofRealVec u)).re) 0 :=
    (Complex.reCLM.analyticAt (F (ofRealVec 0))).comp (f := fun u : Fin N → ℝ => F (ofRealVec u)) hFreal
  refine ⟨hre, ?_⟩
  have hT := tendsto_ofRealVec_zero N
  filter_upwards [hT.eventually hconj] with u hu
  have hfix : conjVec (ofRealVec u) = ofRealVec u := by
    funext i
    simp [conjVec, ofRealVec]
  rw [hfix] at hu
  have him : (F (ofRealVec u)).im = 0 := by
    have hi := congrArg Complex.im hu
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  apply Complex.ext
  · rfl
  · simp [him]

theorem S_8_4_real_complexify_basic_v1 : T_8_4_real_complexify_basic :=
  ⟨physFrame_inverses,
   ⟨minkowskiMatrix_det, minkowskiMatrix_quad, toPhysMetric_fixedTangent⟩,
   toPhysMetric_sigmaMatrix,
   isLorentzRealGerm_iff_phys,
   exists_complexification_scalar,
   analyticAt_eq_of_real_slice,
   restrict_conj_equivariant⟩

end ProjectiveTwistorEinsteinGerms.Cards
