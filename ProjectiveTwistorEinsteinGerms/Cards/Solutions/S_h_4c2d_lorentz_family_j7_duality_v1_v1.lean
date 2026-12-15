module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_simultaneous_diagram_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_7_lorentz_antilinear_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solution Card for S3 Helper S3.5a (`S_h_4c2d_lorentz_family_j7_duality_v1_v1`) -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Analyticity, Symmetry, Flag Exchange, and Point-Plane Primitives -/

private lemma s35a_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  ext i <;> [exact star_star (p.1 i); exact star_star p.2]
private lemma s35a_h4ConjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)
private lemma s35a_sigma_norm (v : Point) : ‖LorentzWavePair.sigma v‖ = ‖v‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => by
      simpa [LorentzWavePair.sigma, RCLike.norm_conj] using norm_le_pi_norm v a.swap)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
      simpa [LorentzWavePair.sigma, Prod.swap_swap, RCLike.norm_conj] using norm_le_pi_norm (LorentzWavePair.sigma v) a.swap)
private lemma s35a_sigma_smul (c : ℂ) (v : Point) :
    LorentzWavePair.sigma (c • v) = star c • LorentzWavePair.sigma v := by
  funext a; simp [LorentzWavePair.sigma, map_mul]
private lemma s35a_sum_swap {M : Type*} [AddCommMonoid M] (f : Index → M) :
    ∑ a : Index, f a.swap = ∑ a : Index, f a := (Equiv.prodComm SpinIndex SpinIndex).sum_comp f
private lemma s35a_sigma_mulVec (M : Matrix Index Index ℂ) (v : Point) :
    (LorentzWavePair.sigmaMatrix M).mulVec (LorentzWavePair.sigma v) = LorentzWavePair.sigma (M.mulVec v) := by
  funext a; simp only [LorentzWavePair.sigma, LorentzWavePair.sigmaMatrix, Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact s35a_sum_swap (fun b => star (M a.swap b) * star (v b))
private lemma s35a_sigmaMatrix_inv {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    LorentzWavePair.sigmaMatrix M⁻¹ = (LorentzWavePair.sigmaMatrix M)⁻¹ := by
  have h1 : LorentzWavePair.sigmaMatrix M * LorentzWavePair.sigmaMatrix M⁻¹ = 1 := by
    rw [← LorentzWavePair.sigmaMatrix_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), LorentzWavePair.sigmaMatrix_one]
  have hdet' : IsUnit (LorentzWavePair.sigmaMatrix M).det := isUnit_iff_ne_zero.mpr fun hz => by
    have hd := congrArg Matrix.det h1; rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  calc LorentzWavePair.sigmaMatrix M⁻¹ = ((LorentzWavePair.sigmaMatrix M)⁻¹ * LorentzWavePair.sigmaMatrix M) * LorentzWavePair.sigmaMatrix M⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet', Matrix.one_mul]
    _ = (LorentzWavePair.sigmaMatrix M)⁻¹ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
private lemma s35a_frame_det_ne_zero {gmat Fmat : Matrix Index Index ℂ}
    (hO : Fmat.transpose * gmat * Fmat = FixedTangent.metric) : Fmat.det ≠ 0 := fun h0 => by
  have hd := congrArg Matrix.det hO; simp only [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul] at hd
  have hm := congrArg Matrix.det FixedTangent.metric_mul_self; rw [Matrix.det_mul, Matrix.det_one, ← hd, mul_zero] at hm
  exact zero_ne_one hm

private lemma s35a_hasDerivAt_schwarz {f : ℂ → ℂ} {v t : ℂ} (hf : HasDerivAt f v (star t)) :
    HasDerivAt (fun s : ℂ => star (f (star s))) (star v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hstar : Tendsto (fun s : ℂ => star s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))),
      eventually_nhdsWithin_of_forall fun s hs => by simpa using star_ne_zero.mpr hs⟩
  refine (((Complex.continuous_conj.continuousAt (x := v)).tendsto.comp hf).comp hstar).congr'
    (eventually_nhdsWithin_of_forall fun s _ => ?_)
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub,
    map_add, Complex.conj_conj]

private lemma s35a_hasDerivAt_shift (x : Point) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a (1 : ℂ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ))).const_add x
  convert h using 1
  · ext t b; by_cases hba : b = a <;> simp [shift, hba]
  · simp

private lemma s35a_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point}
    (he : f₁ =ᶠ[𝓝 x] f₂) (a : Index) : coordPartial a f₁ x = coordPartial a f₂ x :=
  (he.comp_tendsto (by simpa only [shift_zero] using
    ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto)).deriv_eq

private lemma s35a_shift_sigma (x : Point) (a : Index) (t : ℂ) :
    shift (LorentzWavePair.sigma x) a.swap t = LorentzWavePair.sigma (shift x a (star t)) := by
  funext b; simp only [shift, LorentzWavePair.sigma, map_add]; congr 1
  by_cases h : b = a.swap
  · subst h; simp
  · have h' : b.swap ≠ a := fun heq => h (by rw [← heq, Prod.swap_swap])
    simp [h, h']

private lemma s35a_coordPartial_sigma {f : Point → ℂ} {z : Point}
    (hf : DifferentiableAt ℂ f z) (a : Index) :
    coordPartial a.swap (fun y => star (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma z) =
      star (coordPartial a f z) := by
  have hline : HasDerivAt (fun t : ℂ => f (shift z a t)) (coordPartial a f z) 0 :=
    ((by simpa [shift_zero] using hf : DifferentiableAt ℂ f (shift z a 0)).comp 0
      (s35a_hasDerivAt_shift z a).differentiableAt).hasDerivAt
  have hsch := s35a_hasDerivAt_schwarz (t := (0 : ℂ)) (by simpa using hline)
  have heq : (fun t : ℂ => star (f (LorentzWavePair.sigma (shift (LorentzWavePair.sigma z) a.swap t)))) =
      (fun t : ℂ => star (f (shift z a (star t)))) := by
    funext t; rw [s35a_shift_sigma, LorentzWavePair.sigma_sigma]
  unfold coordPartial; rw [heq]; exact hsch.deriv

private lemma s35a_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private lemma s35a_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := fun i j => by
  have hAdj : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    rw [show (fun z => (M z).adjugate i j) =
        fun z => ((M z).updateRow j (Pi.single i (1 : ℂ))).det from
      funext fun z => Matrix.adjugate_apply (M z) i j]
    refine s35a_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  rw [show (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j from
    funext fun z => by simp [Matrix.inv_def, smul_eq_mul]]
  exact ((s35a_analyticAt_det hAn).inv hDet).mul hAdj

private lemma s35a_analyticAt_coordPartial_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × Point → ℂ} {p₀ : E} {y₀ : Point} (hf : AnalyticAt ℂ f (p₀, y₀)) (a : Index) :
    AnalyticAt ℂ (fun q : E × Point => coordPartial a (fun y => f (q.1, y)) q.2) (p₀, y₀) := by
  have hev : (fun q : E × Point => coordPartial a (fun y => f (q.1, y)) q.2) =ᶠ[𝓝 (p₀, y₀)]
      fun q => fderiv ℂ f q (0, Pi.single a (1 : ℂ)) := by
    filter_upwards [hf.eventually_analyticAt] with q hq
    have hsh : HasDerivAt (fun t : ℂ => (q.1, shift q.2 a t)) (0, Pi.single a (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℂ) q.1).prodMk (s35a_hasDerivAt_shift q.2 a)
    have hfd : HasFDerivAt f (fderiv ℂ f q) (q.1, shift q.2 a 0) := by
      simpa only [shift_zero] using hq.differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hsh).deriv
  let ev : ((E × Point) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : E), Pi.single a (1 : ℂ))
  exact ((ev.analyticAt _).comp_of_eq hf.fderiv rfl).congr hev.symm

private lemma s35a_einsteinLTConn_smul (Λ : ℂ) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (y v : Point) (a : ℂ) :
    j6EinsteinLTConn Λ g F y (a • v) = a • j6EinsteinLTConn Λ g F y v := by
  have hfc : j6FrameConn g F y (a • v) = a • j6FrameConn g F y v := by
    unfold j6FrameConn; dsimp only; rw [← Matrix.mul_smul]; congr 1; ext m i
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => by ring
  have hU : SpinConnectionAlgebra.alpha (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.alpha (j6FrameConn g F y v) := by
    ext p q; simp [SpinConnectionAlgebra.alpha]; ring
  have hV : SpinConnectionAlgebra.beta (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.beta (j6FrameConn g F y v) := by
    ext p q; simp [SpinConnectionAlgebra.beta]; ring
  have hθ : i3SolderMat ((F y)⁻¹.mulVec (a • v)) = a • i3SolderMat ((F y)⁻¹.mulVec v) := by
    rw [Matrix.mulVec_smul]; ext p q; simp [i3SolderMat, Pi.smul_apply, smul_eq_mul]
  unfold j6EinsteinLTConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
  dsimp only
  rw [hfc, hU, hV, hθ]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3Block4, i3Adjugate2, Algebra.algebraMap_self, smul_eq_mul] <;> ring

private lemma s35a_antilinearDual_from_paired {T₁ T₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hPair : T₁.conjTranspose * j7HermitianH * T₂ = j7HermitianH)
    (hdet₂ : T₂.det = 1) (Z : Fin 4 → ℂ) :
    j7AntilinearDual (T₁.mulVec Z) = Matrix.vecMul (j7AntilinearDual Z) T₂⁻¹ := by
  have hmul : T₁.conjTranspose * j7HermitianH = j7HermitianH * T₂⁻¹ := by
    calc T₁.conjTranspose * j7HermitianH
        = (T₁.conjTranspose * j7HermitianH * T₂) * T₂⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv T₂ (by rw [hdet₂]; exact isUnit_one),
            Matrix.mul_one]
      _ = j7HermitianH * T₂⁻¹ := by rw [hPair]
  funext i
  have h1 : j7AntilinearDual (T₁.mulVec Z) i =
      Matrix.vecMul (fun k => star (Z k)) (T₁.conjTranspose * j7HermitianH) i := by
    simp only [j7AntilinearDual, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : Matrix.vecMul (j7AntilinearDual Z) T₂⁻¹ i =
      Matrix.vecMul (fun k => star (Z k)) (j7HermitianH * T₂⁻¹) i := by
    simp only [j7AntilinearDual, Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, hmul]

private lemma s35a_flag_duality (hJ7 : T_j_7_lorentz_antilinear_duality_v1)
    (i : Bool × Bool) (w : Fin 5 → ℂ) :
    j7AntilinearDual '' (j2FlagLine (p1Spinor i.2 (w 4)) : Set (Fin 4 → ℂ)) =
      (j2FlagAnnLine (p1Spinor i.swap.1 ((h4LorentzRayInvV1 w) 3)) : Set (Fin 4 → ℂ)) ∧
    j7AntilinearDualComp '' (j2FlagAnnLine (p1Spinor i.1 (w 3)) : Set (Fin 4 → ℂ)) =
      (j2FlagLine (p1Spinor i.swap.2 ((h4LorentzRayInvV1 w) 4)) : Set (Fin 4 → ℂ)) := by
  have hSp : ∀ (b : Bool) (z : ℂ), (fun r => star (p1Spinor b z r)) = p1Spinor b (star z) := fun b z => by
    cases b <;> funext r <;> fin_cases r <;> simp [p1Spinor, p1Hat]
  have hFv : ∀ π : Fin 2 → ℂ,
      j7AntilinearDual (j2FlagVec π) = j2FlagCovec (fun r => star (π r)) := fun π => by
    funext q; fin_cases q <;>
      simp [j7AntilinearDual, j7HermitianH, j1Block4, j2FlagVec, j2FlagCovec, j2LowerSpinor,
        i3TwistorCol, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  have hFc : ∀ κ : Fin 2 → ℂ,
      j7AntilinearDualComp (j2FlagCovec κ) = j2FlagVec (fun r => star (κ r)) := fun κ => by
    funext q; fin_cases q <;>
      simp [j7AntilinearDualComp, j7HermitianH, j1Block4, j2FlagVec, j2FlagCovec, j2LowerSpinor,
        i3TwistorCol, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  have hCompSmul : ∀ (a : ℂ) (W : Fin 4 → ℂ),
      j7AntilinearDualComp (a • W) = star a • j7AntilinearDualComp W := fun a W => by
    have h1 := congrArg j7AntilinearDualComp (hJ7.1.2.2.2.2.2.1 (star a) (j7AntilinearDualComp W))
    rw [hJ7.1.2.2.2.2.2.2.1, hJ7.1.2.2.2.2.2.2.2.1, star_star] at h1; exact h1.symm
  constructor
  · ext v
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, j2FlagAnnLine,
      Submodule.mem_span_singleton, h4LorentzRayInvV1, Prod.fst_swap, Matrix.cons_val]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨star c, by rw [hJ7.1.2.2.2.2.2.1, hFv, hSp]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨star c • j2FlagVec (p1Spinor i.2 (w 4)), ⟨star c, rfl⟩,
        by rw [hJ7.1.2.2.2.2.2.1, star_star, hFv, hSp]⟩
  · ext v
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, j2FlagAnnLine,
      Submodule.mem_span_singleton, h4LorentzRayInvV1, Prod.snd_swap, Matrix.cons_val]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨star c, by rw [hCompSmul, hFc, hSp]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨star c • j2FlagCovec (p1Spinor i.1 (w 3)), ⟨star c, rfl⟩,
        by rw [hCompSmul, star_star, hFc, hSp]⟩

private lemma s35a_pointPlane_duality (hJ7 : T_j_7_lorentz_antilinear_duality_v1)
    {P₁ P₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hPair : P₁.conjTranspose * j7HermitianH * P₂ = j7HermitianH)
    (hdet₂ : P₂.det = 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    j7AntilinearDual '' (Matrix.toLin' P₁ '' j7PointPlane X) =
      {W : Fin 4 → ℂ |
        ∀ Z' ∈ Matrix.toLin' P₂ '' j7PointPlane X.conjTranspose, dotProduct W Z' = 0} := by
  have hP₂u : IsUnit P₂.det := by rw [hdet₂]; exact isUnit_one
  have hAnn := hJ7.2.2.2.1.2.2.1 X.conjTranspose
  have hImg := (hJ7.2.2.2.1.2.2.1 X).2.1
  ext W; simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.toLin'_apply]
  constructor
  · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩ _ ⟨Z₀, hZ₀, rfl⟩
    rw [s35a_antilinearDual_from_paired hPair hdet₂ Z, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P₂ hP₂u, Matrix.vecMul_one]
    exact (hAnn.1 ▸ (hImg ▸ ⟨Z, hZ, rfl⟩ : j7AntilinearDual Z ∈ j7PointPlaneAnn X.conjTranspose)) Z₀ hZ₀
  · intro hW
    have hW0 : Matrix.vecMul W P₂ ∈ j7PointPlaneAnn X.conjTranspose := by
      rw [hAnn.1]; intro Z₀ hZ₀; rw [← Matrix.dotProduct_mulVec]; exact hW _ ⟨Z₀, hZ₀, rfl⟩
    rw [← hImg] at hW0; rcases hW0 with ⟨Z, hZ, hZW⟩
    exact ⟨P₁.mulVec Z, ⟨Z, hZ, rfl⟩, by
      rw [s35a_antilinearDual_from_paired hPair hdet₂ Z, hZW, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv P₂ hP₂u, Matrix.vecMul_one]⟩

/-! ### Section 2: Parameterized `j6EinsteinLTConn` Analyticity, Scaled Ray ODE, and Cocycle Helper -/

private lemma s35a_einsteinLTConn_param_analyticAt
    {k : ℕ} {L : GenerationParam k → ℂ → ℂ} {Ω_in : Set (H1PassiveParameterV1 k)} {R : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ} {p₀ : H1PassiveParameterV1 k}
    (hp₀ : p₀ ∈ Ω_in) (hR : 0 < R)
    (hL : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_in)
    (hgAn : ∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_in ×ˢ Metric.ball (0 : Point) R))
    (hgSym : ∀ q ∈ Ω_in ×ˢ Metric.ball (0 : Point) R, ∀ a b, gN q a b = gN q b a)
    (hgDet : (gN (p₀, 0)).det ≠ 0)
    (hFAn : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_in ×ˢ Metric.ball (0 : Point) R))
    (hF0 : F_N (p₀, 0) = 1) :
    ∀ i j : Fin 4,
      AnalyticAt ℂ
        (fun z : (H1PassiveParameterV1 k × Point) × Point =>
          j6EinsteinLTConn (L z.1.1.1 z.1.1.2)
            (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2 i j)
        ((p₀, 0), 0) := by
  have hmem : (p₀, (0 : Point)) ∈ Ω_in ×ˢ Metric.ball (0 : Point) R := ⟨hp₀, Metric.mem_ball_self hR⟩
  let gS : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ :=
    fun q => (1 / 2 : ℂ) • (gN q + (gN q).transpose)
  have hgS_an : ∀ a b, AnalyticAt ℂ (fun q => gS q a b) (p₀, 0) := fun a b =>
    analyticAt_const.mul ((hgAn a b _ hmem).add (hgAn b a _ hmem))
  have hgS_det : (gS (p₀, 0)).det ≠ 0 := by
    rwa [show gS (p₀, 0) = gN (p₀, 0) by
      ext a b; simp only [gS, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, hgSym _ hmem a b]; ring]
  have hinv_an := s35a_analyticAt_inv hgS_an hgS_det
  have hF_an : ∀ a b, AnalyticAt ℂ (fun q => F_N q a b) (p₀, 0) := fun a b => hFAn a b _ hmem
  have hFinv_an := s35a_analyticAt_inv hF_an (by rw [hF0, Matrix.det_one]; exact one_ne_zero)
  have hconn_an : ∀ a b m, AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × Point =>
      connection (fun y => gS (q.1, y))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => gS (q.1, y)))
        q.2 a b m) (p₀, 0) := fun a b m => by
    unfold connection CoordinateCurvature.lowerConnection metricFirst
    simp only [ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hinv_an m c).mul
      ((((s35a_analyticAt_coordPartial_param (hgS_an b c) a).add
        (s35a_analyticAt_coordPartial_param (hgS_an a c) b)).sub
        (s35a_analyticAt_coordPartial_param (hgS_an a b) c)).div analyticAt_const (by norm_num))
  have hfst : AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point => z.1) ((p₀, 0), 0) :=
    analyticAt_fst
  have hv_an : ∀ a : Index,
      AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point => z.2 a) ((p₀, 0), 0) := fun a =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k × Point) Point)).analyticAt _
  have hfc_an : ∀ p q : Index,
      AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
        j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2 p q) ((p₀, 0), 0) := by
    intro p q
    rw [show (fun z : (H1PassiveParameterV1 k × Point) × Point =>
        j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2 p q) =
      fun z => ∑ m : Index, (F_N z.1)⁻¹ p m *
        ((∑ a : Index, z.2 a * coordPartial a (fun y => F_N (z.1.1, y) m q) z.1.2) +
         ∑ a : Index, ∑ n : Index,
          connection (fun y => gS (z.1.1, y))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => gS (z.1.1, y)))
            z.1.2 a n m * z.2 a * F_N z.1 n q) from funext fun z => by simp [j6FrameConn, gS, Matrix.mul_apply]]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ => ((hFinv_an p m).comp_of_eq hfst rfl).mul
      ((Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        (hv_an a).mul ((s35a_analyticAt_coordPartial_param (hF_an m q) a).comp_of_eq hfst rfl)).add
       (Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (((hconn_an a n m).comp_of_eq hfst rfl).mul (hv_an a)).mul ((hF_an n q).comp_of_eq hfst rfl)))
  have hU : ∀ p q, AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      SpinConnectionAlgebra.alpha
        (j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2) p q) ((p₀, 0), 0) :=
    fun p q => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (p, r) (q, r))
  have hV : ∀ p q, AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      SpinConnectionAlgebra.beta
        (j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2) p q) ((p₀, 0), 0) :=
    fun p q => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (r, p) (r, q))
  have hθ : ∀ p q, AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      i3SolderMat ((F_N z.1)⁻¹.mulVec z.2) p q) ((p₀, 0), 0) := fun p q => by
    rw [show (fun z : (H1PassiveParameterV1 k × Point) × Point =>
        i3SolderMat ((F_N z.1)⁻¹.mulVec z.2) p q) =
      fun z => ∑ b : Index, (F_N z.1)⁻¹ (p, q) b * z.2 b from
        funext fun z => by simp [i3SolderMat, Matrix.mulVec, dotProduct]]
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ => ((hFinv_an (p, q) b).comp_of_eq hfst rfl).mul (hv_an b)
  have hL_at : AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      Complex.I * (L z.1.1.1 z.1.1.2 / 6)) ((p₀, 0), 0) :=
    analyticAt_const.mul (((hL p₀ hp₀).comp_of_eq (analyticAt_fst.comp_of_eq hfst rfl) rfl).div analyticAt_const (by norm_num))
  have hAdj : ∀ p q : Fin 2, AnalyticAt ℂ (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      (Complex.I • ((L z.1.1.1 z.1.1.2 / 6) • i3Adjugate2 (i3SolderMat ((F_N z.1)⁻¹.mulVec z.2)))) p q)
      ((p₀, 0), 0) := fun p q => by
    rw [show (fun z : (H1PassiveParameterV1 k × Point) × Point =>
        (Complex.I • ((L z.1.1.1 z.1.1.2 / 6) • i3Adjugate2 (i3SolderMat ((F_N z.1)⁻¹.mulVec z.2)))) p q) =
      fun z => (Complex.I * (L z.1.1.1 z.1.1.2 / 6)) *
        i3Adjugate2 (i3SolderMat ((F_N z.1)⁻¹.mulVec z.2)) p q from
      funext fun z => by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]]
    refine hL_at.mul ?_
    fin_cases p <;> fin_cases q <;>
      dsimp only [i3Adjugate2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hθ 1 1
    · exact (hθ 0 1).neg
    · exact (hθ 1 0).neg
    · exact hθ 0 0
  intro i j
  rw [show (fun z : (H1PassiveParameterV1 k × Point) × Point =>
      j6EinsteinLTConn (L z.1.1.1 z.1.1.2)
        (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2 i j) =
    fun z => i3Block4
      (SpinConnectionAlgebra.alpha (j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2))
      (Complex.I • i3SolderMat ((F_N z.1)⁻¹.mulVec z.2))
      (Complex.I • ((L z.1.1.1 z.1.1.2 / 6) • i3Adjugate2 (i3SolderMat ((F_N z.1)⁻¹.mulVec z.2))))
      (-(SpinConnectionAlgebra.beta (j6FrameConn (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2)).transpose) i j from
    funext fun z => by
      unfold j6EinsteinLTConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
      fin_cases i <;> fin_cases j <;> simp [i3Block4, Algebra.algebraMap_self, smul_eq_mul, mul_assoc]]
  fin_cases i <;> fin_cases j <;> dsimp [i3Block4]
  all_goals first | exact hU _ _ | exact analyticAt_const.mul (hθ _ _) | exact hAdj _ _ | exact (hV _ _).neg

private lemma s35a_scaled_ray_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Γ G : (E × Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {A_ray : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {q₀ : E} {r_ode T_loc c : ℝ} {p : E} {x k : Point}
    (hTloc : 0 < T_loc) (hc_ne : (c : ℂ) ≠ 0)
    (hG_init : ∀ u ∈ Metric.ball ((q₀, (0 : Point), (0 : Point)), (0 : ℂ)) r_ode, G (u.1, 0) = 1)
    (hG_ode : ∀ u ∈ Metric.ball ((q₀, (0 : Point), (0 : Point)), (0 : ℂ)) r_ode, ∀ i j : Fin 4,
      HasDerivAt (fun ζ => G (u.1, ζ) i j) (-(Γ u * G u) i j) u.2)
    (hmem : ∀ t : ℂ, ‖t‖ < T_loc →
      ((p, x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball ((q₀, (0 : Point), (0 : Point)), (0 : ℂ)) r_ode)
    (hΓ_sc : ∀ t : ℂ, ‖t‖ < T_loc → Γ ((p, x, (c : ℂ) • k), t / (c : ℂ)) = (c : ℂ) • A_ray t) :
    J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc) A_ray
      (fun t => G ((p, x, (c : ℂ) • k), t / (c : ℂ))) := by
  refine ⟨by simpa using hTloc, ?_, fun t ht i j => ?_⟩
  · have hm0 : ((p, x, (c : ℂ) • k), (0 : ℂ)) ∈ Metric.ball ((q₀, (0 : Point), (0 : Point)), (0 : ℂ)) r_ode := by
      have hm := hmem 0 (by simpa using hTloc); rwa [zero_div] at hm
    dsimp only; rw [zero_div]; exact hG_init _ hm0
  have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  refine ((hG_ode _ (hmem t ht') i j).comp t ((hasDerivAt_id t).div_const (c : ℂ))).congr_deriv ?_
  change -(Γ ((p, x, (c : ℂ) • k), t / (c : ℂ)) * G ((p, x, (c : ℂ) • k), t / (c : ℂ))) i j *
      (1 / (c : ℂ)) = -(A_ray t * G ((p, x, (c : ℂ) • k), t / (c : ℂ))) i j
  rw [hΓ_sc t ht', Matrix.smul_mul]; simp only [Matrix.smul_apply, smul_eq_mul]; field_simp [hc_ne]

private lemma s35a_cocycle_and_det
    (hJ2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hJ6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {P : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {R r_N Tm_N : ℝ}
    (hHit : IsHitFlowData g F γ R r_N 5 Tm_N)
    (hRad : IsRadialFrameOn g R F)
    (hTr : IsHitTransition F γ Tm_N r_N (Equiv.refl _) (hitTransition F γ Tm_N r_N (Equiv.refl _)))
    (hP_diff : ∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P q.1 q.2.1 q.2.2 a b)
      (flowDom r_N 5 Tm_N))
    (hP_ode : ∀ x k : Point, ‖x‖ < r_N → ‖k‖ < 5 →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
        (fun t => j6EinsteinLTConn Λ g F (γ x k t) (deriv (γ x k) t)) (fun t => P x k t)) :
    J2IsDescendedLTBundleCocycle (fun i : Bool × Bool => canonChart r_N i)
      (fun i j => hitOverlap F γ Tm_N r_N i j)
      (hitTransition F γ Tm_N r_N (Equiv.refl _))
      (j2RayLTTransition (fun _ => 1) F γ P Tm_N (Equiv.refl _) (hitTransition F γ Tm_N r_N (Equiv.refl _))) ∧
    (∀ x k : Point, ∀ t : ℂ, ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N → (P x k t).det = 1) := by
  have hTr0 : ∀ y : Point, ‖y‖ < R → ∀ v : Point, (j6EinsteinLTConn Λ g F y v).trace = 0 :=
    fun y hy v => (hJ6a.2.1 Λ g F R y hy hHit.2.2.2.2.1 hRad v).2.2.2.2
  refine ⟨(hJ2.1.2.2.2.2 g F γ R r_N 5 Tm_N r_N Tm_N (Bool × Bool) (Equiv.refl _)
    (hitTransition F γ Tm_N r_N (Equiv.refl _)) (j6EinsteinLTConn Λ g F) P (fun _ => 1)
    hHit hHit.1 le_rfl hHit.2.1 le_rfl hTr
    (fun y hy v => ⟨hTr0 y hy v, fun a => s35a_einsteinLTConn_smul Λ g F y v a⟩)
    hP_diff hP_ode (fun _ _ => differentiableOn_const _) (fun _ _ => Matrix.det_one)).2.1,
    fun x k t hx hk ht => ((hJ2.1.2.1 (Metric.ball (0 : ℂ) Tm_N) _ _ Metric.isOpen_ball
      (convex_ball 0 Tm_N) (hP_ode x k hx hk) fun u hu =>
        hTr0 _ (hHit.2.2.2.2.2.2.2.2.1 x k u hx hk (by simpa [Metric.mem_ball, dist_zero_right] using hu)) _).1
      t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).1⟩

/-! ### Section 3: Paired Complex Frame-Connection Symmetry & Hit-Time Conjugation -/

private lemma s35a_connection_sigma_paired {g gbar : MetricField} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {z : Point} (hz : ‖z‖ < ρ) (a b m : Index) :
    connection gbar (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gbar)
        (LorentzWavePair.sigma z) a.swap b.swap m.swap =
      star (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z a b m) := by
  have hsz : ‖LorentzWavePair.sigma z‖ < ρ := by rwa [s35a_sigma_norm]
  have hmf : ∀ i j k : Index,
      metricFirst gbar (LorentzWavePair.sigma z) i.swap j.swap k.swap = star (metricFirst g z i j k) := by
    intro i j k
    have hev : (fun y => gbar y j.swap k.swap) =ᶠ[𝓝 (LorentzWavePair.sigma z)]
        (fun y => star (g (LorentzWavePair.sigma y) j k)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hsz)) fun y hy => by
        simpa [LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix] using
          congrFun (congrFun (hpair (LorentzWavePair.sigma y)
            (by rw [s35a_sigma_norm]; exact mem_ball_zero_iff.mp hy)) j.swap) k.swap
    change coordPartial i.swap (fun y => gbar y j.swap k.swap) (LorentzWavePair.sigma z) =
      star (coordPartial i (fun y => g y j k) z)
    rw [s35a_coordPartial_congr hev i.swap]
    exact s35a_coordPartial_sigma ((hg z hz).1 j k).differentiableAt i
  have hlow : ∀ n : Index,
      CoordinateCurvature.lowerConnection (metricFirst gbar (LorentzWavePair.sigma z)) a.swap b.swap n.swap =
        star (CoordinateCurvature.lowerConnection (metricFirst g z) a b n) := fun n => by
    simp only [CoordinateCurvature.lowerConnection, hmf, map_div₀, map_sub, map_add,
      Complex.star_def, map_ofNat]
  have hinv : (gbar (LorentzWavePair.sigma z))⁻¹ = LorentzWavePair.sigmaMatrix (g z)⁻¹ := by
    rw [hpair z hz, ← s35a_sigmaMatrix_inv (hg z hz).2]
  simp only [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, Matrix.mulVec,
    dotProduct, hinv, LorentzWavePair.sigmaMatrix, Prod.swap_swap, Complex.star_def, map_sum, map_mul]
  rw [← s35a_sum_swap (fun n => (starRingEnd ℂ) ((g z)⁻¹ m n.swap) *
    CoordinateCurvature.lowerConnection (metricFirst gbar (LorentzWavePair.sigma z)) a.swap b.swap n)]
  exact Finset.sum_congr rfl fun n _ => by simp only [Prod.swap_swap, hlow n, Complex.star_def]

private lemma s35a_frameConn_sigma_paired {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ}
    {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0)
    (hgbar_sym : ∀ y : Point, ‖y‖ < ρ → ∀ a b, gbar y a b = gbar y b a)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    (hRad : IsRadialFrameOn g ρ F)
    (hFpair : ∀ y : Point, ‖y‖ < ρ → Fbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y))
    {z : Point} (hz : ‖z‖ < ρ) (v : Point) :
    j6FrameConn gbar Fbar (LorentzWavePair.sigma z) (LorentzWavePair.sigma v) =
      LorentzWavePair.sigmaMatrix (j6FrameConn g F z v) := by
  have hsz : ‖LorentzWavePair.sigma z‖ < ρ := by rwa [s35a_sigma_norm]
  have hzb : z ∈ Metric.ball (0 : Point) ρ := mem_ball_zero_iff.mpr hz
  have hconn_gS : ∀ (g₀ : MetricField) (hSym : ∀ y, ‖y‖ < ρ → ∀ a b, g₀ y a b = g₀ y b a)
      (y : Point) (hy : ‖y‖ < ρ) (a n m : Index),
      connection (fun w => (1 / 2 : ℂ) • (g₀ w + (g₀ w).transpose))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
          (fun w => (1 / 2 : ℂ) • (g₀ w + (g₀ w).transpose))) y a n m =
        connection g₀ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₀) y a n m := by
    intro g₀ hSym y hy a n m
    have hev : (fun w => (1 / 2 : ℂ) • (g₀ w + (g₀ w).transpose)) =ᶠ[𝓝 y] g₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)) fun w hw => by
        ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
          hSym w (mem_ball_zero_iff.mp hw) p q]; ring
    have hmf : metricFirst (fun w => (1 / 2 : ℂ) • (g₀ w + (g₀ w).transpose)) y = metricFirst g₀ y := by
      funext a' b' c'; exact s35a_coordPartial_congr (hev.mono fun w hw => congrFun (congrFun hw b') c') a'
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hmf, hev.self_of_nhds]
  have hFpart : ∀ a m i : Index,
      coordPartial a.swap (fun y => Fbar y m.swap i.swap) (LorentzWavePair.sigma z) =
        star (coordPartial a (fun y => F y m i) z) := fun a m i => by
    have hev : (fun y => Fbar y m.swap i.swap) =ᶠ[𝓝 (LorentzWavePair.sigma z)]
        (fun y => star (F (LorentzWavePair.sigma y) m i)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hsz)) fun y hy => by
        simpa [LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix] using
          congrFun (congrFun (hFpair (LorentzWavePair.sigma y)
            (by rw [s35a_sigma_norm]; exact mem_ball_zero_iff.mp hy)) m.swap) i.swap
    rw [s35a_coordPartial_congr hev a.swap]
    exact s35a_coordPartial_sigma ((hRad.2 _ hzb).1 m i).differentiableAt a
  have hFinv : (Fbar (LorentzWavePair.sigma z))⁻¹ = LorentzWavePair.sigmaMatrix (F z)⁻¹ := by
    rw [hFpair z hz, ← s35a_sigmaMatrix_inv (s35a_frame_det_ne_zero (hRad.2 _ hzb).2.1)]
  have hM : Matrix.of (fun m i =>
      (∑ a : Index, LorentzWavePair.sigma v a *
        coordPartial a (fun y => Fbar y m i) (LorentzWavePair.sigma z)) +
      ∑ a : Index, ∑ n : Index,
        connection (fun w => (1 / 2 : ℂ) • (gbar w + (gbar w).transpose))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
            (fun w => (1 / 2 : ℂ) • (gbar w + (gbar w).transpose)))
          (LorentzWavePair.sigma z) a n m * LorentzWavePair.sigma v a *
          Fbar (LorentzWavePair.sigma z) n i) =
    LorentzWavePair.sigmaMatrix (Matrix.of (fun m i =>
      (∑ a : Index, v a * coordPartial a (fun y => F y m i) z) +
      ∑ a : Index, ∑ n : Index,
        connection (fun w => (1 / 2 : ℂ) • (g w + (g w).transpose))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
            (fun w => (1 / 2 : ℂ) • (g w + (g w).transpose))) z a n m *
          v a * F z n i)) := by
    ext m i
    simp only [Matrix.of_apply, LorentzWavePair.sigmaMatrix,
      hconn_gS gbar hgbar_sym _ hsz, hconn_gS g (fun y hy => (hg y hy).2.1) _ hz,
      hFpair z hz, LorentzWavePair.sigma, map_add, map_sum, map_mul]
    congr 1
    · rw [← s35a_sum_swap]
      exact Finset.sum_congr rfl fun a _ => by
        have hp := hFpart a m.swap i.swap; simp only [Prod.swap_swap, Complex.star_def] at hp ⊢; rw [hp]
    · rw [← s35a_sum_swap]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← s35a_sum_swap]
      exact Finset.sum_congr rfl fun n _ => by
        have hc := s35a_connection_sigma_paired (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hpair hz a n m.swap
        simp only [Prod.swap_swap, Complex.star_def] at hc ⊢; rw [hc]
  unfold j6FrameConn; dsimp only
  rw [hFinv, hM, ← LorentzWavePair.sigmaMatrix_mul]

private lemma s35a_alpha_beta_sigmaMatrix (ω : Matrix Index Index ℂ) :
    SpinConnectionAlgebra.alpha (LorentzWavePair.sigmaMatrix ω) = (SpinConnectionAlgebra.beta ω).map star ∧
    SpinConnectionAlgebra.beta (LorentzWavePair.sigmaMatrix ω) = (SpinConnectionAlgebra.alpha ω).map star := by
  constructor <;> (ext a b; simp only [SpinConnectionAlgebra.alpha, SpinConnectionAlgebra.beta,
    LorentzWavePair.sigmaMatrix, Matrix.map_apply, Fin.sum_univ_two, Prod.swap,
    map_mul, map_add, map_div₀, map_one, Complex.star_def, map_ofNat])

private lemma s35a_solder_sigma (v : Point) :
    i3SolderMat (LorentzWavePair.sigma v) = (i3SolderMat v).conjTranspose := by
  ext a b; simp [i3SolderMat, LorentzWavePair.sigma, Matrix.conjTranspose_apply, Prod.swap]

private lemma s35a_hitBase_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]

private lemma s35a_nullDir_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    nullDir c.swap (hitDir (h4LorentzRayInvV1 w)) = LorentzWavePair.sigma (nullDir c (hitDir w)) := by
  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [nullDir, hitDir, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Spinor, p1Hat, mul_comm]

private lemma s35a_isHitTransition_of_hitFlow (h42u : T_4_2_hit_unique)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ r K Tm : ℝ} (hHit : IsHitFlowData g F γ ρ r K Tm) :
    IsHitTransition F γ Tm r (Equiv.refl (Bool × Bool))
      (hitTransition F γ Tm r (Equiv.refl (Bool × Bool))) := fun i j w hw => by
  rcases Classical.epsilon_spec hw.2 with ⟨hmem, s, τ, hhit⟩
  exact ⟨hmem, s, τ, hhit, fun w' s' τ' hw' hhit' =>
    let ⟨hwEq, _, hτEq⟩ := h42u g F γ ρ r K Tm r Tm hHit le_rfl le_rfl i j w w' _ s' s τ' τ
      hw.1 hw' hmem hhit' hhit
    ⟨hwEq, hτEq⟩⟩

private lemma s35a_hitTime_eq_of_isHitTransition
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {r Tm : ℝ}
    {φ : (Bool × Bool) → (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hTr : IsHitTransition F γ Tm r (Equiv.refl _) φ)
    {i j : Bool × Bool} {w : Fin 5 → ℂ} (hw : w ∈ hitOverlap F γ Tm r i j) :
    ∃ s : ℂ, canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) s
      (hitTime F γ Tm (Equiv.refl _) φ i j w) := by
  rcases hTr i j w hw with ⟨hφ_mem, s, τ, hhit, huniq⟩
  rcases Classical.epsilon_spec (show ∃ τ', ∃ s',
    canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) s' τ' from ⟨τ, s, hhit⟩) with ⟨s', hh'⟩
  exact ⟨s', hh'⟩

private lemma s35a_hitTime_lorentzInv
    {F Fbar : Point → Matrix Index Index ℂ} {γ γbar : Point → Point → ℂ → Point} {r K Tm : ℝ}
    (hFpair : ∀ y : Point, ‖y‖ < r → Fbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y))
    (hγpair : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
        LorentzWavePair.sigma (γ x k t) ∧
      deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
        LorentzWavePair.sigma (deriv (γ x k) t))
    (hkB : ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K)
    (hTr : IsHitTransition F γ Tm r (Equiv.refl _) (hitTransition F γ Tm r (Equiv.refl _)))
    (hTrBar : IsHitTransition Fbar γbar Tm r (Equiv.refl _) (hitTransition Fbar γbar Tm r (Equiv.refl _)))
    {i j : Bool × Bool} {w : Fin 5 → ℂ} (hw : w ∈ hitOverlap F γ Tm r i j)
    (hwBar : h4LorentzRayInvV1 w ∈ hitOverlap Fbar γbar Tm r i.swap j.swap) :
    hitTime Fbar γbar Tm (Equiv.refl _) (hitTransition Fbar γbar Tm r (Equiv.refl _))
        i.swap j.swap (h4LorentzRayInvV1 w) =
      star (hitTime F γ Tm (Equiv.refl _) (hitTransition F γ Tm r (Equiv.refl _)) i j w) := by
  let φ := hitTransition F γ Tm r (Equiv.refl _)
  let φbar := hitTransition Fbar γbar Tm r (Equiv.refl _)
  have hcc : ∀ c u, u ∈ canonChart r c →
      h4LorentzRayInvV1 u ∈ canonChart r c.swap ∧
      canonDir Fbar c.swap (h4LorentzRayInvV1 u) = LorentzWavePair.sigma (canonDir F c u) := fun c u hu =>
    ⟨⟨by rw [s35a_hitBase_lorentzInv, s35a_sigma_norm]; exact hu.1,
      by simpa [h4LorentzRayInvV1] using hu.2.2, by simpa [h4LorentzRayInvV1] using hu.2.1⟩, by
      unfold canonDir
      rw [s35a_hitBase_lorentzInv, s35a_nullDir_lorentzInv, hFpair _ hu.1, s35a_sigma_mulVec]⟩
  rcases hTr i j w hw with ⟨hφ_mem, _, _, _, huniq⟩
  rcases s35a_hitTime_eq_of_isHitTransition hTr hw with ⟨s, hhit⟩
  have hγ := hγpair (hitBase i w) (canonDir F i w) _ hw.1.1
    (hkB i (hitBase i w) (hitDir w) hw.1.1 hw.1.2.1 hw.1.2.2) hhit.1
  have hhit_s : canonHitAt Fbar γbar Tm (hitBase i.swap (h4LorentzRayInvV1 w))
      (canonDir Fbar i.swap (h4LorentzRayInvV1 w)) j.swap (h4LorentzRayInvV1 (φ i j w))
      (star s) (star (hitTime F γ Tm (Equiv.refl _) φ i j w)) :=
    ⟨by simpa using hhit.1,
     by rw [s35a_hitBase_lorentzInv, (hcc i w hw.1).2, hγ.1, hhit.2.1, ← s35a_hitBase_lorentzInv],
     by rw [s35a_hitBase_lorentzInv, (hcc i w hw.1).2, hγ.2, hhit.2.2, s35a_sigma_smul,
       ← (hcc j (φ i j w) hφ_mem).2]⟩
  rcases hTrBar i.swap j.swap (h4LorentzRayInvV1 w) hwBar with ⟨hφb_mem, _, _, _, huniq2⟩
  rcases s35a_hitTime_eq_of_isHitTransition hTrBar hwBar with ⟨s2, hhit2⟩
  have heq1 := huniq2 (h4LorentzRayInvV1 (φ i j w)) (star s) _ (hcc j (φ i j w) hφ_mem).1 hhit_s
  have heq2 := huniq2 (φbar i.swap j.swap (h4LorentzRayInvV1 w)) s2 _ hφb_mem hhit2
  rw [heq2.2, ← heq1.2]

private lemma s35a_i3_eq_j7_infinity (c : ℂ) :
    i3InfinityCov c = j7InfinityCov c ∧ i3InfinityContra c = j7InfinityContra c := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [i3InfinityCov, i3InfinityCovOver, i3InfinityContra, i3InfinityContraOver,
      j7InfinityCov, j7InfinityContra, i3Block4, j1Block4, i3SympJOver, j1SymplecticJ])

private lemma s35a_ofReal_re_eq {z : ℂ} (hz : star z = z) : ((z.re : ℝ) : ℂ) = z := by
  have h1 := congrArg Complex.im hz; simp only [Complex.star_def, Complex.conj_im] at h1
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)

private def s35a_reassocCLM (k : ℕ) :
    ((H1PassiveParameterV1 k × Point × Point) × ℂ) →L[ℂ] (H1PassiveParameterV1 k × (Point × Point × ℂ)) :=
  let f1 := ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k × Point × Point) ℂ
  let pP := (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) (Point × Point)).comp f1
  ((ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) (Point × Point)).comp f1).prod
    (((ContinuousLinearMap.fst ℂ Point Point).comp pP).prod
      (((ContinuousLinearMap.snd ℂ Point Point).comp pP).prod (ContinuousLinearMap.snd ℂ _ ℂ)))
private lemma s35a_local_ode_at
    (hJ2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {k : ℕ} {Ω_in : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    (conn : (H1PassiveParameterV1 k × Point) × Point → Matrix (Fin 4) (Fin 4) ℂ)
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point} {p₀ : H1PassiveParameterV1 k}
    (hΩ_open : IsOpen Ω_in) (hp₀_in : p₀ ∈ Ω_in) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hConn0 : ∀ i j : Fin 4, AnalyticAt ℂ (fun z => conn z i j) ((p₀, 0), 0))
    (hγN_an : AnalyticOnNhd ℂ γ_N (Ω_in ×ˢ flowDom R 5 T))
    (hγ0 : γ_N (p₀, 0, 0, 0) = 0 ∧ deriv (fun s => γ_N (p₀, 0, 0, s)) 0 = 0) :
    ∃ (G₀ : (H1PassiveParameterV1 k × Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r₀ δ₀ : ℝ),
      J2IsHolomorphicRayTransport (p₀, (0 : Point), (0 : Point)) r₀
        (fun u => conn ((u.1.1, γ_N (u.1.1, u.1.2.1, u.1.2.2, u.2)),
          deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2)) G₀ ∧
      0 < δ₀ ∧ δ₀ < r₀ / 2 ∧ Metric.closedBall p₀ δ₀ ⊆ Ω_in := by
  have hγN_0 : AnalyticAt ℂ γ_N (p₀, (0 : Point), (0 : Point), (0 : ℂ)) :=
    hγN_an _ ⟨hp₀_in, by simp [flowDom, hR_pos, hT_pos]⟩
  have hγ_an0 : AnalyticAt ℂ (fun u : (H1PassiveParameterV1 k × Point × Point) × ℂ =>
      γ_N (u.1.1, u.1.2.1, u.1.2.2, u.2)) ((p₀, 0, 0), 0) :=
    hγN_0.comp_of_eq ((s35a_reassocCLM k).analyticAt _) rfl
  have hγd_an0 : AnalyticAt ℂ (fun u : (H1PassiveParameterV1 k × Point × Point) × ℂ =>
      deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2) ((p₀, 0, 0), 0) := by
    have hev : (fun u : (H1PassiveParameterV1 k × Point × Point) × ℂ =>
        deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2) =ᶠ[𝓝 ((p₀, 0, 0), 0)]
        fun u => fderiv ℂ γ_N (s35a_reassocCLM k u) (0, 0, 0, 1) := by
      have hnb : ∀ᶠ u in 𝓝 ((p₀, (0 : Point), (0 : Point)), (0 : ℂ)),
          AnalyticAt ℂ γ_N (s35a_reassocCLM k u) :=
        ((s35a_reassocCLM k).continuous.continuousAt (x := ((p₀, (0 : Point), (0 : Point)), (0 : ℂ)))).eventually
          hγN_0.eventually_analyticAt
      filter_upwards [hnb] with u hu
      have h3 : HasDerivAt (fun s : ℂ => (u.1.2.2, s)) ((0 : Point), (1 : ℂ)) u.2 :=
        (hasDerivAt_const u.2 u.1.2.2).prodMk (hasDerivAt_id u.2)
      have h2 : HasDerivAt (fun s : ℂ => (u.1.2.1, (u.1.2.2, s))) ((0 : Point), ((0 : Point), (1 : ℂ))) u.2 :=
        (hasDerivAt_const u.2 u.1.2.1).prodMk h3
      have hinj : HasDerivAt (fun s : ℂ => (u.1.1, (u.1.2.1, (u.1.2.2, s))))
          ((0 : H1PassiveParameterV1 k), ((0 : Point), ((0 : Point), (1 : ℂ)))) u.2 :=
        (hasDerivAt_const u.2 u.1.1).prodMk h2
      exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2 hinj).deriv
    let ev : ((H1PassiveParameterV1 k × (Point × Point × ℂ)) →L[ℂ] Point) →L[ℂ] Point :=
      ContinuousLinearMap.apply ℂ Point ((0 : H1PassiveParameterV1 k), ((0 : Point), ((0 : Point), (1 : ℂ))))
    exact (((ev.analyticAt _).comp_of_eq hγN_0.fderiv rfl).comp_of_eq
      ((s35a_reassocCLM k).analyticAt _) rfl).congr hev.symm
  let pParamCLM : ((H1PassiveParameterV1 k × Point × Point) × ℂ) →L[ℂ] H1PassiveParameterV1 k :=
    (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) (Point × Point)).comp
      (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k × Point × Point) ℂ)
  have hPack : AnalyticAt ℂ (fun u : (H1PassiveParameterV1 k × Point × Point) × ℂ =>
      ((u.1.1, γ_N (u.1.1, u.1.2.1, u.1.2.2, u.2)),
        deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2)) ((p₀, 0, 0), 0) :=
    ((pParamCLM.analyticAt _).prod hγ_an0).prod hγd_an0
  let Γ : (H1PassiveParameterV1 k × Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun u => conn ((u.1.1, γ_N (u.1.1, u.1.2.1, u.1.2.2, u.2)),
      deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2)
  have hΓ_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun u => Γ u i j) ((p₀, 0, 0), 0) := fun i j =>
    (hConn0 i j).comp_of_eq hPack (Prod.ext (Prod.ext rfl hγ0.1) hγ0.2)
  obtain ⟨G₀, r₀, hG₀, _, _⟩ := hJ2.1.1 (p₀, (0 : Point), (0 : Point)) Γ hΓ_an
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hΩ_open p₀ hp₀_in
  exact ⟨G₀, r₀, min (r₀ / 4) (δ₁ / 2), hG₀, lt_min (by linarith [hG₀.1]) (by linarith),
    (min_le_left _ _).trans_lt (by linarith [hG₀.1]),
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))).trans hδ₁_sub⟩

/-! ### Section 4: Main Theorem Proof -/

theorem S_h_4c2d_lorentz_family_j7_duality_v1_v1
    (h42fam : T_4_2_family_hit_flow_data)
    (h42rep : T_4_2_flow_reparam)
    (h42u : T_4_2_hit_unique)
    (hJ2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hJ6 : T_j_6_simultaneous_diagram_comparisons_v1)
    (hJ6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hJ7 : T_j_7_lorentz_antilinear_duality_v1)
    (h84rb : T_8_4_real_bridge)
    (hHitSym : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1) :
    T_h_4c2d_lorentz_family_j7_duality_v1 := by
  refine ⟨fun Λ _ _ comp => hJ6.2.2.2.2.2.1.1 Λ _ _ comp, ?_, ?_⟩
  · -- Part (2): Direct J.7 curved rank-4 antilinear duality family builder
    intro k L K_sub Ω_in r_G ρ_in B_N G gN φ_exp ψ_exp
      hK_comp hK_sym hΩ_open hK_sub hΩ_sym hrG hρ_in hBN hL_an hL_conj
      hgN_an hgN_bnd hφ_an hψ_an hgN_prop
    obtain ⟨R, T, hR_pos, h3RT, hR_lt, hFam⟩ := h42fam ρ_in B_N hρ_in
    obtain ⟨F_N, γ_N, hFN_an, hγN_an, hHit_in⟩ :=
      hFam (H1PassiveParameterV1 k) Ω_in gN hΩ_open hgN_an hgN_bnd (fun p hp => (hgN_prop p hp).1)
    have hT_pos : 0 < T := by linarith
    -- Local ODE solutions G_p around every p₀ ∈ K_sub via T_j_2 Clause (1.1)
    let Γ : (H1PassiveParameterV1 k × Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
      fun u => j6EinsteinLTConn (L u.1.1.1 u.1.1.2)
        (fun y => gN (u.1.1, y)) (fun y => F_N (u.1.1, y))
        (γ_N (u.1.1, u.1.2.1, u.1.2.2, u.2))
        (deriv (fun s => γ_N (u.1.1, u.1.2.1, u.1.2.2, s)) u.2)
    have hLocODE : ∀ p₀ ∈ K_sub,
        ∃ (G₀ : (H1PassiveParameterV1 k × Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ)
          (r₀ δ₀ : ℝ),
          J2IsHolomorphicRayTransport (p₀, (0 : Point), (0 : Point)) r₀ Γ G₀ ∧
          0 < δ₀ ∧ δ₀ < r₀ / 2 ∧ Metric.closedBall p₀ δ₀ ⊆ Ω_in := fun p₀ hp₀ =>
      let hp₀_in := hK_sub hp₀
      let hHit0 := hHit_in p₀ hp₀_in
      s35a_local_ode_at hJ2
        (fun z => j6EinsteinLTConn (L z.1.1.1 z.1.1.2)
          (fun y => gN (z.1.1, y)) (fun y => F_N (z.1.1, y)) z.1.2 z.2)
        hΩ_open hp₀_in hR_pos hT_pos
        (s35a_einsteinLTConn_param_analyticAt hp₀_in hR_pos hL_an
          (fun a b => (hgN_an a b).mono (Set.prod_mono subset_rfl (Metric.ball_subset_ball hR_lt.le)))
          (fun q hq => (hgN_bnd q ⟨hq.1, Metric.ball_subset_ball hR_lt.le hq.2⟩).1)
          (hgN_bnd (p₀, 0) ⟨hp₀_in, Metric.mem_ball_self hρ_in⟩).2.1
          hFN_an hHit0.2.2.2.2.2.1.1)
        hγN_an
        ⟨(hHit0.2.2.2.2.2.2.1.2 0 0 (by simpa using hR_pos) (by norm_num)).1,
         (hHit0.2.2.2.2.2.2.1.2 0 0 (by simpa using hR_pos) (by norm_num)).2.1⟩
    -- Finite cover of K_sub, symmetrize Ω_j7, and choose uniform radii (r_N, Tm_N)
    choose G_loc r_loc δ_loc hLocSpec using fun p : K_sub => hLocODE p.1 p.2
    obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover (fun p : K_sub => Metric.ball p.1 (δ_loc p))
      (fun _ => Metric.isOpen_ball) fun p hp =>
        Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hLocSpec ⟨p, hp⟩).2.1⟩
    let U_raw : Set (H1PassiveParameterV1 k) := ⋃ q ∈ s, Metric.ball q.1 (δ_loc q)
    let Ω_j7 : Set (H1PassiveParameterV1 k) := U_raw ∩ h4ConjParamV1 ⁻¹' U_raw
    have hUraw_open : IsOpen U_raw := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hΩj7_open : IsOpen Ω_j7 := hUraw_open.inter (hUraw_open.preimage s35a_h4ConjParam_cont)
    have hK_sub_j7 : K_sub ⊆ Ω_j7 := fun p hp => ⟨hs_cov hp, hs_cov (hK_sym p hp)⟩
    have hΩj7_sym : ∀ p ∈ Ω_j7, h4ConjParamV1 p ∈ Ω_j7 := fun p hp =>
      ⟨hp.2, by simpa [Set.mem_preimage, s35a_h4ConjParam_invol] using hp.1⟩
    have hCl_sub : closure Ω_j7 ⊆ ⋃ q ∈ s, Metric.closedBall q.1 (δ_loc q) :=
      (closure_mono Set.inter_subset_left).trans
        ((IsClosed.closure_subset_iff (s.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)).mpr
          (Set.iUnion₂_mono fun q _ => Metric.ball_subset_closedBall))
    have hCl_in : closure Ω_j7 ⊆ Ω_in := hCl_sub.trans (Set.iUnion₂_subset fun q _ => (hLocSpec q).2.2.2)
    have hΩj7_in : Ω_j7 ⊆ Ω_in := subset_closure.trans hCl_in
    have hCl_comp : IsCompact (closure Ω_j7) :=
      (s.isCompact_biUnion fun q _ => isCompact_closedBall q.1 (δ_loc q)).of_isClosed_subset
        isClosed_closure hCl_sub
    let r_ode_min : ℝ := if hs : s.Nonempty then s.inf' hs (fun q => r_loc q) else 1
    have hr_ode_pos : 0 < r_ode_min := by
      dsimp only [r_ode_min]; split_ifs with hs
      · exact (Finset.lt_inf'_iff hs).2 fun q _ => (hLocSpec q).1.1
      · exact one_pos
    have hr_ode_le : ∀ q ∈ s, r_ode_min ≤ r_loc q := fun q hq => by
      dsimp only [r_ode_min]; split_ifs with hs
      · exact Finset.inf'_le _ hq
      · exact absurd ⟨q, hq⟩ hs
    let c : ℝ := min (1 / 2) (r_ode_min / 10)
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let Tm_N : ℝ := min T (min (c * min T r_ode_min / 2) (R / 24))
    have hTm_pos : 0 < Tm_N :=
      lt_min hT_pos (lt_min (div_pos (mul_pos hc_pos (lt_min hT_pos hr_ode_pos)) (by norm_num)) (by positivity))
    have hTm_le_T : Tm_N ≤ T := min_le_left _ _
    let r_N : ℝ := min R (min (r_ode_min / 2) (min (Tm_N / 3) (R / 4)))
    have hrN_pos : 0 < r_N := lt_min hR_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    have hrN_le_R : r_N ≤ R := min_le_left _ _
    have hrN_lt_R : r_N < R :=
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)
    have h3rN : 3 * r_N ≤ Tm_N := by
      have h1 : r_N ≤ Tm_N / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hrN_lt_ode : r_N < r_ode_min := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hTm_div_c : Tm_N / c < min T r_ode_min := by
      have h1 : Tm_N ≤ c * min T r_ode_min / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_lt_iff₀ hc_pos]
      have hpos : 0 < c * min T r_ode_min := mul_pos hc_pos (lt_min hT_pos hr_ode_pos)
      have hcomm : min T r_ode_min * c = c * min T r_ode_min := mul_comm _ _
      linarith
    -- Geodesics stay in ball 0 R, so IsHitFlowData holds with ρ_N = R
    have hStay_R : ∀ p ∈ Ω_in, ∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        ‖γ_N (p, x, k, t)‖ < R := by
      intro p hp x k t hx hk ht
      have hHit := hHit_in p hp
      have hmv := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le (f := fun s => γ_N (p, x, k, s))
        (fun s hs => ((hHit.2.2.2.2.2.2.2.2.2.1 (x, k, s)
          ⟨hx.trans_le hrN_le_R, hk, mem_ball_zero_iff.mp hs⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt)
        (fun s hs => by
          have hv := (hHit.2.2.2.2.2.2.2.2.2.2.2.1 x k s (hx.trans_le hrN_le_R) hk
            (mem_ball_zero_iff.mp hs)).1
          calc ‖deriv (fun u => γ_N (p, x, k, u)) s‖
              = ‖(deriv (fun u => γ_N (p, x, k, u)) s - k) + k‖ := by rw [sub_add_cancel]
            _ ≤ ‖deriv (fun u => γ_N (p, x, k, u)) s - k‖ + ‖k‖ := norm_add_le _ _
            _ ≤ 6 := by linarith)
        (Metric.mem_ball_self hT_pos) (mem_ball_zero_iff.mpr (ht.trans_le hTm_le_T))
      have h0 : γ_N (p, x, k, 0) = x := (hHit.2.2.2.2.2.2.1.2 x k (hx.trans_le hrN_le_R) hk).1
      rw [h0, sub_zero] at hmv
      have hTcap : Tm_N ≤ R / 24 := (min_le_right _ _).trans (min_le_right _ _)
      have hxcap : ‖x‖ < R / 4 :=
        hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      calc ‖γ_N (p, x, k, t)‖ = ‖(γ_N (p, x, k, t) - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖γ_N (p, x, k, t) - x‖ + ‖x‖ := norm_add_le _ _
        _ < R := by linarith
    have hHit_N : ∀ p ∈ Ω_in,
        IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
          (fun x k t => γ_N (p, x, k, t)) R r_N 5 Tm_N := fun p hp => by
      have hH := hHit_in p hp
      exact ⟨hrN_pos, h3rN, hrN_lt_R, by norm_num, fun y hy => hH.2.2.2.2.1 y (hy.trans hR_lt),
        ⟨hH.2.2.2.2.2.1.1, fun x hx => hH.2.2.2.2.2.1.2 x (Metric.ball_subset_ball hrN_le_R hx)⟩,
        ⟨fun u hu => (hH.2.2.2.2.2.2.1.1 u ⟨hu.1.trans_le hrN_le_R, hu.2.1, hu.2.2.trans_le hTm_le_T⟩).mono
          (fun v hv => ⟨hv.1.trans_le hrN_le_R, hv.2.1, hv.2.2.trans_le hTm_le_T⟩),
         fun x k hx hk => let h := hH.2.2.2.2.2.2.1.2 x k (hx.trans_le hrN_le_R) hk
           ⟨h.1, h.2.1, fun t ht => h.2.2 t (ht.trans_le hTm_le_T)⟩⟩,
        fun d y z hy hz1 hz2 => hH.2.2.2.2.2.2.2.1 d y z (hy.trans_le hrN_le_R) hz1 hz2,
        hStay_R p hp,
        hH.2.2.2.2.2.2.2.2.2.1.mono (fun u hu => ⟨hu.1.trans_le hrN_le_R, hu.2.1, hu.2.2.trans_le hTm_le_T⟩),
        fun y hy => hH.2.2.2.2.2.2.2.2.2.2.1 y (hy.trans_le hrN_le_R),
        fun x k t hx hk ht => hH.2.2.2.2.2.2.2.2.2.2.2.1 x k t (hx.trans_le hrN_le_R) hk (ht.trans_le hTm_le_T),
        fun idx x k hx hk hkp t t' ht ht' =>
          hH.2.2.2.2.2.2.2.2.2.2.2.2 idx x k (hx.trans_le hrN_le_R) hk hkp t t'
            (ht.trans_le hTm_le_T) (ht'.trans_le hTm_le_T)⟩
    -- Scaled local ODE transports P_loc and global ODE-unique gluing P_LT
    let P_loc : K_sub → H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
      fun q u => G_loc q ((u.1, u.2.1, (c : ℂ) • u.2.2.1), u.2.2.2 / (c : ℂ))
    have hLoc_mem : ∀ q ∈ s, ∀ (p : H1PassiveParameterV1 k) (x k : Point) (t : ℂ),
        p ∈ Metric.ball q.1 (δ_loc q) → ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        ((p, x, (c : ℂ) • k), t / (c : ℂ)) ∈
          Metric.ball ((q.1, (0 : Point), (0 : Point)), (0 : ℂ)) (r_loc q) := by
      intro q hq p x k t hp hx hk ht
      have hro := hr_ode_le q hq
      rw [Metric.mem_ball]
      simp only [Prod.dist_eq, dist_zero_right, norm_smul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      refine max_lt (max_lt
        ((Metric.mem_ball.mp hp).trans ((hLocSpec q).2.2.1.trans (by linarith [(hLocSpec q).1.1])))
        (max_lt ((hx.trans hrN_lt_ode).trans_le hro) ?_))
        (((div_lt_div_of_pos_right ht hc_pos).trans (hTm_div_c.trans_le (min_le_right _ _))).trans_le hro)
      have hc_div : c ≤ r_ode_min / 10 := min_le_right _ _
      calc c * ‖k‖ < c * 5 := mul_lt_mul_of_pos_left hk hc_pos
        _ ≤ (r_ode_min / 10) * 5 := mul_le_mul_of_nonneg_right hc_div (by norm_num)
        _ < r_loc q := by linarith
    have hLoc_ode : ∀ q ∈ s, ∀ p ∈ Metric.ball q.1 (δ_loc q), ∀ x k : Point, ‖x‖ < r_N → ‖k‖ < 5 →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
          (fun t => j6EinsteinLTConn (L p.1 p.2) (fun y => gN (p, y)) (fun y => F_N (p, y))
            (γ_N (p, x, k, t)) (deriv (fun s => γ_N (p, x, k, s)) t))
          (fun t => P_loc q (p, x, k, t)) := by
      intro q hq p hp x k hx hk
      have hHit := hHit_in p ((hLocSpec q).2.2.2 (Metric.ball_subset_closedBall hp))
      refine s35a_scaled_ray_ode hTm_pos hc_ne (hLocSpec q).1.2.2.1 (hLocSpec q).1.2.2.2
        (fun t ht => hLoc_mem q hq p x k t hp hx hk ht) fun t ht => ?_
      have hck : ‖(c : ℂ) • k‖ < 5 := by
        have hc_half : c ≤ 1 / 2 := min_le_left _ _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]; nlinarith [norm_nonneg k]
      have htc : ‖t / (c : ℂ)‖ < T := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        exact (div_lt_div_of_pos_right ht hc_pos).trans (hTm_div_c.trans_le (min_le_left _ _))
      have hγ0 : γ_N (p, x, k, 0) = x := (hHit.2.2.2.2.2.2.1.2 x k (hx.trans_le hrN_le_R) hk).1
      have hd0 : deriv (fun s => γ_N (p, x, k, s)) 0 = k :=
        (hHit.2.2.2.2.2.2.1.2 x k (hx.trans_le hrN_le_R) hk).2.1
      have hrep := h42rep (fun y => gN (p, y)) (fun x k t => γ_N (p, x, k, t)) ρ_in R 5 T
        (fun y hy => ⟨(hHit.2.2.2.2.1 y hy).1, (hHit.2.2.2.2.1 y hy).2.2⟩)
        hHit.2.2.2.2.2.2.1 hHit.2.2.2.2.2.2.2.2.1 x k 0 (c : ℂ) (hx.trans_le hrN_le_R) hk
        (by simpa using hT_pos) (by rw [hγ0]; exact hx.trans_le hrN_le_R) (by rw [hd0]; exact hck)
        (t / (c : ℂ)) htc (by rw [zero_add, mul_div_cancel₀ _ hc_ne]; exact ht.trans_le hTm_le_T)
      rw [hγ0, hd0, zero_add, mul_div_cancel₀ _ hc_ne] at hrep
      dsimp only [Γ]; rw [hrep.1, hrep.2, s35a_einsteinLTConn_smul]
    let P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
      fun u => if h : ∃ q ∈ s, u.1 ∈ Metric.ball q.1 (δ_loc q) then P_loc h.choose u else 1
    have hPLT_eq_loc : ∀ q ∈ s, ∀ p ∈ Metric.ball q.1 (δ_loc q),
        ∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        P_LT (p, x, k, t) = P_loc q (p, x, k, t) := by
      intro q hq p hp x k t hx hk ht
      have hex : ∃ q' ∈ s, p ∈ Metric.ball q'.1 (δ_loc q') := ⟨q, hq, hp⟩
      change (if h : ∃ q' ∈ s, p ∈ Metric.ball q'.1 (δ_loc q') then P_loc h.choose (p, x, k, t) else 1) = _
      split_ifs
      have hp_in := (hLocSpec q).2.2.2 (Metric.ball_subset_closedBall hp)
      have hODE2 := hLoc_ode q hq p hp x k hx hk
      have hUniq := (hJ2.1.2.1 (Metric.ball (0 : ℂ) Tm_N) _ _ Metric.isOpen_ball (convex_ball 0 Tm_N)
        hODE2 fun u hu => (hJ6a.2.1 (L p.1 p.2) _ _ R _
          (hStay_R p hp_in x k u hx hk (mem_ball_zero_iff.mp hu))
          (hHit_N p hp_in).2.2.2.2.1 (hHit_in p hp_in).2.2.2.2.2.1 _).2.2.2.2).2.2.2.2.1
        0 (Metric.mem_ball_self hTm_pos) (fun u => P_loc hex.choose (p, x, k, u))
        (hLoc_ode hex.choose hex.choose_spec.1 p hex.choose_spec.2 x k hx hk)
        t (mem_ball_zero_iff.mpr ht)
      simpa [hODE2.2.1] using hUniq
    have hPLT_an : ∀ a b : Fin 4,
        AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × (Point × Point × ℂ) => P_LT u a b)
          (Ω_j7 ×ˢ flowDom r_N 5 Tm_N) := fun a b u hu => by
      obtain ⟨q, hqs, hqp⟩ := Set.mem_iUnion₂.mp hu.1.1
      let Lmap : (H1PassiveParameterV1 k × (Point × Point × ℂ)) →L[ℂ]
          ((H1PassiveParameterV1 k × Point × Point) × ℂ) :=
        ((ContinuousLinearMap.fst ℂ _ _).prod
          (((ContinuousLinearMap.fst ℂ Point (Point × ℂ)).comp (ContinuousLinearMap.snd ℂ _ _)).prod
            ((c : ℂ) • ((ContinuousLinearMap.fst ℂ Point ℂ).comp
              ((ContinuousLinearMap.snd ℂ Point (Point × ℂ)).comp (ContinuousLinearMap.snd ℂ _ _)))))).prod
        (((c : ℂ)⁻¹) • ((ContinuousLinearMap.snd ℂ Point ℂ).comp
          ((ContinuousLinearMap.snd ℂ Point (Point × ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))))
      have hflow_open : IsOpen (flowDom r_N 5 Tm_N) :=
        (isOpen_lt continuous_fst.norm continuous_const).inter
          ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
      refine (((hLocSpec q).1.2.1 a b _ (hLoc_mem q hqs u.1 u.2.1 u.2.2.1 u.2.2.2 hqp hu.2.1 hu.2.2.1 hu.2.2.2)).comp_of_eq
        (Lmap.analyticAt u) (by ext <;> simp [Lmap, div_eq_inv_mul])).congr
        (Filter.eventually_of_mem ((Metric.isOpen_ball.prod hflow_open).mem_nhds ⟨hqp, hu.2⟩) fun v hv => by
          have hLm : Lmap v = ((v.1, v.2.1, (c : ℂ) • v.2.2.1), v.2.2.2 / (c : ℂ)) := by
            ext <;> simp [Lmap, div_eq_inv_mul]
          change G_loc q (Lmap v) a b = P_LT v a b
          rw [hLm]
          exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
            (hPLT_eq_loc q hqs v.1 hv.1 v.2.1 v.2.2.1 v.2.2.2 hv.2.1 hv.2.2.1 hv.2.2.2).symm)
    have hPLT_ode : ∀ p ∈ Ω_j7, ∀ x k : Point, ‖x‖ < r_N → ‖k‖ < 5 →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
          (fun t => j6EinsteinLTConn (L p.1 p.2) (fun y => gN (p, y)) (fun y => F_N (p, y))
            (γ_N (p, x, k, t)) (deriv (fun s => γ_N (p, x, k, s)) t))
          (fun t => P_LT (p, x, k, t)) := fun p hp x k hx hk => by
      obtain ⟨q, hqs, hqp⟩ := Set.mem_iUnion₂.mp hp.1
      have hLoc := hLoc_ode q hqs p hqp x k hx hk
      have heq : ∀ t ∈ Metric.ball (0 : ℂ) Tm_N, P_LT (p, x, k, t) = P_loc q (p, x, k, t) :=
        fun t ht => hPLT_eq_loc q hqs p hqp x k t hx hk (mem_ball_zero_iff.mp ht)
      refine ⟨hLoc.1, by dsimp only; rw [heq 0 hLoc.1]; exact hLoc.2.1, fun t ht i j => ?_⟩
      dsimp only; rw [heq t ht]
      exact (hLoc.2.2 t ht i j).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun u hu =>
          congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (heq u hu))
    -- Assemble witnesses and verify all per-parameter clauses
    refine ⟨Ω_j7, R, r_N, 5, Tm_N, F_N, γ_N, P_LT,
      hΩj7_open, hK_sub_j7, hΩj7_in, hCl_comp, hCl_in, hΩj7_sym, hR_lt.le,
      hΩj7_open, hΩj7_sym, hrG, hR_pos, hrN_pos, hrN_le_R, by norm_num, h3rN,
      fun a b => ⟨(hgN_an a b).mono (Set.prod_mono hΩj7_in (Metric.ball_subset_ball hR_lt.le)),
        (hFN_an a b).mono (Set.prod_mono hΩj7_in subset_rfl)⟩,
      hφ_an.mono (Set.prod_mono hΩj7_in (Metric.ball_subset_ball hR_lt.le)),
      hψ_an.mono (Set.prod_mono hΩj7_in (Metric.ball_subset_ball hR_lt.le)),
      hγN_an.mono (Set.prod_mono hΩj7_in fun u hu => ⟨hu.1.trans_le hrN_le_R, hu.2.1, hu.2.2.trans_le hTm_le_T⟩),
      hPLT_an, fun p hp => ?_⟩
    let pbar := h4ConjParamV1 p
    let gP : MetricField := fun x => gN (p, x)
    let FP : Point → Matrix Index Index ℂ := fun x => F_N (p, x)
    let γP : Point → Point → ℂ → Point := fun x k t => γ_N (p, x, k, t)
    let PP : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun x k t => P_LT (p, x, k, t)
    let gPb : MetricField := fun x => gN (pbar, x)
    let FPb : Point → Matrix Index Index ℂ := fun x => F_N (pbar, x)
    let γPb : Point → Point → ℂ → Point := fun x k t => γ_N (pbar, x, k, t)
    let PPb : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun x k t => P_LT (pbar, x, k, t)
    have hp_in := hΩj7_in hp
    have hpb := hΩj7_sym p hp
    have hpb_in := hΩj7_in hpb
    have hgp := hgN_prop p hp_in
    have hHit := hHit_N p hp_in
    have hHitb := hHit_N pbar hpb_in
    have hRad := (hHit_in p hp_in).2.2.2.2.2.1
    have hRadb := (hHit_in pbar hpb_in).2.2.2.2.2.1
    have hTr := s35a_isHitTransition_of_hitFlow h42u hHit
    have hTrb := s35a_isHitTransition_of_hitFlow h42u hHitb
    have hgPairR : ∀ y : Point, ‖y‖ < R → gPb (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (gP y) :=
      fun y hy => hgp.2.2.2.2.2.2.2 y (mem_ball_zero_iff.mpr (hy.trans hR_lt))
    have hFPair : ∀ y : Point, ‖y‖ < R → FPb (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (FP y) :=
      hHitSym.1.2.1 (fun y hy => ⟨(hHit.2.2.2.2.1 y hy).1, (hHit.2.2.2.2.1 y hy).2.2⟩) hgPairR hRad hRadb
    have hγPair : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) = LorentzWavePair.sigma (γP x k t) ∧
        deriv (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
          LorentzWavePair.sigma (deriv (γP x k) t) :=
      fun x k t hx hk ht => hHitSym.1.2.2.1 hHit hHitb hgPairR hx hk t ht
    have hCoc := s35a_cocycle_and_det hJ2 hJ6a hHit hRad hTr
      (fun a b q hq => ((hPLT_an a b (p, q) ⟨hp, hq⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt) (hPLT_ode p hp)
    have hCocb := s35a_cocycle_and_det hJ2 hJ6a hHitb hRadb hTrb
      (fun a b q hq => ((hPLT_an a b (pbar, q) ⟨hpb, hq⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt) (hPLT_ode pbar hpb)
    have hODE_inf : ∀ x k : Point, ‖x‖ < r_N → ‖k‖ < 5 →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
          (fun t => j6EinsteinLTConn (L p.1 p.2) gP FP (γP x k t) (deriv (γP x k) t)) (fun t => PP x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm_N →
          j3PullbackTwoForm (PP x k t) (i3InfinityCov (L p.1 p.2 / 6)) = i3InfinityCov (L p.1 p.2 / 6) ∧
          j3PushforwardContraTwoForm (PP x k t) (i3InfinityContra (L p.1 p.2 / 6)) =
            i3InfinityContra (L p.1 p.2 / 6) := fun x k hx hk =>
      ⟨hPLT_ode p hp x k hx hk, fun t ht =>
        ((hJ2.2.2.2.1.1 (L p.1 p.2)).2.2.2.2.2.2.2.2.2 (Metric.ball (0 : ℂ) Tm_N)
          (fun s => SpinConnectionAlgebra.alpha (j6FrameConn gP FP (γP x k s) (deriv (γP x k) s)))
          (fun s => SpinConnectionAlgebra.beta (j6FrameConn gP FP (γP x k s) (deriv (γP x k) s)))
          (fun s => i3SolderMat ((FP (γP x k s))⁻¹.mulVec (deriv (γP x k) s))) (fun s => PP x k s)
          Metric.isOpen_ball (convex_ball 0 Tm_N)
          (fun s hs => by
            have hS := hJ6a.2.1 (L p.1 p.2) gP FP R (γP x k s)
              (hStay_R p hp_in x k s hx hk (mem_ball_zero_iff.mp hs)) hHit.2.2.2.2.1 hRad (deriv (γP x k) s)
            exact ⟨hS.2.1, hS.2.2.1⟩) (hPLT_ode p hp x k hx hk)).2 t (mem_ball_zero_iff.mpr ht)⟩
    have hPairConn : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        let ω₁ := j6FrameConn gP FP (γP x k (star t)) (deriv (γP x k) (star t))
        let ω₂ := j6FrameConn gPb FPb (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t)
          (deriv (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) t)
        SpinConnectionAlgebra.alpha ω₂ = (SpinConnectionAlgebra.beta ω₁).map star ∧
        SpinConnectionAlgebra.beta ω₂ = (SpinConnectionAlgebra.alpha ω₁).map star ∧
        i3SolderMat ((FPb (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t))⁻¹.mulVec
          (deriv (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) t)) =
          (i3SolderMat ((FP (γP x k (star t)))⁻¹.mulVec (deriv (γP x k) (star t)))).conjTranspose := by
      intro x k t hx hk ht
      have hst : ‖star t‖ < Tm_N := by simpa using ht
      have hγt := hγPair x k (star t) hx hk hst; rw [star_star] at hγt
      have hstay := hStay_R p hp_in x k (star t) hx hk hst
      have hω := s35a_frameConn_sigma_paired hHit.2.2.2.2.1 (fun y hy => (hHitb.2.2.2.2.1 y hy).2.1)
        hgPairR hRad hFPair hstay (deriv (γP x k) (star t))
      have hαβ := s35a_alpha_beta_sigmaMatrix (j6FrameConn gP FP (γP x k (star t)) (deriv (γP x k) (star t)))
      have hFinv : (FPb (LorentzWavePair.sigma (γP x k (star t))))⁻¹ =
          LorentzWavePair.sigmaMatrix (FP (γP x k (star t)))⁻¹ := by
        rw [hFPair _ hstay, ← s35a_sigmaMatrix_inv (s35a_frame_det_ne_zero (hRad.2 _ (mem_ball_zero_iff.mpr hstay)).2.1)]
      exact ⟨by rw [hγt.1, hγt.2, hω]; exact hαβ.1,
             by rw [hγt.1, hγt.2, hω]; exact hαβ.2,
             by rw [hγt.1, hγt.2, hFinv, s35a_sigma_mulVec, s35a_solder_sigma]⟩
    have hHerm : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_N → ‖k‖ < 5 → ‖t‖ < Tm_N →
        (PP x k (star t)).conjTranspose * j7HermitianH *
          PPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH := fun x k t hx hk ht =>
      (hJ6.2.2.2.2.1.2.2.2.1 (Metric.ball (0 : ℂ) Tm_N)
        (fun s => j6EinsteinLTConn (L p.1 p.2) gP FP (γP x k s) (deriv (γP x k) s))
        (fun s => j6EinsteinLTConn (L pbar.1 pbar.2) gPb FPb
          (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) s)
          (deriv (γPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) s))
        (fun s => PP x k s) (fun s => PPb (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) s)
        (convex_ball 0 Tm_N) (fun s hs => by simpa [Metric.mem_ball, dist_zero_right] using hs)
        (hPLT_ode p hp x k hx hk)
        (hPLT_ode pbar hpb _ _ (by rwa [s35a_sigma_norm]) (by rwa [s35a_sigma_norm]))
        fun s hs => by
          have hpc := hPairConn x k s hx hk (mem_ball_zero_iff.mp hs)
          have hsc : star (L p.1 p.2 / 6) = L pbar.1 pbar.2 / 6 := by rw [hL_conj p hp_in]; simp
          simpa only [j6EinsteinLTConn, hsc, hpc.1, hpc.2.1, hpc.2.2] using
            hJ6.2.2.2.2.1.2.2.1 (L p.1 p.2 / 6)
              (SpinConnectionAlgebra.alpha (j6FrameConn gP FP (γP x k (star s)) (deriv (γP x k) (star s))))
              (SpinConnectionAlgebra.beta (j6FrameConn gP FP (γP x k (star s)) (deriv (γP x k) (star s))))
              (i3SolderMat ((FP (γP x k (star s)))⁻¹.mulVec (deriv (γP x k) (star s))))).1
        t (mem_ball_zero_iff.mpr ht)
    have hOvSym : ∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ hitOverlap FP γP Tm_N r_N i j →
        h4LorentzRayInvV1 w ∈ hitOverlap FPb γPb Tm_N r_N i.swap j.swap ∧
        hitTransition FPb γPb Tm_N r_N (Equiv.refl _) i.swap j.swap (h4LorentzRayInvV1 w) =
          h4LorentzRayInvV1 (hitTransition FP γP Tm_N r_N (Equiv.refl _) i j w) ∧
        hitTime FPb γPb Tm_N (Equiv.refl _) (hitTransition FPb γPb Tm_N r_N (Equiv.refl _))
            i.swap j.swap (h4LorentzRayInvV1 w) =
          star (hitTime FP γP Tm_N (Equiv.refl _) (hitTransition FP γP Tm_N r_N (Equiv.refl _)) i j w) := by
      intro i j w hw
      have h2 := hHitSym.1.2.2.2 hHit hHitb le_rfl le_rfl hgPairR i j w hw
      exact ⟨h2.1, h2.2, s35a_hitTime_lorentzInv (fun y hy => hFPair y (hy.trans hrN_lt_R))
        hγPair hHit.2.2.2.2.2.2.2.1 hTr hTrb hw h2.1⟩
    have hPaired : J6CurvedLorentzPairedCocycle (fun i j => hitOverlap FP γP Tm_N r_N i j)
        (j2RayLTTransition (fun _ => 1) FP γP PP Tm_N (Equiv.refl _) (hitTransition FP γP Tm_N r_N (Equiv.refl _)))
        (j2RayLTTransition (fun _ => 1) FPb γPb PPb Tm_N (Equiv.refl _) (hitTransition FPb γPb Tm_N r_N (Equiv.refl _)))
        Prod.swap h4LorentzRayInvV1 :=
      hJ6.2.2.2.2.1.2.2.2.2 (L p.1 p.2) gP gPb (fun i j => hitOverlap FP γP Tm_N r_N i j)
        (fun _ => 1) (fun _ => 1) FP FPb γP γPb PP PPb Tm_N (Equiv.refl _)
        (hitTransition FP γP Tm_N r_N (Equiv.refl _)) (hitTransition FPb γPb Tm_N r_N (Equiv.refl _))
        Prod.swap h4LorentzRayInvV1 fun i j w hw => by
          have hov := hOvSym i j w hw
          rcases s35a_hitTime_eq_of_isHitTransition hTrb hov.1 with ⟨_, hhit2⟩
          have hkx : ‖canonDir FP i w‖ < 5 := hHit.2.2.2.2.2.2.2.1 i (hitBase i w) (hitDir w) hw.1.1 hw.1.2.1 hw.1.2.2
          have hy2 : hitBase i.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase i w) :=
            s35a_hitBase_lorentzInv i w
          have hk2 : canonDir FPb i.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (canonDir FP i w) := by
            unfold canonDir
            rw [hy2, s35a_nullDir_lorentzInv, hFPair _ (hw.1.1.trans hrN_lt_R), s35a_sigma_mulVec]
          have hOdeB : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm_N)
              (fun t => j6EinsteinLTConn (star (L p.1 p.2)) gPb FPb
                (γPb (hitBase i.swap (h4LorentzRayInvV1 w)) (canonDir FPb i.swap (h4LorentzRayInvV1 w)) t)
                (deriv (γPb (hitBase i.swap (h4LorentzRayInvV1 w)) (canonDir FPb i.swap (h4LorentzRayInvV1 w))) t))
              (fun t => PPb (hitBase i.swap (h4LorentzRayInvV1 w)) (canonDir FPb i.swap (h4LorentzRayInvV1 w)) t) := by
            rw [← hL_conj p hp_in]
            exact hPLT_ode pbar hpb _ _ (by rw [hy2, s35a_sigma_norm]; exact hw.1.1)
              (by rw [hk2, s35a_sigma_norm]; exact hkx)
          exact ⟨Matrix.det_one, Matrix.det_one, Matrix.det_one, Matrix.det_one, by simp, by simp,
            hhit2.1, by rw [hov.2.2, star_star], hPLT_ode p hp _ _ hw.1.1 hkx, hOdeB,
            fun t ht => by
              dsimp only [Equiv.refl_apply]; rw [hy2, hk2]
              exact hPairConn (hitBase i w) (canonDir FP i w) t hw.1.1 hkx ht⟩
    refine ⟨⟨hR_pos, hgp.2.1.2.1, fun x hx => hgp.2.1.2.2 x (Metric.ball_subset_ball hR_lt.le hx)⟩,
      hgp.2.2.1, hRad, hHit, hTr,
      hgp.2.2.2.1, hgp.2.2.2.2.1, hgp.2.2.2.2.2.1, hgp.2.2.2.2.2.2.1,
      fun x hx => ⟨hgPairR x (mem_ball_zero_iff.mp hx), hFPair x (mem_ball_zero_iff.mp hx)⟩,
      hODE_inf, hCoc.1,
      fun x k t hx hk ht => ⟨(hγPair x k t hx hk ht).1, hHerm x k t hx hk ht⟩,
      hOvSym, hPaired,
      fun i j w hw Z => ⟨s35a_antilinearDual_from_paired (hPaired i j w hw)
          (hCocb.1.2.1 i.swap j.swap (h4LorentzRayInvV1 w) (hOvSym i j w hw).1) Z,
        hJ7.1.2.2.2.2.2.2.1 Z⟩, ?_, fun i w => s35a_flag_duality hJ7 i w,
      fun x k t X hx hk ht => s35a_pointPlane_duality hJ7 (hHerm x k t hx hk ht)
        (hCocb.2 _ _ t (by rwa [s35a_sigma_norm]) (by rwa [s35a_sigma_norm]) ht) X, ?_⟩
    · rw [(s35a_i3_eq_j7_infinity (L p.1 p.2 / 6)).1, (s35a_i3_eq_j7_infinity (L pbar.1 pbar.2 / 6)).2,
        show L pbar.1 pbar.2 / 6 = star (L p.1 p.2 / 6) by rw [hL_conj p hp_in]; simp]
      exact (hJ7.2.2.2.1.2.2.2.1 (L p.1 p.2 / 6)).1
    · intro hRealP
      have hLR : IsLorentzRealGerm gP :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos)) fun x hx => by
          simpa [gP, gPb, pbar, hRealP] using hgPairR x (mem_ball_zero_iff.mp hx)
      have hEinR : IsMarkedEinsteinGerm (((L p.1 p.2).re : ℝ) : ℂ) gP := by
        simpa only [s35a_ofReal_re_eq (by rw [← hL_conj p hp_in, show h4ConjParamV1 p = p from hRealP])] using hgp.2.2.1
      obtain ⟨hRealEin, hComp⟩ := h84rb.2.1 (L p.1 p.2).re gP hEinR hLR
      exact ⟨hLR, hRealEin, hComp,
        by simpa only [FPb, γPb, PPb, FP, γP, PP, pbar, hRealP] using hPaired,
        fun x k t hx hk ht hxs hks => by
          simpa only [PPb, PP, pbar, hRealP, hxs, hks, Complex.star_def, Complex.conj_ofReal] using
            hHerm x k (t : ℂ) hx hk ht⟩
  · -- Part (3): Monotonicity of IsCurvedLorentzDualityFamilyV1 under symmetric open shrinking
    intro k L Ω₁ Ω₂ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT hΩ₂ hSub hSym hCurv
    rcases hCurv with ⟨_, _, hrG, hρN, hrN, hrNρ, hKN, h3rN, hGF, hφ, hψ, hγ, hP, hPt⟩
    exact ⟨hΩ₂, hSym, hrG, hρN, hrN, hrNρ, hKN, h3rN,
      fun a b => ⟨(hGF a b).1.mono (Set.prod_mono hSub subset_rfl),
        (hGF a b).2.mono (Set.prod_mono hSub subset_rfl)⟩,
      hφ.mono (Set.prod_mono hSub subset_rfl), hψ.mono (Set.prod_mono hSub subset_rfl),
      hγ.mono (Set.prod_mono hSub subset_rfl),
      fun a b => (hP a b).mono (Set.prod_mono hSub subset_rfl), fun p hp => hPt p (hSub hp)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
