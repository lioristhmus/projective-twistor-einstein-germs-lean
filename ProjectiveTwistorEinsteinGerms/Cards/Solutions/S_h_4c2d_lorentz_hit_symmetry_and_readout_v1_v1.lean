module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Solution Card for S3 Helper S3.1b1 (`S_h_4c2d_lorentz_hit_symmetry_and_readout_v1_v1`)

Proves `T_h_4c2d_lorentz_hit_symmetry_and_readout_v1`:
1. Radial-frame uniqueness & paired Schwarz symmetry of radial frames, geodesics, and hit overlaps.
2. Five-point null rank-1 polarization readout & global quadratic matrix identity `Qmat ∝ η`.
3. Uniform radial-segment hit-overlap preservation for compactly bounded families of hit flows.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Primitives & Paired Schwarz Symmetry of Frames, Geodesics, and Hit Overlaps -/

private lemma s31b1_mat_inv_one : (1 : Matrix Index Index ℂ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

private lemma s31b1_sigma_norm (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ := by
  simp only [Pi.norm_def, LorentzWavePair.sigma]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a _ => ?_
    simpa [nnnorm_star] using Finset.le_sup (f := fun b => ‖x b‖₊) (Finset.mem_univ a.swap)
  · refine Finset.sup_le fun a _ => ?_
    have h := Finset.le_sup (f := fun b => ‖starRingEnd ℂ (x b.swap)‖₊) (Finset.mem_univ a.swap)
    simpa [nnnorm_star] using h

private lemma s31b1_sigma_smul (c : ℂ) (x : Point) :
    LorentzWavePair.sigma (c • x) = star c • LorentzWavePair.sigma x := by
  funext a; simp [LorentzWavePair.sigma, map_mul]

private lemma s31b1_sigma_zero : LorentzWavePair.sigma (0 : Point) = 0 := by
  funext a; simp [LorentzWavePair.sigma]

private lemma s31b1_hitBase_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
  funext ⟨a, b⟩
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]

private lemma s31b1_nullDir_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    nullDir c.swap (hitDir (h4LorentzRayInvV1 w)) = LorentzWavePair.sigma (nullDir c (hitDir w)) := by
  funext ⟨a, b⟩
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [nullDir, hitDir, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Spinor, p1Hat, mul_comm]

private lemma s31b1_sigmaMatrix_mulVec (M : Matrix Index Index ℂ) (v : Point) :
    (LorentzWavePair.sigmaMatrix M).mulVec (LorentzWavePair.sigma v) =
      LorentzWavePair.sigma (M.mulVec v) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, LorentzWavePair.sigmaMatrix, LorentzWavePair.sigma,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap, map_add, map_mul]
  ring

private lemma s31b1_hasDerivAt_pi {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ} {v : ι → ℂ} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  convert hpi using 1
  ext i; simp

private lemma s31b1_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private lemma s31b1_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := by
  intro i j
  have hAdjAn : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    have hEq : (fun z => (M z).adjugate i j) =
        fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
      funext z; rw [Matrix.adjugate_apply]
    rw [hEq]
    refine s31b1_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  have hInvEq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hInvEq]
  exact ((s31b1_analyticAt_det hAn).inv hDet).fun_mul hAdjAn

private lemma s31b1_const_of_hasDerivAt_zero {D : Set ℂ} {f : ℂ → ℂ} {s0 t : ℂ}
    (hconv : Convex ℝ D) (hs0 : s0 ∈ D) (ht : t ∈ D)
    (hd : ∀ u ∈ D, HasDerivAt f 0 u) : f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1 : ℝ) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) • s0 + x • t) ((-1 : ℝ) • s0 + (1 : ℝ) • t) u :=
      (h1.smul_const s0).fun_add ((hasDerivAt_id u).smul_const t)
    exact h2.congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := fun u hu => by
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [((hcomp u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        ((uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)) u hu)]
      ext; simp)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simpa [γ] using hconst.symm

private lemma s31b1_hasDerivAt_mat_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {dM : Matrix n n ℂ} {t : ℂ}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun s => M s i j) t) (hDet : (M t).det ≠ 0)
    (hDer : ∀ i j : n, HasDerivAt (fun s => M s i j) (dM i j) t) :
    ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (-((M t)⁻¹ * dM * (M t)⁻¹) i j) t := by
  have hInvAn := s31b1_analyticAt_inv hAn hDet
  let dMinv : Matrix n n ℂ := Matrix.of fun i j => deriv (fun s => (M s)⁻¹ i j) t
  have hInvDer : ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (dMinv i j) t :=
    fun i j => (hInvAn i j).differentiableAt.hasDerivAt
  have hEvUnit : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    Filter.Eventually.mono ((s31b1_analyticAt_det hAn).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hDet)) fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hProd0 : dM * (M t)⁻¹ + M t * dMinv = 0 := by
    ext i j
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hDer i k).fun_mul (hInvDer k j)
    have hconst : (fun s => ∑ k : n, M s i k * (M s)⁻¹ k j) =ᶠ[𝓝 t] fun _ => (1 : Matrix n n ℂ) i j :=
      hEvUnit.mono fun s hs => by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv (M s) hs) i) j
    have heq := hsum.unique ((hasDerivAt_const t ((1 : Matrix n n ℂ) i j)).congr_of_eventuallyEq hconst)
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Finset.sum_add_distrib, add_comm] using heq
  have hMinv_eq : dMinv = -((M t)⁻¹ * dM * (M t)⁻¹) := by
    have h1 := congrArg (fun X => (M t)⁻¹ * X) hProd0
    simp only [mul_add, mul_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  intro i j; rw [← Matrix.neg_apply, ← congrFun (congrFun hMinv_eq i) j]; exact hInvDer i j

private lemma s31b1_frame_det_ne_zero {gmat Fmat : Matrix Index Index ℂ}
    (hO : Fmat.transpose * gmat * Fmat = FixedTangent.metric) : Fmat.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det hO
  simp only [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul] at hd
  have hm := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one, ← hd, mul_zero] at hm
  exact zero_ne_one hm

private lemma s31b1_radial_frame_ray_ode {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {ρ δ : ℝ} {v : Point} (hδpos : 0 < δ)
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (hRad : IsRadialFrameOn g ρ F)
    (hv : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖t • v‖ < ρ) :
    (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k, AnalyticAt ℂ (fun s => F (s • v) m k) t) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k,
      HasDerivAt (fun s => F (s • v) m k)
        (-(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (t • v) a b m * v a) * F (t • v) b k)) t := by
  have hAn : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k, AnalyticAt ℂ (fun s => F (s • v) m k) t :=
    fun t ht m k => ((hRad.2 (t • v) (mem_ball_zero_iff.mpr (hv t ht))).1 m k).comp_of_eq
      (analyticAt_id.smul analyticAt_const) rfl
  refine ⟨hAn, fun t ht m k => ?_⟩
  have hEq_ne : ∀ s ∈ Metric.ball (0 : ℂ) δ, s ≠ 0 →
      deriv (fun u => F (u • v) m k) s =
        -(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k) := by
    intro s hs hs0
    have hFdiff : HasFDerivAt (fun y => F y m k) (fderiv ℂ (fun y => F y m k) (s • v)) (s • v) :=
      ((hRad.2 (s • v) (mem_ball_zero_iff.mpr (hv s hs))).1 m k).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun u => F (u • v) m k)
        (fderiv ℂ (fun y => F y m k) (s • v) v) s := by
      have hlin : HasDerivAt (fun u : ℂ => u • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      exact hFdiff.comp_hasDerivAt s hlin
    have hode := (hRad.2 (s • v) (mem_ball_zero_iff.mpr (hv s hs))).2.2 m k
    have hscale : s * fderiv ℂ (fun y => F y m k) (s • v) v =
        fderiv ℂ (fun y => F y m k) (s • v) (s • v) := by
      rw [map_smul, smul_eq_mul]
    have hsum : ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (s • v) a b m *
          (s • v) a * F (s • v) b k =
        s * (∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (s • v) a b m *
            v a) * F (s • v) b k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomp.deriv]
    apply mul_left_cancel₀ hs0
    rw [hscale, mul_neg, ← hsum]
    exact eq_neg_of_add_eq_zero_left hode
  by_cases ht0 : t = 0
  · subst ht0
    have hcontL : ContinuousAt (fun s : ℂ => deriv (fun u => F (u • v) m k) s) (0 : ℂ) :=
      (hAn (0 : ℂ) (Metric.mem_ball_self hδpos) m k).deriv.continuousAt
    have hcontR : ContinuousAt (fun s : ℂ => -(∑ b : Index, (∑ a : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (s • v) a b m * v a) * F (s • v) b k)) (0 : ℂ) := by
      have h0v : ‖(0 : ℂ) • v‖ < ρ := hv 0 (Metric.mem_ball_self hδpos)
      have hAnR : AnalyticAt ℂ (fun s : ℂ => ∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k) (0 : ℂ) :=
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            ((ActualMetricCovariantSlotCommutator.analyticAt_connection g ((0 : ℂ) • v)
              (hg _ h0v).1 (hg _ h0v).2 a b m).comp_of_eq
              (analyticAt_id.smul analyticAt_const) rfl).fun_mul analyticAt_const).fun_mul
            (hAn 0 (Metric.mem_ball_self hδpos) b k)
      exact hAnR.fun_neg.continuousAt
    have hev : (fun s : ℂ => deriv (fun u => F (u • v) m k) s) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun s : ℂ => -(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos)),
        self_mem_nhdsWithin] with s hs hs0
      exact hEq_ne s hs hs0
    have h0eq := tendsto_nhds_unique (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    rw [← h0eq]
    exact (hAn (0 : ℂ) (Metric.mem_ball_self hδpos) m k).differentiableAt.hasDerivAt
  · rw [← hEq_ne t ht ht0]
    exact (hAn t ht m k).differentiableAt.hasDerivAt

private lemma s31b1_radial_frame_unique {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (h1 : IsRadialFrameOn g ρ F₁) (h2 : IsRadialFrameOn g ρ F₂) :
    ∀ y : Point, ‖y‖ < ρ → F₁ y = F₂ y := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; rw [h1.1, h2.1]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let δ : ℝ := (1 + ρ / ‖y‖) / 2
  have h1δ : 1 < δ := by have : 1 < ρ / ‖y‖ := (one_lt_div hypos).mpr hy; dsimp [δ]; linarith
  have hδpos : 0 < δ := by linarith
  have hty : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖t • y‖ < ρ := fun t ht => by
    have hδlt : δ < ρ / ‖y‖ := by have : 1 < ρ / ‖y‖ := (one_lt_div hypos).mpr hy; dsimp [δ]; linarith
    rw [norm_smul]
    exact (mul_lt_mul_of_pos_right ((by simpa [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < δ).trans hδlt)
      hypos).trans_eq (div_mul_cancel₀ ρ hypos.ne')
  have hRay1 := s31b1_radial_frame_ray_ode hδpos hg h1 hty
  have hRay2 := s31b1_radial_frame_ray_ode hδpos hg h2 hty
  let A : ℂ → Matrix Index Index ℂ := fun t => Matrix.of fun m b =>
    ∑ a : Index, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
      (t • y) a b m * y a
  let Y₁ : ℂ → Matrix Index Index ℂ := fun t => F₁ (t • y)
  let Y₂ : ℂ → Matrix Index Index ℂ := fun t => F₂ (t • y)
  have hY₂_det : ∀ t ∈ Metric.ball (0 : ℂ) δ, (Y₂ t).det ≠ 0 :=
    fun t ht => s31b1_frame_det_ne_zero (h2.2 _ (mem_ball_zero_iff.mpr (hty t ht))).2.1
  have hconst : ∀ m k, ((Y₂ 1)⁻¹ * Y₁ 1) m k = ((Y₂ 0)⁻¹ * Y₁ 0) m k := fun m k => by
    refine s31b1_const_of_hasDerivAt_zero (f := fun s => ((Y₂ s)⁻¹ * Y₁ s) m k)
      (convex_ball 0 δ) (Metric.mem_ball_self hδpos)
      (by simpa [Metric.mem_ball, dist_zero_right] using h1δ) fun t ht => ?_
    have hinv_der := s31b1_hasDerivAt_mat_inv (M := Y₂) (dM := -(A t * Y₂ t))
      (hRay2.1 t ht) (hY₂_det t ht) (fun a b => (hRay2.2 t ht a b).congr_deriv (by rw [Matrix.neg_apply, Matrix.mul_apply]; rfl))
    have h1_der : ∀ a b, HasDerivAt (fun s => Y₁ s a b) ((-(A t * Y₁ t)) a b) t :=
      fun a b => (hRay1.2 t ht a b).congr_deriv (by rw [Matrix.neg_apply, Matrix.mul_apply]; rfl)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hinv_der m r).fun_mul (h1_der r k)
    refine hsum.congr_deriv ?_
    have hY₂mul : Y₂ t * (Y₂ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hY₂_det t ht))
    have hneg : ∀ i, -(((Y₂ t)⁻¹ * -(A t * Y₂ t) * (Y₂ t)⁻¹) m i) = ((Y₂ t)⁻¹ * A t) m i := fun i => by
      rw [← Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
        hY₂mul, Matrix.mul_one]
    have hterm : ∀ r : Index,
        -(((Y₂ t)⁻¹ * -(A t * Y₂ t) * (Y₂ t)⁻¹) m r) * Y₁ t r k + (Y₂ t)⁻¹ m r * (-(A t * Y₁ t)) r k =
          ((Y₂ t)⁻¹ * A t) m r * Y₁ t r k - (Y₂ t)⁻¹ m r * (A t * Y₁ t) r k := fun r => by
      rw [hneg r, Matrix.neg_apply]; ring
    have hsum_eq : ∑ r : Index,
        (-(((Y₂ t)⁻¹ * -(A t * Y₂ t) * (Y₂ t)⁻¹) m r) * Y₁ t r k + (Y₂ t)⁻¹ m r * (-(A t * Y₁ t)) r k) =
        (((Y₂ t)⁻¹ * A t) * Y₁ t - (Y₂ t)⁻¹ * (A t * Y₁ t)) m k := by
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_eq, Matrix.mul_assoc, sub_self, Matrix.zero_apply]
  have hmat : (Y₂ 1)⁻¹ * Y₁ 1 = 1 := by
    ext m k
    rw [hconst m k]
    have hY0 : Y₁ 0 = 1 ∧ Y₂ 0 = 1 := ⟨by simp [Y₁, h1.1], by simp [Y₂, h2.1]⟩
    rw [hY0.1, hY0.2, s31b1_mat_inv_one, Matrix.one_mul]
  have hY1_eq : Y₁ 1 = Y₂ 1 := by
    calc Y₁ 1 = (Y₂ 1 * (Y₂ 1)⁻¹) * Y₁ 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
            (hY₂_det 1 (by simpa [Metric.mem_ball, dist_zero_right] using h1δ))), Matrix.one_mul]
      _ = Y₂ 1 * ((Y₂ 1)⁻¹ * Y₁ 1) := Matrix.mul_assoc _ _ _
      _ = Y₂ 1 := by rw [hmat, Matrix.mul_one]
  simpa [Y₁, Y₂] using hY1_eq

private lemma s31b1_hasDerivAt_schwarz {f : ℂ → ℂ} {v t : ℂ}
    (hf : HasDerivAt f v (star t)) :
    HasDerivAt (fun s : ℂ => star (f (star s))) (star v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcomp := (Complex.continuous_conj.continuousAt (x := v)).tendsto.comp hf
  have hstar_tend : Tendsto (fun s : ℂ => star s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))),
      eventually_nhdsWithin_of_forall fun s hs => by simpa using star_ne_zero.mpr hs⟩
  refine (hcomp.comp hstar_tend).congr' (eventually_nhdsWithin_of_forall fun s _ => ?_)
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub,
    map_add, Complex.conj_conj]

private lemma s31b1_connection_sigma_paired {g gbar : MetricField} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {y : Point} (hy : ‖y‖ < ρ) (a b m : Index) :
    connection gbar (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gbar)
        (LorentzWavePair.sigma y) a.swap b.swap m.swap =
      star (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) := by
  have hgb_inv : ∀ z : Point, ‖z‖ < ρ →
      (gbar (LorentzWavePair.sigma z))⁻¹ = LorentzWavePair.sigmaMatrix (g z)⁻¹ := fun z hz => by
    have hmul : gbar (LorentzWavePair.sigma z) * LorentzWavePair.sigmaMatrix (g z)⁻¹ = 1 := by
      rw [hpair z hz, ← LorentzWavePair.sigmaMatrix_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg z hz).2), LorentzWavePair.sigmaMatrix_one]
    exact Matrix.inv_eq_right_inv hmul
  have hpart : ∀ (r p q : Index),
      coordPartial r.swap (fun z => gbar z p.swap q.swap) (LorentzWavePair.sigma y) =
        star (coordPartial r (fun z => g z p q) y) := fun r p q => by
    unfold coordPartial
    have hfn : (fun t : ℂ => gbar (shift (LorentzWavePair.sigma y) r.swap t) p.swap q.swap) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => star (g (shift y r (star t)) p q)) := by
      have hopen : IsOpen {t : ℂ | ‖shift y r (star t)‖ < ρ} :=
        isOpen_lt ((CoordinateFields.continuous_shift y r).comp continuous_star).norm continuous_const
      filter_upwards [hopen.mem_nhds (by simpa [CoordinateFields.shift_zero] using hy)] with t ht
      have hsh : shift (LorentzWavePair.sigma y) r.swap t = LorentzWavePair.sigma (shift y r (star t)) := by
        funext c
        by_cases hcr : c = r.swap
        · subst hcr; simp [shift, LorentzWavePair.sigma]
        · have hcne : c.swap ≠ r := fun h => hcr (by rw [← h, Prod.swap_swap])
          simp [shift, LorentzWavePair.sigma, hcr, hcne]
      rw [hsh, hpair _ ht]
      simp [LorentzWavePair.sigmaMatrix]
    have hder : HasDerivAt (fun t : ℂ => g (shift y r t) p q)
        (deriv (fun t : ℂ => g (shift y r t) p q) (0 : ℂ)) (star (0 : ℂ)) := by
      rw [star_zero]
      have hsh0 : AnalyticAt ℂ (shift y r) (0 : ℂ) := by
        refine analyticAt_pi_iff.mpr fun c => ?_
        by_cases hcr : c = r
        · subst hcr; simp only [shift, ite_true]; exact analyticAt_const.add analyticAt_id
        · simp only [shift, hcr, ite_false]; exact analyticAt_const
      exact (((hg y hy).1 p q).comp_of_eq hsh0 (CoordinateFields.shift_zero y r)).differentiableAt.hasDerivAt
    have hsch := s31b1_hasDerivAt_schwarz hder
    rw [hfn.deriv_eq, hsch.deriv]
  unfold connection CoordinateCurvature.lowerConnection metricFirst
  simp only [ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, Matrix.mulVec, dotProduct,
    Complex.star_def, map_sum, map_mul, map_div₀, map_sub, map_add]
  have hsum_swap : ∀ f : Index → ℂ, (∑ c : Index, f c.swap) = ∑ c : Index, f c := fun f =>
    Fintype.sum_equiv (Equiv.prodComm SpinIndex SpinIndex) _ _ fun _ => rfl
  conv_lhs => rw [← hsum_swap]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hinv := congrFun (congrFun (hgb_inv y hy) m.swap) c.swap
  simp only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] at hinv
  rw [hinv, hpart a b c, hpart b a c, hpart c a b]
  simp only [Complex.star_def]

private lemma s31b1_frame_sigma_paired (h84c : T_8_4_conj_holomorphic)
    {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    (hRad : IsRadialFrameOn g ρ F) (hRadBar : IsRadialFrameOn gbar ρ Fbar) :
    ∀ y : Point, ‖y‖ < ρ → Fbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y) := by
  let F₂ : Point → Matrix Index Index ℂ := fun x =>
    LorentzWavePair.sigmaMatrix (Fbar (LorentzWavePair.sigma x))
  have hRad2 : IsRadialFrameOn g ρ F₂ := by
    refine ⟨by simp [F₂, s31b1_sigma_zero, hRadBar.1, LorentzWavePair.sigmaMatrix_one], fun x hx => ?_⟩
    have hx' : LorentzWavePair.sigma x ∈ Metric.ball (0 : Point) ρ := by
      simpa [mem_ball_zero_iff, s31b1_sigma_norm] using hx
    have hx_lt : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
    have hAn : ∀ i k, AnalyticAt ℂ (fun y => F₂ y i k) x := fun i k => by
      have h := h84c.2.2.2.2.1 (fun z => Fbar z i.swap k.swap) (LorentzWavePair.sigma x)
        ((hRadBar.2 _ hx').1 i.swap k.swap)
      rwa [LorentzWavePair.sigma_sigma] at h
    have hOrth : (F₂ x)ᵀ * g x * F₂ x = FixedTangent.metric := by
      have hO := (hRadBar.2 _ hx').2.1
      have hs := congrArg LorentzWavePair.sigmaMatrix hO
      rw [LorentzWavePair.sigmaMatrix_mul, LorentzWavePair.sigmaMatrix_mul,
        LorentzWavePair.sigmaMatrix_metric, hpair x hx_lt, LorentzWavePair.sigmaMatrix_sigmaMatrix] at hs
      have hTr : LorentzWavePair.sigmaMatrix (Fbar (LorentzWavePair.sigma x))ᵀ = (F₂ x)ᵀ := by
        ext a b; rfl
      simpa only [F₂, hTr] using hs
    refine ⟨hAn, hOrth, fun m k => ?_⟩
    have hline : HasDerivAt (fun s : ℂ => F₂ (s • x) m k)
        (fderiv ℂ (fun y => F₂ y m k) x x) (1 : ℂ) := by
      have h1 : HasDerivAt (fun s : ℂ => s • x) x (1 : ℂ) := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const x
      have hF : HasFDerivAt (fun y => F₂ y m k) (fderiv ℂ (fun y => F₂ y m k) x) ((1 : ℂ) • x) := by
        rw [one_smul]; exact (hAn m k).differentiableAt.hasFDerivAt
      exact hF.comp_hasDerivAt (1 : ℂ) h1
    have hlineB : HasDerivAt (fun s : ℂ => Fbar (s • LorentzWavePair.sigma x) m.swap k.swap)
        (fderiv ℂ (fun y => Fbar y m.swap k.swap) (LorentzWavePair.sigma x) (LorentzWavePair.sigma x)) (star (1 : ℂ)) := by
      rw [star_one]
      have h1 : HasDerivAt (fun s : ℂ => s • LorentzWavePair.sigma x) (LorentzWavePair.sigma x) (1 : ℂ) := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const (LorentzWavePair.sigma x)
      have hFb : HasFDerivAt (fun y => Fbar y m.swap k.swap)
          (fderiv ℂ (fun y => Fbar y m.swap k.swap) (LorentzWavePair.sigma x)) ((1 : ℂ) • LorentzWavePair.sigma x) := by
        rw [one_smul]; exact ((hRadBar.2 _ hx').1 m.swap k.swap).differentiableAt.hasFDerivAt
      exact hFb.comp_hasDerivAt (1 : ℂ) h1
    have hsch := s31b1_hasDerivAt_schwarz hlineB
    have hfn : (fun s : ℂ => F₂ (s • x) m k) =
        fun s : ℂ => star (Fbar (star s • LorentzWavePair.sigma x) m.swap k.swap) := by
      funext s; simp [F₂, LorentzWavePair.sigmaMatrix, s31b1_sigma_smul]
    rw [hfn] at hline
    have hfd := hline.unique hsch
    rw [hfd]
    have hodeB := (hRadBar.2 _ hx').2.2 m.swap k.swap
    have hodeB' := congrArg star hodeB
    simp only [Complex.star_def, map_add, map_zero, map_sum, map_mul] at hodeB'
    rw [← hodeB']
    congr 1
    have hsum_swap : ∀ f : Index → ℂ, (∑ c : Index, f c.swap) = ∑ c : Index, f c := fun f =>
      Fintype.sum_equiv (Equiv.prodComm SpinIndex SpinIndex) _ _ fun _ => rfl
    conv_lhs => rw [← hsum_swap]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [← hsum_swap]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := s31b1_connection_sigma_paired hg hpair hx_lt a.swap b.swap m
    simp only [Prod.swap_swap, Complex.star_def] at hc
    rw [hc, starRingEnd_self_apply]
    simp only [F₂, LorentzWavePair.sigmaMatrix, LorentzWavePair.sigma, Prod.swap_swap,
      starRingEnd_self_apply]
  intro y hy
  have heq := s31b1_radial_frame_unique hg hRad hRad2 y hy
  rw [heq]
  exact (LorentzWavePair.sigmaMatrix_sigmaMatrix _).symm

private lemma s31b1_geodesic_sigma_paired (h42u : T_4_2_geodesic_unique)
    {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ}
    {γ γbar : Point → Point → ℂ → Point} {ρ r K Tm : ℝ}
    (hHit : IsHitFlowData g F γ ρ r K Tm) (hHitBar : IsHitFlowData gbar Fbar γbar ρ r K Tm)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {x k : Point} (hx : ‖x‖ < r) (hk : ‖k‖ < K) :
    ∀ t : ℂ, ‖t‖ < Tm →
      γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
        LorentzWavePair.sigma (γ x k t) ∧
      deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
        LorentzWavePair.sigma (deriv (γ x k) t) := by
  have hx' : ‖LorentzWavePair.sigma x‖ < r := by simpa [s31b1_sigma_norm] using hx
  have hk' : ‖LorentzWavePair.sigma k‖ < K := by simpa [s31b1_sigma_norm] using hk
  let f₁ : ℂ → Point := fun t => γ x k t
  let f₂ : ℂ → Point := fun t =>
    LorentzWavePair.sigma (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t))
  have hGeo1 := hHit.2.2.2.2.2.2.1.2 x k hx hk
  have hGeo2 := hHitBar.2.2.2.2.2.2.1.2 (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) hx' hk'
  have hDiff1 : DifferentiableOn ℂ f₁ (Metric.ball 0 Tm) := fun t ht => by
    have ht' : ‖t‖ < Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
    exact ((hHit.2.2.2.2.2.2.2.2.2.1 (x, k, t) ⟨hx, hk, ht'⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt.differentiableWithinAt
  have hf₂_der : ∀ t ∈ Metric.ball (0 : ℂ) Tm,
      HasDerivAt f₂ (LorentzWavePair.sigma (deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))) t := by
    intro t ht
    have ht' : ‖star t‖ < Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hd : DifferentiableAt ℂ (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) :=
      ((hHitBar.2.2.2.2.2.2.2.2.2.1 (LorentzWavePair.sigma x, LorentzWavePair.sigma k, star t)
        ⟨hx', hk', ht'⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    refine s31b1_hasDerivAt_pi fun a => ?_
    have ha : HasDerivAt (fun s => γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) s a.swap)
        (deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) a.swap) (star t) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a.swap).hasFDerivAt.comp_hasDerivAt
        (star t) hd.hasDerivAt
    exact s31b1_hasDerivAt_schwarz ha
  have hDiff2 : DifferentiableOn ℂ f₂ (Metric.ball 0 Tm) :=
    fun t ht => (hf₂_der t ht).differentiableAt.differentiableWithinAt
  have hf₂_ode : ∀ t ∈ Metric.ball (0 : ℂ) Tm, ‖f₂ t‖ < ρ ∧
      HasDerivAt (deriv f₂) (-christoffelAction g (f₂ t) (deriv f₂ t) (deriv f₂ t)) t := by
    intro t ht
    have ht' : ‖star t‖ < Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hnorm2 : ‖f₂ t‖ < ρ := by
      simpa [f₂, s31b1_sigma_norm] using hHitBar.2.2.2.2.2.2.2.2.1 _ _ _ hx' hk' ht'
    refine ⟨hnorm2, ?_⟩
    have hEqDer : deriv f₂ =ᶠ[𝓝 t] fun s =>
        LorentzWavePair.sigma (deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star s)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact (hf₂_der s hs).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEqDer
    have h2ode := hGeo2.2.2 (star t) ht'
    refine s31b1_hasDerivAt_pi fun m => ?_
    have hm : HasDerivAt (fun s => deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) s m.swap)
        ((-christoffelAction gbar (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t))
          (deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))
          (deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))) m.swap) (star t) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) m.swap).hasFDerivAt.comp_hasDerivAt
        (star t) h2ode
    refine (s31b1_hasDerivAt_schwarz hm).congr_deriv ?_
    have hsum_swap : ∀ f : Index → ℂ, (∑ c : Index, f c.swap) = ∑ c : Index, f c := fun f =>
      Fintype.sum_equiv (Equiv.prodComm SpinIndex SpinIndex) _ _ fun _ => rfl
    simp only [Pi.neg_apply, christoffelAction, Complex.star_def, map_neg, map_sum, map_mul]
    congr 1
    conv_lhs => rw [← hsum_swap]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [← hsum_swap]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := s31b1_connection_sigma_paired
      (fun y hy => ⟨(hHit.2.2.2.2.1 y hy).1, (hHit.2.2.2.2.1 y hy).2.2⟩) hpair hnorm2 a b m
    have hsig : LorentzWavePair.sigma (f₂ t) =
        γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) := by
      simp [f₂, LorentzWavePair.sigma_sigma]
    rw [hsig] at hc
    simp only [Complex.star_def] at hc
    rw [hc, starRingEnd_self_apply, (hf₂_der t ht).deriv]
    simp [LorentzWavePair.sigma]
  have hTm : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Tm := by
    have : 0 < Tm := by linarith [hHit.1, hHit.2.1]
    exact Metric.mem_ball_self this
  have hEqOn := h42u g ρ (Metric.ball 0 Tm) f₁ f₂ 0
    (fun y hy => ⟨(hHit.2.2.2.2.1 y hy).1, (hHit.2.2.2.2.1 y hy).2.2⟩)
    Metric.isOpen_ball (convex_ball 0 Tm).isPreconnected hTm hDiff1 hDiff2
    (fun t ht => ⟨hHit.2.2.2.2.2.2.2.2.1 x k t hx hk (by simpa [Metric.mem_ball, dist_zero_right] using ht),
      hGeo1.2.2 t (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩)
    hf₂_ode
    (by simp [f₁, f₂, hGeo1.1, hGeo2.1, LorentzWavePair.sigma_sigma])
    (by rw [hGeo1.2.1, (hf₂_der 0 hTm).deriv]; simp [hGeo2.2.1, LorentzWavePair.sigma_sigma])
  intro t ht
  have htB : t ∈ Metric.ball (0 : ℂ) Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have h1 := hEqOn htB
  have h2 : deriv f₁ t = deriv f₂ t := by
    have hev : f₁ =ᶠ[𝓝 t] f₂ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds htB) fun s hs => hEqOn hs
    exact hev.deriv_eq
  rw [(hf₂_der t htB).deriv] at h2
  constructor
  · have := congrArg LorentzWavePair.sigma h1
    simpa [f₁, f₂, LorentzWavePair.sigma_sigma] using this.symm
  · have := congrArg LorentzWavePair.sigma h2
    simpa [f₁, LorentzWavePair.sigma_sigma] using this.symm

private lemma s31b1_hitOverlap_sigma_paired (h84c : T_8_4_conj_holomorphic)
    (h42u : T_4_2_geodesic_unique) (h42uniq : T_4_2_hit_unique)
    {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ}
    {γ γbar : Point → Point → ℂ → Point} {ρ r K Tm r' Tm' : ℝ}
    (hHit : IsHitFlowData g F γ ρ r K Tm) (hHitBar : IsHitFlowData gbar Fbar γbar ρ r K Tm)
    (hr' : r' ≤ r) (hTm' : Tm' ≤ Tm)
    (hpair : ∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    (c d : Bool × Bool) (w : Fin 5 → ℂ) (hw : w ∈ hitOverlap F γ Tm' r' c d) :
    h4LorentzRayInvV1 w ∈ hitOverlap Fbar γbar Tm' r' c.swap d.swap ∧
    hitTransition Fbar γbar Tm' r' (Equiv.refl _) c.swap d.swap (h4LorentzRayInvV1 w) =
      h4LorentzRayInvV1 (hitTransition F γ Tm' r' (Equiv.refl _) c d w) := by
  have hFsig : ∀ y : Point, ‖y‖ < r → Fbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y) :=
    s31b1_frame_sigma_paired h84c
      (fun y hy => ⟨(hHit.2.2.2.2.1 y (lt_trans hy hHit.2.2.1)).1,
        (hHit.2.2.2.2.1 y (lt_trans hy hHit.2.2.1)).2.2⟩)
      (fun y hy => hpair y (lt_trans hy hHit.2.2.1))
      hHit.2.2.2.2.2.1 hHitBar.2.2.2.2.2.1
  have hchart : ∀ (a : Bool × Bool) (u : Fin 5 → ℂ),
      u ∈ canonChart r' a → h4LorentzRayInvV1 u ∈ canonChart r' a.swap := fun a u hu => by
    refine ⟨?_, ?_, ?_⟩
    · rw [s31b1_hitBase_lorentzInv, s31b1_sigma_norm]; exact hu.1
    · simpa [h4LorentzRayInvV1] using hu.2.2
    · simpa [h4LorentzRayInvV1] using hu.2.1
  have hdir : ∀ (a : Bool × Bool) (u : Fin 5 → ℂ), ‖hitBase a u‖ < r →
      canonDir Fbar a.swap (h4LorentzRayInvV1 u) = LorentzWavePair.sigma (canonDir F a u) := fun a u hu => by
    unfold canonDir
    rw [s31b1_hitBase_lorentzInv, s31b1_nullDir_lorentzInv, hFsig _ hu, s31b1_sigmaMatrix_mulVec]
  have hhit_map : ∀ (u v : Fin 5 → ℂ) (s τ : ℂ),
      u ∈ canonChart r' c → v ∈ canonChart r' d →
      canonHitAt F γ Tm' (hitBase c u) (canonDir F c u) d v s τ →
      canonHitAt Fbar γbar Tm' (hitBase c.swap (h4LorentzRayInvV1 u))
        (canonDir Fbar c.swap (h4LorentzRayInvV1 u)) d.swap (h4LorentzRayInvV1 v) (star s) (star τ) := by
    intro u v s τ hu hv hhit
    have hxu : ‖hitBase c u‖ < r := lt_of_lt_of_le hu.1 hr'
    have hxv : ‖hitBase d v‖ < r := lt_of_lt_of_le hv.1 hr'
    have hku : ‖canonDir F c u‖ < K := hHit.2.2.2.2.2.2.2.1 c _ (hitDir u) hxu hu.2.1 hu.2.2
    have hgs := s31b1_geodesic_sigma_paired h42u hHit hHitBar hpair hxu hku τ (lt_of_lt_of_le hhit.1 hTm')
    refine ⟨by simpa using hhit.1, ?_, ?_⟩
    · rw [s31b1_hitBase_lorentzInv, hdir c u hxu, hgs.1, hhit.2.1, ← s31b1_hitBase_lorentzInv]
    · rw [s31b1_hitBase_lorentzInv, hdir c u hxu, hgs.2, hhit.2.2, s31b1_sigma_smul, ← hdir d v hxv]
  have hw_ex : ∃ w' ∈ canonChart r' d, ∃ s τ : ℂ,
      canonHitAt F γ Tm' (hitBase c w) (canonDir F c w) d w' s τ := hw.2
  have htr : hitTransition F γ Tm' r' (Equiv.refl _) c d w ∈ canonChart r' d ∧
      ∃ s τ : ℂ, canonHitAt F γ Tm' (hitBase c w) (canonDir F c w) d
        (hitTransition F γ Tm' r' (Equiv.refl _) c d w) s τ :=
    Classical.epsilon_spec (p := fun w' => w' ∈ canonChart r' d ∧
      ∃ s τ : ℂ, canonHitAt F γ Tm' (hitBase c w) (canonDir F c w) d w' s τ) hw_ex
  obtain ⟨htr_mem, s, τ, htr_hit⟩ := htr
  have hmem_bar : h4LorentzRayInvV1 w ∈ hitOverlap Fbar γbar Tm' r' c.swap d.swap :=
    ⟨hchart c w hw.1, h4LorentzRayInvV1 (hitTransition F γ Tm' r' (Equiv.refl _) c d w),
      hchart d _ htr_mem, star s, star τ, hhit_map w _ s τ hw.1 htr_mem htr_hit⟩
  have htr_bar := Classical.epsilon_spec (p := fun w' => w' ∈ canonChart r' d.swap ∧
      ∃ s' τ' : ℂ, canonHitAt Fbar γbar Tm' (hitBase c.swap (h4LorentzRayInvV1 w))
        (canonDir Fbar c.swap (h4LorentzRayInvV1 w)) d.swap w' s' τ') hmem_bar.2
  obtain ⟨htr_bar_mem, s', τ', htr_bar_hit⟩ := htr_bar
  refine ⟨hmem_bar, (h42uniq gbar Fbar γbar ρ r K Tm r' Tm' hHitBar hr' hTm' c.swap d.swap
    (h4LorentzRayInvV1 w) _ _ s' (star s) τ' (star τ) hmem_bar.1 htr_bar_mem (hchart d _ htr_mem)
    htr_bar_hit (hhit_map w _ s τ hw.1 htr_mem htr_hit)).1⟩

/-! ### Section 2: Five-Point Null Rank-1 Polarization Readout & Global Quadratic Matrix Identity -/

private lemma s31b1_sym_null_on_rankOne_mat {B : Matrix Index Index ℂ}
    (hSym : ∀ a b, B a b = B b a)
    (hNull : ∀ (lam pi : SpinIndex → ℂ),
      dotProduct (fun q : Index => lam q.1 * pi q.2)
        (B.mulVec (fun q : Index => lam q.1 * pi q.2)) = 0) :
    ∀ a b : Index, B a b = B (0, 0) (1, 1) * FixedTangent.metric a b := by
  have eval_eq (l0 l1 p0 p1 : ℂ) :
      dotProduct (fun q : Index => (![l0, l1] q.1) * (![p0, p1] q.2))
        (B.mulVec (fun q : Index => (![l0, l1] q.1) * (![p0, p1] q.2))) = 0 :=
    hNull ![l0, l1] ![p0, p1]
  have h00 : B (0, 0) (0, 0) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] using eval_eq 1 0 1 0
  have h01 : B (0, 1) (0, 1) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] using eval_eq 1 0 0 1
  have h10 : B (1, 0) (1, 0) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] using eval_eq 0 1 1 0
  have h11 : B (1, 1) (1, 1) = 0 := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] using eval_eq 0 1 0 1
  have h_00_01 : B (0, 0) (0, 1) = 0 := by
    have h := eval_eq 1 0 1 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      h00, h01, hSym (0, 1) (0, 0)] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B (0, 0) (0, 1) = 0 by linear_combination h)).resolve_left (by norm_num)
  have h_00_10 : B (0, 0) (1, 0) = 0 := by
    have h := eval_eq 1 1 1 0
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      h00, h10, hSym (1, 0) (0, 0)] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B (0, 0) (1, 0) = 0 by linear_combination h)).resolve_left (by norm_num)
  have h_10_11 : B (1, 0) (1, 1) = 0 := by
    have h := eval_eq 0 1 1 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      h10, h11, hSym (1, 1) (1, 0)] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B (1, 0) (1, 1) = 0 by linear_combination h)).resolve_left (by norm_num)
  have h_01_11 : B (0, 1) (1, 1) = 0 := by
    have h := eval_eq 1 1 0 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      h01, h11, hSym (1, 1) (0, 1)] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B (0, 1) (1, 1) = 0 by linear_combination h)).resolve_left (by norm_num)
  have h_10_01 : B (1, 0) (0, 1) = -B (0, 0) (1, 1) := by
    have h := eval_eq 1 1 1 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      h00, h01, h10, h11, h_00_01, h_00_10, h_10_11, h_01_11,
      hSym (0, 1) (0, 0), hSym (1, 0) (0, 0), hSym (1, 1) (1, 0), hSym (1, 1) (0, 1),
      hSym (1, 1) (0, 0), hSym (0, 1) (1, 0)] at h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (show (2 : ℂ) * (B (1, 0) (0, 1) + B (0, 0) (1, 1)) = 0 by linear_combination h)).resolve_left (by norm_num))
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [FixedTangent.metric, FixedTangent.epsilonLower, h00, h01, h10, h11,
      h_00_01, h_00_10, h_10_11, h_01_11, h_10_01,
      hSym (0, 1) (0, 0), hSym (1, 0) (0, 0), hSym (1, 1) (1, 0), hSym (1, 1) (0, 1),
      hSym (1, 1) (0, 0), hSym (0, 1) (1, 0)]

private lemma s31b1_qmat_null_rankOne {Gmat R : Matrix Index Index ℂ} {d : Index → ℂ}
    (hSym : ∀ a b, Gmat a b = Gmat b a) (hDet : Gmat.det ≠ 0) (hRdet : R.det ≠ 0)
    (hd0 : ∀ q : Index, d q ≠ 0)
    (hQprop : let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
      ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b)
    (k : MPt) (hk0 : k ≠ 0) (hkNull : metricPair Gmat k k = 0) :
    let ξ : Index → ℂ := fun q => ((fun u => metricPair Gmat k (Pi.single u 1)) ᵥ* R⁻¹) q / d q
    ξ ≠ 0 ∧ ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1) := by
  let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
  let ω : Index → ℂ := fun u => metricPair Gmat k (Pi.single u 1)
  let ξ : Index → ℂ := fun q => (ω ᵥ* R⁻¹) q / d q
  have hω_eq : ω = Gmat.mulVec k := by
    funext u
    have h1 : dotProduct (Pi.single u (1 : ℂ)) (Gmat.mulVec k) = Gmat.mulVec k u := by
      simp [dotProduct, Pi.single_apply]
    have h2 : metricPair Gmat k (Pi.single u (1 : ℂ)) = dotProduct (Pi.single u (1 : ℂ)) (Gmat.mulVec k) := by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
        rw [hSym c r]; ring
    exact h2.trans h1
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have hωR0 : ω ᵥ* R⁻¹ = 0 := by
      funext q
      have hq := congrFun h0 q
      exact (div_eq_zero_iff.mp hq).resolve_right (hd0 q)
    have hω0 : ω = 0 := by
      have := congrArg (fun v => v ᵥ* R) hωR0
      rwa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRdet),
        Matrix.vecMul_one, Matrix.zero_vecMul] at this
    rw [hω_eq] at hω0
    have hk : k = 0 := by
      have := congrArg (Gmat⁻¹.mulVec) hω0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hk0 hk
  have hdξ : (Matrix.diagonal d).mulVec ξ = ω ᵥ* R⁻¹ := by
    funext q; simp only [Matrix.mulVec_diagonal, ξ]; exact mul_div_cancel₀ _ (hd0 q)
  have hR_dξ : Rᵀ.mulVec ((Matrix.diagonal d).mulVec ξ) = Gmat.mulVec k := by
    rw [hdξ, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRdet), Matrix.vecMul_one, hω_eq]
  have hQξ : dotProduct ξ (Qmat.mulVec ξ) = 0 := by
    have h1 : Qmat.mulVec ξ = (Matrix.diagonal d).mulVec (R.mulVec k) := by
      calc Qmat.mulVec ξ
          = (Matrix.diagonal d).mulVec ((R * Gmat⁻¹ * Rᵀ).mulVec ((Matrix.diagonal d).mulVec ξ)) := by
              dsimp only [Qmat]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Matrix.diagonal d).mulVec (R.mulVec (Gmat⁻¹.mulVec (Rᵀ.mulVec ((Matrix.diagonal d).mulVec ξ)))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Matrix.diagonal d).mulVec (R.mulVec (Gmat⁻¹.mulVec (Gmat.mulVec k))) := by rw [hR_dξ]
        _ = (Matrix.diagonal d).mulVec (R.mulVec k) := by
              have hGk : Gmat⁻¹.mulVec (Gmat.mulVec k) = k := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mulVec]
              rw [hGk]
    rw [h1]
    have hdiag_t : (Matrix.diagonal d)ᵀ = Matrix.diagonal d := Matrix.diagonal_transpose d
    calc dotProduct ξ ((Matrix.diagonal d).mulVec (R.mulVec k))
        = dotProduct ((Matrix.diagonal d).mulVec ξ) (R.mulVec k) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdiag_t]
      _ = dotProduct (Rᵀ.mulVec ((Matrix.diagonal d).mulVec ξ)) k := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (Gmat.mulVec k) k := by rw [hR_dξ]
      _ = metricPair Gmat k k := dotProduct_comm _ _
      _ = 0 := hkNull
  have hQ_det : Qmat.det ≠ 0 := by
    have hGinv_det : (Gmat⁻¹).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det (Matrix.mul_nonsing_inv Gmat (isUnit_iff_ne_zero.mpr hDet))
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hd_det : (Matrix.diagonal d).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun q _ => hd0 q
    simp only [Qmat, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hd_det (mul_ne_zero (mul_ne_zero hRdet hGinv_det) hRdet)) hd_det
  let c₀ : ℂ := Qmat (0, 0) (1, 1)
  have hQprop' : ∀ a b : Index, Qmat a b = c₀ * FixedTangent.metric a b := hQprop
  have hQ0011 : c₀ ≠ 0 := by
    intro h0
    have hQ0 : Qmat = 0 := by ext a b; rw [hQprop' a b, h0, zero_mul]; rfl
    rw [hQ0, Matrix.det_zero] at hQ_det
    exact hQ_det rfl
  have hQ_eval : dotProduct ξ (Qmat.mulVec ξ) =
      2 * c₀ * (ξ (0, 0) * ξ (1, 1) - ξ (1, 0) * ξ (0, 1)) := by
    simp only [dotProduct, Matrix.mulVec, hQprop', FixedTangent.metric, FixedTangent.epsilonLower,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.reduceEq, ite_true, ite_false]
    ring
  rw [hQξ] at hQ_eval
  have hsub0 : ξ (0, 0) * ξ (1, 1) - ξ (1, 0) * ξ (0, 1) = 0 :=
    (mul_eq_zero.mp hQ_eval.symm).resolve_left (mul_ne_zero (by norm_num) hQ0011)
  exact ⟨hξ_ne, sub_eq_zero.mp hsub0⟩

private lemma s31b1_rank1_nullDir (ξ : Index → ℂ)
    (hrank : ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1))
    (a b : Bool) (hhat : ξ (p1Hat a, p1Hat b) ≠ 0) :
    let z : ℂ × ℂ :=
      (ξ (p1Other a, p1Hat b) / ξ (p1Hat a, p1Hat b),
       ξ (p1Hat a, p1Other b) / ξ (p1Hat a, p1Hat b))
    ∀ q : Index, ξ q = ξ (p1Hat a, p1Hat b) * nullDir (a, b) z q := by
  intro z ⟨q1, q2⟩
  have hcross : ξ (p1Hat a, p1Hat b) * ξ (p1Other a, p1Other b) =
      ξ (p1Other a, p1Hat b) * ξ (p1Hat a, p1Other b) := by
    cases a <;> cases b <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ite_true, ite_false]
    · exact hrank
    · linear_combination -hrank
    · linear_combination -hrank
    · linear_combination hrank
  have hne_a : p1Other a ≠ p1Hat a := by cases a <;> decide
  have hne_b : p1Other b ≠ p1Hat b := by cases b <;> decide
  have hmem : ∀ (fl : Bool) (s : SpinIndex), s = p1Hat fl ∨ s = p1Other fl := by
    intro fl s; cases fl <;> fin_cases s <;> simp [p1Hat, p1Other]
  rcases hmem a q1 with rfl | rfl <;> rcases hmem b q2 with rfl | rfl
  · simp [nullDir, p1Spinor]
  · simp only [nullDir, p1Spinor, z, hne_b, ite_true, ite_false, one_mul]
    exact (mul_div_cancel₀ _ hhat).symm
  · simp only [nullDir, p1Spinor, z, hne_a, ite_true, ite_false, mul_one]
    exact (mul_div_cancel₀ _ hhat).symm
  · simp only [nullDir, p1Spinor, z, hne_a, hne_b, ite_false]
    field_simp [hhat]
    linear_combination hcross

private lemma s31b1_fivePoint_null_rankOne (hSegre : T_4_3_sky_segre_frame)
    {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt} {Gmat : Matrix Index Index ℂ}
    {corner : Index → ι} {ref : ι}
    (hSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hCorner : ∀ j : Index, AtlasInChart C.O (C.Q x (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)) (corner j))
    (hRef : AtlasInChart C.O (C.Q x false false (1, 1)) ref)
    (hSym : ∀ a b, Gmat a b = Gmat b a) (hDet : Gmat.det ≠ 0)
    (hRec : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
      ∃ c : ℂ, c ≠ 0 ∧ ∃ v : MPt, metricPair Gmat v v = 0 ∧
        ∀ u : MPt, metricPair Gmat v u = c * skyKod C.phi C.alpha C.Q x u a b z i) :
    let R : Matrix Index Index ℂ := fun j k =>
      skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j)
    let ell : Index → ℂ := fun k =>
      skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) false false (1, 1) ref
    let d : Index → ℂ := ell ᵥ* R⁻¹
    let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
    R.det ≠ 0 ∧ (∀ q : Index, d q ≠ 0) ∧
    (∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b) ∧
    (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
      ∃ lam : ℂ, lam ≠ 0 ∧ ∀ q : Index,
        ((fun u => skyKod C.phi C.alpha C.Q x (Pi.single u 1) a b z i) ᵥ* R⁻¹) q / d q =
          lam * nullDir (a, b) z q) ∧
    (∀ k : MPt, k ≠ 0 → metricPair Gmat k k = 0 →
      let ξ : Index → ℂ := fun q => ((fun u => metricPair Gmat k (Pi.single u 1)) ᵥ* R⁻¹) q / d q
      ξ ≠ 0 ∧ ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1) ∧
      ∀ (a b : Bool), ξ (p1Hat a, p1Hat b) ≠ 0 →
        let z : ℂ × ℂ :=
          (ξ (p1Other a, p1Hat b) / ξ (p1Hat a, p1Hat b),
           ξ (p1Hat a, p1Other b) / ξ (p1Hat a, p1Hat b))
        ∀ i : ι, AtlasInChart C.O (C.Q x a b z) i →
          ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
            metricPair Gmat k u = μ * skyKod C.phi C.alpha C.Q x u a b z i) := by
  obtain ⟨L, s, _, hs0, hL⟩ := hSegre ι C.O C.phi C.alpha C.c C.Q x hSky
  let A : Matrix Index Index ℂ := LinearMap.toMatrix' L.toLinearMap
  have hA_det : A.det ≠ 0 := by
    have hAinv : A * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : L.toLinearMap * L.symm.toLinearMap = 1 := by ext v; simp
      rw [hcomp, LinearMap.toMatrix'_one]
    intro h0
    have hd := congrArg Matrix.det hAinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  let R : Matrix Index Index ℂ := fun j k =>
    skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j)
  let ell : Index → ℂ := fun k =>
    skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) false false (1, 1) ref
  have hsky_lin : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (u : MPt),
      skyKod C.phi C.alpha C.Q x u a b z i =
        ∑ m : Index, skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z i * u m := by
    intro a b z i u
    have hu : u = ∑ m : Index, u m • Pi.single m (1 : ℂ) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    unfold skyKod
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hvecA : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
      ∀ q : Index,
        ((fun u => skyKod C.phi C.alpha C.Q x (Pi.single u 1) a b z i) ᵥ* A) q =
          s a b z i * nullDir (a, b) z q := fun a b z i hi q => by
    change ∑ m : Index, skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z i * (L (Pi.single q 1)) m = _
    rw [← hsky_lin a b z i (L (Pi.single q 1)), hL (Pi.single q 1) a b z i hi]
    simp [Pi.single_apply]
  have hRA : ∀ j q : Index, (R * A) j q =
      if j = q then s (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j) else 0 := by
    intro j q
    have h1 := hvecA (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j) (hCorner j) q
    change ((fun u => R j u) ᵥ* A) q = _
    rw [h1]
    rcases j with ⟨j1, j2⟩; rcases q with ⟨q1, q2⟩
    fin_cases j1 <;> fin_cases j2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [nullDir, p1Spinor, p1Hat]
  let sc : Index → ℂ := fun j => s (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j)
  have hsc0 : ∀ j : Index, sc j ≠ 0 := fun j => hs0 _ _ _ _ (hCorner j)
  have hRA_diag : R * A = Matrix.diagonal sc := by
    ext j q; rw [hRA j q, Matrix.diagonal_apply]
  have hR_det : R.det ≠ 0 := by
    have hd := congrArg Matrix.det hRA_diag
    rw [Matrix.det_mul, Matrix.det_diagonal] at hd
    intro h0; rw [h0, zero_mul] at hd
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hsc0 j) hd.symm
  have hRinv_eq : R⁻¹ = A * Matrix.diagonal (fun j => (sc j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, hRA_diag, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hsc0 i)
    · rfl
  have hvRinv : ∀ (v : Index → ℂ) (q : Index), (v ᵥ* R⁻¹) q = (v ᵥ* A) q * (sc q)⁻¹ := fun v q => by
    rw [hRinv_eq, ← Matrix.vecMul_vecMul]
    simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  let d : Index → ℂ := ell ᵥ* R⁻¹
  have hell_val : ∀ q : Index, d q = s false false (1, 1) ref * (sc q)⁻¹ := fun q => by
    dsimp only [d]; rw [hvRinv, hvecA false false (1, 1) ref hRef q]
    have hnd : nullDir (false, false) (1, 1) q = 1 := by
      rcases q with ⟨q1, q2⟩; fin_cases q1 <;> fin_cases q2 <;> simp [nullDir, p1Spinor, p1Hat]
    rw [hnd, mul_one]
  have hsref0 : s false false (1, 1) ref ≠ 0 := hs0 false false (1, 1) ref hRef
  have hell0 : ∀ q : Index, d q ≠ 0 := fun q => by
    rw [hell_val q]; exact mul_ne_zero hsref0 (inv_ne_zero (hsc0 q))
  have hRead : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
      ∃ lam : ℂ, lam ≠ 0 ∧ ∀ q : Index,
        ((fun u => skyKod C.phi C.alpha C.Q x (Pi.single u 1) a b z i) ᵥ* R⁻¹) q / d q =
          lam * nullDir (a, b) z q := fun a b z i hi => by
    refine ⟨s a b z i / s false false (1, 1) ref, div_ne_zero (hs0 a b z i hi) hsref0, fun q => ?_⟩
    rw [hvRinv, hvecA a b z i hi q, hell_val q]
    field_simp [hsref0, hsc0 q]
  have hGmat_sym : Gmatᵀ = Gmat := by ext a b; exact hSym b a
  let M : Matrix Index Index ℂ := Aᵀ * Gmat * A
  have hM_det : M.det ≠ 0 := by
    simp only [M, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hA_det hDet) hA_det
  have hMinv_sym : ∀ a b, M⁻¹ a b = M⁻¹ b a := by
    have hM_sym : Mᵀ = M := by simp [M, Matrix.transpose_mul, hGmat_sym, Matrix.mul_assoc]
    have htr : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_sym]
    intro a b; exact congrFun (congrFun htr b) a
  have hMinv_null : ∀ (lam pi : SpinIndex → ℂ),
      dotProduct (fun q : Index => lam q.1 * pi q.2)
        (M⁻¹.mulVec (fun q : Index => lam q.1 * pi q.2)) = 0 := by
    intro lam pi
    by_cases hlam : lam = 0
    · simp [hlam]
    by_cases hpi : pi = 0
    · simp [hpi]
    let a : Bool := h1SpinorChartV1 lam
    let b : Bool := h1SpinorChartV1 pi
    let z : ℂ × ℂ := (h1SpinorAffCoordV1 a lam, h1SpinorAffCoordV1 b pi)
    have hlam_hat : lam (p1Hat a) ≠ 0 := by
      by_cases h0 : lam 0 = 0
      · simp only [a, h1SpinorChartV1, h0, decide_true, p1Hat, ite_true]
        intro h1; apply hlam; funext r; fin_cases r <;> assumption
      · simp [a, h1SpinorChartV1, h0, p1Hat]
    have hpi_hat : pi (p1Hat b) ≠ 0 := by
      by_cases h0 : pi 0 = 0
      · simp only [b, h1SpinorChartV1, h0, decide_true, p1Hat, ite_true]
        intro h1; apply hpi; funext r; fin_cases r <;> assumption
      · simp [b, h1SpinorChartV1, h0, p1Hat]
    have hlp : (fun q : Index => lam q.1 * pi q.2) =
        (lam (p1Hat a) * pi (p1Hat b)) • nullDir (a, b) z := by
      funext ⟨r1, r2⟩
      simp only [Pi.smul_apply, smul_eq_mul, nullDir, p1Spinor, z, h1SpinorAffCoordV1]
      cases ha : a <;> cases hb : b <;>
        simp only [ha, hb, p1Hat, ite_true, ite_false, Bool.false_eq_true] at hlam_hat hpi_hat ⊢ <;>
        fin_cases r1 <;> fin_cases r2 <;>
        simp only [ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, one_mul, mul_one] <;>
        field_simp [hlam_hat, hpi_hat]
    have hIn : AtlasInChart C.O (C.Q x a b z) (C.Q x a b z).1 :=
      (hSky.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    obtain ⟨c0, hc0, v, hvNull, hvEq⟩ := hRec a b z (C.Q x a b z).1 hIn
    have hv_vec : (Gmat.mulVec v) ᵥ* A = (c0 * s a b z (C.Q x a b z).1) • nullDir (a, b) z := by
      funext q
      have h1 := hvecA a b z (C.Q x a b z).1 hIn q
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 : ∑ m : Index, Gmat.mulVec v m * A m q =
          c0 * ∑ m : Index, skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z (C.Q x a b z).1 * A m q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hvm := hvEq (Pi.single m 1)
        have hmp : metricPair Gmat v (Pi.single m 1) = Gmat.mulVec v m := by
          have h1 : dotProduct (Pi.single m (1 : ℂ)) (Gmat.mulVec v) = Gmat.mulVec v m := by
            simp [dotProduct, Pi.single_apply]
          have h2 : metricPair Gmat v (Pi.single m 1) = dotProduct (Pi.single m (1 : ℂ)) (Gmat.mulVec v) := by
            simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
              rw [hSym c r]; ring
          exact h2.trans h1
        rw [← hmp, hvm]; ring
      rw [h2, h1]; ring
    have hcs0 : c0 * s a b z (C.Q x a b z).1 ≠ 0 := mul_ne_zero hc0 (hs0 a b z _ hIn)
    have hAinv_v : M.mulVec (A⁻¹.mulVec v) = (Gmat.mulVec v) ᵥ* A := by
      have h1 : (Aᵀ * Gmat * A).mulVec (A⁻¹.mulVec v) = Aᵀ.mulVec (Gmat.mulVec v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det), Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.mulVec_transpose]
    have hnd_null : dotProduct (nullDir (a, b) z) (M⁻¹.mulVec (nullDir (a, b) z)) = 0 := by
      have hMnd : M⁻¹.mulVec ((c0 * s a b z (C.Q x a b z).1) • nullDir (a, b) z) = A⁻¹.mulVec v := by
        rw [← hv_vec, ← hAinv_v, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det), Matrix.one_mulVec]
      have hdot : dotProduct ((c0 * s a b z (C.Q x a b z).1) • nullDir (a, b) z)
          (M⁻¹.mulVec ((c0 * s a b z (C.Q x a b z).1) • nullDir (a, b) z)) = 0 := by
        rw [hMnd, ← hv_vec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det), Matrix.vecMul_one,
          dotProduct_comm]
        exact hvNull
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left hcs0)).resolve_left hcs0
    rw [hlp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hnd_null, smul_zero, smul_zero]
  have hMinv_prop := s31b1_sym_null_on_rankOne_mat hMinv_sym hMinv_null
  let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
  have hDR : Matrix.diagonal d * R = s false false (1, 1) ref • A⁻¹ := by
    have h1 : Matrix.diagonal d * R * A = s false false (1, 1) ref • (1 : Matrix Index Index ℂ) := by
      rw [Matrix.mul_assoc, hRA_diag, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with h
      · rw [hell_val i, mul_one, mul_assoc, inv_mul_cancel₀ (hsc0 i), mul_one]
      · simp
    calc Matrix.diagonal d * R = (Matrix.diagonal d * R * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det), Matrix.mul_one]
      _ = (s false false (1, 1) ref • (1 : Matrix Index Index ℂ)) * A⁻¹ := by rw [h1]
      _ = s false false (1, 1) ref • A⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hQ_eq : Qmat = (s false false (1, 1) ref ^ 2) • M⁻¹ := by
    have hMinv_eq : M⁻¹ = A⁻¹ * Gmat⁻¹ * (A⁻¹)ᵀ := by
      apply Matrix.inv_eq_right_inv
      have hAt : Aᵀ * (A⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det), Matrix.transpose_one]
      calc (Aᵀ * Gmat * A) * (A⁻¹ * Gmat⁻¹ * (A⁻¹)ᵀ)
          = Aᵀ * Gmat * (A * A⁻¹) * Gmat⁻¹ * (A⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * (Gmat * Gmat⁻¹) * (A⁻¹)ᵀ := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Aᵀ * (A⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet), Matrix.mul_one]
        _ = 1 := hAt
    have hDRt : Rᵀ * Matrix.diagonal d = s false false (1, 1) ref • (A⁻¹)ᵀ := by
      have := congrArg Matrix.transpose hDR
      simpa [Matrix.transpose_mul, Matrix.diagonal_transpose] using this
    calc Qmat = (Matrix.diagonal d * R) * Gmat⁻¹ * (Rᵀ * Matrix.diagonal d) := by
          dsimp only [Qmat]; simp only [Matrix.mul_assoc]
      _ = (s false false (1, 1) ref • A⁻¹) * Gmat⁻¹ * (s false false (1, 1) ref • (A⁻¹)ᵀ) := by
          rw [hDR, hDRt]
      _ = (s false false (1, 1) ref ^ 2) • (A⁻¹ * Gmat⁻¹ * (A⁻¹)ᵀ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      _ = (s false false (1, 1) ref ^ 2) • M⁻¹ := by rw [hMinv_eq]
  have hQprop : ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b := fun a b => by
    rw [hQ_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, hMinv_prop a b]
    ring
  refine ⟨hR_det, hell0, hQprop, hRead, fun k hk0 hkNull => ?_⟩
  obtain ⟨hξ_ne, hξ_rank1⟩ := s31b1_qmat_null_rankOne hSym hDet hR_det hell0 hQprop k hk0 hkNull
  let ω : Index → ℂ := fun u => metricPair Gmat k (Pi.single u 1)
  let ξ : Index → ℂ := fun q => (ω ᵥ* R⁻¹) q / d q
  have hξ_rank1' : ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1) := hξ_rank1
  refine ⟨hξ_ne, hξ_rank1, fun a b hhat i hi => ?_⟩
  have hhat' : ξ (p1Hat a, p1Hat b) ≠ 0 := hhat
  let z : ℂ × ℂ :=
    (ξ (p1Other a, p1Hat b) / ξ (p1Hat a, p1Hat b),
     ξ (p1Hat a, p1Other b) / ξ (p1Hat a, p1Hat b))
  have hξ_nd : ∀ q : Index, ξ q = ξ (p1Hat a, p1Hat b) * nullDir (a, b) z q :=
    s31b1_rank1_nullDir ξ hξ_rank1' a b hhat'
  obtain ⟨lam, hlam, hRead_z⟩ := hRead a b z i hi
  let μ : ℂ := ξ (p1Hat a, p1Hat b) / lam
  have hμ : μ ≠ 0 := div_ne_zero hhat hlam
  refine ⟨μ, hμ, fun u => ?_⟩
  have hω_row : ω = μ • fun m => skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z i := by
    have hR_eq : ω ᵥ* R⁻¹ = (μ • fun m => skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z i) ᵥ* R⁻¹ := by
      funext q
      have h1 : (ω ᵥ* R⁻¹) q = ξ q * d q := (div_mul_cancel₀ _ (hell0 q)).symm
      have h2 := hRead_z q
      have h3 : ((fun m => skyKod C.phi C.alpha C.Q x (Pi.single m 1) a b z i) ᵥ* R⁻¹) q =
          lam * nullDir (a, b) z q * d q := (div_eq_iff (hell0 q)).mp h2
      rw [h1, hξ_nd q, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, h3]
      dsimp only [μ]; field_simp [hlam]
    have := congrArg (fun v => v ᵥ* R) hR_eq
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_det), Matrix.vecMul_one, Matrix.vecMul_one] at this
  have hmp : metricPair Gmat k u = ∑ m : Index, ω m * u m := by
    have hu : u = ∑ m : Index, u m • Pi.single m (1 : ℂ) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [metricPair, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, ω, mul_comm]
  rw [hmp, hsky_lin a b z i u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [congrFun hω_row m]; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Section 3: Radial-Segment Hit-Overlap Preservation -/

private lemma s31b1_mat_sub_one_mulVec_norm {M : Matrix Index Index ℂ} {v : Point} {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ a b : Index, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε) :
    ‖M.mulVec v - v‖ ≤ 4 * ε * ‖v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun a => ?_
  have heq : (M.mulVec v - v) a = ∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * v b := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [heq]
  calc ‖∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * v b‖
      ≤ ∑ b : Index, ‖(M a b - (1 : Matrix Index Index ℂ) a b) * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, (ε * ‖v‖) := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul (hM a b) (norm_le_pi_norm v b) (norm_nonneg _) hε
    _ = 4 * ε * ‖v‖ := by simp [Finset.sum_const, Fintype.card_prod, mul_assoc]

private lemma s31b1_nullDir_norm_le (c : Bool × Bool) (z : ℂ × ℂ)
    (h1 : ‖z.1‖ ≤ 3 / 2) (h2 : ‖z.2‖ ≤ 3 / 2) : ‖nullDir c z‖ ≤ 9 / 4 := by
  refine pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun ⟨a, b⟩ => ?_
  have hs : ∀ (fl : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ 3 / 2 → ‖p1Spinor fl ζ s‖ ≤ 3 / 2 :=
    fun fl ζ s hζ => by
      dsimp only [p1Spinor]
      split_ifs
      · norm_num
      · exact hζ
  calc ‖nullDir c z (a, b)‖ = ‖p1Spinor c.1 z.1 a‖ * ‖p1Spinor c.2 z.2 b‖ := by simp [nullDir]
    _ ≤ (3 / 2 : ℝ) * (3 / 2) := mul_le_mul (hs c.1 z.1 a h1) (hs c.2 z.2 b h2) (norm_nonneg _) (by norm_num)
    _ = 9 / 4 := by norm_num

private lemma s31b1_finset_fold_min_pos {α : Type*} (s : Finset α) {r₀ : ℝ} {f : α → ℝ}
    (hr₀ : 0 < r₀) (hf : ∀ x ∈ s, 0 < f x) : 0 < s.fold min r₀ f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hr₀
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    exact lt_min (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma s31b1_finset_fold_min_le_init {α : Type*} (s : Finset α) {r₀ : ℝ} {f : α → ℝ} :
    s.fold min r₀ f ≤ r₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih

private lemma s31b1_finset_fold_min_le_mem {α : Type*} (s : Finset α) {r₀ : ℝ} {f : α → ℝ}
    {x : α} (hx : x ∈ s) : s.fold min r₀ f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

private lemma s31b1_hitBase_radScale (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) :
    hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4] : Fin 5 → ℂ) = t • hitBase c w := by
  funext ⟨a, b⟩
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, p1Hat, p1Other, Pi.smul_apply, smul_eq_mul]

private lemma s31b1_frame_small_near_zero
    {k : ℕ} {Ω_cov K_loc : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hr_N : 0 < r_N) (hK_comp : IsCompact K_loc) (hK_sub : K_loc ⊆ Ω_cov)
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r_N ∧
      ∀ p ∈ K_loc, ∀ y ∈ Metric.ball (0 : Point) r₁, ∀ a b : Index,
        ‖F_N (p, y) a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 ∧
        ‖(F_N (p, y))⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 := by
  classical
  have hAt0 : ∀ p ∈ K_loc, ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ Metric.ball p δ, ∀ y ∈ Metric.ball (0 : Point) δ, ∀ a b : Index,
        ‖F_N (q, y) a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 ∧
        ‖(F_N (q, y))⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 := fun p hp => by
    have hpΩ := hK_sub hp
    have hF0 : F_N (p, 0) = 1 := (hHit p hpΩ).2.2.2.2.2.1.1
    have hFdet : (F_N (p, 0)).det ≠ 0 := by rw [hF0, Matrix.det_one]; exact one_ne_zero
    have hEv_ab : ∀ a b : Index, ∀ᶠ u : H1PassiveParameterV1 k × Point in 𝓝 (p, 0),
        ‖F_N u a b - (1 : Matrix Index Index ℂ) a b‖ < 1 / 40000 ∧
        ‖(F_N u)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ < 1 / 40000 := fun a b => by
      have h1 : ContinuousAt (fun u => ‖F_N u a b - (1 : Matrix Index Index ℂ) a b‖) (p, 0) :=
        ((hF_an a b (p, 0) ⟨hpΩ, Metric.mem_ball_self hr_N⟩).continuousAt.sub continuousAt_const).norm
      have h2 : ContinuousAt (fun u => ‖(F_N u)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖) (p, 0) :=
        ((s31b1_analyticAt_inv (fun i j => hF_an i j (p, 0) ⟨hpΩ, Metric.mem_ball_self hr_N⟩)
          hFdet a b).continuousAt.sub continuousAt_const).norm
      have hv1 : ‖F_N (p, 0) a b - (1 : Matrix Index Index ℂ) a b‖ < 1 / 40000 := by
        rw [hF0, sub_self, norm_zero]; norm_num
      have hv2 : ‖(F_N (p, 0))⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ < 1 / 40000 := by
        rw [hF0, s31b1_mat_inv_one, sub_self, norm_zero]; norm_num
      exact Filter.inter_mem (h1.preimage_mem_nhds (Iio_mem_nhds hv1))
        (h2.preimage_mem_nhds (Iio_mem_nhds hv2))
    have hEv : ∀ᶠ u : H1PassiveParameterV1 k × Point in 𝓝 (p, 0), ∀ a b : Index,
        ‖F_N u a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 ∧
        ‖(F_N u)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 40000 := by
      have hall := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => hEv_ab a b
      exact hall.mono fun u hu a b => ⟨(hu a b).1.le, (hu a b).2.le⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEv
    refine ⟨δ, hδ, fun q hq y hy => hball ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hq, hy⟩
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image
    (c := fun p => if h : p ∈ K_loc then Metric.ball p (hAt0 p h).choose else ∅)
    (fun p hp => by simp only [hp, dite_true]; exact Metric.isOpen_ball)
    (fun p hp => mem_biUnion hp (by simp only [hp, dite_true]; exact Metric.mem_ball_self (hAt0 p hp).choose_spec.1))
  let s : Finset (H1PassiveParameterV1 k) := hs_fin.toFinset
  let rad : H1PassiveParameterV1 k → ℝ := fun p => if h : p ∈ K_loc then (hAt0 p h).choose else 1
  let r₁ : ℝ := s.fold min (r_N / 2) rad
  have hr₁_pos : 0 < r₁ := s31b1_finset_fold_min_pos s (half_pos hr_N) fun q hq => by
    have hqK := hs_sub (hs_fin.mem_toFinset.mp hq); simp only [rad, hqK, dite_true]; exact (hAt0 q hqK).choose_spec.1
  refine ⟨r₁, hr₁_pos, lt_of_le_of_lt (s31b1_finset_fold_min_le_init s) (half_lt_self hr_N), fun p hp y hy => ?_⟩
  obtain ⟨q, hqs_set, hpq⟩ := mem_iUnion₂.mp (hs_cov hp)
  have hqs : q ∈ s := hs_fin.mem_toFinset.mpr hqs_set
  have hqK := hs_sub hqs_set
  simp only [hqK, dite_true] at hpq
  have hle : r₁ ≤ (hAt0 q hqK).choose := by
    have h := s31b1_finset_fold_min_le_mem (r₀ := r_N / 2) (f := rad) s hqs
    simpa only [r₁, rad, hqK, dite_true] using h
  exact (hAt0 q hqK).choose_spec.2 p hpq y (Metric.ball_subset_ball hle hy)

private lemma s31b1_geodesic_vel_small_near_zero
    {k : ℕ} {Ω_cov K_loc : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N r₁ : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hΩ_open : IsOpen Ω_cov) (hTm_pos : 0 < Tm_N) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r_N)
    (hK_comp : IsCompact K_loc) (hK_sub : K_loc ⊆ Ω_cov)
    (hγ_an : AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) :
    let M_comp : Set (H1PassiveParameterV1 k × Point × Point) :=
      K_loc ×ˢ Metric.closedBall (0 : Point) (r₁ / 2) ×ˢ Metric.closedBall (0 : Point) (9 / 2)
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < Tm_N ∧
      ∀ m ∈ M_comp, ∀ t : ℂ, ‖t‖ < t₁ →
        ‖deriv (fun s => γ_N (m.1, m.2.1, m.2.2, s)) t - m.2.2‖ ≤ 1 / 40000 := by
  classical
  let M_comp : Set (H1PassiveParameterV1 k × Point × Point) :=
    K_loc ×ˢ Metric.closedBall (0 : Point) (r₁ / 2) ×ˢ Metric.closedBall (0 : Point) (9 / 2)
  have hM_comp : IsCompact M_comp :=
    hK_comp.prod ((isCompact_closedBall (0 : Point) (r₁ / 2)).prod (isCompact_closedBall (0 : Point) (9 / 2)))
  have hM_in : ∀ m ∈ M_comp, (m.1, m.2.1, m.2.2, (0 : ℂ)) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N := fun m hm =>
    ⟨hK_sub hm.1,
     lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hm.2.1) (by linarith),
     lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hm.2.2) (by norm_num),
     by simpa using hTm_pos⟩
  let Dγ : (H1PassiveParameterV1 k × Point × Point) × ℂ → Point := fun q =>
    fderiv ℂ γ_N (q.1.1, q.1.2.1, q.1.2.2, q.2) (0, 0, 0, 1) - q.1.2.2
  have hDγ_eq : ∀ q : (H1PassiveParameterV1 k × Point × Point) × ℂ,
      (q.1.1, q.1.2.1, q.1.2.2, q.2) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N →
      Dγ q = deriv (fun s => γ_N (q.1.1, q.1.2.1, q.1.2.2, s)) q.2 - q.1.2.2 := fun q hq => by
    have hd := (hγ_an _ hq).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℂ => (q.1.1, q.1.2.1, q.1.2.2, s))
        ((0, 0, 0, 1) : H1PassiveParameterV1 k × Point × Point × ℂ) q.2 :=
      (hasDerivAt_const q.2 q.1.1).prodMk ((hasDerivAt_const q.2 q.1.2.1).prodMk
        ((hasDerivAt_const q.2 q.1.2.2).prodMk (hasDerivAt_id q.2)))
    have hcomp := hd.comp_hasDerivAt q.2 hline
    exact congrArg (· - q.1.2.2) hcomp.deriv.symm
  have hflow_open : IsOpen (Ω_cov ×ˢ flowDom r_N 5 Tm_N) :=
    hΩ_open.prod ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const)))
  let re : (H1PassiveParameterV1 k × Point × Point) × ℂ → H1PassiveParameterV1 k × Point × Point × ℂ :=
    fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hcont_re : Continuous re :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
  have hAt0 : ∀ m ∈ M_comp, ∃ δ : ℝ, 0 < δ ∧
      ∀ m' ∈ Metric.ball m δ, ∀ t : ℂ, ‖t‖ < δ →
        (m'.1, m'.2.1, m'.2.2, t) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N ∧
        ‖deriv (fun s => γ_N (m'.1, m'.2.1, m'.2.2, s)) t - m'.2.2‖ ≤ 1 / 40000 := fun m hm => by
    have hmem : re (m, 0) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N := hM_in m hm
    have hDγ_cont : ContinuousAt (fun q => ‖Dγ q‖) (m, 0) := by
      have h1_base : ContinuousAt
          (fun u : H1PassiveParameterV1 k × Point × Point × ℂ =>
            fderiv ℂ γ_N u ((0, 0, 0, 1) : H1PassiveParameterV1 k × Point × Point × ℂ))
          (re (m, 0)) :=
        (((ContinuousLinearMap.apply ℂ Point
          ((0, 0, 0, 1) : H1PassiveParameterV1 k × Point × Point × ℂ)).analyticAt _).comp
          (hγ_an _ hmem).fderiv).continuousAt
      have h1 : ContinuousAt (fun q => fderiv ℂ γ_N (re q) (0, 0, 0, 1)) (m, 0) :=
        h1_base.comp (hcont_re.continuousAt (x := (m, (0 : ℂ))))
      have h2 : ContinuousAt (fun q : (H1PassiveParameterV1 k × Point × Point) × ℂ => q.1.2.2) (m, 0) :=
        (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt
      exact (h1.sub h2).norm
    have hDγ0 : Dγ (m, 0) = 0 := by
      rw [hDγ_eq (m, 0) hmem, ((hHit m.1 (hK_sub hm.1)).2.2.2.2.2.2.1.2 m.2.1 m.2.2 hmem.2.1 hmem.2.2.1).2.1, sub_self]
    have hEv : ∀ᶠ q : (H1PassiveParameterV1 k × Point × Point) × ℂ in 𝓝 (m, 0),
        re q ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N ∧ ‖Dγ q‖ < 1 / 40000 :=
      Filter.inter_mem ((hcont_re.continuousAt (x := (m, (0 : ℂ)))).preimage_mem_nhds (hflow_open.mem_nhds hmem))
        (hDγ_cont.preimage_mem_nhds (Iio_mem_nhds (by rw [hDγ0, norm_zero]; norm_num)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEv
    refine ⟨δ, hδ, fun m' hm' t ht => ?_⟩
    have hdist : dist (m', t) (m, (0 : ℂ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hm', by simpa [dist_zero_right] using ht⟩
    have hq := hball hdist
    refine ⟨hq.1, ?_⟩
    rw [hDγ_eq (m', t) hq.1] at hq
    exact hq.2.le
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ := hM_comp.elim_finite_subcover_image
    (c := fun m => if h : m ∈ M_comp then Metric.ball m (hAt0 m h).choose else ∅)
    (fun m hm => by simp only [hm, dite_true]; exact Metric.isOpen_ball)
    (fun m hm => mem_biUnion hm (by simp only [hm, dite_true]; exact Metric.mem_ball_self (hAt0 m hm).choose_spec.1))
  let s : Finset (H1PassiveParameterV1 k × Point × Point) := hs_fin.toFinset
  let rad : H1PassiveParameterV1 k × Point × Point → ℝ := fun m => if h : m ∈ M_comp then (hAt0 m h).choose else 1
  let t₁ : ℝ := s.fold min (Tm_N / 2) rad
  have ht₁_pos : 0 < t₁ := s31b1_finset_fold_min_pos s (half_pos hTm_pos) fun q hq => by
    have hqM := hs_sub (hs_fin.mem_toFinset.mp hq); simp only [rad, hqM, dite_true]; exact (hAt0 q hqM).choose_spec.1
  refine ⟨t₁, ht₁_pos, lt_of_le_of_lt (s31b1_finset_fold_min_le_init s) (half_lt_self hTm_pos), fun m hm t ht => ?_⟩
  obtain ⟨q, hqs_set, hmq⟩ := mem_iUnion₂.mp (hs_cov hm)
  have hqs : q ∈ s := hs_fin.mem_toFinset.mpr hqs_set
  have hqM := hs_sub hqs_set
  simp only [hqM, dite_true] at hmq
  have hle : t₁ ≤ (hAt0 q hqM).choose := by
    have h := s31b1_finset_fold_min_le_mem (r₀ := Tm_N / 2) (f := rad) s hqs
    simpa only [t₁, rad, hqM, dite_true] using h
  exact ((hAt0 q hqM).choose_spec.2 m hmq t (lt_of_lt_of_le ht hle)).2

private lemma s31b1_radScale_hitOverlap
    (h42est : T_4_2_hit_estimates) (h42imp : T_4_2_hit_implicit)
    {k : ℕ} {Ω_cov K_loc : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hΩ_open : IsOpen Ω_cov) (hr_N : 0 < r_N) (hTm_N : 3 * r_N ≤ Tm_N)
    (hK_comp : IsCompact K_loc) (hK_sub : K_loc ⊆ Ω_cov)
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N))
    (hγ_an : AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) :
    ∃ r_cut : ℝ, 0 < r_cut ∧ r_cut < r_N / 200 ∧ 20 * r_cut < Tm_N ∧
      ∀ p ∈ K_loc, ∀ c d : Bool × Bool, ∀ w : Fin 5 → ℂ,
        (‖hitBase c w‖ < r_cut ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
        w ∈ hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N c d →
        let w' := hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
          (Equiv.refl _) c d w
        (‖hitBase d w'‖ < r_cut ∧ ‖w' 3‖ < 3 / 2 ∧ ‖w' 4‖ < 3 / 2) →
        ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
          (![t * w 0, t * w 1, t * w 2, w 3, w 4] : Fin 5 → ℂ) ∈
            hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N c d := by
  classical
  have hTm_pos : 0 < Tm_N := by linarith
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hF_bd⟩ :=
    s31b1_frame_small_near_zero hr_N hK_comp hK_sub hF_an hHit
  let M_comp : Set (H1PassiveParameterV1 k × Point × Point) :=
    K_loc ×ˢ Metric.closedBall (0 : Point) (r₁ / 2) ×ˢ Metric.closedBall (0 : Point) (9 / 2)
  obtain ⟨t₁, ht₁_pos, ht₁_lt, hγ_bd⟩ :=
    s31b1_geodesic_vel_small_near_zero hΩ_open hTm_pos hr₁_pos hr₁_lt hK_comp hK_sub hγ_an hHit
  let r_cut : ℝ := min (r₁ / 400) (t₁ / 25)
  have hr_cut_pos : 0 < r_cut := lt_min (by positivity) (by positivity)
  have hr_cut_r1 : r_cut ≤ r₁ / 400 := min_le_left _ _
  have hr_cut_t1 : r_cut ≤ t₁ / 25 := min_le_right _ _
  refine ⟨r_cut, hr_cut_pos, by linarith, by linarith, fun p hp c d w hw hOv hw' t ht => ?_⟩
  have hpΩ := hK_sub hp
  have hHit_p := hHit p hpΩ
  have hEst := h42est (fun x => gN (p, x)) (fun x => F_N (p, x)) (fun x k u => γ_N (p, x, k, u))
    ρ_N r_N 5 Tm_N hHit_p
  let w' := hitTransition (fun x => F_N (p, x)) (fun x k u => γ_N (p, x, k, u)) Tm_N r_N (Equiv.refl _) c d w
  have hw'_spec : w' ∈ canonChart r_N d ∧
      ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k v => γ_N (p, x, k, v)) Tm_N
        (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ :=
    Classical.epsilon_spec (p := fun u => u ∈ canonChart r_N d ∧
      ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k v => γ_N (p, x, k, v)) Tm_N
        (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d u s τ) hOv.2
  obtain ⟨_, s, τ, hHit_w⟩ := hw'_spec
  have hEst3 := hEst.2.2 r_cut Tm_N (by linarith) le_rfl c d w w' s τ
    ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    ⟨hw'.1, by linarith [hw'.2.1], by linarith [hw'.2.2]⟩ hHit_w
  let wt : Fin 5 → ℂ := ![t * w 0, t * w 1, t * w 2, w 3, w 4]
  let x := hitBase c w
  let y := hitBase d w'
  let xt := hitBase c wt
  let k := canonDir (fun z => F_N (p, z)) c w
  let kt := canonDir (fun z => F_N (p, z)) c wt
  have ht_le : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
  have hxt_lt : ‖xt‖ < r_cut := by
    dsimp only [xt, wt]; rw [s31b1_hitBase_radScale, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht_le) hw.1
  have hwt3 : wt 3 = w 3 := rfl
  have hwt4 : wt 4 = w 4 := rfl
  have hwt_chart : wt ∈ canonChart r_N c :=
    ⟨by linarith, by rw [hwt3]; linarith [hw.2.1], by rw [hwt4]; linarith [hw.2.2]⟩
  have hk_est := hEst.1 c w (by linarith [hw.1]) (by linarith [hw.2.1]) (by linarith [hw.2.2])
  have hkt_est := hEst.1 c wt (by linarith) (by rw [hwt3]; linarith [hw.2.1]) (by rw [hwt4]; linarith [hw.2.2])
  have hm_x : (p, x, k) ∈ M_comp :=
    ⟨hp, mem_closedBall_zero_iff.mpr (by linarith [hw.1]),
     mem_closedBall_zero_iff.mpr (by linarith [hk_est.1])⟩
  have hm_xt : (p, xt, kt) ∈ M_comp :=
    ⟨hp, mem_closedBall_zero_iff.mpr (by linarith),
     mem_closedBall_zero_iff.mpr (by linarith [hkt_est.1])⟩
  have hnd_c_le : ‖nullDir c (hitDir w)‖ ≤ 9 / 4 := s31b1_nullDir_norm_le c (hitDir w) hw.2.1.le hw.2.2.le
  have hnd_d_le : ‖nullDir d (hitDir w')‖ ≤ 9 / 4 := s31b1_nullDir_norm_le d (hitDir w') hw'.2.1.le hw'.2.2.le
  have hkt_sub_k : ‖kt - k‖ ≤ 9 / 20000 := by
    have h1 : ‖kt - nullDir c (hitDir w)‖ ≤ 4 * (1 / 40000) * ‖nullDir c (hitDir w)‖ :=
      s31b1_mat_sub_one_mulVec_norm (by norm_num) fun a b =>
        (hF_bd p hp xt (mem_ball_zero_iff.mpr (by linarith)) a b).1
    have h2 : ‖k - nullDir c (hitDir w)‖ ≤ 4 * (1 / 40000) * ‖nullDir c (hitDir w)‖ :=
      s31b1_mat_sub_one_mulVec_norm (by norm_num) fun a b =>
        (hF_bd p hp x (mem_ball_zero_iff.mpr (by linarith [hw.1])) a b).1
    calc ‖kt - k‖ = ‖(kt - nullDir c (hitDir w)) - (k - nullDir c (hitDir w))‖ := by abel_nf
      _ ≤ ‖kt - nullDir c (hitDir w)‖ + ‖k - nullDir c (hitDir w)‖ := norm_sub_le _ _
      _ ≤ 4 * (1 / 40000) * (9 / 4) + 4 * (1 / 40000) * (9 / 4) := by nlinarith
      _ = 9 / 20000 := by norm_num
  have hkt_d_pos : 1 / 10 ≤ ‖kt (p1Hat d.1, p1Hat d.2)‖ := by
    have h1 : ‖k (p1Hat d.1, p1Hat d.2)‖ - ‖kt (p1Hat d.1, p1Hat d.2)‖ ≤ ‖k (p1Hat d.1, p1Hat d.2) - kt (p1Hat d.1, p1Hat d.2)‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖k (p1Hat d.1, p1Hat d.2) - kt (p1Hat d.1, p1Hat d.2)‖ ≤ ‖kt - k‖ := by
      rw [norm_sub_rev]; exact norm_le_pi_norm (kt - k) _
    linarith [hEst3.2.2.2]
  have hImp := h42imp ℂ Set.univ
    (fun q : ℂ × ℂ => γ_N (p, xt, kt, q.2) (p1Hat d.1, p1Hat d.2))
    (fun _ => kt (p1Hat d.1, p1Hat d.2)) t₁ (1 / 10) isOpen_univ (by norm_num)
    (fun q _ u hu => by
      have hmem : (p, xt, kt, u) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N :=
        ⟨hpΩ, by linarith, hkt_est.2.2, lt_trans hu ht₁_lt⟩
      have hAn : AnalyticAt ℂ (fun q' : ℂ × ℂ => γ_N (p, xt, kt, q'.2) (p1Hat d.1, p1Hat d.2)) (q, u) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Hat d.1, p1Hat d.2)).analyticAt _).comp_of_eq
          ((hγ_an _ hmem).comp_of_eq
            (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_snd))) rfl) rfl
      exact hAn.differentiableAt)
    (fun _ _ => hkt_d_pos)
    (fun _ _ u hu => by
      have hd_eq : deriv (fun s => γ_N (p, xt, kt, s) (p1Hat d.1, p1Hat d.2)) u =
          deriv (fun s => γ_N (p, xt, kt, s)) u (p1Hat d.1, p1Hat d.2) := by
        have hmem : (p, xt, kt, u) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N :=
          ⟨hpΩ, by linarith, hkt_est.2.2, lt_trans hu ht₁_lt⟩
        have hdiff : DifferentiableAt ℂ (fun s => γ_N (p, xt, kt, s)) u :=
          ((hγ_an _ hmem).comp_of_eq
            (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))) rfl).differentiableAt
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat d.1, p1Hat d.2)).hasFDerivAt.comp_hasDerivAt u hdiff.hasDerivAt).deriv
      rw [hd_eq]
      have hbd := (norm_le_pi_norm (deriv (fun s => γ_N (p, xt, kt, s)) u - kt) (p1Hat d.1, p1Hat d.2)).trans
        (hγ_bd (p, xt, kt) hm_xt u hu)
      simp only [Pi.sub_apply] at hbd
      linarith [hkt_d_pos])
  have hImp2 := hImp.2 fun _ _ => by
    have h0 : γ_N (p, xt, kt, 0) = xt := (hHit_p.2.2.2.2.2.2.1.2 xt kt (by linarith) hkt_est.2.2).1
    rw [h0]
    have hx_le : ‖xt (p1Hat d.1, p1Hat d.2)‖ ≤ ‖xt‖ := norm_le_pi_norm xt _
    nlinarith
  obtain ⟨τfn, _, hτfn⟩ := hImp2
  let τt : ℂ := τfn 0
  have hτt_spec := hτfn 0 (Set.mem_univ _)
  have hτt_le : ‖τt‖ < 20 * r_cut := by
    have h0 : γ_N (p, xt, kt, 0) = xt := (hHit_p.2.2.2.2.2.2.1.2 xt kt (by linarith) hkt_est.2.2).1
    have hnum : ‖γ_N (p, xt, kt, 0) (p1Hat d.1, p1Hat d.2)‖ < r_cut :=
      lt_of_le_of_lt (by rw [h0]; exact norm_le_pi_norm xt _) hxt_lt
    have hdiv : 2 * ‖γ_N (p, xt, kt, 0) (p1Hat d.1, p1Hat d.2)‖ / ‖kt (p1Hat d.1, p1Hat d.2)‖ < 20 * r_cut := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt hτt_spec.1 hdiv
  have hτt_lt_t1 : ‖τt‖ < t₁ := by linarith
  have hτt_lt_Tm : ‖τt‖ < Tm_N := lt_trans hτt_lt_t1 ht₁_lt
  let yt : Point := γ_N (p, xt, kt, τt)
  have hyt_lt : ‖yt‖ < 100 * r_cut := by
    have he : ‖yt - xt - τt • kt‖ ≤ ‖τt‖ / 100 :=
      hEst.2.1 xt kt τt (by linarith) hkt_est.2.2 hτt_lt_Tm
    have hkt_le : ‖kt‖ ≤ 104 / 25 := hkt_est.1
    have hτ0 : 0 ≤ ‖τt‖ := norm_nonneg _
    have htri : ‖yt‖ ≤ ‖yt - xt - τt • kt‖ + ‖xt‖ + ‖τt‖ * ‖kt‖ := by
      have h1 : yt = (yt - xt - τt • kt) + (xt + τt • kt) := by abel
      calc ‖yt‖ = ‖(yt - xt - τt • kt) + (xt + τt • kt)‖ := congrArg norm h1
        _ ≤ ‖yt - xt - τt • kt‖ + ‖xt + τt • kt‖ := norm_add_le _ _
        _ ≤ ‖yt - xt - τt • kt‖ + (‖xt‖ + ‖τt • kt‖) := by linarith [norm_add_le xt (τt • kt)]
        _ = ‖yt - xt - τt • kt‖ + ‖xt‖ + ‖τt‖ * ‖kt‖ := by rw [norm_smul]; ring
    have hprod : ‖τt‖ * ‖kt‖ ≤ (20 * r_cut) * (104 / 25) :=
      mul_le_mul hτt_le.le hkt_le (norm_nonneg _) (by positivity)
    linarith only [htri, he, hxt_lt, hτt_le, hprod, hr_cut_pos]
  have hyt_lt_r1 : ‖yt‖ < r₁ := by linarith
  have hyt_lt_rN : ‖yt‖ < r_N := lt_trans hyt_lt_r1 hr₁_lt
  let vt_vel : Point := deriv (fun u => γ_N (p, xt, kt, u)) τt
  let vt : Point := (F_N (p, yt))⁻¹.mulVec vt_vel
  have hvt_close : ‖vt - s • nullDir d (hitDir w')‖ < 1 / 400 := by
    have h1 : ‖vt_vel - kt‖ ≤ 1 / 40000 := hγ_bd (p, xt, kt) hm_xt τt hτt_lt_t1
    have h2 : ‖deriv (fun u => γ_N (p, x, k, u)) τ - k‖ ≤ 1 / 40000 :=
      hγ_bd (p, x, k) hm_x τ (by linarith [hEst3.1])
    have h3 : ‖deriv (fun u => γ_N (p, x, k, u)) τ - s • nullDir d (hitDir w')‖ ≤ 9 / 8000 := by
      rw [hHit_w.2.2]
      have hsc : s • canonDir (fun z => F_N (p, z)) d w' - s • nullDir d (hitDir w') =
          s • ((F_N (p, y)).mulVec (nullDir d (hitDir w')) - nullDir d (hitDir w')) := by
        simp [canonDir, y, smul_sub]
      rw [hsc, norm_smul]
      have hm := s31b1_mat_sub_one_mulVec_norm (v := nullDir d (hitDir w')) (by norm_num) fun a b =>
        (hF_bd p hp y (mem_ball_zero_iff.mpr (by linarith [hw'.1])) a b).1
      calc ‖s‖ * ‖(F_N (p, y)).mulVec (nullDir d (hitDir w')) - nullDir d (hitDir w')‖
          ≤ 5 * (4 * (1 / 40000) * (9 / 4)) :=
            mul_le_mul hEst3.2.2.1 (hm.trans (by linarith only [hnd_d_le])) (norm_nonneg _) (by norm_num)
        _ = 9 / 8000 := by norm_num
    have h4 : ‖vt_vel - s • nullDir d (hitDir w')‖ ≤ 1 / 40000 + 9 / 20000 + 1 / 40000 + 9 / 8000 := by
      calc ‖vt_vel - s • nullDir d (hitDir w')‖
          = ‖(vt_vel - kt) + (kt - k) - (deriv (fun u => γ_N (p, x, k, u)) τ - k) +
              (deriv (fun u => γ_N (p, x, k, u)) τ - s • nullDir d (hitDir w'))‖ := by abel_nf
        _ ≤ ‖vt_vel - kt‖ + ‖kt - k‖ + ‖deriv (fun u => γ_N (p, x, k, u)) τ - k‖ +
              ‖deriv (fun u => γ_N (p, x, k, u)) τ - s • nullDir d (hitDir w')‖ := by
            have a1 := norm_add_le ((vt_vel - kt) + (kt - k) - (deriv (fun u => γ_N (p, x, k, u)) τ - k))
              (deriv (fun u => γ_N (p, x, k, u)) τ - s • nullDir d (hitDir w'))
            have a2 := norm_sub_le ((vt_vel - kt) + (kt - k)) (deriv (fun u => γ_N (p, x, k, u)) τ - k)
            have a3 := norm_add_le (vt_vel - kt) (kt - k)
            linarith only [a1, a2, a3]
        _ ≤ _ := by linarith only [h1, hkt_sub_k, h2, h3]
    have hvt_vel_le : ‖vt_vel‖ ≤ 5 := by
      have hkt_le : ‖kt‖ ≤ 104 / 25 := hkt_est.1
      linarith only [norm_sub_norm_le vt_vel kt, h1, hkt_le]
    have h5 : ‖vt - vt_vel‖ ≤ 4 * (1 / 40000) * 5 := by
      have h5a := s31b1_mat_sub_one_mulVec_norm (M := (F_N (p, yt))⁻¹) (v := vt_vel) (ε := 1 / 40000)
        (by norm_num) fun a b => (hF_bd p hp yt (mem_ball_zero_iff.mpr hyt_lt_r1) a b).2
      change ‖vt - vt_vel‖ ≤ 4 * (1 / 40000) * ‖vt_vel‖ at h5a
      linarith only [h5a, hvt_vel_le]
    have h6 : ‖vt - s • nullDir d (hitDir w')‖ ≤ ‖vt - vt_vel‖ + ‖vt_vel - s • nullDir d (hitDir w')‖ := by
      have : vt - s • nullDir d (hitDir w') = (vt - vt_vel) + (vt_vel - s • nullDir d (hitDir w')) := by abel
      rw [this]; exact norm_add_le _ _
    linarith only [h4, h5, h6]
  have hvt_null : vt (0, 0) * vt (1, 1) = vt (1, 0) * vt (0, 1) := by
    have hFy_orth := (hHit_p.2.2.2.2.2.1.2 yt (mem_ball_zero_iff.mpr hyt_lt_rN)).2.1
    have hFy_det : (F_N (p, yt)).det ≠ 0 := s31b1_frame_det_ne_zero hFy_orth
    have hFx_orth := (hHit_p.2.2.2.2.2.1.2 xt (mem_ball_zero_iff.mpr (by linarith))).2.1
    have hη_nd : metricPair FixedTangent.metric (nullDir c (hitDir w)) (nullDir c (hitDir w)) = 0 := by
      rcases c with ⟨c1, c2⟩
      cases c1 <;> cases c2 <;>
        simp only [metricPair, dotProduct, Matrix.mulVec, FixedTangent.metric, FixedTangent.epsilonLower,
          nullDir, p1Spinor, p1Hat, Bool.false_eq_true, ite_true, ite_false,
          Fintype.sum_prod_type, Fin.sum_univ_two, Fin.reduceEq] <;> ring
    have hcons := (hHit_p.2.2.2.2.2.2.2.2.2.2.2.1 xt kt τt (by linarith) hkt_est.2.2 hτt_lt_Tm).2
    have hmp_yt : metricPair FixedTangent.metric vt vt = metricPair (gN (p, yt)) vt_vel vt_vel := by
      have h1 : (F_N (p, yt)).mulVec vt = vt_vel := by
        dsimp only [vt]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFy_det), Matrix.one_mulVec]
      rw [← hFy_orth, metricPair, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, h1, metricPair]
    have hmp_xt : metricPair (gN (p, xt)) kt kt = 0 := by
      have h1 : metricPair FixedTangent.metric (nullDir c (hitDir w)) (nullDir c (hitDir w)) =
          metricPair (gN (p, xt)) kt kt := by
        rw [← hFx_orth, metricPair, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, metricPair]
        rfl
      rw [← h1, hη_nd]
    have h0 : metricPair FixedTangent.metric vt vt = 0 := by rw [hmp_yt, hcons, hmp_xt]
    simp only [metricPair, dotProduct, Matrix.mulVec, FixedTangent.metric, FixedTangent.epsilonLower,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.reduceEq, ite_true, ite_false] at h0
    have h2 : (2 : ℂ) * (vt (0, 0) * vt (1, 1) - vt (1, 0) * vt (0, 1)) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  let st : ℂ := vt (p1Hat d.1, p1Hat d.2)
  have hst_close : ‖st - s‖ < 1 / 400 := by
    have h1 : (s • nullDir d (hitDir w')) (p1Hat d.1, p1Hat d.2) = s := by
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [nullDir, p1Spinor, p1Hat]
    have h2 := norm_le_pi_norm (vt - s • nullDir d (hitDir w')) (p1Hat d.1, p1Hat d.2)
    rw [Pi.sub_apply, h1] at h2
    exact lt_of_le_of_lt h2 hvt_close
  have hst_lb : 1 / 7 < ‖st‖ := by
    have := norm_sub_norm_le s st
    rw [norm_sub_rev] at this
    linarith [hEst3.2.1]
  have hst_ne : st ≠ 0 := norm_pos_iff.mp (by linarith)
  let z1 : ℂ := vt (p1Other d.1, p1Hat d.2) / st
  let z2 : ℂ := vt (p1Hat d.1, p1Other d.2) / st
  have hz1_lt : ‖z1‖ < 2 := by
    have h1 : (s • nullDir d (hitDir w')) (p1Other d.1, p1Hat d.2) = s * w' 3 := by
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [nullDir, hitDir, p1Spinor, p1Hat, p1Other]
    have h2 : ‖vt (p1Other d.1, p1Hat d.2) - s * w' 3‖ < 1 / 400 := by
      have h2' := norm_le_pi_norm (vt - s • nullDir d (hitDir w')) (p1Other d.1, p1Hat d.2)
      rw [Pi.sub_apply, h1] at h2'
      exact lt_of_le_of_lt h2' hvt_close
    have hdiff : z1 - w' 3 = ((vt (p1Other d.1, p1Hat d.2) - s * w' 3) + (s - st) * w' 3) / st := by
      dsimp only [z1]; field_simp [hst_ne]; ring
    have hnum : ‖(vt (p1Other d.1, p1Hat d.2) - s * w' 3) + (s - st) * w' 3‖ < 1 / 100 := by
      have htri := norm_add_le (vt (p1Other d.1, p1Hat d.2) - s * w' 3) ((s - st) * w' 3)
      rw [norm_mul, norm_sub_rev s st] at htri
      have hw3 : ‖w' 3‖ < 3 / 2 := hw'.2.1
      have hmul : ‖st - s‖ * ‖w' 3‖ ≤ (1 / 400) * (3 / 2) :=
        mul_le_mul hst_close.le hw3.le (norm_nonneg _) (by norm_num)
      linarith only [htri, h2, hmul]
    have hdz : ‖z1 - w' 3‖ < 1 / 2 := by
      rw [hdiff, norm_div, div_lt_iff₀ (by linarith only [hst_lb])]
      linarith only [hnum, hst_lb]
    have hw3 : ‖w' 3‖ < 3 / 2 := hw'.2.1
    linarith only [norm_sub_norm_le z1 (w' 3), hdz, hw3]
  have hz2_lt : ‖z2‖ < 2 := by
    have h1 : (s • nullDir d (hitDir w')) (p1Hat d.1, p1Other d.2) = s * w' 4 := by
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [nullDir, hitDir, p1Spinor, p1Hat, p1Other]
    have h2 : ‖vt (p1Hat d.1, p1Other d.2) - s * w' 4‖ < 1 / 400 := by
      have h2' := norm_le_pi_norm (vt - s • nullDir d (hitDir w')) (p1Hat d.1, p1Other d.2)
      rw [Pi.sub_apply, h1] at h2'
      exact lt_of_le_of_lt h2' hvt_close
    have hdiff : z2 - w' 4 = ((vt (p1Hat d.1, p1Other d.2) - s * w' 4) + (s - st) * w' 4) / st := by
      dsimp only [z2]; field_simp [hst_ne]; ring
    have hnum : ‖(vt (p1Hat d.1, p1Other d.2) - s * w' 4) + (s - st) * w' 4‖ < 1 / 100 := by
      have htri := norm_add_le (vt (p1Hat d.1, p1Other d.2) - s * w' 4) ((s - st) * w' 4)
      rw [norm_mul, norm_sub_rev s st] at htri
      have hw4 : ‖w' 4‖ < 3 / 2 := hw'.2.2
      have hmul : ‖st - s‖ * ‖w' 4‖ ≤ (1 / 400) * (3 / 2) :=
        mul_le_mul hst_close.le hw4.le (norm_nonneg _) (by norm_num)
      linarith only [htri, h2, hmul]
    have hdz : ‖z2 - w' 4‖ < 1 / 2 := by
      rw [hdiff, norm_div, div_lt_iff₀ (by linarith only [hst_lb])]
      linarith only [hnum, hst_lb]
    have hw4 : ‖w' 4‖ < 3 / 2 := hw'.2.2
    linarith only [norm_sub_norm_le z2 (w' 4), hdz, hw4]
  let wt' : Fin 5 → ℂ :=
    ![yt (p1Other d.1, p1Hat d.2), yt (p1Hat d.1, p1Other d.2), yt (p1Other d.1, p1Other d.2), z1, z2]
  have hhit_wt' : hitBase d wt' = yt := by
    funext ⟨a, b⟩
    rcases d with ⟨d1, d2⟩
    have h0 : yt (p1Hat d1, p1Hat d2) = 0 := hτt_spec.2
    cases d1 <;> cases d2 <;>
      simp only [p1Hat, Bool.false_eq_true, ite_true, ite_false] at h0 ⊢ <;>
      fin_cases a <;> fin_cases b <;>
      simp [hitBase, wt', p1Hat, p1Other, h0]
  have hwt'3 : wt' 3 = z1 := rfl
  have hwt'4 : wt' 4 = z2 := rfl
  have hvt_eq : vt = st • nullDir d (hitDir wt') := by
    funext q
    have hhd : hitDir wt' = (vt (p1Other d.1, p1Hat d.2) / vt (p1Hat d.1, p1Hat d.2),
        vt (p1Hat d.1, p1Other d.2) / vt (p1Hat d.1, p1Hat d.2)) := by
      simp [hitDir, hwt'3, hwt'4, z1, z2, st]
    rw [hhd]
    exact s31b1_rank1_nullDir vt hvt_null d.1 d.2 hst_ne q
  have hFy_det : (F_N (p, yt)).det ≠ 0 :=
    s31b1_frame_det_ne_zero (hHit_p.2.2.2.2.2.1.2 yt (mem_ball_zero_iff.mpr hyt_lt_rN)).2.1
  have hder_eq : vt_vel = st • canonDir (fun z => F_N (p, z)) d wt' := by
    unfold canonDir
    rw [hhit_wt', ← Matrix.mulVec_smul, ← hvt_eq]
    dsimp only [vt]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFy_det), Matrix.one_mulVec]
  exact ⟨hwt_chart, wt', ⟨by rw [hhit_wt']; exact hyt_lt_rN, hz1_lt, hz2_lt⟩, st, τt,
    hτt_lt_Tm, hhit_wt'.symm, hder_eq⟩

/-! ### Section 4: Assembly -/

theorem S_h_4c2d_lorentz_hit_symmetry_and_readout_v1_v1
    (h42uniq : T_4_2_hit_unique)
    (h42est : T_4_2_hit_estimates)
    (h42imp : T_4_2_hit_implicit)
    (h42u : T_4_2_geodesic_unique)
    (hSegre : T_4_3_sky_segre_frame)
    (h84c : T_8_4_conj_holomorphic) :
    T_h_4c2d_lorentz_hit_symmetry_and_readout_v1 :=
  ⟨⟨s31b1_radial_frame_unique,
    s31b1_frame_sigma_paired h84c,
    s31b1_geodesic_sigma_paired h42u,
    s31b1_hitOverlap_sigma_paired h84c h42u h42uniq⟩,
   ⟨s31b1_fivePoint_null_rankOne hSegre,
    s31b1_qmat_null_rankOne⟩,
   s31b1_radScale_hitOverlap h42est h42imp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
