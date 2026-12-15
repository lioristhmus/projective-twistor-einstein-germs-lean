module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d2_lorentz_real_paired_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_simultaneous_diagram_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv

/-!
# Solution Card for Theorem J.6d2 Helper (`S_j_6d2_lorentz_real_paired_cocycle_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6d2_lorentz_real_paired_cocycle_v1_v1`),
zero `S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*`/direct-Mathlib imports, zero division by `Λ`,
zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Compact Analytic, Matrix, Block, and Lorentz-Conjugation Helpers -/

private theorem j6d_const_of_hasDerivAt_zero {D : Set ℂ} {f : ℂ → ℂ} {s0 t : ℂ}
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

private theorem j6d_hasDerivAt_schwarz {f : ℂ → ℂ} {v t : ℂ}
    (hf : HasDerivAt f v (star t)) :
    HasDerivAt (fun s : ℂ => star (f (star s))) (star v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcomp := (Complex.continuous_conj.continuousAt (x := v)).tendsto.comp hf
  have hstar_tend : Tendsto (fun s : ℂ => star s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))),
      eventually_nhdsWithin_of_forall fun s hs => by simpa using star_ne_zero.mpr hs⟩
  refine (hcomp.comp hstar_tend).congr' (eventually_nhdsWithin_of_forall fun s _ => ?_)
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub,
    map_add, Complex.conj_conj]

private theorem j6d_hasDerivAt_pi {α : Type*} [Fintype α] {f : ℂ → α → ℂ} {f' : α → ℂ} {t : ℂ} :
    HasDerivAt f f' t ↔ ∀ a : α, HasDerivAt (fun s => f s a) (f' a) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ⟨fun h a => (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => ℂ) a).hasFDerivAt.comp t h).hasDerivAt).congr_deriv (by simp),
         fun h => hasFDerivAt_pi.mpr fun a => (h a).hasFDerivAt⟩

private theorem j6d_hasDerivAt_shift (x : Point) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a (1 : ℂ)) 0 := by
  rw [j6d_hasDerivAt_pi]
  intro b
  by_cases h : b = a
  · subst h
    have h1 : HasDerivAt (fun s : ℂ => x b + s) 1 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x b)).fun_add (hasDerivAt_id' (0 : ℂ))
    simpa only [shift, ite_true, Pi.single_eq_same] using h1
  · simpa only [shift, h, ite_false, add_zero, Pi.single_eq_of_ne h] using hasDerivAt_const (0 : ℂ) (x b)

private theorem j6d_coordPartial_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f x = coordPartial a g x :=
  (he.comp_tendsto (by simpa only [CoordinateFields.shift_zero] using
    ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto)).deriv_eq

private theorem j6d_frame_det_ne_zero {gmat Fmat : Matrix Index Index ℂ}
    (hO : Fmat.transpose * gmat * Fmat = FixedTangent.metric) : Fmat.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det hO
  simp only [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul] at hd
  have hm := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one, ← hd, mul_zero] at hm
  exact zero_ne_one hm

private theorem j6d_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private theorem j6d_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := by
  intro i j
  have hAdjAn : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    have hEq : (fun z => (M z).adjugate i j) =
        fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
      funext z; rw [Matrix.adjugate_apply]
    rw [hEq]
    refine j6d_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  have hInvEq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hInvEq]
  exact ((j6d_analyticAt_det hAn).inv hDet).fun_mul hAdjAn

private theorem j6d_hasDerivAt_mat_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {dM : Matrix n n ℂ} {t : ℂ}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun s => M s i j) t) (hDet : (M t).det ≠ 0)
    (hDer : ∀ i j : n, HasDerivAt (fun s => M s i j) (dM i j) t) :
    ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (-((M t)⁻¹ * dM * (M t)⁻¹) i j) t := by
  have hInvAn := j6d_analyticAt_inv hAn hDet
  let dMinv : Matrix n n ℂ := Matrix.of fun i j => deriv (fun s => (M s)⁻¹ i j) t
  have hInvDer : ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (dMinv i j) t :=
    fun i j => (hInvAn i j).differentiableAt.hasDerivAt
  have hEvUnit : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    Filter.Eventually.mono ((j6d_analyticAt_det hAn).continuousAt.preimage_mem_nhds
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

private theorem j6d_inv_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hdetA : IsUnit A.det) (hAB : A * B = 1) : A⁻¹ = B := by
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]

private theorem j6d_sigma_norm (v : Point) : ‖LorentzWavePair.sigma v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    simpa [LorentzWavePair.sigma, RCLike.norm_conj] using norm_le_pi_norm v a.swap
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (LorentzWavePair.sigma v))).2 fun a => ?_
    simpa [LorentzWavePair.sigma, Prod.swap_swap, RCLike.norm_conj] using
      norm_le_pi_norm (LorentzWavePair.sigma v) a.swap

private theorem j6d_sigma_smul (c : ℂ) (v : Point) :
    LorentzWavePair.sigma (c • v) = star c • LorentzWavePair.sigma v := by
  funext a; simp [LorentzWavePair.sigma, map_mul]

private theorem j6d_sigma_neg (v : Point) :
    LorentzWavePair.sigma (-v) = -LorentzWavePair.sigma v := by
  funext a; simp [LorentzWavePair.sigma]

private theorem j6d_sum_swap {M : Type*} [AddCommMonoid M] (f : Index → M) :
    ∑ a : Index, f a.swap = ∑ a : Index, f a :=
  (Equiv.prodComm SpinIndex SpinIndex).sum_comp f

private theorem j6d_sigma_mulVec (M : Matrix Index Index ℂ) (v : Point) :
    (LorentzWavePair.sigmaMatrix M).mulVec (LorentzWavePair.sigma v) =
      LorentzWavePair.sigma (M.mulVec v) := by
  funext a
  simp only [LorentzWavePair.sigma, LorentzWavePair.sigmaMatrix, Matrix.mulVec, dotProduct,
    map_sum, map_mul]
  exact j6d_sum_swap (fun b => star (M a.swap b) * star (v b))

private theorem j6d_sigmaMatrix_inv {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    LorentzWavePair.sigmaMatrix M⁻¹ = (LorentzWavePair.sigmaMatrix M)⁻¹ := by
  have h1 : LorentzWavePair.sigmaMatrix M * LorentzWavePair.sigmaMatrix M⁻¹ = 1 := by
    rw [← LorentzWavePair.sigmaMatrix_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      LorentzWavePair.sigmaMatrix_one]
  have hdet' : IsUnit (LorentzWavePair.sigmaMatrix M).det := isUnit_iff_ne_zero.mpr fun hz => by
    have hd := congrArg Matrix.det h1; rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  exact (j6d_inv_mul_eq hdet' h1).symm

/-! ### Section 2: Part 1 — Real-Lorentz Symmetry of Radial Frame, Geodesics, Connection & Hit Atlas -/

private theorem j6d_shift_sigma (x : Point) (a : Index) (t : ℂ) :
    shift (LorentzWavePair.sigma x) a.swap t = LorentzWavePair.sigma (shift x a (star t)) := by
  funext b
  simp only [shift, LorentzWavePair.sigma, map_add]
  congr 1
  by_cases h : b = a.swap
  · subst h; simp
  · have h' : b.swap ≠ a := fun heq => h (by rw [← heq, Prod.swap_swap])
    simp [h, h']

private theorem j6d_coordPartial_sigma {f : Point → ℂ} {z : Point}
    (hf : DifferentiableAt ℂ f z) (a : Index) :
    coordPartial a.swap (fun y => star (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma z) =
      star (coordPartial a f z) := by
  have hline : HasDerivAt (fun t : ℂ => f (shift z a t)) (coordPartial a f z) 0 :=
    ((by simpa [shift_zero] using hf : DifferentiableAt ℂ f (shift z a 0)).comp 0
      (j6d_hasDerivAt_shift z a).differentiableAt).hasDerivAt
  have hsch := j6d_hasDerivAt_schwarz (t := (0 : ℂ)) (by simpa using hline)
  have heq : (fun t : ℂ => star (f (LorentzWavePair.sigma (shift (LorentzWavePair.sigma z) a.swap t)))) =
      (fun t : ℂ => star (f (shift z a (star t)))) := by
    funext t; rw [j6d_shift_sigma, LorentzWavePair.sigma_sigma]
  unfold coordPartial; rw [heq]; exact hsch.deriv

private theorem j6d_connection_sigma {g : MetricField} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {z : Point} (hz : ‖z‖ < ρ) (a b m : Index) :
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        (LorentzWavePair.sigma z) a.swap b.swap m.swap =
      star (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z a b m) := by
  have hsz : ‖LorentzWavePair.sigma z‖ < ρ := by rwa [j6d_sigma_norm]
  have hmf : ∀ i j k : Index,
      metricFirst g (LorentzWavePair.sigma z) i.swap j.swap k.swap = star (metricFirst g z i j k) := by
    intro i j k
    have hev : (fun y => g y j.swap k.swap) =ᶠ[𝓝 (LorentzWavePair.sigma z)]
        (fun y => star (g (LorentzWavePair.sigma y) j k)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (show LorentzWavePair.sigma z ∈ Metric.ball (0 : Point) ρ by simpa [Metric.mem_ball, dist_zero_right] using hsz)) fun y hy => by
        have hsy' : ‖LorentzWavePair.sigma y‖ < ρ := by
          simpa [j6d_sigma_norm, Metric.mem_ball, dist_zero_right] using hy
        simpa [LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix] using
          congrFun (congrFun (hg (LorentzWavePair.sigma y) hsy').2.2 j.swap) k.swap
    change coordPartial i.swap (fun y => g y j.swap k.swap) (LorentzWavePair.sigma z) =
      star (coordPartial i (fun y => g y j k) z)
    rw [j6d_coordPartial_congr hev i.swap]
    exact j6d_coordPartial_sigma ((hg z hz).1 j k).differentiableAt i
  have hlow : ∀ n : Index,
      CoordinateCurvature.lowerConnection (metricFirst g (LorentzWavePair.sigma z)) a.swap b.swap n.swap =
        star (CoordinateCurvature.lowerConnection (metricFirst g z) a b n) := fun n => by
    simp only [CoordinateCurvature.lowerConnection, hmf, map_div₀, map_sub, map_add,
      Complex.star_def, map_ofNat]
  have hinv : (g (LorentzWavePair.sigma z))⁻¹ = LorentzWavePair.sigmaMatrix (g z)⁻¹ := by
    rw [(hg z hz).2.2, ← j6d_sigmaMatrix_inv (hg z hz).2.1]
  simp only [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, Matrix.mulVec,
    dotProduct, hinv, LorentzWavePair.sigmaMatrix, Prod.swap_swap, Complex.star_def, map_sum, map_mul]
  rw [← j6d_sum_swap (fun n => (starRingEnd ℂ) ((g z)⁻¹ m n.swap) *
    CoordinateCurvature.lowerConnection (metricFirst g (LorentzWavePair.sigma z)) a.swap b.swap n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Prod.swap_swap, hlow n, Complex.star_def]

private theorem j6d_christoffelAction_sigma {g : MetricField} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {z : Point} (hz : ‖z‖ < ρ) (v μ : Point) :
    christoffelAction g (LorentzWavePair.sigma z)
        (LorentzWavePair.sigma v) (LorentzWavePair.sigma μ) =
      LorentzWavePair.sigma (christoffelAction g z v μ) := by
  funext m
  simp only [christoffelAction, LorentzWavePair.sigma, map_sum, map_mul]
  rw [← j6d_sum_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← j6d_sum_swap]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc := j6d_connection_sigma hg hz a b m.swap
  simp only [Prod.swap_swap, Complex.star_def] at hc ⊢
  rw [hc]

private theorem j6d_radial_frame_ray_ode {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ δ : ℝ}
    {v : Point} (hδpos : 0 < δ)
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0)
    (hRad : IsRadialFrameOn g ρ F)
    (htv : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖t • v‖ < ρ) :
    (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k, AnalyticAt ℂ (fun s => F (s • v) m k) t) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k,
      HasDerivAt (fun s => F (s • v) m k)
        (-(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (t • v) a b m * v a) * F (t • v) b k)) t) := by
  have hAn : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k, AnalyticAt ℂ (fun s => F (s • v) m k) t :=
    fun t ht m k => ((hRad.2 _ (by simpa [Metric.mem_ball, dist_zero_right] using htv t ht)).1 m k).comp
      (analyticAt_id.smul analyticAt_const)
  refine ⟨hAn, ?_⟩
  intro t ht m k
  have hEq_ne : ∀ s ∈ Metric.ball (0 : ℂ) δ, s ≠ 0 →
      deriv (fun u => F (u • v) m k) s =
        -(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k) := by
    intro s hs hs0
    have hsm : s • v ∈ Metric.ball (0 : Point) ρ := by simpa [Metric.mem_ball, dist_zero_right] using htv s hs
    have hrad := (hRad.2 _ hsm).2.2 m k
    rw [map_smul, smul_eq_mul] at hrad
    have hsum : ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (s • v) a b m * (s • v) a * F (s • v) b k =
        s * (∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, ← mul_add] at hrad
    have hder : HasDerivAt (fun u => F (u • v) m k) (fderiv ℂ (fun z => F z m k) (s • v) v) s := by
      simpa only [Function.comp_def] using
        ((hRad.2 _ hsm).1 m k).differentiableAt.hasFDerivAt.comp_hasDerivAt s
          (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const v)
    rw [hder.deriv]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrad).resolve_left hs0)
  by_cases ht0 : t = 0
  · subst ht0
    have hcontL := ((hAn 0 (Metric.mem_ball_self hδpos) m k).deriv).continuousAt
    have hcontR : ContinuousAt (fun s : ℂ => -(∑ b : Index, (∑ a : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (s • v) a b m * v a) * F (s • v) b k)) (0 : ℂ) := by
      have h0v : ‖(0 : ℂ) • v‖ < ρ := htv 0 (Metric.mem_ball_self hδpos)
      have hAnR : AnalyticAt ℂ (fun s : ℂ => ∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k) (0 : ℂ) :=
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            ((ActualMetricCovariantSlotCommutator.analyticAt_connection g ((0 : ℂ) • v)
              (hg _ h0v).1 (hg _ h0v).2 a b m).comp_of_eq
              (analyticAt_id.smul analyticAt_const) rfl).fun_mul analyticAt_const).fun_mul
            (hAn 0 (Metric.mem_ball_self hδpos) b k)
      exact hAnR.neg.continuousAt
    have hev : (fun s => deriv (fun u => F (u • v) m k) s) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun s => -(∑ b : Index, (∑ a : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (s • v) a b m * v a) * F (s • v) b k)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos)),
        self_mem_nhdsWithin] with s hs hs0
      exact hEq_ne s hs hs0
    have h0eq := tendsto_nhds_unique (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    rw [← h0eq]
    exact (hAn 0 (Metric.mem_ball_self hδpos) m k).differentiableAt.hasDerivAt
  · rw [← hEq_ne t ht ht0]
    exact (hAn t ht m k).differentiableAt.hasDerivAt

private theorem j6d_radial_frame_sigma (h84c : T_8_4_conj_holomorphic)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    (hRad : IsRadialFrameOn g ρ F) :
    ∀ y : Point, ‖y‖ < ρ → F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    have hs0 : LorentzWavePair.sigma (0 : Point) = 0 := by funext a; simp [LorentzWavePair.sigma]
    rw [hs0, hRad.1, LorentzWavePair.sigmaMatrix_one]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let δ : ℝ := (1 + ρ / ‖y‖) / 2
  have h1δ : 1 < δ := by have h1 : 1 < ρ / ‖y‖ := (one_lt_div hypos).mpr hy; dsimp only [δ]; linarith
  have hδpos : 0 < δ := by linarith
  have hty : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖t • y‖ < ρ := fun t ht => by
    have hδlt : δ < ρ / ‖y‖ := by have h1 : 1 < ρ / ‖y‖ := (one_lt_div hypos).mpr hy; dsimp only [δ]; linarith
    rw [norm_smul]
    exact (mul_lt_mul_of_pos_right ((by simpa [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < δ).trans hδlt)
      hypos).trans_eq (div_mul_cancel₀ ρ hypos.ne')
  have htsy : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖t • LorentzWavePair.sigma y‖ < ρ := fun t ht => by
    have h := hty (star t) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    rwa [← j6d_sigma_norm, j6d_sigma_smul, star_star] at h
  have hRay1 := j6d_radial_frame_ray_ode hδpos (fun z hz => ⟨(hg z hz).1, (hg z hz).2.1⟩) hRad hty
  have hRay2 := j6d_radial_frame_ray_ode hδpos (fun z hz => ⟨(hg z hz).1, (hg z hz).2.1⟩) hRad htsy
  let A : ℂ → Matrix Index Index ℂ := fun t => Matrix.of fun m b =>
    ∑ a : Index, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
      (t • y) a b m * y a
  let Y₁ : ℂ → Matrix Index Index ℂ := fun t => F (t • y)
  let Y₂ : ℂ → Matrix Index Index ℂ := fun t =>
    LorentzWavePair.sigmaMatrix (F (LorentzWavePair.sigma (t • y)))
  have hY₁_der : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k,
      HasDerivAt (fun s => Y₁ s m k) (-(A t * Y₁ t) m k) t := fun t ht m k =>
    (hRay1.2 t ht m k).congr_deriv (by rw [Matrix.mul_apply]; rfl)
  have hY₂_an : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k, AnalyticAt ℂ (fun s => Y₂ s m k) t := by
    intro t ht m k
    have hsm : LorentzWavePair.sigma (t • y) ∈ Metric.ball (0 : Point) ρ := by
      simpa [Metric.mem_ball, dist_zero_right, j6d_sigma_norm] using hty t ht
    have hstar := h84c.2.2.2.2.1 (fun z => F z m.swap k.swap) (LorentzWavePair.sigma (t • y))
      ((hRad.2 _ hsm).1 m.swap k.swap)
    rw [LorentzWavePair.sigma_sigma] at hstar
    exact hstar.comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have hY₂_der : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k,
      HasDerivAt (fun s => Y₂ s m k) (-(A t * Y₂ t) m k) t := by
    intro t ht m k
    have hsch := j6d_hasDerivAt_schwarz (hRay2.2 (star t) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
      m.swap k.swap)
    have hfn : (fun s : ℂ => Y₂ s m k) =
        fun s : ℂ => star (F (star s • LorentzWavePair.sigma y) m.swap k.swap) := by
      funext s; simp only [Y₂, LorentzWavePair.sigmaMatrix, j6d_sigma_smul]; rfl
    rw [hfn]; refine hsch.congr_deriv ?_
    rw [Matrix.mul_apply]
    simp only [A, Y₂, Matrix.of_apply, LorentzWavePair.sigmaMatrix, j6d_sigma_smul,
      LorentzWavePair.sigma, Complex.star_def, map_neg, map_sum, map_mul,
      Complex.conj_conj]
    congr 1
    rw [← j6d_sum_swap]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [← j6d_sum_swap]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc := congrArg star (j6d_connection_sigma hg (hty t ht) a b m)
    simp only [j6d_sigma_smul, Complex.star_def, Complex.conj_conj, Prod.swap_swap] at hc ⊢
    rw [hc]
  have hY₂_det : ∀ t ∈ Metric.ball (0 : ℂ) δ, (Y₂ t).det ≠ 0 := fun t ht => by
    have hsm : LorentzWavePair.sigma (t • y) ∈ Metric.ball (0 : Point) ρ := by
      simpa [Metric.mem_ball, dist_zero_right, j6d_sigma_norm] using hty t ht
    have hFd := j6d_frame_det_ne_zero (hRad.2 _ hsm).2.1
    intro h0
    have h1 : Y₂ t * LorentzWavePair.sigmaMatrix (F (LorentzWavePair.sigma (t • y)))⁻¹ = 1 := by
      rw [← LorentzWavePair.sigmaMatrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFd),
        LorentzWavePair.sigmaMatrix_one]
    have hd := congrArg Matrix.det h1; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hconst : ∀ m k, ((Y₂ 1)⁻¹ * Y₁ 1) m k = ((Y₂ 0)⁻¹ * Y₁ 0) m k := fun m k => by
    refine j6d_const_of_hasDerivAt_zero (f := fun s => ((Y₂ s)⁻¹ * Y₁ s) m k)
      (convex_ball 0 δ) (Metric.mem_ball_self hδpos)
      (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) δ by simpa [Metric.mem_ball, dist_zero_right] using h1δ) fun t ht => ?_
    have hinv_der := j6d_hasDerivAt_mat_inv (dM := -(A t * Y₂ t)) (hY₂_an t ht) (hY₂_det t ht) (hY₂_der t ht)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hinv_der m r).fun_mul (hY₁_der t ht r k)
    refine hsum.congr_deriv ?_
    have hY₂mul : Y₂ t * (Y₂ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hY₂_det t ht))
    have hneg : ∀ i, -(((Y₂ t)⁻¹ * -(A t * Y₂ t) * (Y₂ t)⁻¹) m i) = ((Y₂ t)⁻¹ * A t) m i := fun i => by
      rw [← Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
        hY₂mul, Matrix.mul_one]
    have h1 : ∀ M N : Matrix Index Index ℂ,
        (∑ r : Index, (M m r * Y₁ t r k + (Y₂ t)⁻¹ m r * (-(N r k)))) =
        (M * Y₁ t - (Y₂ t)⁻¹ * N) m k := fun M N => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    simp_rw [hneg]
    rw [h1 ((Y₂ t)⁻¹ * A t) (A t * Y₁ t), Matrix.mul_assoc, sub_self, Matrix.zero_apply]
  have h01 : (Y₂ 0)⁻¹ * Y₁ 0 = 1 := by
    have hs0 : LorentzWavePair.sigma ((0 : ℂ) • y) = 0 := by simp only [zero_smul]; funext a; simp [LorentzWavePair.sigma]
    have hY0 : Y₂ 0 = 1 := by simp only [Y₂, hs0, hRad.1, LorentzWavePair.sigmaMatrix_one]
    have hY1 : Y₁ 0 = 1 := by simp only [Y₁, zero_smul, hRad.1]
    rw [hY0, hY1, Matrix.mul_one]
    exact j6d_inv_mul_eq (by rw [Matrix.det_one]; exact isUnit_one) (Matrix.mul_one 1)
  have hmat : (Y₂ 1)⁻¹ * Y₁ 1 = 1 := by ext m k; rw [hconst m k, h01]
  have hY1_eq : Y₁ 1 = Y₂ 1 := by
    calc Y₁ 1 = (Y₂ 1 * (Y₂ 1)⁻¹) * Y₁ 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
            (hY₂_det 1 (by simpa [Metric.mem_ball, dist_zero_right] using h1δ))), Matrix.one_mul]
      _ = Y₂ 1 * ((Y₂ 1)⁻¹ * Y₁ 1) := Matrix.mul_assoc _ _ _
      _ = Y₂ 1 := by rw [hmat, Matrix.mul_one]
  have hFinal : F y = LorentzWavePair.sigmaMatrix (F (LorentzWavePair.sigma y)) := by simpa [Y₁, Y₂] using hY1_eq
  rw [hFinal, LorentzWavePair.sigmaMatrix_sigmaMatrix]

private theorem j6d_geodesic_sigma (h42u : T_4_2_geodesic_unique)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ r K Tm : ℝ} (hHit : IsHitFlowData g F γ ρ r K Tm)
    (hReal : ∀ y : Point, ‖y‖ < ρ → g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    {x k : Point} (hx : ‖x‖ < r) (hk : ‖k‖ < K) :
    ∀ t : ℂ, ‖t‖ < Tm →
      γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) = LorentzWavePair.sigma (γ x k t) ∧
      deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
        LorentzWavePair.sigma (deriv (γ x k) t) := by
  have hgReg := hHit.2.2.2.2.1
  have hgAll : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧
      (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) :=
    fun y hy => ⟨(hgReg y hy).1, (hgReg y hy).2.2, hReal y hy⟩
  have hGeo := hHit.2.2.2.2.2.2.1
  have hStay := hHit.2.2.2.2.2.2.2.2.1
  have hsx : ‖LorentzWavePair.sigma x‖ < r := by rwa [j6d_sigma_norm]
  have hsk : ‖LorentzWavePair.sigma k‖ < K := by rwa [j6d_sigma_norm]
  have hTm_pos : 0 < Tm := by linarith [hHit.1, hHit.2.1]
  let f₁ : ℂ → Point := fun t => γ x k t
  let f₂ : ℂ → Point := fun t =>
    LorentzWavePair.sigma (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t))
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 Tm) := fun t ht =>
    ((hHit.2.2.2.2.2.2.2.2.2.1 (x, k, t) ⟨hx, hk, by simpa [Metric.mem_ball, dist_zero_right] using ht⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt.differentiableWithinAt
  have hf₂_hasDeriv : ∀ t ∈ Metric.ball (0 : ℂ) Tm,
      HasDerivAt f₂ (LorentzWavePair.sigma
        (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))) t := fun t ht => by
    have hdiff_s : DifferentiableAt ℂ (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) :=
      ((hHit.2.2.2.2.2.2.2.2.2.1 _ ⟨hsx, hsk, by simpa [Metric.mem_ball, dist_zero_right] using ht⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    exact j6d_hasDerivAt_pi.mpr fun a => by
      change HasDerivAt (fun s => star (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star s) a.swap))
        (star (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) a.swap)) t
      exact j6d_hasDerivAt_schwarz ((j6d_hasDerivAt_pi.mp hdiff_s.hasDerivAt) a.swap)
  have hf₂_geo : ∀ t ∈ Metric.ball (0 : ℂ) Tm,
      ‖f₂ t‖ < ρ ∧ HasDerivAt (deriv f₂) (-christoffelAction g (f₂ t) (deriv f₂ t) (deriv f₂ t)) t := by
    intro t ht
    have hst : ‖star t‖ < Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hlt : ‖γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t)‖ < ρ := hStay _ _ _ hsx hsk hst
    refine ⟨by simpa [f₂, j6d_sigma_norm] using hlt, ?_⟩
    have hdd := (hGeo.2 _ _ hsx hsk).2.2 (star t) hst
    have hd_ev : deriv f₂ =ᶠ[𝓝 t] fun s =>
        LorentzWavePair.sigma (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star s)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => (hf₂_hasDeriv s hs).deriv
    have hder_rhs : HasDerivAt (fun s =>
        LorentzWavePair.sigma (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star s)))
        (LorentzWavePair.sigma (-christoffelAction g
          (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t))
          (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))
          (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t)))) t :=
      j6d_hasDerivAt_pi.mpr fun a => j6d_hasDerivAt_schwarz ((j6d_hasDerivAt_pi.mp hdd) a.swap)
    refine (hder_rhs.congr_of_eventuallyEq hd_ev).congr_deriv ?_
    rw [(hf₂_hasDeriv t ht).deriv, j6d_sigma_neg]
    have hch := congrArg LorentzWavePair.sigma (j6d_christoffelAction_sigma hgAll hlt
      (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t))
      (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t)))
    rw [LorentzWavePair.sigma_sigma] at hch
    rw [← hch, LorentzWavePair.sigma_sigma]
  have hEqOn : Set.EqOn f₁ f₂ (Metric.ball 0 Tm) :=
    h42u g ρ (Metric.ball 0 Tm) f₁ f₂ 0 (fun y hy => ⟨(hgReg y hy).1, (hgReg y hy).2.2⟩)
      Metric.isOpen_ball (convex_ball 0 Tm).isPreconnected (Metric.mem_ball_self hTm_pos)
      hf₁_diff (fun t ht => (hf₂_hasDeriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => ⟨hStay x k t hx hk (by simpa [Metric.mem_ball, dist_zero_right] using ht),
        (hGeo.2 x k hx hk).2.2 t (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩)
      hf₂_geo
      (by simp [f₁, f₂, (hGeo.2 x k hx hk).1, (hGeo.2 _ _ hsx hsk).1, LorentzWavePair.sigma_sigma])
      (by rw [(hGeo.2 x k hx hk).2.1, (hf₂_hasDeriv 0 (Metric.mem_ball_self hTm_pos)).deriv]
          simp [(hGeo.2 _ _ hsx hsk).2.1, LorentzWavePair.sigma_sigma])
  intro t ht
  have htm : t ∈ Metric.ball (0 : ℂ) Tm := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have h1 := congrArg LorentzWavePair.sigma (hEqOn htm)
  have h2 := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds htm) hEqOn)
  rw [(hf₂_hasDeriv t htm).deriv] at h2
  have h2s := congrArg LorentzWavePair.sigma h2
  exact ⟨by simpa [f₁, f₂, LorentzWavePair.sigma_sigma] using h1.symm,
         by simpa [f₁, LorentzWavePair.sigma_sigma] using h2s.symm⟩

private theorem j6d_frameConn_sigma {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0 ∧
      g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y))
    (hRad : IsRadialFrameOn g ρ F)
    (hFReal : ∀ y : Point, ‖y‖ < ρ → F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y))
    {z : Point} (hz : ‖z‖ < ρ) (v : Point) :
    j6FrameConn g F (LorentzWavePair.sigma z) (LorentzWavePair.sigma v) =
      LorentzWavePair.sigmaMatrix (j6FrameConn g F z v) := by
  have hsz : ‖LorentzWavePair.sigma z‖ < ρ := by rwa [j6d_sigma_norm]
  have hzb : z ∈ Metric.ball (0 : Point) ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hszb : LorentzWavePair.sigma z ∈ Metric.ball (0 : Point) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hsz
  have hgAll : ∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) :=
    fun y hy => ⟨(hg y hy).1, (hg y hy).2.2.1, (hg y hy).2.2.2⟩
  let gS : MetricField := fun y => (1 / 2 : ℂ) • (g y + (g y).transpose)
  have hconn_gS : ∀ (y : Point) (hy : ‖y‖ < ρ) (a n m : Index),
      connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) y a n m =
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a n m := by
    intro y hy a n m
    have hev : gS =ᶠ[𝓝 y] g := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (0 : Point) ρ by simpa [Metric.mem_ball, dist_zero_right] using hy)) fun w hw => by
        ext p q
        simp only [gS, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
          (hg w (by simpa [Metric.mem_ball, dist_zero_right] using hw)).2.1 p q]
        ring
    have hmf : metricFirst gS y = metricFirst g y := by
      funext a' b' c'; exact j6d_coordPartial_congr (hev.mono fun w hw => congrFun (congrFun hw b') c') a'
    simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, hev.self_of_nhds]
  have hFpart : ∀ a m i : Index,
      coordPartial a.swap (fun y => F y m.swap i.swap) (LorentzWavePair.sigma z) =
        star (coordPartial a (fun y => F y m i) z) := fun a m i => by
    have hev : (fun y => F y m.swap i.swap) =ᶠ[𝓝 (LorentzWavePair.sigma z)]
        (fun y => star (F (LorentzWavePair.sigma y) m i)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hszb) fun y hy => by
        have hsy' : ‖LorentzWavePair.sigma y‖ < ρ := by
          simpa [j6d_sigma_norm, Metric.mem_ball, dist_zero_right] using hy
        simpa [LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix] using
          congrFun (congrFun (hFReal (LorentzWavePair.sigma y) hsy') m.swap) i.swap
    rw [j6d_coordPartial_congr hev a.swap]
    exact j6d_coordPartial_sigma ((hRad.2 _ hzb).1 m i).differentiableAt a
  have hFinv : (F (LorentzWavePair.sigma z))⁻¹ = LorentzWavePair.sigmaMatrix (F z)⁻¹ := by
    rw [hFReal z hz, ← j6d_sigmaMatrix_inv (j6d_frame_det_ne_zero (hRad.2 _ hzb).2.1)]
  have hM : Matrix.of (fun m i =>
      (∑ a : Index, LorentzWavePair.sigma v a *
        coordPartial a (fun y => F y m i) (LorentzWavePair.sigma z)) +
      ∑ a : Index, ∑ n : Index,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS)
          (LorentzWavePair.sigma z) a n m * LorentzWavePair.sigma v a *
          F (LorentzWavePair.sigma z) n i) =
    LorentzWavePair.sigmaMatrix (Matrix.of (fun m i =>
      (∑ a : Index, v a * coordPartial a (fun y => F y m i) z) +
      ∑ a : Index, ∑ n : Index,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) z a n m *
          v a * F z n i)) := by
    ext m i
    simp only [Matrix.of_apply, LorentzWavePair.sigmaMatrix, hconn_gS _ hsz, hconn_gS _ hz,
      hFReal z hz, LorentzWavePair.sigma, map_add, map_sum, map_mul]
    congr 1
    · rw [← j6d_sum_swap]
      refine Finset.sum_congr rfl fun a _ => by
        have hp := hFpart a m.swap i.swap; simp only [Prod.swap_swap, Complex.star_def] at hp ⊢; rw [hp]
    · rw [← j6d_sum_swap]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← j6d_sum_swap]
      refine Finset.sum_congr rfl fun n _ => by
        have hc := j6d_connection_sigma hgAll hz a n m.swap; simp only [Prod.swap_swap, Complex.star_def] at hc ⊢; rw [hc]
  unfold j6FrameConn
  change (F (LorentzWavePair.sigma z))⁻¹ * _ = LorentzWavePair.sigmaMatrix ((F z)⁻¹ * _)
  rw [hFinv, hM, ← LorentzWavePair.sigmaMatrix_mul]

private theorem j6d_alpha_beta_sigmaMatrix (ω : Matrix Index Index ℂ) :
    SpinConnectionAlgebra.alpha (LorentzWavePair.sigmaMatrix ω) = (SpinConnectionAlgebra.beta ω).map star ∧
    SpinConnectionAlgebra.beta (LorentzWavePair.sigmaMatrix ω) = (SpinConnectionAlgebra.alpha ω).map star := by
  constructor <;>
  · ext a b
    simp only [SpinConnectionAlgebra.alpha, SpinConnectionAlgebra.beta, LorentzWavePair.sigmaMatrix,
      Matrix.map_apply, Fin.sum_univ_two, Prod.swap, map_mul, map_add, map_div₀, map_one,
      Complex.star_def, map_ofNat]

private theorem j6d_solder_sigma (v : Point) :
    i3SolderMat (LorentzWavePair.sigma v) = (i3SolderMat v).conjTranspose := by
  ext a b; simp [i3SolderMat, LorentzWavePair.sigma, Matrix.conjTranspose_apply, Prod.swap]

private theorem j6d_iota_ray_eqs {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {r K Tm : ℝ} (hFReal : ∀ y : Point, ‖y‖ < r → F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y))
    (hγReal : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) = LorentzWavePair.sigma (γ x k t) ∧
      deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
        LorentzWavePair.sigma (deriv (γ x k) t))
    (hkB : ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K) :
    let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
      fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
    (∀ i w, hitBase i.swap (ι_ray w) = LorentzWavePair.sigma (hitBase i w)) ∧
    (∀ i w, w ∈ canonChart r i →
      ι_ray w ∈ canonChart r i.swap ∧
      canonDir F i.swap (ι_ray w) = LorentzWavePair.sigma (canonDir F i w)) ∧
    (∀ i j w w' s τ, w ∈ canonChart r i → w' ∈ canonChart r j →
      canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j w' s τ →
      canonHitAt F γ Tm (hitBase i.swap (ι_ray w)) (canonDir F i.swap (ι_ray w))
        j.swap (ι_ray w') (star s) (star τ)) := by
  intro ι_ray
  have hhb : ∀ i w, hitBase i.swap (ι_ray w) = LorentzWavePair.sigma (hitBase i w) := by
    intro ⟨a, b⟩ w; funext ⟨p1, p2⟩
    cases a <;> cases b <;> fin_cases p1 <;> fin_cases p2 <;>
      simp only [hitBase, ι_ray, LorentzWavePair.sigma, p1Hat, p1Other, Prod.swap,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def,
        map_zero, Bool.false_eq_true, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, Prod.mk.injEq, and_true, and_false]
  have hnd : ∀ i w, nullDir i.swap (hitDir (ι_ray w)) = LorentzWavePair.sigma (nullDir i (hitDir w)) := by
    intro ⟨a, b⟩ w; funext ⟨p1, p2⟩
    cases a <;> cases b <;> fin_cases p1 <;> fin_cases p2 <;>
      simp only [nullDir, hitDir, ι_ray, LorentzWavePair.sigma, p1Spinor, p1Hat, Prod.swap,
        Matrix.cons_val, Complex.star_def, map_mul, map_one, one_mul, mul_one, mul_comm,
        Bool.false_eq_true, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  have hcc : ∀ i w, w ∈ canonChart r i →
      ι_ray w ∈ canonChart r i.swap ∧
      canonDir F i.swap (ι_ray w) = LorentzWavePair.sigma (canonDir F i w) := fun i w hw => by
    refine ⟨⟨by rw [hhb, j6d_sigma_norm]; exact hw.1, by simpa [ι_ray] using hw.2.2,
      by simpa [ι_ray] using hw.2.1⟩, ?_⟩
    unfold canonDir; rw [hhb, hnd, hFReal _ hw.1, j6d_sigma_mulVec]
  refine ⟨hhb, hcc, fun i j w w' s τ hw hw' hhit => ?_⟩
  have hγ := hγReal (hitBase i w) (canonDir F i w) τ hw.1 (hkB i (hitBase i w) (hitDir w) hw.1 hw.2.1 hw.2.2) hhit.1
  exact ⟨by simpa using hhit.1, by rw [hhb, (hcc i w hw).2, hγ.1, hhit.2.1, ← hhb],
    by rw [hhb, (hcc i w hw).2, hγ.2, hhit.2.2, j6d_sigma_smul, ← (hcc j w' hw').2]⟩

private theorem j6d_antilinearDual_from_paired {T₁ T₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hPair : T₁.conjTranspose * j7HermitianH * T₂ = j7HermitianH)
    (hdet₂ : T₂.det = 1) (Z : Fin 4 → ℂ) :
    j7AntilinearDual (T₁.mulVec Z) = Matrix.vecMul (j7AntilinearDual Z) T₂⁻¹ := by
  have hmul : T₁.conjTranspose * j7HermitianH = j7HermitianH * T₂⁻¹ := by
    calc T₁.conjTranspose * j7HermitianH
        = (T₁.conjTranspose * j7HermitianH * T₂) * T₂⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv T₂ (by rw [hdet₂]; exact isUnit_one), Matrix.mul_one]
      _ = j7HermitianH * T₂⁻¹ := by rw [hPair]
  funext i
  have h1 : j7AntilinearDual (T₁.mulVec Z) i =
      Matrix.vecMul (fun k => star (Z k)) (T₁.conjTranspose * j7HermitianH) i := by
    simp only [j7AntilinearDual, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : Matrix.vecMul (j7AntilinearDual Z) T₂⁻¹ i =
      Matrix.vecMul (fun k => star (Z k)) (j7HermitianH * T₂⁻¹) i := by
    simp only [j7AntilinearDual, Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, hmul]


/-! ### Section 3: Unconditional Real-Lorentz Curved Paired-Cocycle Driver -/

private theorem j6d_part1a
    (hj6 : T_j_6_simultaneous_diagram_comparisons_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (h42 : T_4_2_hit_atlas) (h42u : T_4_2_geodesic_unique) (h84c : T_8_4_conj_holomorphic)
    (Λ : ℝ) (g : MetricField) (hEin : IsMarkedEinsteinGerm (Λ : ℂ) g) (hRealGerm : IsLorentzRealGerm g) :
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData g F γ ρ₀ r K Tm ∧ IsRadialFrameOn g ρ₀ F ∧ IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b) (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn (Λ : ℂ) g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov ((Λ : ℂ) / 6)) = i3InfinityCov ((Λ : ℂ) / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra ((Λ : ℂ) / 6)) = i3InfinityContra ((Λ : ℂ) / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ y : Point, ‖y‖ < ρ₀ →
        g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) ∧
        F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y)) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
        γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) = LorentzWavePair.sigma (γ x k t) ∧
        (P_LT x k (star t)).conjTranspose * j7HermitianH *
          P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH) ∧
      (∀ (x k : Point) (t : ℝ), ‖x‖ < r → ‖k‖ < K → ‖(t : ℂ)‖ < Tm →
        LorentzWavePair.sigma x = x → LorentzWavePair.sigma k = k →
        (P_LT x k (t : ℂ)).conjTranspose * j7HermitianH * P_LT x k (t : ℂ) = j7HermitianH) ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ι_ray w ∈ O_hit i.swap j.swap ∧ φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) ∧
        hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = star (hitTime F γ Tm e φ i j w)) ∧
      J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j → ∀ Z : Fin 4 → ℂ,
        j7AntilinearDual ((T_LT i j w).mulVec Z) =
          Matrix.vecMul (j7AntilinearDual Z) (T_LT i.swap j.swap (ι_ray w))⁻¹ ∧
        j7AntilinearDualComp (j7AntilinearDual Z) = Z) := by
  rcases Metric.eventually_nhds_iff.mp hRealGerm with ⟨ρ_real, hρ_real_pos, hρ_real⟩
  have hRealBall : ∀ y : Point, ‖y‖ < ρ_real → g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) :=
    fun y hy => hρ_real (by simpa [dist_zero_right] using hy)
  rcases h42 (Λ : ℂ) g hEin with
    ⟨F, γ, ρ_orig, R_orig, K, T_orig, hRpos, h3RT, hRρ, hKpos, hgReg, hFam, hγAn, hFClose,
      hγVel, _, _, hHitOrig, hAtlasOrig⟩
  let ρ₀ : ℝ := min R_orig ρ_real
  have hρ₀_pos : 0 < ρ₀ := lt_min hRpos hρ_real_pos
  have hK1_pos : 0 < K + 1 := by linarith
  rcases hj6a.2.2.1 (Λ : ℂ) g hEin F γ ρ_orig R_orig K T_orig (ρ₀ / 4) (ρ₀ / (4 * (K + 1)))
      hRpos h3RT hRρ hKpos (by positivity) (by positivity) hgReg hFam hγAn hFClose hγVel hHitOrig hAtlasOrig with
    ⟨r, Tm, P_LT, hr_le, hTm_le, hHitR, hRadR, hHitTr, hP_diff, hP_ode, _, hCocycle⟩
  have hr_lt_ρ₀ : r < ρ₀ := by have := hr_le.trans (min_le_right _ _); linarith
  have hStay_ρ₀ : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀ := fun x k t hx hk ht => by
    have hTm_pos : 0 < Tm := by linarith [hHitR.1, hHitR.2.1]
    have hdiff_on : DifferentiableOn ℂ (γ x k) (Metric.ball 0 Tm) := fun s hs =>
      ((hHitR.2.2.2.2.2.2.2.2.2.1 _ ⟨hx, hk, by simpa [Metric.mem_ball, dist_zero_right] using hs⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt.differentiableWithinAt
    have hbound : ∀ s ∈ Metric.ball (0 : ℂ) Tm, ‖deriv (γ x k) s‖ ≤ K + 1 := fun s hs => by
      have hv := (hHitR.2.2.2.2.2.2.2.2.2.2.2.1 x k s hx hk (by simpa [Metric.mem_ball, dist_zero_right] using hs)).1
      calc ‖deriv (γ x k) s‖ = ‖(deriv (γ x k) s - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ x k) s - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ K + 1 := by linarith
    have hmv := (convex_ball (0 : ℂ) Tm).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hdiff_on s hs).differentiableAt (Metric.isOpen_ball.mem_nhds hs))
      hbound (Metric.mem_ball_self hTm_pos) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    rw [(hHitR.2.2.2.2.2.2.1.2 x k hx hk).1, sub_zero] at hmv
    have hTm_cap : Tm ≤ ρ₀ / (4 * (K + 1)) := hTm_le.trans (min_le_right _ _)
    have h2 : (K + 1) * Tm ≤ ρ₀ / 4 := by rw [le_div_iff₀ (show (0 : ℝ) < 4 * (K + 1) by linarith)] at hTm_cap; linarith
    have hTbd : (K + 1) * ‖t‖ < ρ₀ / 4 := (mul_lt_mul_of_pos_left ht hK1_pos).trans_le h2
    have hxbd : ‖x‖ < ρ₀ / 4 := hx.trans_le (hr_le.trans (min_le_right _ _))
    calc ‖γ x k t‖ = ‖(γ x k t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ x k t - x‖ + ‖x‖ := norm_add_le _ _
      _ < ρ₀ := by linarith
  have hHit : IsHitFlowData g F γ ρ₀ r K Tm :=
    ⟨hHitR.1, hHitR.2.1, hr_lt_ρ₀, hHitR.2.2.2.1, fun y hy => hHitR.2.2.2.2.1 y (hy.trans_le (min_le_left _ _)),
      hHitR.2.2.2.2.2.1, hHitR.2.2.2.2.2.2.1, hHitR.2.2.2.2.2.2.2.1, hStay_ρ₀,
      hHitR.2.2.2.2.2.2.2.2.2.1, hHitR.2.2.2.2.2.2.2.2.2.2.1, hHitR.2.2.2.2.2.2.2.2.2.2.2.1, hHitR.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hRad : IsRadialFrameOn g ρ₀ F := ⟨hRadR.1, fun y hy => hRadR.2 y
    (by simpa [Metric.mem_ball, dist_zero_right] using (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < ρ₀).trans_le (min_le_left _ _))⟩
  have hgρ₀ : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0 ∧ g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) :=
    fun y hy => ⟨(hHit.2.2.2.2.1 y hy).1, (hHit.2.2.2.2.1 y hy).2.1, (hHit.2.2.2.2.1 y hy).2.2,
      hRealBall y (hy.trans_le (min_le_right _ _))⟩
  have hFReal := j6d_radial_frame_sigma h84c (fun y hy => ⟨(hgρ₀ y hy).1, (hgρ₀ y hy).2.2.1, (hgρ₀ y hy).2.2.2⟩) hRad
  have hγReal : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) = LorentzWavePair.sigma (γ x k t) ∧
      deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
        LorentzWavePair.sigma (deriv (γ x k) t) :=
    fun x k t hx hk ht => j6d_geodesic_sigma h42u hHit (fun y hy => (hgρ₀ y hy).2.2.2) hx hk t ht
  have hStarΛ : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  have hPairConn : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      let ω₁ := j6FrameConn g F (γ x k (star t)) (deriv (γ x k) (star t))
      let ω₂ := j6FrameConn g F (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t)
        (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) t)
      SpinConnectionAlgebra.alpha ω₂ = (SpinConnectionAlgebra.beta ω₁).map star ∧
      SpinConnectionAlgebra.beta ω₂ = (SpinConnectionAlgebra.alpha ω₁).map star ∧
      i3SolderMat ((F (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t))⁻¹.mulVec
          (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) t)) =
        (i3SolderMat ((F (γ x k (star t)))⁻¹.mulVec (deriv (γ x k) (star t)))).conjTranspose := fun x k t hx hk ht => by
    have hst : ‖star t‖ < Tm := by simpa using ht
    have hγt := hγReal x k (star t) hx hk hst; rw [star_star] at hγt
    have hstay := hStay_ρ₀ x k (star t) hx hk hst
    have hω := j6d_frameConn_sigma hgρ₀ hRad hFReal hstay (deriv (γ x k) (star t))
    have hαβ := j6d_alpha_beta_sigmaMatrix (j6FrameConn g F (γ x k (star t)) (deriv (γ x k) (star t)))
    have hFinv : (F (LorentzWavePair.sigma (γ x k (star t))))⁻¹ = LorentzWavePair.sigmaMatrix (F (γ x k (star t)))⁻¹ := by
      rw [hFReal _ hstay, ← j6d_sigmaMatrix_inv (j6d_frame_det_ne_zero (hRad.2 _ (by simpa [Metric.mem_ball, dist_zero_right] using hstay)).2.1)]
    exact ⟨by simpa only [hγt.1, hγt.2, hω] using hαβ.1, by simpa only [hγt.1, hγt.2, hω] using hαβ.2,
           by rw [hγt.1, hγt.2, hFinv, j6d_sigma_mulVec, j6d_solder_sigma]⟩
  have hP_herm : ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      (P_LT x k (star t)).conjTranspose * j7HermitianH * P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH :=
    fun x k t hx hk ht => (hj6.2.2.2.2.1.2.2.2.1 (Metric.ball (0 : ℂ) Tm)
      (fun s => j6EinsteinLTConn (Λ : ℂ) g F (γ x k s) (deriv (γ x k) s))
      (fun s => j6EinsteinLTConn (Λ : ℂ) g F (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) s)
        (deriv (γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) s))
      (fun s => P_LT x k s) (fun s => P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) s)
      (convex_ball 0 Tm) (fun s hs => by simpa [Metric.mem_ball, dist_zero_right] using hs)
      (hP_ode x k hx hk).1 (hP_ode _ _ (by rwa [j6d_sigma_norm]) (by rwa [j6d_sigma_norm])).1
      (fun s hs => by
        have hp := hPairConn x k s hx hk (by simpa [Metric.mem_ball, dist_zero_right] using hs)
        have hsc : star ((Λ : ℂ) / 6) = (Λ : ℂ) / 6 := by simp [hStarΛ]
        simpa only [j6EinsteinLTConn, hsc, hp.1, hp.2.1, hp.2.2] using
          hj6.2.2.2.2.1.2.2.1 ((Λ : ℂ) / 6)
            (SpinConnectionAlgebra.alpha (j6FrameConn g F (γ x k (star s)) (deriv (γ x k) (star s))))
            (SpinConnectionAlgebra.beta (j6FrameConn g F (γ x k (star s)) (deriv (γ x k) (star s))))
            (i3SolderMat ((F (γ x k (star s)))⁻¹.mulVec (deriv (γ x k) (star s)))))).1 t
      (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hIota := j6d_iota_ray_eqs (fun y hy => hFReal y (hy.trans hr_lt_ρ₀)) hγReal hHit.2.2.2.2.2.2.2.1
  let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ Tm r e
  let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
  let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
  have hOv_sym : ∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
      ι_ray w ∈ O_hit i.swap j.swap ∧ φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) ∧
      hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = star (hitTime F γ Tm e φ i j w) := fun i j w hw => by
    rcases hHitTr i j w hw with ⟨hφ_mem, s, τ, hhit, huniq⟩
    have hhit_s := hIota.2.2 i j w (φ i j w) s τ hw.1 hφ_mem hhit
    have hιφ_mem := (hIota.2.1 j (φ i j w) hφ_mem).1
    have hmem_s : ι_ray w ∈ O_hit i.swap j.swap := ⟨(hIota.2.1 i w hw.1).1, ι_ray (φ i j w), hιφ_mem, star s, star τ, hhit_s⟩
    rcases hHitTr i.swap j.swap (ι_ray w) hmem_s with ⟨_, s2, τ2, hhit2, huniq2⟩
    have heq2 := huniq2 (ι_ray (φ i j w)) (star s) (star τ) hιφ_mem hhit_s
    have ht1 : hitTime F γ Tm e φ i j w = τ := by
      rcases Classical.epsilon_spec (show ∃ τ', ∃ s', canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) s' τ'
        from ⟨τ, s, hhit⟩) with ⟨s', hh'⟩
      exact (huniq (φ i j w) s' _ hφ_mem hh').2
    have ht2 : hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = τ2 := by
      rcases Classical.epsilon_spec (show ∃ τ', ∃ s', canonHitAt F γ Tm (hitBase i.swap (ι_ray w))
        (canonDir F i.swap (ι_ray w)) j.swap (φ i.swap j.swap (ι_ray w)) s' τ' from ⟨τ2, s2, hhit2⟩) with ⟨s', hh'⟩
      exact (huniq2 (φ i.swap j.swap (ι_ray w)) s' _
        (by rw [show φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) from heq2.1.symm]; exact hιφ_mem) hh').2
    exact ⟨hmem_s, heq2.1.symm, by rw [ht2, ht1, ← heq2.2]⟩
  have hPaired : J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray :=
    hj6.2.2.2.2.1.2.2.2.2 (Λ₁ := (Λ : ℂ)) g g O_hit (fun _ => 1) (fun _ => 1) F F γ γ P_LT P_LT Tm e φ φ Prod.swap ι_ray
      fun i j w hw => by
        have hov := hOv_sym i j w hw
        rcases hHitTr i.swap j.swap (ι_ray w) hov.1 with ⟨hφs_mem, s2, τ2, hhit2, huniq2⟩
        have ht2 : hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = τ2 := by
          rcases Classical.epsilon_spec (show ∃ τ', ∃ s', canonHitAt F γ Tm (hitBase i.swap (ι_ray w))
            (canonDir F i.swap (ι_ray w)) j.swap (φ i.swap j.swap (ι_ray w)) s' τ' from ⟨τ2, s2, hhit2⟩) with ⟨s', hh'⟩
          exact (huniq2 (φ i.swap j.swap (ι_ray w)) s' _ hφs_mem hh').2
        have hkx : ‖canonDir F i w‖ < K := hHit.2.2.2.2.2.2.2.1 i (hitBase i w) (hitDir w) hw.1.1 hw.1.2.1 hw.1.2.2
        have hy2 : hitBase (e i.swap) (ι_ray w) = LorentzWavePair.sigma (hitBase (e i) w) := hIota.1 i w
        have hk2 : canonDir F (e i.swap) (ι_ray w) = LorentzWavePair.sigma (canonDir F (e i) w) := (hIota.2.1 i w hw.1).2
        exact ⟨Matrix.det_one, Matrix.det_one, Matrix.det_one, Matrix.det_one, by simp, by simp,
          by rw [ht2]; exact hhit2.1, by rw [hov.2.2, star_star], (hP_ode _ _ hw.1.1 hkx).1,
          by rw [hStarΛ]; exact (hP_ode _ _ (by rw [hy2, j6d_sigma_norm]; exact hw.1.1) (by rw [hk2, j6d_sigma_norm]; exact hkx)).1,
          fun t ht => by rw [hy2, hk2]; exact hPairConn (hitBase i w) (canonDir F i w) t hw.1.1 hkx ht⟩
  exact ⟨F, γ, ρ₀, r, K, Tm, P_LT, hHit, hRad, hHitTr, hP_diff, hP_ode, hCocycle,
    fun y hy => ⟨(hgρ₀ y hy).2.2.2, hFReal y hy⟩,
    fun x k t hx hk ht => ⟨(hγReal x k t hx hk ht).1, hP_herm x k t hx hk ht⟩,
    fun x k t hx hk ht hxs hks => by simpa only [Complex.star_def, Complex.conj_ofReal, hxs, hks] using hP_herm x k (t : ℂ) hx hk ht,
    hOv_sym, hPaired,
    fun i j w hw Z => ⟨j6d_antilinearDual_from_paired (hPaired i j w hw) (hCocycle.2.1 i.swap j.swap (ι_ray w) (hOv_sym i j w hw).1) Z,
      hj6.2.2.2.2.1.1 Z⟩⟩


/-! ### Main Theorem -/

/-- Solution card for `T_j_6d2_lorentz_real_paired_cocycle_v1`: unconditional real-Lorentz
curved paired-cocycle instantiation for all `Λ : ℝ` (including `Λ = 0`) from Lorentz-real
marked Einstein germs, real-analytic Lorentzian Einstein germs, and record-real marked
Einstein germs. -/
theorem S_j_6d2_lorentz_real_paired_cocycle_v1_v1
    (hj6 : T_j_6_simultaneous_diagram_comparisons_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (h42 : T_4_2_hit_atlas)
    (h42u : T_4_2_geodesic_unique)
    (h84c : T_8_4_conj_holomorphic)
    (h84rb : T_8_4_real_bridge)
    (h84re : T_8_4_record_reality_equiv) :
    T_j_6d2_lorentz_real_paired_cocycle_v1 := by
  unfold T_j_6d2_lorentz_real_paired_cocycle_v1
  intro ι_ray CurvedLorentzRealPackage
  refine ⟨fun Λ g hE hR => j6d_part1a hj6 hj6a h42 h42u h84c Λ g hE hR, ?_, ?_⟩
  · intro Λ gR hReal
    rcases h84rb.1 Λ gR hReal with ⟨g, hEin, hLR, hCx, _⟩
    exact ⟨g, hEin, hLR, hCx, j6d_part1a hj6 hj6a h42 h42u h84c Λ g hEin hLR⟩
  · intro Λ g hEin hRec
    rcases h84re.2.2.2.2.2.2.2.2.1 (Λ : ℂ) g hEin hRec with ⟨h, _, hEin_h, _, hLR_h, hIso1, hIso2⟩
    exact ⟨h, hEin_h, hLR_h, hIso1, hIso2, j6d_part1a hj6 hj6a h42 h42u h84c Λ h hEin_h hLR_h⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
