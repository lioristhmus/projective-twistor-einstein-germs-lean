module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_neg_massless_free_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_framed_curvature_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualMarkedFrameSpinNaturality
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Proof of `T_7_3_neg_massless_free_records`

Modular proof of the curved spin-2 massless field package for Proposition 7.3 and Theorem 7.4:
1. Multilinear calculus: symmetry of `iteratedFDeriv`, CLM composition, diagonal-ray
   `iteratedDeriv`, polarization for symmetric multilinear maps, product vanishing/leading-order
   rules, and `∂_t ↔ iteratedFDeriv`;
2. Orthonormal frame connection & nonlinear Einstein Bianchi: `EtaSkew` of `e1FrameConnMatrix`,
   vanishing of the `EtaSkew` action on `scalarPart Λ`, `tensorSum (alpha ω) (beta ω)` action
   under `readMinus`, `e1FrameCovDeriv (Ψ⁻) = readMinus (∇ R)`, and `actual_marked_nativeFiniteCompletion`
   at order 1 yielding `IsNegMasslessOn g E ρ (Ψ⁻)`;
3. Curved Weyl free-record identity via `T_7_2_framed_curvature_taylor` + polarization +
   `HighestSpinor.average` permutation absorption;
4. Factorial Cauchy bound & weight-`-6` Čech encoder convergence via `HasFPowerSeriesOnBall`,
   `T_3_1_residue_component_ev_bounds`, and `T_3_1_residue_correspondence`;
5. Curved massless uniqueness via strong induction on `r`, `HighestCurvature.spinor_compatible_of_first_trace`,
   and analytic continuation on `ball 0 ρ'`;
6. 1-Parameter linearization of `Ψ⁻(g_t, E_t)` at a self-dual background `t = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Multilinear calculus, symmetry of `iteratedFDeriv`, and polarization -/

private theorem nmfr_norm_pi_single (i : Index) : ‖(Pi.single i (1 : ℂ) : Point)‖ = 1 := by
  rw [Pi.norm_def]
  have hsup : Finset.univ.sup (fun j : Index => ‖(Pi.single i (1 : ℂ) : Point) j‖₊) = 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · have hle := Finset.le_sup (f := fun j : Index => ‖(Pi.single i (1 : ℂ) : Point) j‖₊)
        (Finset.mem_univ i)
      simpa using hle
  simp [hsup]

private theorem nmfr_iteratedFDeriv_eq_sum_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℂ E F} {x : E}
    (hf : HasFPowerSeriesAt f p x) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℂ n f x v = ∑ σ : Equiv.Perm (Fin n), p n (v ∘ σ) := by
  obtain ⟨r, hr⟩ := hf
  simpa [Function.comp_def] using hr.iteratedFDeriv_eq_sum_of_completeSpace (n := n) v

private theorem nmfr_iteratedFDeriv_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℂ n f x (v ∘ σ) = iteratedFDeriv ℂ n f x v := by
  obtain ⟨p, hp⟩ := hf
  rw [nmfr_iteratedFDeriv_eq_sum_perm hp n (v ∘ σ), nmfr_iteratedFDeriv_eq_sum_perm hp n v]
  exact Fintype.sum_bijective (σ * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun τ => ⟨σ⁻¹ * τ, by simp⟩⟩ _ _
    (fun τ => by congr 1)

private theorem nmfr_iteratedFDeriv_comp_clm_right {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] F) :
    ∀ (n : ℕ) (f : F → G) (x : E), AnalyticAt ℂ f (L x) →
      iteratedFDeriv ℂ n (f ∘ L) x = (iteratedFDeriv ℂ n f (L x)).compContinuousLinearMap (fun _ => L)
  | 0, f, x, _ => by
      ext v; simp [iteratedFDeriv_zero_apply]
  | n + 1, f, x, hf => by
      have hopen : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f (L y) :=
        L.continuous.continuousAt.tendsto.eventually hf.eventually_analyticAt
      have hev : iteratedFDeriv ℂ n (f ∘ L) =ᶠ[𝓝 x]
          fun y => (iteratedFDeriv ℂ n f (L y)).compContinuousLinearMap (fun _ => L) :=
        hopen.mono fun y hy => nmfr_iteratedFDeriv_comp_clm_right L n f y hy
      have hf_an_on : ∃ u ∈ 𝓝 (L x), AnalyticOnNhd ℂ f u := hf.exists_mem_nhds_analyticOnNhd
      obtain ⟨u, hu, hfu⟩ := hf_an_on
      have hit_an : AnalyticAt ℂ (iteratedFDeriv ℂ n f) (L x) :=
        (hfu.iteratedFDeriv n) (L x) (mem_of_mem_nhds hu)
      let compL : (F [×n]→L[ℂ] G) →L[ℂ] (E [×n]→L[ℂ] G) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)
      have hd_comp : HasFDerivAt (fun y => compL (iteratedFDeriv ℂ n f (L y)))
          (compL.comp ((fderiv ℂ (iteratedFDeriv ℂ n f) (L x)).comp L)) x :=
        compL.hasFDerivAt.comp x (hit_an.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt)
      have hfd_eq : fderiv ℂ (iteratedFDeriv ℂ n (f ∘ L)) x =
          compL.comp ((fderiv ℂ (iteratedFDeriv ℂ n f) (L x)).comp L) := by
        rw [hev.fderiv_eq (𝕜 := ℂ)]
        exact hd_comp.fderiv
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfd_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        compL, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      rw [iteratedFDeriv_succ_apply_left]
      rfl

private theorem nmfr_iteratedFDeriv_succ_right_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (n : ℕ) (v : Fin (n + 1) → E) :
    iteratedFDeriv ℂ (n + 1) f x v =
      iteratedFDeriv ℂ n (fun y => fderiv ℂ f y (v (Fin.last n))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  let ev : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (v (Fin.last n))
  have hcd : ContDiffAt ℂ n (fderiv ℂ f) x := hf.fderiv.contDiffAt.of_le le_top
  have hcomp := ev.iteratedFDeriv_comp_left hcd le_rfl
  have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F => M (Fin.init v)) hcomp
  simpa [ev, Function.comp_def] using happ.symm

private theorem nmfr_iteratedFDeriv_diag_eq_iteratedDeriv
    {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) (v : Point) (r : ℕ) :
    iteratedFDeriv ℂ r f 0 (fun _ => v) = iteratedDeriv r (fun t : ℂ => f (t • v)) 0 := by
  let L : ℂ →L[ℂ] Point := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hcomp : (fun t : ℂ => f (t • v)) = f ∘ L := by
    funext t; simp [L]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv]
  have h1 := nmfr_iteratedFDeriv_comp_clm_right L r f 0 (by simpa [L] using hf)
  have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => ℂ) ℂ => M (fun _ => 1)) h1
  simpa [L] using happ.symm

private theorem nmfr_iteratedDeriv_of_hasSum_pow
    {F : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ => t ^ n * c n) (F t))
    (r : ℕ) :
    iteratedDeriv r F 0 = (r.factorial : ℂ) * c r := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun n => c n • ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (1 : ℂ)
  have hp_eval : ∀ (n : ℕ) (t : ℂ), p n (fun _ => t) = t ^ n * c n := by
    intro n t
    simp only [p, smul_apply, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hp_norm : ∀ n : ℕ, ‖p n‖ ≤ ‖c n‖ := by
    intro n
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun v => ?_
    simp only [p, smul_apply, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, norm_mul,
      norm_prod, mul_one]
    exact le_rfl
  let r₀ : NNReal := ⟨R / 2, by linarith⟩
  have hr₀_pos : (0 : ENNReal) < (r₀ : ENNReal) := ENNReal.coe_pos.mpr (half_pos hR)
  have hr₀_lt_R : (r₀ : ℝ) < R := by change R / 2 < R; linarith
  have hrad : (r₀ : ENNReal) ≤ p.radius := by
    have hmem : ((r₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg]
      exact hr₀_lt_R
    have hs := (hsum ((r₀ : ℝ) : ℂ) hmem).summable
    have hbd : ∀ n : ℕ, ‖(((r₀ : ℝ) : ℂ) ^ n * c n)‖ = ‖c n‖ * (r₀ : ℝ) ^ n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg, mul_comm]
    have htend : Tendsto (fun n : ℕ => ‖c n‖ * (r₀ : ℝ) ^ n) atTop (𝓝 0) := by
      simp_rw [← hbd]
      exact hs.norm.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    exact FormalMultilinearSeries.le_radius_of_bound p C fun n =>
      (mul_le_mul_of_nonneg_right (hp_norm n) (pow_nonneg r₀.coe_nonneg n)).trans (hC ⟨n, rfl⟩)
  have hfps : HasFPowerSeriesOnBall F p 0 (r₀ : ENNReal) :=
    { r_le := hrad
      r_pos := hr₀_pos
      hasSum := fun {y} hy => by
        have hy_lt : ‖y‖ < R := by
          have h1 : edist y 0 < (r₀ : ENNReal) := Metric.mem_eball.mp hy
          rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at h1
          have h2 : ‖y‖ < (r₀ : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (half_pos hR)).mp h1
          linarith
        have h := hsum y (by simpa [mem_ball_zero_iff] using hy_lt)
        simpa [hp_eval] using h }
  have hd := nmfr_iteratedFDeriv_eq_sum_perm hfps.hasFPowerSeriesAt r (fun _ => (1 : ℂ))
  rw [iteratedDeriv_eq_iteratedFDeriv, hd]
  have hone : ∀ σ : Equiv.Perm (Fin r), p r ((fun _ => (1 : ℂ)) ∘ σ) = c r := by
    intro σ
    have h1 := hp_eval r 1
    simpa [Function.comp_def] using h1
  simp_rw [hone]
  simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

private theorem nmfr_symm_multilinear_ext_diag {r : ℕ}
    (L₁ L₂ : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ)
    (h₁ : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → Point), L₁ (v ∘ σ) = L₁ v)
    (h₂ : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → Point), L₂ (v ∘ σ) = L₂ v)
    (hdiag : ∀ x : Point, L₁ (fun _ => x) = L₂ (fun _ => x)) (v : Fin r → Point) :
    L₁ v = L₂ v := by
  have hfun : (fun x : Point => L₁ (fun _ => x)) = fun x : Point => L₂ (fun _ => x) :=
    funext hdiag
  have hd := congrArg (fun F => iteratedFDeriv ℂ r F 0 v) hfun
  rw [L₁.iteratedFDeriv_comp_diagonal 0 v, L₂.iteratedFDeriv_comp_diagonal 0 v] at hd
  have h1' : ∀ σ : Equiv.Perm (Fin r), L₁ (fun i => v (σ i)) = L₁ v := fun σ => h₁ σ v
  have h2' : ∀ σ : Equiv.Perm (Fin r), L₂ (fun i => v (σ i)) = L₂ v := fun σ => h₂ σ v
  simp only [h1', h2', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin] at hd
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact mul_left_cancel₀ hfac hd

private theorem nmfr_iteratedFDeriv_eq_zero_of_basis {r : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ)
    (h : ∀ w : Fin r → Index, L (fun k => Pi.single (w k) (1 : ℂ)) = 0) :
    L = 0 := by
  ext v
  have hv : v = fun k => ∑ i : Index, v k i • (Pi.single i (1 : ℂ) : Point) := by
    funext k; ext j; simp [Pi.single_apply]
  rw [hv]
  change L.toMultilinearMap (fun k => ∑ i : Index, v k i • (Pi.single i (1 : ℂ) : Point)) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, v i (w i)) • L (fun k => Pi.single (w k) (1 : ℂ)) = 0
  rw [h w, smul_zero]

private theorem nmfr_iteratedFDeriv_fun_sub_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {n : ℕ}
    (hf : ContDiffAt ℂ n f x) (hg : ContDiffAt ℂ n g x) (v : Fin n → E) :
    iteratedFDeriv ℂ n (fun y => f y - g y) x v =
      iteratedFDeriv ℂ n f x v - iteratedFDeriv ℂ n g x v := by
  have h1 : iteratedFDeriv ℂ n (f - g) x = iteratedFDeriv ℂ n f x - iteratedFDeriv ℂ n g x :=
    iteratedFDeriv_sub_apply hf hg
  exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ => M v) h1

private theorem nmfr_iteratedFDeriv_mul_zero_of_le :
    ∀ (m : ℕ) (a b : Point → ℂ), AnalyticAt ℂ a 0 → AnalyticAt ℂ b 0 →
      (∀ k ≤ m, iteratedFDeriv ℂ k b 0 = 0) →
      iteratedFDeriv ℂ m (fun x => a x * b x) 0 = 0
  | 0, a, b, _, _, hb => by
      ext v
      have h0 := congrArg (fun L : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => Point) ℂ => L Fin.elim0)
        (hb 0 le_rfl)
      simp only [iteratedFDeriv_zero_apply, zero_apply] at h0 ⊢
      rw [h0, mul_zero]
  | m + 1, a, b, ha, hb, hbz => by
      ext v
      rw [nmfr_iteratedFDeriv_succ_right_eval (ha.fun_mul hb) m v]
      set w := v (Fin.last m)
      have hev : (fun y => fderiv ℂ (fun z => a z * b z) y w) =ᶠ[𝓝 (0 : Point)]
          fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w := by
        filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with y hay hby
        have hd := hay.differentiableAt.hasFDerivAt.fun_mul hby.differentiableAt.hasFDerivAt
        rw [hd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [(hev.iteratedFDeriv ℂ m).eq_of_nhds]
      have hfa : AnalyticAt ℂ (fun y => fderiv ℂ a y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp ha.fderiv
      have hfb : AnalyticAt ℂ (fun y => fderiv ℂ b y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hb.fderiv
      have h1_cd : ContDiffAt ℂ m (fun y => a y * fderiv ℂ b y w) 0 :=
        (ha.fun_mul hfb).contDiffAt.of_le le_top
      have h2_cd : ContDiffAt ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        (hb.fun_mul hfa).contDiffAt.of_le le_top
      have hadd_eq : iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w) 0 =
          iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w) 0 +
            iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        iteratedFDeriv_add_apply h1_cd h2_cd
      rw [hadd_eq]
      have hfb_zero : ∀ k ≤ m, iteratedFDeriv ℂ k (fun y => fderiv ℂ b y w) 0 = 0 := by
        intro k hk
        ext u
        have hsucc := nmfr_iteratedFDeriv_succ_right_eval hb k (Fin.snoc u w)
        simp only [Fin.snoc_last, Fin.init_snoc] at hsucc
        rw [← hsucc, hbz (k + 1) (Nat.succ_le_succ hk)]
        rfl
      have ht1 := nmfr_iteratedFDeriv_mul_zero_of_le m a (fun y => fderiv ℂ b y w) ha hfb hfb_zero
      have ht2 := nmfr_iteratedFDeriv_mul_zero_of_le m (fun y => fderiv ℂ a y w) b hfa hb
        (fun k hk => hbz k (hk.trans (Nat.le_succ m)))
      have ht2' : iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 = 0 := by
        have hcomm : (fun y => b y * fderiv ℂ a y w) = fun y => fderiv ℂ a y w * b y := by
          funext y; exact mul_comm _ _
        rw [hcomm]; exact ht2
      rw [ht1, ht2']
      simp

private theorem nmfr_iteratedFDeriv_mul_top :
    ∀ (m : ℕ) (a b : Point → ℂ), AnalyticAt ℂ a 0 → AnalyticAt ℂ b 0 →
      (∀ k < m, iteratedFDeriv ℂ k b 0 = 0) →
      ∀ v : Fin m → Point,
        iteratedFDeriv ℂ m (fun x => a x * b x) 0 v = a 0 * iteratedFDeriv ℂ m b 0 v
  | 0, a, b, _, _, _, v => by
      simp [iteratedFDeriv_zero_apply]
  | m + 1, a, b, ha, hb, hbz, v => by
      rw [nmfr_iteratedFDeriv_succ_right_eval (ha.fun_mul hb) m v,
        nmfr_iteratedFDeriv_succ_right_eval hb m v]
      set w := v (Fin.last m)
      have hev : (fun y => fderiv ℂ (fun z => a z * b z) y w) =ᶠ[𝓝 (0 : Point)]
          fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w := by
        filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with y hay hby
        have hd := hay.differentiableAt.hasFDerivAt.fun_mul hby.differentiableAt.hasFDerivAt
        rw [hd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [(hev.iteratedFDeriv ℂ m).eq_of_nhds]
      have hfa : AnalyticAt ℂ (fun y => fderiv ℂ a y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp ha.fderiv
      have hfb : AnalyticAt ℂ (fun y => fderiv ℂ b y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hb.fderiv
      have h1_cd : ContDiffAt ℂ m (fun y => a y * fderiv ℂ b y w) 0 :=
        (ha.fun_mul hfb).contDiffAt.of_le le_top
      have h2_cd : ContDiffAt ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        (hb.fun_mul hfa).contDiffAt.of_le le_top
      have hadd_eq : iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w) 0 =
          iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w) 0 +
            iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        iteratedFDeriv_add_apply h1_cd h2_cd
      rw [hadd_eq]
      have ht2 : iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 = 0 := by
        have hcomm : (fun y => b y * fderiv ℂ a y w) = fun y => fderiv ℂ a y w * b y := by
          funext y; exact mul_comm _ _
        rw [hcomm]
        exact nmfr_iteratedFDeriv_mul_zero_of_le m (fun y => fderiv ℂ a y w) b hfa hb
          (fun k hk => hbz k (Nat.lt_succ_of_le hk))
      have hfb_lt : ∀ k < m, iteratedFDeriv ℂ k (fun y => fderiv ℂ b y w) 0 = 0 := by
        intro k hk
        ext u
        have hsucc := nmfr_iteratedFDeriv_succ_right_eval hb k (Fin.snoc u w)
        simp only [Fin.snoc_last, Fin.init_snoc] at hsucc
        rw [← hsucc, hbz (k + 1) (Nat.succ_lt_succ hk)]
        rfl
      have ht1 := nmfr_iteratedFDeriv_mul_top m a (fun y => fderiv ℂ b y w) ha hfb hfb_lt (Fin.init v)
      rw [ht2]
      simp [ht1]

private theorem nmfr_deriv_iteratedFDeriv_swap {R_t ρ : ℝ} (hRt : 0 < R_t) (hρ : 0 < ρ)
    {F : ℂ × Point → ℂ} (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ))
    (r : ℕ) (v : Fin r → Point) :
    deriv (fun t : ℂ => iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v) 0 =
      iteratedFDeriv ℂ r (fun x => deriv (fun t : ℂ => F (t, x)) 0) 0 v := by
  let ι₂ : Point →L[ℂ] ℂ × Point := ContinuousLinearMap.inr ℂ ℂ Point
  have hF00 : AnalyticAt ℂ F (0, (0 : Point)) :=
    hF (0, 0) ⟨mem_ball_self hRt, mem_ball_self hρ⟩
  have hF_t : ∀ t ∈ ball (0 : ℂ) R_t,
      iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v =
        iteratedFDeriv ℂ r F (t, (0 : Point)) (ι₂ ∘ v) := by
    intro t ht
    have hcomp : (fun x => F (t, x)) = (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) ∘ ι₂ := by
      funext x; simp [ι₂]
    rw [hcomp]
    have hshift : AnalyticAt ℂ (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) (ι₂ 0) := by
      rw [map_zero]
      exact (hF (t, 0) ⟨ht, mem_ball_self hρ⟩).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
    have h1 := nmfr_iteratedFDeriv_comp_clm_right ι₂ r (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) 0 hshift
    have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ => M v) h1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at happ
    rw [happ]
    have hadd : iteratedFDeriv ℂ r (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) (0 : ℂ × Point) =
        iteratedFDeriv ℂ r F (t, (0 : Point)) := by
      simpa using iteratedFDeriv_comp_add_left (𝕜 := ℂ) (f := F) r (t, (0 : Point)) (0 : ℂ × Point)
    rw [hadd]
    rfl
  have hLHS : deriv (fun t : ℂ => iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v) 0 =
      iteratedFDeriv ℂ (r + 1) F (0, (0 : Point)) (Fin.cons ((1 : ℂ), (0 : Point)) (ι₂ ∘ v)) := by
    have hev : (fun t : ℂ => iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v) =ᶠ[𝓝 (0 : ℂ)]
        fun t => iteratedFDeriv ℂ r F (t, (0 : Point)) (ι₂ ∘ v) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) hF_t
    rw [hev.deriv_eq]
    let ev : ContinuousMultilinearMap ℂ (fun _ : Fin r => ℂ × Point) ℂ →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => ℂ × Point) ℂ (ι₂ ∘ v)
    have hit_an : AnalyticAt ℂ (iteratedFDeriv ℂ r F) (0, (0 : Point)) :=
      (hF.iteratedFDeriv r) (0, 0) ⟨mem_ball_self hRt, mem_ball_self hρ⟩
    have hd_ev : HasDerivAt (fun t : ℂ => ev (iteratedFDeriv ℂ r F (t, (0 : Point))))
        (ev (fderiv ℂ (iteratedFDeriv ℂ r F) (0, 0) ((1 : ℂ), (0 : Point)))) 0 := by
      have hd2 : HasDerivAt (fun t : ℂ => (t, (0 : Point))) ((1 : ℂ), (0 : Point)) 0 :=
        (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : Point))
      have hd_it : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ r F (t, (0 : Point)))
          (fderiv ℂ (iteratedFDeriv ℂ r F) (0, 0) ((1 : ℂ), (0 : Point))) 0 :=
        hit_an.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd2
      exact ev.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd_it
    change deriv (fun t : ℂ => ev (iteratedFDeriv ℂ r F (t, (0 : Point)))) 0 = _
    rw [hd_ev.deriv]
    simp only [ev, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    simp
  have hRHS : iteratedFDeriv ℂ r (fun x => deriv (fun t : ℂ => F (t, x)) 0) 0 v =
      iteratedFDeriv ℂ (r + 1) F (0, (0 : Point)) (Fin.snoc (ι₂ ∘ v) ((1 : ℂ), (0 : Point))) := by
    have hev_x : (fun x : Point => deriv (fun t : ℂ => F (t, x)) 0) =ᶠ[𝓝 (0 : Point)]
        fun x => fderiv ℂ F (0, x) ((1 : ℂ), (0 : Point)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun x hx => by
        have hFx : AnalyticAt ℂ F (0, x) := hF (0, x) ⟨mem_ball_self hRt, hx⟩
        have hd_lin : HasDerivAt (fun t : ℂ => (t, x)) ((1 : ℂ), (0 : Point)) 0 :=
          (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) x)
        exact (hFx.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd_lin).deriv
    rw [(hev_x.iteratedFDeriv ℂ r).eq_of_nhds]
    let ev1 : ((ℂ × Point) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : Point))
    have hf_an : AnalyticAt ℂ (fun q : ℂ × Point => ev1 (fderiv ℂ F q)) (ι₂ 0) := by
      rw [map_zero]; exact (ev1.analyticAt _).comp hF00.fderiv
    have h1 := nmfr_iteratedFDeriv_comp_clm_right ι₂ r (fun q : ℂ × Point => ev1 (fderiv ℂ F q)) 0 hf_an
    have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ => M v) h1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, ev1,
      ContinuousLinearMap.apply_apply] at happ
    have h2 : iteratedFDeriv ℂ r (fun q : ℂ × Point => fderiv ℂ F q ((1 : ℂ), (0 : Point))) (0, 0) (ι₂ ∘ v) =
        iteratedFDeriv ℂ (r + 1) F (0, 0) (Fin.snoc (ι₂ ∘ v) ((1 : ℂ), (0 : Point))) := by
      have hs := nmfr_iteratedFDeriv_succ_right_eval hF00 r (Fin.snoc (ι₂ ∘ v) ((1 : ℂ), (0 : Point)))
      simp only [Fin.snoc_last, Fin.init_snoc] at hs
      exact hs.symm
    exact happ.trans h2
  rw [hLHS, hRHS]
  let σ : Equiv.Perm (Fin (r + 1)) :=
    { toFun := Fin.cases (Fin.last r) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun k => by refine Fin.cases ?_ ?_ k <;> simp
      right_inv := fun k => by refine Fin.lastCases ?_ ?_ k <;> simp }
  have hrot : Fin.cons ((1 : ℂ), (0 : Point)) (ι₂ ∘ v) =
      (Fin.snoc (ι₂ ∘ v) ((1 : ℂ), (0 : Point))) ∘ σ := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [σ]
    · intro i; simp [σ]
  rw [hrot]
  exact nmfr_iteratedFDeriv_perm hF00 (r + 1) σ _

/-! ### Section 2: Orthonormal frame connection and nonlinear Einstein Bianchi -/

private theorem nmfr_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have h := FixedTangent.metric_mul_self
  have hdet : FixedTangent.metric.det * FixedTangent.metric.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

private theorem nmfr_frame_det_ne_zero {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {x : Point} (hGram : (E x)ᵀ * g x * E x = FixedTangent.metric) :
    (E x).det ≠ 0 := by
  have hdet : (E x).det * (g x).det * (E x).det = FixedTangent.metric.det := by
    have h := congrArg Matrix.det hGram
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  intro h0
  rw [h0, zero_mul, zero_mul] at hdet
  exact nmfr_metric_det_ne_zero hdet.symm

private def nmfr_matrixLinearEquiv (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    Point ≃ₗ[ℂ] Point :=
  LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.toLin'_one])

private theorem nmfr_frameMatrix_matrixLinearEquiv (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    ActualPointMarkedContraction.frameMatrix (nmfr_matrixLinearEquiv M hdet) = M := by
  change LinearMap.toMatrix' (Matrix.toLin' M) = M
  exact LinearMap.toMatrix'_toLin' M

private theorem nmfr_e1FrameConnMatrix_eta_skew
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {x : Point} (hx : x ∈ ball (0 : Point) ρ) (m : Index) :
    SpinConnectionAlgebra.EtaSkew (e1FrameConnMatrix g E x m) := by
  intro i j
  have hgx := hg.2.2 x hx
  have hEx := hE.2 x hx
  have hdetE : (E x).det ≠ 0 := nmfr_frame_det_ne_zero hEx.2.1
  have hE_mul_inv : E x * (E x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetE)
  have hginv : g x * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x = 1 := by
    simpa [ActualMetricCovariantSlotCommutator.ordinaryMetricInverse] using
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hgx.2.1)
  have hω : E x * e1FrameConnMatrix g E x m =
      ActualMatrixGaugeCurvature.matrixPartial m E x + e1CoordConnMatrix g x m * E x := by
    unfold e1FrameConnMatrix
    rw [← Matrix.mul_assoc, hE_mul_inv, Matrix.one_mul]
  have hM_ev : ∀ᶠ y in 𝓝 x, (E y)ᵀ * g y * E y = FixedTangent.metric :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hE.2 y hy).2.1
  have hAnE : ActualMatrixGaugeCurvature.AnalyticEntries E x := hEx.1
  have hAnEt : ActualMatrixGaugeCurvature.AnalyticEntries (fun y => (E y)ᵀ) x :=
    fun a b => hEx.1 b a
  have hAng : ActualMatrixGaugeCurvature.AnalyticEntries g x := hgx.1
  have hzero : ActualMatrixGaugeCurvature.matrixPartial m (fun y => (E y)ᵀ * g y * E y) x = 0 := by
    rw [ActualMatrixGaugeCurvature.partial_congr hM_ev m]
    ext a b
    simp [ActualMatrixGaugeCurvature.matrixPartial, coordPartial]
  have hprod : ActualMatrixGaugeCurvature.matrixPartial m (fun y => (E y)ᵀ * g y * E y) x =
      (ActualMatrixGaugeCurvature.matrixPartial m E x)ᵀ * g x * E x +
      (E x)ᵀ * ActualMatrixGaugeCurvature.matrixPartial m g x * E x +
      (E x)ᵀ * g x * ActualMatrixGaugeCurvature.matrixPartial m E x := by
    rw [ActualMatrixGaugeCurvature.partial_mul (fun y => (E y)ᵀ * g y) E x
        (ActualMatrixGaugeCurvature.analyticEntries_mul _ _ x hAnEt hAng) hAnE m,
      ActualMatrixGaugeCurvature.partial_mul (fun y => (E y)ᵀ) g x hAnEt hAng m]
    have hpt : ActualMatrixGaugeCurvature.matrixPartial m (fun y => (E y)ᵀ) x =
        (ActualMatrixGaugeCurvature.matrixPartial m E x)ᵀ := by
      ext a b; rfl
    rw [hpt]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hdg : ActualMatrixGaugeCurvature.matrixPartial m g x =
      (e1CoordConnMatrix g x m)ᵀ * g x + g x * e1CoordConnMatrix g x m := by
    ext b c
    have hmc : metricFirst g x m b c =
        (∑ r, g x c r * connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m b r) +
        ∑ r, g x b r * connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m c r := by
      rw [lower_connection g _ x hginv, lower_connection g _ x hginv]
      apply (CoordinateCurvature.lowerConnection_metric_compatibility (metricFirst g x) _ m b c).symm
      intro a p q
      exact ActualCoordinateCalculus.coordPartial_congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg.2.2 y hy).2.2.1 p q) a
    change metricFirst g x m b c = _
    rw [hmc]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, e1CoordConnMatrix,
      Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [hgx.2.2.1 c r, mul_comm]
  have hcomb : (e1FrameConnMatrix g E x m)ᵀ * FixedTangent.metric +
      FixedTangent.metric * e1FrameConnMatrix g E x m = 0 := by
    calc
      (e1FrameConnMatrix g E x m)ᵀ * FixedTangent.metric +
          FixedTangent.metric * e1FrameConnMatrix g E x m
        = (e1FrameConnMatrix g E x m)ᵀ * ((E x)ᵀ * g x * E x) +
            ((E x)ᵀ * g x * E x) * e1FrameConnMatrix g E x m := by rw [hEx.2.1]
      _ = (E x * e1FrameConnMatrix g E x m)ᵀ * g x * E x +
            (E x)ᵀ * g x * (E x * e1FrameConnMatrix g E x m) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (ActualMatrixGaugeCurvature.matrixPartial m E x + e1CoordConnMatrix g x m * E x)ᵀ *
            g x * E x +
            (E x)ᵀ * g x *
              (ActualMatrixGaugeCurvature.matrixPartial m E x + e1CoordConnMatrix g x m * E x) := by
            rw [hω]
      _ = (ActualMatrixGaugeCurvature.matrixPartial m E x)ᵀ * g x * E x +
            (E x)ᵀ * ((e1CoordConnMatrix g x m)ᵀ * g x + g x * e1CoordConnMatrix g x m) * E x +
            (E x)ᵀ * g x * ActualMatrixGaugeCurvature.matrixPartial m E x := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_assoc]
            abel
      _ = ActualMatrixGaugeCurvature.matrixPartial m (fun y => (E y)ᵀ * g y * E y) x := by
            rw [← hdg, hprod]
      _ = 0 := hzero
  have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hcomb
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  calc
    (∑ k, FixedTangent.metric k j * e1FrameConnMatrix g E x m k i) +
        (∑ k, FixedTangent.metric i k * e1FrameConnMatrix g E x m k j)
      = (∑ k, e1FrameConnMatrix g E x m k i * FixedTangent.metric k j) +
          (∑ k, FixedTangent.metric i k * e1FrameConnMatrix g E x m k j) := by
          congr 1; apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _
    _ = 0 := hij

private theorem nmfr_eta_skew_scalarPart_zero (N : Matrix Index Index ℂ)
    (hN : SpinConnectionAlgebra.EtaSkew N) (Λ : ℂ) (a b c d : Index) :
    (∑ k, N k a * OrderZeroCurvature.scalarPart Λ k b c d) +
    (∑ k, N k b * OrderZeroCurvature.scalarPart Λ a k c d) +
    (∑ k, N k c * OrderZeroCurvature.scalarPart Λ a b k d) +
    (∑ k, N k d * OrderZeroCurvature.scalarPart Λ a b c k) = 0 := by
  have hpair (p q : Index) :
      (∑ k, N k p * FixedTangent.metric k q) + (∑ k, N k q * FixedTangent.metric p k) = 0 := by
    have h := hN p q
    convert h using 2 <;> (apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _)
  unfold OrderZeroCurvature.scalarPart
  have h1 : (∑ k, N k a * ((Λ / 3) * (FixedTangent.metric k d * FixedTangent.metric b c -
        FixedTangent.metric b d * FixedTangent.metric k c))) =
      (Λ / 3) * (FixedTangent.metric b c * (∑ k, N k a * FixedTangent.metric k d) -
        FixedTangent.metric b d * (∑ k, N k a * FixedTangent.metric k c)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
  have h2 : (∑ k, N k b * ((Λ / 3) * (FixedTangent.metric a d * FixedTangent.metric k c -
        FixedTangent.metric k d * FixedTangent.metric a c))) =
      (Λ / 3) * (FixedTangent.metric a d * (∑ k, N k b * FixedTangent.metric k c) -
        FixedTangent.metric a c * (∑ k, N k b * FixedTangent.metric k d)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
  have h3 : (∑ k, N k c * ((Λ / 3) * (FixedTangent.metric a d * FixedTangent.metric b k -
        FixedTangent.metric b d * FixedTangent.metric a k))) =
      (Λ / 3) * (FixedTangent.metric a d * (∑ k, N k c * FixedTangent.metric b k) -
        FixedTangent.metric b d * (∑ k, N k c * FixedTangent.metric a k)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
  have h4 : (∑ k, N k d * ((Λ / 3) * (FixedTangent.metric a k * FixedTangent.metric b c -
        FixedTangent.metric b k * FixedTangent.metric a c))) =
      (Λ / 3) * (FixedTangent.metric b c * (∑ k, N k d * FixedTangent.metric a k) -
        FixedTangent.metric a c * (∑ k, N k d * FixedTangent.metric b k)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
  rw [h1, h2, h3, h4]
  linear_combination
    (Λ / 3) * FixedTangent.metric b c * hpair a d -
    (Λ / 3) * FixedTangent.metric b d * hpair a c +
    (Λ / 3) * FixedTangent.metric a d * hpair b c -
    (Λ / 3) * FixedTangent.metric a c * hpair b d

private theorem nmfr_traceFree_epsilon_cancel (A : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (f : SpinIndex → SpinIndex → ℂ) :
    ∑ a' : SpinIndex, ∑ b' : SpinIndex,
      epsilonUpper a' b' *
        ((∑ k : SpinIndex, A k a' * f k b') + (∑ k : SpinIndex, A k b' * f a' k)) = 0 := by
  have ht : A 0 0 + A 1 1 = 0 := by
    simpa only [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hA
  norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
  linear_combination (f 1 0 - f 0 1) * ht

private theorem nmfr_readMinus_tensorSum_action
    (A B : SpinConnectionAlgebra.SpinMatrix) (hA : SpinConnectionAlgebra.TraceFree A)
    (T : OrderZeroCurvature.Tensor) (C : Fin 4 → SpinIndex) :
    OrderZeroCurvature.readMinus (fun a b c d =>
      (∑ k, SpinConnectionAlgebra.tensorSum A B k a * T k b c d) +
      (∑ k, SpinConnectionAlgebra.tensorSum A B k b * T a k c d) +
      (∑ k, SpinConnectionAlgebra.tensorSum A B k c * T a b k d) +
      (∑ k, SpinConnectionAlgebra.tensorSum A B k d * T a b c k))
      (C 0) (C 1) (C 2) (C 3) =
    ∑ s : Fin 4, ∑ D : SpinIndex, B D (C s) *
      OrderZeroCurvature.readMinus T
        (Function.update C s D 0) (Function.update C s D 1)
        (Function.update C s D 2) (Function.update C s D 3) := by
  have hslot (idx : Index) (f : Index → ℂ) :
      ∑ k : Index, SpinConnectionAlgebra.tensorSum A B k idx * f k =
        (∑ k1 : SpinIndex, A k1 idx.1 * f (k1, idx.2)) +
        (∑ k2 : SpinIndex, B k2 idx.2 * f (idx.1, k2)) := by
    rw [Fintype.sum_prod_type]
    simp only [SpinConnectionAlgebra.tensorSum, add_mul, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k1 _
      rw [Finset.sum_eq_single idx.2]
      · simp
      · intro k2 _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k2 _
      rw [Finset.sum_eq_single idx.1]
      · simp
      · intro k1 _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  unfold OrderZeroCurvature.readMinus
  simp_rw [hslot]
  let SA12 (a' b' c' d' : SpinIndex) : ℂ :=
    (∑ k1, A k1 a' * T (k1, C 0) (b', C 1) (c', C 2) (d', C 3)) +
    (∑ k1, A k1 b' * T (a', C 0) (k1, C 1) (c', C 2) (d', C 3))
  let SA34 (a' b' c' d' : SpinIndex) : ℂ :=
    (∑ k1, A k1 c' * T (a', C 0) (b', C 1) (k1, C 2) (d', C 3)) +
    (∑ k1, A k1 d' * T (a', C 0) (b', C 1) (c', C 2) (k1, C 3))
  let SB0 (a' b' c' d' : SpinIndex) : ℂ := ∑ k2, B k2 (C 0) * T (a', k2) (b', C 1) (c', C 2) (d', C 3)
  let SB1 (a' b' c' d' : SpinIndex) : ℂ := ∑ k2, B k2 (C 1) * T (a', C 0) (b', k2) (c', C 2) (d', C 3)
  let SB2 (a' b' c' d' : SpinIndex) : ℂ := ∑ k2, B k2 (C 2) * T (a', C 0) (b', C 1) (c', k2) (d', C 3)
  let SB3 (a' b' c' d' : SpinIndex) : ℂ := ∑ k2, B k2 (C 3) * T (a', C 0) (b', C 1) (c', C 2) (d', k2)
  have hsplit1 : (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SA12 a' b' c' d') = 0 := by
    calc
      _ = ∑ c', ∑ d', epsilonUpper c' d' *
            (∑ a', ∑ b', epsilonUpper a' b' * SA12 a' b' c' d') := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c'; rw [Finset.sum_comm]; arg 2; ext a'; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c'; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro d' _
        apply Finset.sum_congr rfl; intro a' _
        apply Finset.sum_congr rfl; intro b' _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero; intro c' _
        apply Finset.sum_eq_zero; intro d' _
        rw [nmfr_traceFree_epsilon_cancel A hA (fun x y => T (x, C 0) (y, C 1) (c', C 2) (d', C 3)),
          mul_zero]
  have hsplit2 : (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SA34 a' b' c' d') = 0 := by
    calc
      _ = ∑ a', ∑ b', epsilonUpper a' b' *
            (∑ c', ∑ d', epsilonUpper c' d' * SA34 a' b' c' d') := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a' _
        apply Finset.sum_congr rfl; intro b' _
        apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro d' _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero; intro a' _
        apply Finset.sum_eq_zero; intro b' _
        rw [nmfr_traceFree_epsilon_cancel A hA (fun x y => T (a', C 0) (b', C 1) (x, C 2) (y, C 3)),
          mul_zero]
  have hrearr :
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' *
        (((∑ k1, A k1 a' * T (k1, C 0) (b', C 1) (c', C 2) (d', C 3)) + SB0 a' b' c' d') +
         ((∑ k1, A k1 b' * T (a', C 0) (k1, C 1) (c', C 2) (d', C 3)) + SB1 a' b' c' d') +
         ((∑ k1, A k1 c' * T (a', C 0) (b', C 1) (k1, C 2) (d', C 3)) + SB2 a' b' c' d') +
         ((∑ k1, A k1 d' * T (a', C 0) (b', C 1) (c', C 2) (k1, C 3)) + SB3 a' b' c' d'))) =
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SA12 a' b' c' d') +
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SA34 a' b' c' d') +
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB0 a' b' c' d') +
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB1 a' b' c' d') +
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB2 a' b' c' d') +
      (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB3 a' b' c' d') := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    dsimp only [SA12, SA34]
    ring
  have hB (F : SpinIndex → SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ) (c : SpinIndex) :
      -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' *
        (∑ D, B D c * F D a' b' c' d') =
      ∑ D, B D c * (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
        epsilonUpper a' b' * epsilonUpper c' d' * F D a' b' c' d') := by
    have hsw : ∀ (G : SpinIndex → SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ),
        (∑ a', ∑ b', ∑ c', ∑ d', ∑ D, G a' b' c' d' D) =
        ∑ D, ∑ a', ∑ b', ∑ c', ∑ d', G a' b' c' d' D := by
      intro G
      calc
        _ = ∑ a', ∑ b', ∑ c', ∑ D, ∑ d', G a' b' c' d' D := by
              apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
              apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
        _ = ∑ a', ∑ b', ∑ D, ∑ c', ∑ d', G a' b' c' d' D := by
              apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
              exact Finset.sum_comm
        _ = ∑ a', ∑ D, ∑ b', ∑ c', ∑ d', G a' b' c' d' D := by
              apply Finset.sum_congr rfl; intro a' _; exact Finset.sum_comm
        _ = ∑ D, ∑ a', ∑ b', ∑ c', ∑ d', G a' b' c' d' D := Finset.sum_comm
    calc
      -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' *
          (∑ D, B D c * F D a' b' c' d')
        = ∑ a', ∑ b', ∑ c', ∑ d', ∑ D,
            -(1 / 4 : ℂ) * (epsilonUpper a' b' * epsilonUpper c' d' * (B D c * F D a' b' c' d')) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ D, ∑ a', ∑ b', ∑ c', ∑ d',
            -(1 / 4 : ℂ) * (epsilonUpper a' b' * epsilonUpper c' d' * (B D c * F D a' b' c' d')) :=
          hsw _
      _ = ∑ D, B D c * (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
            epsilonUpper a' b' * epsilonUpper c' d' * F D a' b' c' d') := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro D _
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _
          apply Finset.sum_congr rfl; intro d' _
          ring
  change -(1 / 4 : ℂ) * (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' *
    (((∑ k1, A k1 a' * T (k1, C 0) (b', C 1) (c', C 2) (d', C 3)) + SB0 a' b' c' d') +
     ((∑ k1, A k1 b' * T (a', C 0) (k1, C 1) (c', C 2) (d', C 3)) + SB1 a' b' c' d') +
     ((∑ k1, A k1 c' * T (a', C 0) (b', C 1) (k1, C 2) (d', C 3)) + SB2 a' b' c' d') +
     ((∑ k1, A k1 d' * T (a', C 0) (b', C 1) (c', C 2) (k1, C 3)) + SB3 a' b' c' d'))) = _
  rw [hrearr, hsplit1, hsplit2, zero_add, zero_add, Fin.sum_univ_four]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  have hdist :
      -(1 / 4 : ℂ) *
        ((∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB0 a' b' c' d') +
         (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB1 a' b' c' d') +
         (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB2 a' b' c' d') +
         (∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB3 a' b' c' d')) =
      (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB0 a' b' c' d') +
      (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB1 a' b' c' d') +
      (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB2 a' b' c' d') +
      (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * SB3 a' b' c' d') := by
    ring
  rw [hdist]
  dsimp only [SB0, SB1, SB2, SB3]
  rw [hB (fun D a' b' c' d' => T (a', D) (b', C 1) (c', C 2) (d', C 3)) (C 0),
    hB (fun D a' b' c' d' => T (a', C 0) (b', D) (c', C 2) (d', C 3)) (C 1),
    hB (fun D a' b' c' d' => T (a', C 0) (b', C 1) (c', D) (d', C 3)) (C 2),
    hB (fun D a' b' c' d' => T (a', C 0) (b', C 1) (c', C 2) (d', D)) (C 3)]

private theorem nmfr_coordPartial_framedCurvature
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {x : Point} (hx : x ∈ ball (0 : Point) ρ) (m a b c d : Index) :
    coordPartial m (fun y => framedCurvature g E y a b c d) x -
      ((∑ k, e1FrameConnMatrix g E x m k a * framedCurvature g E x k b c d) +
       (∑ k, e1FrameConnMatrix g E x m k b * framedCurvature g E x a k c d) +
       (∑ k, e1FrameConnMatrix g E x m k c * framedCurvature g E x a b k d) +
       (∑ k, e1FrameConnMatrix g E x m k d * framedCurvature g E x a b c k)) =
    ∑ a', ∑ b', ∑ c', ∑ d',
      ActualFullRiemannJets.riemannJet g 1 x (Sum.elim ![m] ![a', b', c', d']) *
        E x a' a * E x b' b * E x c' c * E x d' d := by
  have hgx := hg.2.2 x hx
  have hEx := hE.2 x hx
  have hdetE : (E x).det ≠ 0 := nmfr_frame_det_ne_zero hEx.2.1
  have hE_mul_inv : E x * (E x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetE)
  have hR0_an : ∀ a' b' c' d', AnalyticAt ℂ (fun y =>
      ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d'])) x :=
    fun a' b' c' d' => ActualFullRiemannJets.analyticAt_riemannJet g x hgx.1 hgx.2.1 0 _
  have hdE : ∀ r s : Index,
      coordPartial m (fun y => E y r s) x =
        (∑ k, E x r k * e1FrameConnMatrix g E x m k s) -
        ∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k r * E x k s := by
    intro r s
    have hω : E x * e1FrameConnMatrix g E x m =
        ActualMatrixGaugeCurvature.matrixPartial m E x + e1CoordConnMatrix g x m * E x := by
      unfold e1FrameConnMatrix
      rw [← Matrix.mul_assoc, hE_mul_inv, Matrix.one_mul]
    have hrs := congrArg (fun M : Matrix Index Index ℂ => M r s) hω
    simp only [Matrix.add_apply, Matrix.mul_apply, ActualMatrixGaugeCurvature.matrixPartial,
      e1CoordConnMatrix, Matrix.of_apply] at hrs
    linear_combination -hrs
  have hR1 : ∀ a' b' c' d' : Index,
      ActualFullRiemannJets.riemannJet g 1 x (Sum.elim ![m] ![a', b', c', d']) =
        coordPartial m (fun y =>
          ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d'])) x -
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m a' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![r, b', c', d'])) -
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m b' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', r, c', d'])) -
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m c' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', r, d'])) -
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m d' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', r])) := by
    intro a' b' c' d'
    change CoordinateCovariantJets.step g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
      (ActualFullRiemannJets.riemannJet g 0) x (Sum.elim ![m] ![a', b', c', d']) = _
    unfold CoordinateCovariantJets.step
    have htail : CoordinateCovariantJets.tail (Sum.elim ![m] ![a', b', c', d']) =
        Sum.elim Fin.elim0 ![a', b', c', d'] := by
      funext s; rcases s with i | j
      · exact Fin.elim0 i
      · fin_cases j <;> rfl
    rw [htail]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Fintype.sum_sum_type, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add, Fin.sum_univ_four]
    have hu0 (r : Index) : Function.update (Sum.elim Fin.elim0 ![a', b', c', d']) (Sum.inr 0) r =
        Sum.elim Fin.elim0 ![r, b', c', d'] := by
      funext s; rcases s with i | j; · exact Fin.elim0 i
      · fin_cases j <;> simp [Function.update]
    have hu1 (r : Index) : Function.update (Sum.elim Fin.elim0 ![a', b', c', d']) (Sum.inr 1) r =
        Sum.elim Fin.elim0 ![a', r, c', d'] := by
      funext s; rcases s with i | j; · exact Fin.elim0 i
      · fin_cases j <;> simp [Function.update]
    have hu2 (r : Index) : Function.update (Sum.elim Fin.elim0 ![a', b', c', d']) (Sum.inr 2) r =
        Sum.elim Fin.elim0 ![a', b', r, d'] := by
      funext s; rcases s with i | j; · exact Fin.elim0 i
      · fin_cases j <;> simp [Function.update]
    have hu3 (r : Index) : Function.update (Sum.elim Fin.elim0 ![a', b', c', d']) (Sum.inr 3) r =
        Sum.elim Fin.elim0 ![a', b', c', r] := by
      funext s; rcases s with i | j; · exact Fin.elim0 i
      · fin_cases j <;> simp [Function.update]
    have hv0 : (![a', b', c', d'] : Fin 4 → Index) 0 = a' := rfl
    have hv1 : (![a', b', c', d'] : Fin 4 → Index) 1 = b' := rfl
    have hv2 : (![a', b', c', d'] : Fin 4 → Index) 2 = c' := rfl
    have hv3 : (![a', b', c', d'] : Fin 4 → Index) 3 = d' := rfl
    simp only [Sum.elim_inr, hv0, hv1, hv2, hv3, hu0, hu1, hu2, hu3]
    ring
  have hcp_fc : coordPartial m (fun y => framedCurvature g E y a b c d) x =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (coordPartial m (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d'])) x *
            E x a' a * E x b' b * E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            coordPartial m (fun y => E y a' a) x * E x b' b * E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * coordPartial m (fun y => E y b' b) x * E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b * coordPartial m (fun y => E y c' c) x * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b * E x c' c * coordPartial m (fun y => E y d' d) x) := by
    unfold framedCurvature
    have hdiff_term : ∀ a' b' c' d', DifferentiableAt ℂ (fun y =>
        ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E y a' a * E y b' b * E y c' c * E y d' d) x := fun a' b' c' d' =>
      (((((hR0_an a' b' c' d').differentiableAt.fun_mul (hEx.1 a' a).differentiableAt).fun_mul
        (hEx.1 b' b).differentiableAt).fun_mul (hEx.1 c' c).differentiableAt).fun_mul
        (hEx.1 d' d).differentiableAt)
    rw [ActualCoordinateCalculus.coordPartial_finset_sum Finset.univ _ x (fun a' _ =>
      DifferentiableAt.fun_sum fun b' _ => DifferentiableAt.fun_sum fun c' _ =>
        DifferentiableAt.fun_sum fun d' _ => hdiff_term a' b' c' d') m]
    apply Finset.sum_congr rfl; intro a' _
    rw [ActualCoordinateCalculus.coordPartial_finset_sum Finset.univ _ x (fun b' _ =>
      DifferentiableAt.fun_sum fun c' _ => DifferentiableAt.fun_sum fun d' _ => hdiff_term a' b' c' d') m]
    apply Finset.sum_congr rfl; intro b' _
    rw [ActualCoordinateCalculus.coordPartial_finset_sum Finset.univ _ x (fun c' _ =>
      DifferentiableAt.fun_sum fun d' _ => hdiff_term a' b' c' d') m]
    apply Finset.sum_congr rfl; intro c' _
    rw [ActualCoordinateCalculus.coordPartial_finset_sum Finset.univ _ x (fun d' _ =>
      hdiff_term a' b' c' d') m]
    apply Finset.sum_congr rfl; intro d' _
    have d0 := (hR0_an a' b' c' d').differentiableAt
    have d1 := (hEx.1 a' a).differentiableAt
    have d2 := (hEx.1 b' b).differentiableAt
    have d3 := (hEx.1 c' c).differentiableAt
    have d4 := (hEx.1 d' d).differentiableAt
    have p1 := ActualCoordinateCalculus.coordPartial_mul
      (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) *
        E y a' a * E y b' b * E y c' c) (fun y => E y d' d) x
        (((d0.fun_mul d1).fun_mul d2).fun_mul d3) d4 m
    have p2 := ActualCoordinateCalculus.coordPartial_mul
      (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) *
        E y a' a * E y b' b) (fun y => E y c' c) x ((d0.fun_mul d1).fun_mul d2) d3 m
    have p3 := ActualCoordinateCalculus.coordPartial_mul
      (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) *
        E y a' a) (fun y => E y b' b) x (d0.fun_mul d1) d2 m
    have p4 := ActualCoordinateCalculus.coordPartial_mul
      (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d']))
      (fun y => E y a' a) x d0 d1 m
    rw [p1, p2, p3, p4]
    ring
  rw [hcp_fc]
  simp_rw [hdE, hR1]
  have hconn_a :
      (∑ k, e1FrameConnMatrix g E x m k a * framedCurvature g E x k b c d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          (∑ k, E x a' k * e1FrameConnMatrix g E x m k a) * E x b' b * E x c' c * E x d' d := by
    unfold framedCurvature
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hconn_b :
      (∑ k, e1FrameConnMatrix g E x m k b * framedCurvature g E x a k c d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * (∑ k, E x b' k * e1FrameConnMatrix g E x m k b) * E x c' c * E x d' d := by
    unfold framedCurvature
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hconn_c :
      (∑ k, e1FrameConnMatrix g E x m k c * framedCurvature g E x a b k d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b * (∑ k, E x c' k * e1FrameConnMatrix g E x m k c) * E x d' d := by
    unfold framedCurvature
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hconn_d :
      (∑ k, e1FrameConnMatrix g E x m k d * framedCurvature g E x a b c k) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b * E x c' c * (∑ k, E x d' k * e1FrameConnMatrix g E x m k d) := by
    unfold framedCurvature
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [hconn_a, hconn_b, hconn_c, hconn_d]
  have hswap5 : ∀ (F : Index → Index → Index → Index → Index → ℂ),
      (∑ a', ∑ b', ∑ c', ∑ d', ∑ k, F a' b' c' d' k) =
      ∑ k, ∑ b', ∑ c', ∑ d', ∑ a', F a' b' c' d' k := by
    intro F
    calc
      _ = ∑ a', ∑ b', ∑ c', ∑ k, ∑ d', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ k, ∑ c', ∑ d', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            exact Finset.sum_comm
      _ = ∑ a', ∑ k, ∑ b', ∑ c', ∑ d', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro a' _; exact Finset.sum_comm
      _ = ∑ k, ∑ a', ∑ b', ∑ c', ∑ d', F a' b' c' d' k := Finset.sum_comm
      _ = ∑ k, ∑ b', ∑ a', ∑ c', ∑ d', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      _ = ∑ k, ∑ b', ∑ c', ∑ a', ∑ d', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro b' _
            exact Finset.sum_comm
      _ = ∑ k, ∑ b', ∑ c', ∑ d', ∑ a', F a' b' c' d' k := by
            apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
  have hswap4 : ∀ (F : Index → Index → Index → Index → ℂ),
      (∑ b', ∑ c', ∑ d', ∑ k, F b' c' d' k) =
      ∑ k, ∑ c', ∑ d', ∑ b', F b' c' d' k := by
    intro F
    calc
      _ = ∑ b', ∑ c', ∑ k, ∑ d', F b' c' d' k := by
            apply Finset.sum_congr rfl; intro b' _; apply Finset.sum_congr rfl; intro c' _
            exact Finset.sum_comm
      _ = ∑ b', ∑ k, ∑ c', ∑ d', F b' c' d' k := by
            apply Finset.sum_congr rfl; intro b' _; exact Finset.sum_comm
      _ = ∑ k, ∑ b', ∑ c', ∑ d', F b' c' d' k := Finset.sum_comm
      _ = ∑ k, ∑ c', ∑ b', ∑ d', F b' c' d' k := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      _ = ∑ k, ∑ c', ∑ d', ∑ b', F b' c' d' k := by
            apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro c' _
            exact Finset.sum_comm
  have hswap3 : ∀ (F : Index → Index → Index → ℂ),
      (∑ c', ∑ d', ∑ k, F c' d' k) = ∑ k, ∑ d', ∑ c', F c' d' k := by
    intro F
    calc
      _ = ∑ c', ∑ k, ∑ d', F c' d' k := by
            apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
      _ = ∑ k, ∑ c', ∑ d', F c' d' k := Finset.sum_comm
      _ = ∑ k, ∑ d', ∑ c', F c' d' k := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
  have hG1 :
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k a' * E x k a) *
          E x b' b * E x c' c * E x d' d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m a' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![r, b', c', d'])) *
          E x a' a * E x b' b * E x c' c * E x d' d := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap5]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro r _
    ring
  have hG2 :
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k b' * E x k b) *
          E x c' c * E x d' d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m b' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', r, c', d'])) *
          E x a' a * E x b' b * E x c' c * E x d' d := by
    apply Finset.sum_congr rfl; intro a' _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap4]
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro r _
    ring
  have hG3 :
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k c' * E x k c) *
          E x d' d) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m c' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', r, d'])) *
          E x a' a * E x b' b * E x c' c * E x d' d := by
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap3]
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro r _
    ring
  have hG4 :
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b * E x c' c *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k d' * E x k d)) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (∑ r, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m d' r *
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', r])) *
          E x a' a * E x b' b * E x c' c * E x d' d := by
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro r _
    ring
  -- Combine all sums cleanly term by term using `hG1..hG4`
  have hLHS_split :
      (∑ a', ∑ b', ∑ c', ∑ d',
        (coordPartial m (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d'])) x *
            E x a' a * E x b' b * E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            ((∑ k, E x a' k * e1FrameConnMatrix g E x m k a) -
              ∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k a' * E x k a) *
            E x b' b * E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a *
            ((∑ k, E x b' k * e1FrameConnMatrix g E x m k b) -
              ∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k b' * E x k b) *
            E x c' c * E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b *
            ((∑ k, E x c' k * e1FrameConnMatrix g E x m k c) -
              ∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k c' * E x k c) *
            E x d' d +
         ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b * E x c' c *
            ((∑ k, E x d' k * e1FrameConnMatrix g E x m k d) -
              ∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k d' * E x k d))) -
      ((∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            (∑ k, E x a' k * e1FrameConnMatrix g E x m k a) * E x b' b * E x c' c * E x d' d) +
       (∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * (∑ k, E x b' k * e1FrameConnMatrix g E x m k b) * E x c' c * E x d' d) +
       (∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b * (∑ k, E x c' k * e1FrameConnMatrix g E x m k c) * E x d' d) +
       (∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            E x a' a * E x b' b * E x c' c * (∑ k, E x d' k * e1FrameConnMatrix g E x m k d))) =
      (∑ a', ∑ b', ∑ c', ∑ d',
        coordPartial m (fun y => ActualFullRiemannJets.riemannJet g 0 y (Sum.elim Fin.elim0 ![a', b', c', d'])) x *
          E x a' a * E x b' b * E x c' c * E x d' d) -
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k a' * E x k a) *
          E x b' b * E x c' c * E x d' d) -
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k b' * E x k b) *
          E x c' c * E x d' d) -
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k c' * E x k c) *
          E x d' d) -
      (∑ a', ∑ b', ∑ c', ∑ d',
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          E x a' a * E x b' b * E x c' c *
          (∑ k, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m k d' * E x k d)) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hLHS_split, hG1, hG2, hG3, hG4]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro c' _
  apply Finset.sum_congr rfl; intro d' _
  ring

private theorem nmfr_e1FrameCovDeriv_negativeWeyl
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {x : Point} (hx : x ∈ ball (0 : Point) ρ)
    (Ex : Point ≃ₗ[ℂ] Point) (hEx_mat : ActualPointMarkedContraction.frameMatrix Ex = E x)
    (A A' : SpinIndex) (B : Fin 4 → SpinIndex) :
    e1FrameCovDeriv g E (fun y C => negativeWeylSpinor Λ g E y (C 0) (C 1) (C 2) (C 3)) x A A' B =
      OrderZeroCurvature.readMinus
        (fun a b c d => FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
          (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, A')] ![a, b, c, d]))
        (B 0) (B 1) (B 2) (B 3) := by
  have hgx := hg.2.2 x hx
  have hEx := hE.2 x hx
  set v : Point := e1FrameVec E x A A'
  set ω_v : Matrix Index Index ℂ := ∑ m : Index, v m • e1FrameConnMatrix g E x m
  have hω_skew : SpinConnectionAlgebra.EtaSkew ω_v := by
    intro i j
    have hm : ∀ m : Index,
        (∑ k, FixedTangent.metric k j * e1FrameConnMatrix g E x m k i) +
        (∑ k, FixedTangent.metric i k * e1FrameConnMatrix g E x m k j) = 0 :=
      fun m => nmfr_e1FrameConnMatrix_eta_skew hg hE hx m i j
    have hsum : (∑ m : Index, v m *
        ((∑ k, FixedTangent.metric k j * e1FrameConnMatrix g E x m k i) +
         (∑ k, FixedTangent.metric i k * e1FrameConnMatrix g E x m k j))) = 0 := by
      simp [hm]
    rw [← hsum]
    simp only [ω_v, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro k _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro k _; ring
  have hbeta_eq : SpinConnectionAlgebra.beta ω_v = e1PrimedSpinConnDir g E x v := by
    ext p q
    simp only [ω_v, e1PrimedSpinConnDir, e1PrimedSpinConn, SpinConnectionAlgebra.beta,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro c _
    ring
  have hfc_an : ∀ a b c d : Index, AnalyticAt ℂ (fun y => framedCurvature g E y a b c d) x := by
    intro a b c d
    unfold framedCurvature
    exact Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun b' _ =>
      Finset.analyticAt_fun_sum _ fun c' _ => Finset.analyticAt_fun_sum _ fun d' _ =>
        ((((ActualFullRiemannJets.analyticAt_riemannJet g x hgx.1 hgx.2.1 0 _).fun_mul
          (hEx.1 a' a)).fun_mul (hEx.1 b' b)).fun_mul (hEx.1 c' c)).fun_mul (hEx.1 d' d)
  have hfc_dir : ∀ a b c d : Index,
      fderiv ℂ (fun y => framedCurvature g E y a b c d) x v =
        ∑ m : Index, v m * coordPartial m (fun y => framedCurvature g E y a b c d) x := by
    intro a b c d
    have hv : v = ∑ m : Index, v m • (Pi.single m (1 : ℂ) : Point) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [map_smul, smul_eq_mul,
      ActualSpinTaylor.coordPartial_eq_fderiv _ x (hfc_an a b c d).differentiableAt m]
  have hfd_neg :
      fderiv ℂ (fun y => negativeWeylSpinor Λ g E y (B 0) (B 1) (B 2) (B 3)) x v =
      OrderZeroCurvature.readMinus
        (fun a b c d => fderiv ℂ (fun y => framedCurvature g E y a b c d) x v)
        (B 0) (B 1) (B 2) (B 3) := by
    unfold negativeWeylSpinor OrderZeroCurvature.readMinus OrderZeroCurvature.weylPart
    have hd : HasFDerivAt
        (fun y => -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
          epsilonUpper a' b' * epsilonUpper c' d' *
            (framedCurvature g E y (a', B 0) (b', B 1) (c', B 2) (d', B 3) -
              OrderZeroCurvature.scalarPart Λ (a', B 0) (b', B 1) (c', B 2) (d', B 3)))
        (-(1 / 4 : ℂ) • ∑ a', ∑ b', ∑ c', ∑ d',
          (epsilonUpper a' b' * epsilonUpper c' d') •
            fderiv ℂ (fun y => framedCurvature g E y (a', B 0) (b', B 1) (c', B 2) (d', B 3)) x) x := by
      refine HasFDerivAt.const_mul ?_ _
      refine HasFDerivAt.fun_sum fun a' _ => HasFDerivAt.fun_sum fun b' _ =>
        HasFDerivAt.fun_sum fun c' _ => HasFDerivAt.fun_sum fun d' _ => ?_
      refine HasFDerivAt.const_mul ?_ _
      simpa using (hfc_an (a', B 0) (b', B 1) (c', B 2) (d', B 3)).differentiableAt.hasFDerivAt.fun_sub
        (hasFDerivAt_const
          (OrderZeroCurvature.scalarPart Λ (a', B 0) (b', B 1) (c', B 2) (d', B 3)) x)
    rw [hd.fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul]
  have hEx_col : ∀ i j : Index, Ex (Pi.single i (1 : ℂ)) j = E x j i := by
    intro i j
    have h1 : E x = LinearMap.toMatrix' Ex.toLinearMap := hEx_mat.symm
    have h2 := congrFun (LinearMap.toMatrix'_mulVec Ex.toLinearMap (Pi.single i (1 : ℂ))) j
    rw [← h1] at h2
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2.symm
  have hv_entry : ∀ m : Index, v m = E x m (A, A') := by
    intro m
    simp [v, e1FrameVec]
  have htrans_eq : ∀ a b c d : Index,
      FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
        (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, A')] ![a, b, c, d]) =
      ∑ m : Index, v m *
        ∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 1 x (Sum.elim ![m] ![a', b', c', d']) *
            E x a' a * E x b' b * E x c' c * E x d' d := by
    intro a b c d
    unfold FrameContraction.transform
    let e : (CoordinateCovariantJets.Slots 1 → Index) ≃ Index × Index × Index × Index × Index :=
      { toFun := fun p => (p (.inl 0), p (.inr 0), p (.inr 1), p (.inr 2), p (.inr 3))
        invFun := fun q => Sum.elim ![q.1] ![q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2]
        left_inv := fun p => by
          funext s; rcases s with i | j
          · fin_cases i; rfl
          · fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d' _
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_four,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hEx_col, hv_entry]
    ring
  have htensor_eq : ∀ a b c d : Index,
      fderiv ℂ (fun y => framedCurvature g E y a b c d) x v -
        ((∑ k, ω_v k a * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) k b c d) +
         (∑ k, ω_v k b * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a k c d) +
         (∑ k, ω_v k c * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b k d) +
         (∑ k, ω_v k d * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c k)) =
      FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
        (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, A')] ![a, b, c, d]) := by
    intro a b c d
    have hsc := nmfr_eta_skew_scalarPart_zero ω_v hω_skew Λ a b c d
    have hweyl_sub :
        ((∑ k, ω_v k a * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) k b c d) +
         (∑ k, ω_v k b * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a k c d) +
         (∑ k, ω_v k c * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b k d) +
         (∑ k, ω_v k d * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c k)) =
        ((∑ k, ω_v k a * framedCurvature g E x k b c d) +
         (∑ k, ω_v k b * framedCurvature g E x a k c d) +
         (∑ k, ω_v k c * framedCurvature g E x a b k d) +
         (∑ k, ω_v k d * framedCurvature g E x a b c k)) := by
      unfold OrderZeroCurvature.weylPart
      simp only [mul_sub, Finset.sum_sub_distrib]
      linear_combination -hsc
    rw [hweyl_sub, htrans_eq a b c d, hfc_dir a b c d]
    have hsum_m : ∀ m : Index,
        v m * (coordPartial m (fun y => framedCurvature g E y a b c d) x -
          ((∑ k, e1FrameConnMatrix g E x m k a * framedCurvature g E x k b c d) +
           (∑ k, e1FrameConnMatrix g E x m k b * framedCurvature g E x a k c d) +
           (∑ k, e1FrameConnMatrix g E x m k c * framedCurvature g E x a b k d) +
           (∑ k, e1FrameConnMatrix g E x m k d * framedCurvature g E x a b c k))) =
        v m * ∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 1 x (Sum.elim ![m] ![a', b', c', d']) *
            E x a' a * E x b' b * E x c' c * E x d' d := fun m =>
      congrArg (v m * ·) (nmfr_coordPartial_framedCurvature hg hE hx m a b c d)
    rw [← Finset.sum_congr rfl (fun m _ => hsum_m m)]
    simp only [ω_v, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, mul_add,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    have hs1 : (∑ k, ∑ m, v m * e1FrameConnMatrix g E x m k a * framedCurvature g E x k b c d) =
        ∑ m, ∑ k, v m * (e1FrameConnMatrix g E x m k a * framedCurvature g E x k b c d) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
    have hs2 : (∑ k, ∑ m, v m * e1FrameConnMatrix g E x m k b * framedCurvature g E x a k c d) =
        ∑ m, ∑ k, v m * (e1FrameConnMatrix g E x m k b * framedCurvature g E x a k c d) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
    have hs3 : (∑ k, ∑ m, v m * e1FrameConnMatrix g E x m k c * framedCurvature g E x a b k d) =
        ∑ m, ∑ k, v m * (e1FrameConnMatrix g E x m k c * framedCurvature g E x a b k d) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
    have hs4 : (∑ k, ∑ m, v m * e1FrameConnMatrix g E x m k d * framedCurvature g E x a b c k) =
        ∑ m, ∑ k, v m * (e1FrameConnMatrix g E x m k d * framedCurvature g E x a b c k) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
    rw [hs1, hs2, hs3, hs4]
  have hdec := SpinConnectionAlgebra.decomposition ω_v hω_skew
  have hact := nmfr_readMinus_tensorSum_action (SpinConnectionAlgebra.alpha ω_v)
    (SpinConnectionAlgebra.beta ω_v) (SpinConnectionAlgebra.trace_alpha ω_v hω_skew)
    (OrderZeroCurvature.weylPart Λ (framedCurvature g E x)) B
  rw [← hdec, hbeta_eq] at hact
  have hread_sub :
      OrderZeroCurvature.readMinus
        (fun a b c d => fderiv ℂ (fun y => framedCurvature g E y a b c d) x v -
          ((∑ k, ω_v k a * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) k b c d) +
           (∑ k, ω_v k b * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a k c d) +
           (∑ k, ω_v k c * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b k d) +
           (∑ k, ω_v k d * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c k)))
        (B 0) (B 1) (B 2) (B 3) =
      OrderZeroCurvature.readMinus
        (fun a b c d => fderiv ℂ (fun y => framedCurvature g E y a b c d) x v) (B 0) (B 1) (B 2) (B 3) -
      OrderZeroCurvature.readMinus
        (fun a b c d =>
          (∑ k, ω_v k a * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) k b c d) +
          (∑ k, ω_v k b * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a k c d) +
          (∑ k, ω_v k c * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b k d) +
          (∑ k, ω_v k d * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c k))
        (B 0) (B 1) (B 2) (B 3) := by
    unfold OrderZeroCurvature.readMinus
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hfun_eq : (fun a b c d => fderiv ℂ (fun y => framedCurvature g E y a b c d) x v -
      ((∑ k, ω_v k a * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) k b c d) +
       (∑ k, ω_v k b * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a k c d) +
       (∑ k, ω_v k c * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b k d) +
       (∑ k, ω_v k d * OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c k))) =
      fun a b c d => FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
        (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, A')] ![a, b, c, d]) := by
    funext a b c d; exact htensor_eq a b c d
  rw [← hfun_eq, hread_sub, ← hfd_neg, hact]
  rfl

private theorem nmfr_negativeWeyl_isNegMassless
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E) :
    IsNegMasslessOn g E ρ (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) := by
  refine ⟨hg.1, ?_, ?_, ?_⟩
  · intro B x hx
    have hgx := hg.2.2 x hx
    have hEx := hE.2 x hx
    unfold negativeWeylSpinor OrderZeroCurvature.readMinus OrderZeroCurvature.weylPart
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun a' _ =>
      Finset.analyticAt_fun_sum _ fun b' _ => Finset.analyticAt_fun_sum _ fun c' _ =>
      Finset.analyticAt_fun_sum _ fun d' _ => analyticAt_const.fun_mul ?_)
    refine AnalyticAt.fun_sub ?_ analyticAt_const
    unfold framedCurvature
    exact Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q _ =>
      Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun s _ =>
        ((((ActualFullRiemannJets.analyticAt_riemannJet g x hgx.1 hgx.2.1 0 _).fun_mul
          (hEx.1 p _)).fun_mul (hEx.1 q _)).fun_mul (hEx.1 r _)).fun_mul (hEx.1 s _)
  · intro x hx B σ
    have hgx := hg.2.2 x hx
    have hEx := hE.2 x hx
    have hdetE : (E x).det ≠ 0 := nmfr_frame_det_ne_zero hEx.2.1
    let Ex : Point ≃ₗ[ℂ] Point := nmfr_matrixLinearEquiv (E x) hdetE
    have hEx_mat : ActualPointMarkedContraction.frameMatrix Ex = E x :=
      nmfr_frameMatrix_matrixLinearEquiv (E x) hdetE
    have hGram : (ActualPointMarkedContraction.frameMatrix Ex).transpose * g x *
        ActualPointMarkedContraction.frameMatrix Ex = FixedTangent.metric := by
      rw [hEx_mat]; exact hEx.2.1
    have hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg.2.2 y hy).2.2.1
    have hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
        WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c =
          Λ * g y b c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg.2.2 y hy).2.2.2.1
    have hNF := ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
      g x Ex Λ hgx.1 hs hEin hGram 0
    have h0 := hNF 0 le_rfl
    have hraw := (TensorCurvature.nativeAtOrder_iff_raw _ 0 Λ).mp h0
    have hfc_eq : framedCurvature g E x =
        TensorCurvature.rawOfFamily (ActualPointMarkedNativeCommutator.actualFamily g x Ex) [] := by
      have hraw0 : TensorCurvature.rawOfFamily (ActualPointMarkedNativeCommutator.actualFamily g x Ex) [] =
          TensorCurvature.components (ActualPointMarkedNativeCommutator.actualFamily g x Ex 0) Fin.elim0 := by
        rw [show ([] : List Index) = List.ofFn Fin.elim0 from rfl, TensorCurvature.rawOfFamily_ofFn]
      rw [hraw0]
      funext a b c d
      have hEx_col : ∀ i j : Index, Ex (Pi.single i (1 : ℂ)) j = E x j i := by
        intro i j
        have h1 : E x = LinearMap.toMatrix' Ex.toLinearMap := hEx_mat.symm
        have h2 := congrFun (LinearMap.toMatrix'_mulVec Ex.toLinearMap (Pi.single i (1 : ℂ))) j
        rw [← h1] at h2
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2.symm
      rw [ActualMarkedFrameSpinNaturality.actualFamily_markedTensor]
      have hcomp_t : TensorCurvature.components (TensorCurvature.markedTensor Ex
          (ActualMarkedFrameSpinNaturality.orderedJet 0 (ActualFullRiemannJets.riemannJet g 0 x)))
          Fin.elim0 a b c d =
        FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
          (ActualFullRiemannJets.riemannJet g 0 x) (TensorCurvature.joint Fin.elim0 a b c d) := by
        rw [← ActualMarkedFrameSpinNaturality.tensor_frame_transform 0 Ex
          (ActualFullRiemannJets.riemannJet g 0 x)]
        exact congrArg (fun J : HighestCurvature.Jet 0 => J Fin.elim0 a b c d)
          (TensorCurvature.components_tensor _)
      rw [hcomp_t]
      unfold framedCurvature FrameContraction.transform TensorCurvature.joint
      let e : (CoordinateCovariantJets.Slots 0 → Index) ≃ Index × Index × Index × Index :=
        { toFun := fun p => (p (.inr 0), p (.inr 1), p (.inr 2), p (.inr 3))
          invFun := fun q => Sum.elim Fin.elim0 ![q.1, q.2.1, q.2.2.1, q.2.2.2]
          left_inv := fun p => by
            funext s; rcases s with i | j; · exact Fin.elim0 i
            · fin_cases j <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [← e.symm.sum_comp]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a' _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b' _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      simp only [e, Equiv.coe_fn_symm_mk, Fintype.prod_sum_type, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul, Fin.prod_univ_four, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, hEx_col]
      ring
    have halg : OrderZeroCurvature.IsAlgebraic (framedCurvature g E x) := by
      rw [hfc_eq]; exact hraw.algebraic [] rfl
    have hric : ∀ b c, OrderZeroCurvature.ricci (framedCurvature g E x) b c = Λ * FixedTangent.metric b c := by
      intro b c; rw [hfc_eq]; simpa using hraw.ricci [] rfl b c
    have hweyl_alg := OrderZeroCurvature.isAlgebraic_weylPart Λ halg
    have hweyl_ric := OrderZeroCurvature.ricci_weylPart Λ _ hric
    change OrderZeroCurvature.readMinus (OrderZeroCurvature.weylPart Λ (framedCurvature g E x))
        (B (σ 0)) (B (σ 1)) (B (σ 2)) (B (σ 3)) =
      OrderZeroCurvature.readMinus (OrderZeroCurvature.weylPart Λ (framedCurvature g E x))
        (B 0) (B 1) (B 2) (B 3)
    rw [OrderZeroCurvature.readMinus_decoded _ hweyl_alg hweyl_ric,
      OrderZeroCurvature.readMinus_decoded _ hweyl_alg hweyl_ric]
    set ψ4 := OrderZeroCurvature.decodedMinus (OrderZeroCurvature.weylPart Λ (framedCurvature g E x))
    have h1 : ![Spinor.basisVector ℂ (B (σ 0)), Spinor.basisVector ℂ (B (σ 1)),
        Spinor.basisVector ℂ (B (σ 2)), Spinor.basisVector ℂ (B (σ 3))] =
        (fun i : Fin 4 => Spinor.basisVector ℂ (B i)) ∘ σ := by
      funext i; fin_cases i <;> rfl
    have h2 : ![Spinor.basisVector ℂ (B 0), Spinor.basisVector ℂ (B 1),
        Spinor.basisVector ℂ (B 2), Spinor.basisVector ℂ (B 3)] =
        fun i : Fin 4 => Spinor.basisVector ℂ (B i) := by
      funext i; fin_cases i <;> rfl
    unfold Spinor.component
    rw [h1, h2]
    exact ψ4.property σ _
  · intro x hx A B
    have hgx := hg.2.2 x hx
    have hEx := hE.2 x hx
    have hdetE : (E x).det ≠ 0 := nmfr_frame_det_ne_zero hEx.2.1
    let Ex : Point ≃ₗ[ℂ] Point := nmfr_matrixLinearEquiv (E x) hdetE
    have hEx_mat : ActualPointMarkedContraction.frameMatrix Ex = E x :=
      nmfr_frameMatrix_matrixLinearEquiv (E x) hdetE
    have hGram : (ActualPointMarkedContraction.frameMatrix Ex).transpose * g x *
        ActualPointMarkedContraction.frameMatrix Ex = FixedTangent.metric := by
      rw [hEx_mat]; exact hEx.2.1
    have hs : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg.2.2 y hy).2.2.1
    have hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
        WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c =
          Λ * g y b c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hg.2.2 y hy).2.2.2.1
    have hNF := ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
      g x Ex Λ hgx.1 hs hEin hGram 1
    have h1 := hNF 1 le_rfl
    have hNC_of : ∀ (Φ : TensorCurvature.Family),
        TensorCurvature.NativeAtOrder 1 Λ Φ → TensorCurvature.NativeCompatible (Φ 1) :=
      fun Φ hF1 =>
        { first_swap := hF1.algebraic.first_swap
          last_swap := hF1.algebraic.last_swap
          pair_swap := hF1.algebraic.pair_swap
          algebraic_bianchi := hF1.algebraic.bianchi
          ricci_zero := hF1.ricci.trans (TensorCurvature.ricciTarget_succ 0 Λ)
          derivative_perm := fun σ => by
            have hσ : σ = 1 := Subsingleton.elim _ _
            subst hσ
            ext v
            change Φ 1 (fun s => v (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) (Equiv.refl (Fin 4)) s)) = Φ 1 v
            apply congrArg (Φ 1)
            funext s; rcases s with i | j <;> rfl
          bianchi := fun i => by
            fin_cases i
            exact hF1.bianchi }
    have hNC : TensorCurvature.NativeCompatible (ActualPointMarkedNativeCommutator.actualFamily g x Ex 1) :=
      hNC_of _ h1
    have hComp : HighestCurvature.Compatible
        (TensorCurvature.components (ActualPointMarkedNativeCommutator.actualFamily g x Ex 1)) :=
      TensorCurvature.compatible_of_native hNC
    have hMA := HighestCurvature.minusArray_compatible hComp
    have hJ_eq : ∀ e a b c d : Index,
        TensorCurvature.components (ActualPointMarkedNativeCommutator.actualFamily g x Ex 1) ![e] a b c d =
        FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
          (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![e] ![a, b, c, d]) := by
      intro e a b c d
      rw [ActualMarkedFrameSpinNaturality.actualFamily_markedTensor,
        ← ActualMarkedFrameSpinNaturality.tensor_frame_transform 1 Ex
          (ActualFullRiemannJets.riemannJet g 1 x)]
      exact congrArg (fun J : HighestCurvature.Jet 1 => J ![e] a b c d)
        (TensorCurvature.components_tensor _)
    have htr := hMA.trace_zero 0 0 (Sum.elim ![0] (Matrix.vecCons 0 B)) ![A]
    rw [Spinor.alternatingTrace_eq] at htr
    have hu01 : ∀ s : HighestSpinor.Slots 1,
        (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 0) (Sum.inr 0) 1) s =
        Sum.elim ![0] (Matrix.vecCons 1 B) s := by
      intro s; rcases s with i | k
      · fin_cases i; simp [Function.update]
      · fin_cases k <;> simp [Function.update]
    have hu10 : ∀ s : HighestSpinor.Slots 1,
        (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 1) (Sum.inr 0) 0) s =
        Sum.elim ![1] (Matrix.vecCons 0 B) s := by
      intro s; rcases s with i | k
      · fin_cases i; simp [Function.update]
      · fin_cases k <;> simp [Function.update]
    have hcons0 (c : SpinIndex) : Matrix.vecCons c B 0 = c := rfl
    have hcons1 (c : SpinIndex) : Matrix.vecCons c B 1 = B 0 := rfl
    have hcons2 (c : SpinIndex) : Matrix.vecCons c B 2 = B 1 := rfl
    have hcons3 (c : SpinIndex) : Matrix.vecCons c B 3 = B 2 := rfl
    have hev1 : HighestCurvature.minusArray
        (TensorCurvature.components (ActualPointMarkedNativeCommutator.actualFamily g x Ex 1))
        (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 0) (Sum.inr 0) 1)
        ![A] =
        OrderZeroCurvature.readMinus (fun a b c d =>
          FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
            (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, 0)] ![a, b, c, d]))
          1 (B 0) (B 1) (B 2) := by
      unfold HighestCurvature.minusArray
      have hvec : (fun i : Fin 1 => (![A] i,
          (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 0) (Sum.inr 0) 1)
            (Sum.inl i))) = ![(A, 0)] := by
        funext i; fin_cases i; simp [Function.update]
      rw [hvec]
      simp only [hu01, Sum.elim_inr, hcons0, hcons1, hcons2, hcons3]
      congr 1; funext a b c d; exact hJ_eq (A, 0) a b c d
    have hev2 : HighestCurvature.minusArray
        (TensorCurvature.components (ActualPointMarkedNativeCommutator.actualFamily g x Ex 1))
        (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 1) (Sum.inr 0) 0)
        ![A] =
        OrderZeroCurvature.readMinus (fun a b c d =>
          FrameContraction.transform (fun i => Ex (Pi.single i (1 : ℂ)))
            (ActualFullRiemannJets.riemannJet g 1 x) (Sum.elim ![(A, 1)] ![a, b, c, d]))
          0 (B 0) (B 1) (B 2) := by
      unfold HighestCurvature.minusArray
      have hvec : (fun i : Fin 1 => (![A] i,
          (Function.update (Function.update (Sum.elim ![0] (Matrix.vecCons 0 B)) (Sum.inl 0) 1) (Sum.inr 0) 0)
            (Sum.inl i))) = ![(A, 1)] := by
        funext i; fin_cases i; simp [Function.update]
      rw [hvec]
      simp only [hu10, Sum.elim_inr, hcons0, hcons1, hcons2, hcons3]
      congr 1; funext a b c d; exact hJ_eq (A, 1) a b c d
    rw [hev1, hev2] at htr
    unfold e1MasslessDiv
    rw [nmfr_e1FrameCovDeriv_negativeWeyl hg hE hx Ex hEx_mat A 1 (Matrix.vecCons 0 B),
      nmfr_e1FrameCovDeriv_negativeWeyl hg hE hx Ex hEx_mat A 0 (Matrix.vecCons 1 B)]
    simp only [hcons0, hcons1, hcons2, hcons3]
    linear_combination htr

/-! ### Section 3: Curved Weyl free-record identity -/

private theorem nmfr_framedCurvature_iteratedFDeriv
    (hTaylor : T_7_2_framed_curvature_taylor)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (r : ℕ) (w₀ : Fin r → Index) (a b c d : Index) :
    iteratedFDeriv ℂ r (fun x => framedCurvature g E x a b c d) 0
      (fun k => Pi.single (w₀ k) (1 : ℂ)) =
    ((r.factorial : ℂ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin r),
        ActualFullRiemannJets.riemannJet g r 0 (Sum.elim (w₀ ∘ σ) ![a, b, c, d]) := by
  have hgx0 := hg.2.2 0 (mem_ball_self hg.1)
  have hEx0 := hE.2 0 (mem_ball_self hg.1)
  have hfc_an : AnalyticAt ℂ (fun x => framedCurvature g E x a b c d) 0 := by
    unfold framedCurvature
    exact Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun b' _ =>
      Finset.analyticAt_fun_sum _ fun c' _ => Finset.analyticAt_fun_sum _ fun d' _ =>
        ((((ActualFullRiemannJets.analyticAt_riemannJet g 0 hgx0.1 hgx0.2.1 0 _).fun_mul
          (hEx0.1 a' a)).fun_mul (hEx0.1 b' b)).fun_mul (hEx0.1 c' c)).fun_mul (hEx0.1 d' d)
  let L_raw : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ :=
    ∑ w : Fin r → Index,
      (ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d])) •
        ((ContinuousMultilinearMap.mkPiRing ℂ (Fin r) (1 : ℂ)).compContinuousLinearMap
          (fun i : Fin r => ContinuousLinearMap.proj (w i)))
  have hL_raw_eval : ∀ v : Fin r → Point,
      L_raw v = ∑ w : Fin r → Index, (∏ i : Fin r, v i (w i)) *
        ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) := by
    intro v
    simp only [L_raw, sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]
    apply Finset.sum_congr rfl; intro w _; exact mul_comm _ _
  let L₂ : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ :=
    ((r.factorial : ℂ))⁻¹ • ∑ σ : Equiv.Perm (Fin r), L_raw.domDomCongr σ
  have hL₂_symm : ∀ (τ : Equiv.Perm (Fin r)) (v : Fin r → Point), L₂ (v ∘ τ) = L₂ v := by
    intro τ v
    simp only [L₂, smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul]
    congr 1
    exact Fintype.sum_bijective (τ * ·)
      ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨τ⁻¹ * σ, by simp⟩⟩ _ _
      (fun σ => by congr 1)
  have hL₁_symm : ∀ (τ : Equiv.Perm (Fin r)) (v : Fin r → Point),
      iteratedFDeriv ℂ r (fun x => framedCurvature g E x a b c d) 0 (v ∘ τ) =
        iteratedFDeriv ℂ r (fun x => framedCurvature g E x a b c d) 0 v :=
    fun τ v => nmfr_iteratedFDeriv_perm hfc_an r τ v
  have hdiag : ∀ x : Point,
      iteratedFDeriv ℂ r (fun y => framedCurvature g E y a b c d) 0 (fun _ => x) =
        L₂ (fun _ => x) := by
    intro x
    rw [nmfr_iteratedFDeriv_diag_eq_iteratedDeriv hfc_an x r]
    set R : ℝ := ρ / (‖x‖ + 1)
    have hR : 0 < R := div_pos hg.1 (by positivity)
    have hray : ∀ t ∈ ball (0 : ℂ) R,
        HasSum (fun n : ℕ => t ^ n * (((n.factorial : ℂ))⁻¹ *
          ∑ w : Fin n → Index, (∏ i : Fin n, x (w i)) *
            ActualFullRiemannJets.riemannJet g n 0 (Sum.elim w ![a, b, c, d])))
          (framedCurvature g E (t • x) a b c d) := by
      intro t ht
      have htx : t • x ∈ ball (0 : Point) ρ := by
        rw [mem_ball_zero_iff, norm_smul]
        have ht' : ‖t‖ < ρ / (‖x‖ + 1) := by simpa [R, mem_ball_zero_iff] using ht
        have h1 : ‖t‖ * (‖x‖ + 1) < ρ := (lt_div_iff₀ (by positivity)).mp ht'
        have h2 : ‖t‖ * ‖x‖ ≤ ‖t‖ * (‖x‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        linarith
      have hs := hTaylor Λ g ρ E hg hE (t • x) htx a b c d
      refine hs.congr_fun fun n => ?_
      have hprod : ∀ w : Fin n → Index, (∏ i : Fin n, (t • x) (w i)) = t ^ n * ∏ i : Fin n, x (w i) := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
      ring
    rw [nmfr_iteratedDeriv_of_hasSum_pow hR hray r]
    have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    simp only [L₂, smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul]
    rw [hL_raw_eval (fun _ => x)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have heq := nmfr_symm_multilinear_ext_diag
    (iteratedFDeriv ℂ r (fun y => framedCurvature g E y a b c d) 0) L₂ hL₁_symm hL₂_symm hdiag
    (fun k => Pi.single (w₀ k) (1 : ℂ))
  rw [heq]
  simp only [L₂, smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl; intro σ _
  rw [hL_raw_eval]
  rw [Finset.sum_eq_single (w₀ ∘ σ)]
  · simp [Function.comp_def]
  · intro w _ hne
    have hex : ∃ i : Fin r, w i ≠ w₀ (σ i) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j : Fin r, (Pi.single (w₀ (σ j)) (1 : ℂ) : Point) (w j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])
    simp [hzero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem nmfr_iteratedFDeriv_const_mul_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} {n : ℕ} (a : ℂ)
    (hf : ContDiffAt ℂ n f x) (v : Fin n → E) :
    iteratedFDeriv ℂ n (fun y => a * f y) x v = a * iteratedFDeriv ℂ n f x v := by
  have h1 : iteratedFDeriv ℂ n (fun y => a • f y) x = a • iteratedFDeriv ℂ n f x :=
    iteratedFDeriv_const_smul_apply' hf
  exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ => M v) h1

private theorem nmfr_iteratedFDeriv_readMinus_sub
    {n : ℕ} (v : Fin (n + 1) → Point)
    (f : SpinIndex → SpinIndex → SpinIndex → SpinIndex → Point → ℂ)
    (c : SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ)
    (hf : ∀ a' b' c' d', AnalyticAt ℂ (f a' b' c' d') 0) :
    iteratedFDeriv ℂ (n + 1)
      (fun x => -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
        epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 v =
    -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
      epsilonUpper a' b' * epsilonUpper c' d' * iteratedFDeriv ℂ (n + 1) (f a' b' c' d') 0 v := by
  have hcd_d : ∀ a' b' c' d' : SpinIndex,
      ContDiffAt ℂ (n + 1 : ℕ)
        (fun x => epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 :=
    fun a' b' c' d' =>
      (analyticAt_const.fun_mul ((hf a' b' c' d').fun_sub analyticAt_const)).contDiffAt.of_le le_top
  have hcd_c : ∀ a' b' c' : SpinIndex,
      ContDiffAt ℂ (n + 1 : ℕ)
        (fun x => ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 :=
    fun a' b' c' => ContDiffAt.sum fun d' _ => hcd_d a' b' c' d'
  have hcd_b : ∀ a' b' : SpinIndex,
      ContDiffAt ℂ (n + 1 : ℕ)
        (fun x => ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 :=
    fun a' b' => ContDiffAt.sum fun c' _ => hcd_c a' b' c'
  have hcd_a : ∀ a' : SpinIndex,
      ContDiffAt ℂ (n + 1 : ℕ)
        (fun x => ∑ b', ∑ c', ∑ d', epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 :=
    fun a' => ContDiffAt.sum fun b' _ => hcd_b a' b'
  have hcd_all : ContDiffAt ℂ (n + 1 : ℕ)
      (fun x => ∑ a', ∑ b', ∑ c', ∑ d',
        epsilonUpper a' b' * epsilonUpper c' d' * (f a' b' c' d' x - c a' b' c' d')) 0 :=
    ContDiffAt.sum fun a' _ => hcd_a a'
  rw [nmfr_iteratedFDeriv_const_mul_apply (-(1 / 4 : ℂ)) hcd_all v]
  congr 1
  rw [iteratedFDeriv_fun_sum_apply (fun a' _ => hcd_a a'), sum_apply]
  apply Finset.sum_congr rfl; intro a' _
  rw [iteratedFDeriv_fun_sum_apply (fun b' _ => hcd_b a' b'), sum_apply]
  apply Finset.sum_congr rfl; intro b' _
  rw [iteratedFDeriv_fun_sum_apply (fun c' _ => hcd_c a' b' c'), sum_apply]
  apply Finset.sum_congr rfl; intro c' _
  rw [iteratedFDeriv_fun_sum_apply (fun d' _ => hcd_d a' b' c' d'), sum_apply]
  apply Finset.sum_congr rfl; intro d' _
  rw [nmfr_iteratedFDeriv_const_mul_apply (epsilonUpper a' b' * epsilonUpper c' d')
    (((hf a' b' c' d').fun_sub analyticAt_const).contDiffAt.of_le le_top) v]
  congr 1
  rw [nmfr_iteratedFDeriv_fun_sub_apply ((hf a' b' c' d').contDiffAt.of_le le_top) contDiffAt_const]
  have hconst_zero : iteratedFDeriv ℂ (n + 1) (fun _ : Point => c a' b' c' d') 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := Point) (Nat.succ_ne_zero n) (c a' b' c' d')) 0
  rw [hconst_zero]
  simp

private theorem nmfr_negMasslessArray_succ_eq
    (hTaylor : T_7_2_framed_curvature_taylor)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (n : ℕ) (u : HighestSpinor.Slots (n + 1) → SpinIndex) (p : Fin (n + 1) → SpinIndex) :
    negMasslessArray (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) (n + 1) u p =
      (((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
        HighestCurvature.minusArray (fun w a b c d =>
          ActualFullRiemannJets.riemannJet g (n + 1) 0 (Sum.elim w ![a, b, c, d]))
          (u ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) := by
  have hgx0 := hg.2.2 0 (mem_ball_self hg.1)
  have hEx0 := hE.2 0 (mem_ball_self hg.1)
  have hfc_an : ∀ a b c d : Index, AnalyticAt ℂ (fun x => framedCurvature g E x a b c d) 0 := by
    intro a b c d; unfold framedCurvature
    exact Finset.analyticAt_fun_sum _ fun a' _ => Finset.analyticAt_fun_sum _ fun b' _ =>
      Finset.analyticAt_fun_sum _ fun c' _ => Finset.analyticAt_fun_sum _ fun d' _ =>
        ((((ActualFullRiemannJets.analyticAt_riemannJet g 0 hgx0.1 hgx0.2.1 0 _).fun_mul
          (hEx0.1 a' a)).fun_mul (hEx0.1 b' b)).fun_mul (hEx0.1 c' c)).fun_mul (hEx0.1 d' d)
  unfold negMasslessArray negativeWeylSpinor OrderZeroCurvature.readMinus OrderZeroCurvature.weylPart
  have hstep1 := nmfr_iteratedFDeriv_readMinus_sub
    (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))
    (fun a' b' c' d' x => framedCurvature g E x (a', u (Sum.inr 0)) (b', u (Sum.inr 1))
      (c', u (Sum.inr 2)) (d', u (Sum.inr 3)))
    (fun a' b' c' d' => OrderZeroCurvature.scalarPart Λ (a', u (Sum.inr 0)) (b', u (Sum.inr 1))
      (c', u (Sum.inr 2)) (d', u (Sum.inr 3)))
    (fun a' b' c' d' => hfc_an _ _ _ _)
  rw [hstep1]
  have hstep2 :
      (-(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
        epsilonUpper a' b' * epsilonUpper c' d' *
          iteratedFDeriv ℂ (n + 1)
            (fun x => framedCurvature g E x (a', u (Sum.inr 0)) (b', u (Sum.inr 1))
              (c', u (Sum.inr 2)) (d', u (Sum.inr 3))) 0
            (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))) =
      -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
        epsilonUpper a' b' * epsilonUpper c' d' *
          ((((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
            ActualFullRiemannJets.riemannJet g (n + 1) 0
              (Sum.elim ((fun k => (p k, u (Sum.inl k))) ∘ σ)
                ![(a', u (Sum.inr 0)), (b', u (Sum.inr 1)), (c', u (Sum.inr 2)), (d', u (Sum.inr 3))])) := by
    congr 1
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [nmfr_framedCurvature_iteratedFDeriv hTaylor hg hE (n + 1) (fun k => (p k, u (Sum.inl k)))]
  rw [hstep2]
  unfold HighestCurvature.minusArray OrderZeroCurvature.readMinus
  have hsw : ∀ (G : SpinIndex → SpinIndex → SpinIndex → SpinIndex → Equiv.Perm (Fin (n + 1)) → ℂ),
      (∑ a', ∑ b', ∑ c', ∑ d', ∑ σ, G a' b' c' d' σ) =
      ∑ σ, ∑ a', ∑ b', ∑ c', ∑ d', G a' b' c' d' σ := by
    intro G
    calc
      _ = ∑ a', ∑ b', ∑ c', ∑ σ, ∑ d', G a' b' c' d' σ := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro c' _; exact Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ σ, ∑ c', ∑ d', G a' b' c' d' σ := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            exact Finset.sum_comm
      _ = ∑ a', ∑ σ, ∑ b', ∑ c', ∑ d', G a' b' c' d' σ := by
            apply Finset.sum_congr rfl; intro a' _; exact Finset.sum_comm
      _ = ∑ σ, ∑ a', ∑ b', ∑ c', ∑ d', G a' b' c' d' σ := Finset.sum_comm
  simp_rw [Finset.mul_sum]
  rw [hsw]
  apply Finset.sum_congr rfl; intro σ _
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro c' _
  apply Finset.sum_congr rfl; intro d' _
  have hcomp : (fun i : Fin (n + 1) => (p (σ i), u (Sum.inl (σ i)))) =
      (fun k => (p k, u (Sum.inl k))) ∘ σ := rfl
  simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    hcomp]
  ring

private theorem nmfr_negMasslessFreeRecord_eq_germMinusRecord
    (hTaylor : T_7_2_framed_curvature_taylor)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E) (r : ℕ) :
    negMasslessFreeRecord (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) r =
      germMinusRecord Λ g r := by
  have hAt0_fun :
      FiniteCurvature.atOrderJet r
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet g) 0) =
      fun w a b c d => ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) := by
    funext w a b c d
    simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
      TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor]
    simpa [LinearEquiv.refl_apply] using
      FrameContraction.transform_identity (ActualFullRiemannJets.riemannJet g r 0)
        (Sum.elim w ![a, b, c, d])
  unfold negMasslessFreeRecord germMinusRecord germRecordPair FiniteCurvature.sourceProjection
    HighestCurvature.minusInput HighestSpinor.minusProjection HighestSpinor.plusProjection
  dsimp only
  rw [hAt0_fun]
  have havg_eq :
      HighestSpinor.average
        (negMasslessArray (fun x B => negativeWeylSpinor Λ g E x (B 0) (B 1) (B 2) (B 3)) r) =
      HighestSpinor.average
        (HighestCurvature.minusArray
          ((fun w a b c d => ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d])) -
            FiniteCurvature.scalarJet r Λ)) := by
    cases r with
    | zero =>
      congr 1
      funext u p
      simp only [negMasslessArray, iteratedFDeriv_zero_apply, negativeWeylSpinor,
        HighestCurvature.minusArray, FiniteCurvature.scalarJet, Pi.sub_apply]
      congr 1
      funext a b c d
      change framedCurvature g E 0 a b c d - OrderZeroCurvature.scalarPart Λ a b c d =
        ActualFullRiemannJets.riemannJet g 0 0 (Sum.elim (fun i => (p i, u (Sum.inl i))) ![a, b, c, d]) -
          OrderZeroCurvature.scalarPart Λ a b c d
      congr 1
      unfold framedCurvature
      rw [hE.1]
      have hE0 : (∑ a', ∑ b', ∑ c', ∑ d',
          ActualFullRiemannJets.riemannJet g 0 0 (Sum.elim Fin.elim0 ![a', b', c', d']) *
            (1 : Matrix Index Index ℂ) a' a * (1 : Matrix Index Index ℂ) b' b *
            (1 : Matrix Index Index ℂ) c' c * (1 : Matrix Index Index ℂ) d' d) =
          ActualFullRiemannJets.riemannJet g 0 0 (Sum.elim Fin.elim0 ![a, b, c, d]) := by
        simp [Matrix.one_apply]
      rw [hE0]
      congr 1; funext s; rcases s with i | j
      · exact Fin.elim0 i
      · rfl
    | succ n =>
      funext u p
      unfold HighestSpinor.average
      congr 1
      have hRHS_arr : HighestCurvature.minusArray
          ((fun w a b c d => ActualFullRiemannJets.riemannJet g (n + 1) 0 (Sum.elim w ![a, b, c, d])) -
            FiniteCurvature.scalarJet (n + 1) Λ) =
          HighestCurvature.minusArray (fun w a b c d =>
            ActualFullRiemannJets.riemannJet g (n + 1) 0 (Sum.elim w ![a, b, c, d])) := by
        funext u' p'
        unfold HighestCurvature.minusArray
        congr 1; funext a b c d
        simp only [Pi.sub_apply, FiniteCurvature.scalarJet, Pi.zero_apply, sub_zero]
      rw [hRHS_arr]
      simp_rw [nmfr_negMasslessArray_succ_eq hTaylor hg hE n]
      have hperm_cancel : ∀ (M : HighestSpinor.Array (n + 1)),
          (∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
              (((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
                M ((u ∘ π₁) ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) ((p ∘ π₂) ∘ σ)) =
          ∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
            M (u ∘ π₁) (p ∘ π₂) := by
        intro M
        have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
        calc
          (∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
              (((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
                M ((u ∘ π₁) ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) ((p ∘ π₂) ∘ σ))
            = (((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
                ∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
                  M ((u ∘ π₁) ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) ((p ∘ π₂) ∘ σ) := by
              simp_rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext π₂; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro σ _
              exact Finset.sum_comm
          _ = (((n + 1).factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
                ∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
                  M (u ∘ π₁) (p ∘ π₂) := by
              congr 1
              apply Finset.sum_congr rfl; intro σ _
              let e₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)) := Equiv.sumCongr σ (Equiv.refl (Fin 4))
              refine Fintype.sum_bijective (fun π₁ => π₁ * e₁)
                ⟨fun _ _ h => mul_right_cancel h, fun π₁ => ⟨π₁ * e₁⁻¹, by simp⟩⟩ _ _ ?_
              intro π₁
              refine Fintype.sum_bijective (fun π₂ => π₂ * σ)
                ⟨fun _ _ h => mul_right_cancel h, fun π₂ => ⟨π₂ * σ⁻¹, by simp⟩⟩ _ _ ?_
              intro π₂
              rfl
          _ = ∑ π₁ : Equiv.Perm (HighestSpinor.Slots (n + 1)), ∑ π₂ : Equiv.Perm (Fin (n + 1)),
                M (u ∘ π₁) (p ∘ π₂) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
      exact hperm_cancel _
  rw [havg_eq]

/-! ### Section 4: Factorial Cauchy bound and weight-`-6` Čech convergence -/

private theorem nmfr_residueMinusComp_eq_average
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (r a j : ℕ) (ha : a ≤ r) (hj : j ≤ r + 4) :
    residueMinusComp r (negMasslessFreeRecord ψ r) a j =
      HighestSpinor.average (negMasslessArray ψ r)
        (HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le hj⟩)
        (Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le ha⟩) := by
  unfold residueMinusComp negMasslessFreeRecord
  rw [dite_eq_left ⟨ha, hj⟩]
  unfold HighestSpinor.minusProjection
  have hcomm := Spinor.mixedComponent_comm ℂ r (r + 4)
    ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm
      (HighestSpinor.plusProjection (negMasslessArray ψ r)))
    ⟨a, Nat.lt_succ_of_le ha⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  rw [LinearEquiv.apply_symm_apply] at hcomm
  rw [← hcomm]
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [Spinor.mixedComponent_inverse]
  rfl

private theorem nmfr_factorial_and_cech
    (hEv : T_3_1_residue_component_ev_bounds)
    (hCorr : T_3_1_residue_correspondence)
    {ρ' : ℝ} (hρ' : 0 < ρ')
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hψ : ∀ B : Fin 4 → SpinIndex, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) ρ')) :
    ResidueFactorialMinus (negMasslessFreeRecord ψ) ∧
    ∃ δ ρc : ℝ, IsCechRep δ ρc (residueEncoderMinus (negMasslessFreeRecord ψ)) := by
  have hbound_B : ∀ B : Fin 4 → SpinIndex,
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
        ∀ (r : ℕ) (w : Fin r → Index),
          ‖iteratedFDeriv ℂ r (fun x => ψ x B) 0 (fun k => Pi.single (w k) (1 : ℂ))‖ ≤
            C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
    intro B
    obtain ⟨p, r_b, hp⟩ := hψ B 0 (mem_ball_self hρ')
    have hrad_pos : (0 : ENNReal) < p.radius := lt_of_lt_of_le hp.r_pos hp.r_le
    obtain ⟨Rnn, hRnn_pos, hRnn_lt⟩ : ∃ Rnn : NNReal, 0 < Rnn ∧ (Rnn : ENNReal) < p.radius := by
      rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hrad_pos with ⟨q, hq0, hqlt⟩
      exact ⟨q, ENNReal.coe_pos.mp hq0, hqlt⟩
    have hsum : Summable (fun n : ℕ => ‖p n‖ * (Rnn : ℝ) ^ n) :=
      p.summable_norm_mul_pow hRnn_lt
    obtain ⟨C₀, hC₀⟩ := hsum.tendsto_atTop_zero.bddAbove_range
    refine ⟨max C₀ 1, (Rnn : ℝ), lt_of_lt_of_le zero_lt_one (le_max_right _ _), hRnn_pos, ?_⟩
    intro r w
    rw [nmfr_iteratedFDeriv_eq_sum_perm hp.hasFPowerSeriesAt r]
    have hRpos : (0 : ℝ) < (Rnn : ℝ) ^ r := pow_pos hRnn_pos r
    have hpn : ‖p r‖ * (Rnn : ℝ) ^ r ≤ max C₀ 1 :=
      le_trans (hC₀ ⟨r, rfl⟩) (le_max_left _ _)
    have hpn' : ‖p r‖ ≤ max C₀ 1 * ((Rnn : ℝ) ^ r)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hRpos]; exact hpn
    calc
      ‖∑ σ : Equiv.Perm (Fin r), p r ((fun k => Pi.single (w k) (1 : ℂ)) ∘ σ)‖
        ≤ ∑ σ : Equiv.Perm (Fin r), ‖p r ((fun k => Pi.single (w k) (1 : ℂ)) ∘ σ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin r), ‖p r‖ * ∏ k : Fin r, ‖(Pi.single (w (σ k)) (1 : ℂ) : Point)‖ := by
          apply Finset.sum_le_sum; intro σ _
          exact ContinuousMultilinearMap.le_opNorm (p r) _
      _ = (r.factorial : ℝ) * ‖p r‖ := by
          simp only [nmfr_norm_pi_single, Finset.prod_const_one, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r.factorial : ℝ) * (max C₀ 1 * ((Rnn : ℝ) ^ r)⁻¹) :=
          mul_le_mul_of_nonneg_left hpn' (Nat.cast_nonneg _)
      _ = max C₀ 1 * (r.factorial : ℝ) * ((Rnn : ℝ) ^ r)⁻¹ := by ring
  choose CB RB hCB hRB hbdB using hbound_B
  have hne : (Finset.univ : Finset (Fin 4 → SpinIndex)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let C : ℝ := Finset.univ.sup' hne CB
  let R : ℝ := Finset.univ.inf' hne RB
  have hC_pos : 0 < C := lt_of_lt_of_le (hCB (fun _ => 0)) (Finset.le_sup' CB (Finset.mem_univ _))
  have hR_pos : 0 < R := (Finset.lt_inf'_iff hne).mpr fun B _ => hRB B
  have harr_bd : ∀ (r : ℕ) (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex),
      ‖negMasslessArray ψ r u p‖ ≤ C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
    intro r u p
    set B : Fin 4 → SpinIndex := fun i => u (Sum.inr i)
    have hCB_le : CB B ≤ C := Finset.le_sup' CB (Finset.mem_univ B)
    have hR_le : R ≤ RB B := Finset.inf'_le RB (Finset.mem_univ B)
    have hinv_le : (RB B ^ r)⁻¹ ≤ (R ^ r)⁻¹ :=
      inv_anti₀ (pow_pos hR_pos r) (pow_le_pow_left₀ (le_of_lt hR_pos) hR_le r)
    calc
      ‖negMasslessArray ψ r u p‖
        ≤ CB B * (r.factorial : ℝ) * (RB B ^ r)⁻¹ := hbdB B r (fun k => (p k, u (Sum.inl k)))
      _ ≤ C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hCB_le (Nat.cast_nonneg _)) hinv_le
            (inv_nonneg.mpr (pow_nonneg (le_of_lt (hRB B)) r)) (by positivity)
  have hfact : ResidueFactorialMinus (negMasslessFreeRecord ψ) := by
    refine ⟨4 * C, R / 2, by positivity, half_pos hR_pos, ?_⟩
    intro r
    have hcomp_bd : ∀ a j : ℕ, ‖residueMinusComp r (negMasslessFreeRecord ψ r) a j‖ ≤
        C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
      intro a j
      by_cases h : a ≤ r ∧ j ≤ r + 4
      · rw [nmfr_residueMinusComp_eq_average ψ r a j h.1 h.2]
        unfold HighestSpinor.average
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have hsum_le :
            ‖∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
              negMasslessArray ψ r ((HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le h.2⟩) ∘ σ)
                ((Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le h.1⟩) ∘ τ)‖ ≤
            ((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
          calc
            _ ≤ ∑ σ : Equiv.Perm (HighestSpinor.Slots r),
                  ‖∑ τ : Equiv.Perm (Fin r),
                    negMasslessArray ψ r ((HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le h.2⟩) ∘ σ)
                      ((Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le h.1⟩) ∘ τ)‖ := norm_sum_le _ _
            _ ≤ ∑ σ : Equiv.Perm (HighestSpinor.Slots r),
                  ∑ τ : Equiv.Perm (Fin r), (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
                apply Finset.sum_le_sum; intro σ _
                exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => harr_bd r _ _)
            _ = ((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
        have hn_pos : (0 : ℝ) < ((r + 4).factorial : ℝ) * (r.factorial : ℝ) :=
          mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        calc
          _ ≤ (((r + 4).factorial : ℝ) * (r.factorial : ℝ))⁻¹ *
                (((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hn_pos))
          _ = C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn_pos), one_mul]
      · simp only [residueMinusComp, dite_eq_right h, norm_zero]
        positivity
    have hev := (hEv.2 r (negMasslessFreeRecord ψ r)).2 (C * (r.factorial : ℝ) * (R ^ r)⁻¹) hcomp_bd
    have hpow : (2 : ℝ) ^ (r + 2) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) =
        4 * C * (r.factorial : ℝ) * ((R / 2) ^ r)⁻¹ := by
      rw [pow_add, div_pow, inv_div]
      ring
    linarith
  obtain ⟨δ, ρc, hrep, _⟩ := hCorr.2.2.2 (negMasslessFreeRecord ψ) hfact
  exact ⟨hfact, δ, ρc, hrep⟩

/-! ### Section 5: Cramer's rule matrix inverse analyticity and curved massless uniqueness -/

private theorem nmfr_matrix_inv_analyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : X → Matrix Index Index ℂ} {q₀ : X}
    (hM : ∀ i j : Index, AnalyticAt ℂ (fun q => M q i j) q₀)
    (hdet : (M q₀).det ≠ 0) :
    ∀ i j : Index, AnalyticAt ℂ (fun q => (M q)⁻¹ i j) q₀ := by
  have hdet_an : AnalyticAt ℂ (fun q => (M q).det) q₀ := by
    have hform : (fun z => (M z).det) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Index, M z (σ k) k := by
      funext z
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hform]
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => hM (σ k) k)
  have hadj_an : ∀ i j : Index, AnalyticAt ℂ (fun q => (M q).adjugate i j) q₀ := by
    intro i j
    have hform : (fun z => (M z).adjugate i j) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Index, (if σ k = j then (if k = i then (1 : ℂ) else 0) else M z (σ k) k) := by
      funext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      apply Finset.prod_congr rfl; intro k _
      by_cases h : σ k = j
      · subst h; simp [Matrix.updateRow_self, Pi.single_apply]
      · simp [h]
    rw [hform]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => ?_)
    by_cases h : σ k = j
    · simp [h, analyticAt_const]
    · simp only [h, ↓reduceIte]; exact hM (σ k) k
  intro i j
  have hinv_eq : (fun z => (M z)⁻¹ i j) = fun z => (M z).det⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_an.inv hdet).fun_mul (hadj_an i j)

private theorem nmfr_massless_uniqueness
    {Λ : ℂ} {g : MetricField} {ρ ρ' : ℝ} {E : Point → Matrix Index Index ℂ}
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hρ' : 0 < ρ') (_hρ'_le : ρ' ≤ ρ)
    (hψ : IsNegMasslessOn g E ρ' ψ)
    (hzero : ∀ r : ℕ, negMasslessFreeRecord ψ r = 0) :
    ∀ x ∈ ball (0 : Point) ρ', ∀ B : Fin 4 → SpinIndex, ψ x B = 0 := by
  have hall : ∀ r : ℕ, ∀ B : Fin 4 → SpinIndex, iteratedFDeriv ℂ r (fun x => ψ x B) 0 = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have hComp : HighestSpinor.Compatible r (negMasslessArray ψ r) := by
        apply HighestCurvature.spinor_compatible_of_first_trace
        · intro τ u p
          unfold negMasslessArray
          have hev : (fun x => ψ x (fun i => u (Sum.inr (τ i)))) =ᶠ[𝓝 (0 : Point)]
              fun x => ψ x (fun i => u (Sum.inr i)) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ')) fun x hx =>
              hψ.2.2.1 x hx (fun i => u (Sum.inr i)) τ
          have h1 := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ =>
              M (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ)))
            (hev.iteratedFDeriv ℂ r).eq_of_nhds
          simpa [Function.comp_def] using h1
        · intro σ u p
          unfold negMasslessArray
          simpa [Function.comp_def] using
            nmfr_iteratedFDeriv_perm (hψ.2.1 (fun i => u (Sum.inr i)) 0 (mem_ball_self hρ')) r σ
              (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))
        · intro i u p
          cases r with
          | zero => exact Fin.elim0 i
          | succ m =>
            let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
            have hswap_arr : ∀ (u' : HighestSpinor.Slots (m + 1) → SpinIndex),
                negMasslessArray ψ (m + 1) u' p =
                  negMasslessArray ψ (m + 1) (u' ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) := by
              intro u'
              unfold negMasslessArray
              simpa [Function.comp_def] using
                (nmfr_iteratedFDeriv_perm (hψ.2.1 (fun k => u' (Sum.inr k)) 0 (mem_ball_self hρ'))
                  (m + 1) σ (fun k => Pi.single (p k, u' (Sum.inl k)) (1 : ℂ))).symm
            rw [Spinor.alternatingTrace_eq]
            set A : SpinIndex := p i
            set B_rest : Fin 3 → SpinIndex := fun j => u (Sum.inr j.succ)
            set v_init : Fin m → Point :=
              fun j => Pi.single (p (σ (Fin.castSucc j)), u (Sum.inl (σ (Fin.castSucc j)))) (1 : ℂ)
            have hdiv_zero : (fun x => e1MasslessDiv g E ψ x A B_rest) =ᶠ[𝓝 (0 : Point)] 0 :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ')) fun x hx =>
                hψ.2.2.2 x hx A B_rest
            have h0_it : iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B_rest) 0 v_init = 0 := by
              rw [(hdiv_zero.iteratedFDeriv ℂ m).eq_of_nhds]
              simp
            have hgx0 := hg.2.2 0 (mem_ball_self hg.1)
            have hEx0 := hE.2 0 (mem_ball_self hg.1)
            have hE_an : ∀ p q : Index, AnalyticAt ℂ (fun y => E y p q) 0 := hEx0.1
            have hEinv_an : ∀ p q : Index, AnalyticAt ℂ (fun y => (E y)⁻¹ p q) 0 :=
              nmfr_matrix_inv_analyticAt hEx0.1 (nmfr_frame_det_ne_zero hEx0.2.1)
            have hginv_an : ∀ p q : Index,
                AnalyticAt ℂ (fun y => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y p q) 0 :=
              nmfr_matrix_inv_analyticAt hgx0.1 hgx0.2.1
            have hconn_an : ∀ a₁ b₁ c₁ : Index,
                AnalyticAt ℂ (fun y => connection g
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a₁ b₁ c₁) 0 := by
              intro a₁ b₁ c₁
              unfold connection CoordinateCurvature.lowerConnection metricFirst
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.analyticAt_fun_sum _ fun k _ => (hginv_an c₁ k).fun_mul ?_
              have hcp (i₁ j₁ k₁ : Index) : AnalyticAt ℂ (fun y => coordPartial i₁ (fun z => g z j₁ k₁) y) 0 := by
                have hev : (fun y => coordPartial i₁ (fun z => g z j₁ k₁) y) =ᶠ[𝓝 (0 : Point)]
                    fun y => fderiv ℂ (fun z => g z j₁ k₁) y (Pi.single i₁ (1 : ℂ)) :=
                  (hgx0.1 j₁ k₁).eventually_analyticAt.mono fun y hy =>
                    ActualSpinTaylor.coordPartial_eq_fderiv _ y hy.differentiableAt i₁
                exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i₁ (1 : ℂ) : Point)).analyticAt _).comp
                  (hgx0.1 j₁ k₁).fderiv).congr hev.symm
              exact (((hcp a₁ b₁ k).fun_add (hcp b₁ a₁ k)).fun_sub (hcp k a₁ b₁)).div analyticAt_const (by norm_num)
            have hBm_an : ∀ (A' : SpinIndex) (p' q' : SpinIndex),
                AnalyticAt ℂ (fun y => e1PrimedSpinConnDir g E y (e1FrameVec E y A A') p' q') 0 := by
              intro A' p' q'
              unfold e1PrimedSpinConnDir e1PrimedSpinConn SpinConnectionAlgebra.beta
              simp only [Matrix.sum_apply]
              refine Finset.analyticAt_fun_sum _ fun m _ => ?_
              have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' m) 0 := by
                unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an m k).fun_mul analyticAt_const
              refine hv_an.fun_mul (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun c _ => ?_))
              unfold e1FrameConnMatrix
              simp only [Matrix.mul_apply, Matrix.add_apply]
              refine Finset.analyticAt_fun_sum _ fun k _ => (hEinv_an (c, p') k).fun_mul ?_
              have hdE_an : AnalyticAt ℂ (fun y => ActualMatrixGaugeCurvature.matrixPartial m E y k (c, q')) 0 := by
                have hev : (fun y => coordPartial m (fun z => E z k (c, q')) y) =ᶠ[𝓝 (0 : Point)]
                    fun y => fderiv ℂ (fun z => E z k (c, q')) y (Pi.single m (1 : ℂ)) :=
                  (hE_an k (c, q')).eventually_analyticAt.mono fun y hy =>
                    ActualSpinTaylor.coordPartial_eq_fderiv _ y hy.differentiableAt m
                exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : Point)).analyticAt _).comp
                  (hE_an k (c, q')).fderiv).congr hev.symm
              refine hdE_an.fun_add (Finset.analyticAt_fun_sum _ fun r' _ => ?_)
              exact (hconn_an m r' k).fun_mul (hE_an r' (c, q'))
            have hcov_eval : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
                iteratedFDeriv ℂ m (fun x => e1FrameCovDeriv g E ψ x A A' B') 0 v_init =
                iteratedFDeriv ℂ (m + 1) (fun x => ψ x B') 0
                  (Fin.snoc v_init (Pi.single (A, A') (1 : ℂ))) := by
              intro A' B'
              have hψB_an : AnalyticAt ℂ (fun x => ψ x B') 0 := hψ.2.1 B' 0 (mem_ball_self hρ')
              have hterm1 : (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) =
                  fun x => ∑ idx : Index, (e1FrameVec E x A A' idx) *
                    fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ)) := by
                funext x
                have hvx : e1FrameVec E x A A' =
                    ∑ idx : Index, (e1FrameVec E x A A' idx) • (Pi.single idx (1 : ℂ) : Point) := by
                  ext j; simp [Pi.single_apply]
                conv_lhs => rw [hvx]
                rw [map_sum]
                apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
              have h1_cd : ContDiffAt ℂ m (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) 0 := by
                rw [hterm1]
                refine (Finset.analyticAt_fun_sum _ fun idx _ => ?_).contDiffAt.of_le le_top
                have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
                  unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                  exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
                exact hv_an.fun_mul
                  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv)
              have h2_cd : ContDiffAt ℂ m (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
                  e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                    ψ x (Function.update B' k C')) 0 := by
                refine (Finset.analyticAt_fun_sum _ fun k _ =>
                  Finset.analyticAt_fun_sum _ fun C' _ =>
                    (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hρ'))).contDiffAt.of_le le_top
              unfold e1FrameCovDeriv
              rw [nmfr_iteratedFDeriv_fun_sub_apply h1_cd h2_cd]
              have h2_zero : iteratedFDeriv ℂ m (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
                  e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                    ψ x (Function.update B' k C')) 0 v_init = 0 := by
                rw [iteratedFDeriv_fun_sum_apply (fun k _ =>
                  (Finset.analyticAt_fun_sum _ fun C' _ =>
                    (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hρ'))).contDiffAt.of_le le_top),
                  sum_apply]
                apply Finset.sum_eq_zero; intro k _
                rw [iteratedFDeriv_fun_sum_apply (fun C' _ =>
                  ((hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hρ'))).contDiffAt.of_le le_top),
                  sum_apply]
                apply Finset.sum_eq_zero; intro C' _
                rw [nmfr_iteratedFDeriv_mul_zero_of_le m _ _ (hBm_an A' C' (B' k))
                  (hψ.2.1 _ 0 (mem_ball_self hρ'))
                  (fun j hj => ih j (Nat.lt_succ_of_le hj) _)]
                rfl
              rw [h2_zero, sub_zero, hterm1]
              rw [iteratedFDeriv_fun_sum_apply (fun idx _ => by
                have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
                  unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                  exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
                exact (hv_an.fun_mul (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp
                  hψB_an.fderiv)).contDiffAt.of_le le_top),
                sum_apply]
              have hterm_top : ∀ idx : Index,
                  iteratedFDeriv ℂ m (fun x => e1FrameVec E x A A' idx *
                    fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ))) 0 v_init =
                  e1FrameVec E 0 A A' idx *
                    iteratedFDeriv ℂ (m + 1) (fun y => ψ y B') 0
                      (Fin.snoc v_init (Pi.single idx (1 : ℂ))) := by
                intro idx
                have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
                  unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                  exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
                have hfb_an : AnalyticAt ℂ (fun y => fderiv ℂ (fun z => ψ z B') y (Pi.single idx (1 : ℂ))) 0 :=
                  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv
                have hfb_lt : ∀ k < m, iteratedFDeriv ℂ k
                    (fun y => fderiv ℂ (fun z => ψ z B') y (Pi.single idx (1 : ℂ))) 0 = 0 := by
                  intro k hk
                  ext w'
                  have hs := nmfr_iteratedFDeriv_succ_right_eval hψB_an k (Fin.snoc w' (Pi.single idx (1 : ℂ)))
                  simp only [Fin.snoc_last, Fin.init_snoc] at hs
                  rw [← hs, ih (k + 1) (Nat.succ_lt_succ hk) B']
                  rfl
                rw [nmfr_iteratedFDeriv_mul_top m _ _ hv_an hfb_an hfb_lt v_init]
                have hs := nmfr_iteratedFDeriv_succ_right_eval hψB_an m (Fin.snoc v_init (Pi.single idx (1 : ℂ)))
                simp only [Fin.snoc_last, Fin.init_snoc] at hs
                rw [hs]
              simp_rw [hterm_top]
              have hv0 : ∀ idx : Index, e1FrameVec E 0 A A' idx = if idx = (A, A') then 1 else 0 := by
                intro idx
                unfold e1FrameVec
                rw [hE.1, Matrix.one_mulVec, Pi.single_apply]
              simp_rw [hv0]
              simp
            have hcov_cd : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
                ContDiffAt ℂ m (fun x => e1FrameCovDeriv g E ψ x A A' B') 0 := by
              intro A' B'
              have hψB_an : AnalyticAt ℂ (fun x => ψ x B') 0 := hψ.2.1 B' 0 (mem_ball_self hρ')
              unfold e1FrameCovDeriv
              have h1 : AnalyticAt ℂ (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) 0 := by
                have heq : (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) =
                    fun x => ∑ idx : Index, e1FrameVec E x A A' idx *
                      fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ)) := by
                  funext x
                  have hvx : e1FrameVec E x A A' =
                      ∑ idx : Index, e1FrameVec E x A A' idx • (Pi.single idx (1 : ℂ) : Point) := by
                    ext j; simp [Pi.single_apply]
                  conv_lhs => rw [hvx]
                  rw [map_sum]; apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
                rw [heq]
                refine Finset.analyticAt_fun_sum _ fun idx _ => ?_
                have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
                  unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                  exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
                exact hv_an.fun_mul
                  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv)
              have h2 : AnalyticAt ℂ (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
                  e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                    ψ x (Function.update B' k C')) 0 :=
                Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun C' _ =>
                  (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hρ'))
              exact (h1.fun_sub h2).contDiffAt.of_le le_top
            unfold e1MasslessDiv at h0_it
            rw [nmfr_iteratedFDeriv_fun_sub_apply (hcov_cd 1 (Matrix.vecCons 0 B_rest))
              (hcov_cd 0 (Matrix.vecCons 1 B_rest)), hcov_eval, hcov_eval] at h0_it
            have hmatch : ∀ (a b : SpinIndex),
                negMasslessArray ψ (m + 1)
                  (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) p =
                iteratedFDeriv ℂ (m + 1) (fun x => ψ x (Matrix.vecCons b B_rest)) 0
                  (Fin.snoc v_init (Pi.single (A, a) (1 : ℂ))) := by
              intro a b
              rw [hswap_arr]
              unfold negMasslessArray
              have hfn : (fun k : Fin 4 =>
                  ((Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) ∘
                    Equiv.sumCongr σ (Equiv.refl (Fin 4))) (Sum.inr k)) =
                  Matrix.vecCons b B_rest := by
                funext k; refine Fin.cases ?_ ?_ k
                · simp [Function.update]
                · intro j; simp [Function.update, B_rest]
              have hvec : (fun k : Fin (m + 1) =>
                  (Pi.single ((p ∘ σ) k,
                    ((Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) ∘
                      Equiv.sumCongr σ (Equiv.refl (Fin 4))) (Sum.inl k)) (1 : ℂ) : Point)) =
                  Fin.snoc v_init (Pi.single (A, a) (1 : ℂ)) := by
                funext k
                refine Fin.lastCases ?_ ?_ k
                · simp [σ, A, Function.update]
                · intro j
                  have hne : σ (Fin.castSucc j) ≠ i := by
                    intro heq
                    have : Fin.castSucc j = Fin.last m := by
                      apply σ.injective; rw [heq]; simp [σ]
                    exact Fin.castSucc_ne_last j this
                  simp [v_init, Fin.snoc_castSucc, Function.update_of_ne hne]
              rw [hfn, hvec]
            rw [hmatch 0 1, hmatch 1 0]
            linear_combination h0_it
      have havg_eq : HighestSpinor.average (negMasslessArray ψ r) = negMasslessArray ψ r :=
        HighestSpinor.average_eq hComp
      have hplus_zero : HighestSpinor.plusProjection (negMasslessArray ψ r) = 0 := by
        have hm := hzero r
        unfold negMasslessFreeRecord HighestSpinor.minusProjection at hm
        exact (TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm.injective
          (hm.trans (map_zero _).symm)
      have harr_zero : negMasslessArray ψ r = 0 := by
        rw [← havg_eq, ← HighestSpinor.ofInput_plusProjection, hplus_zero]
        funext u p; simp [HighestSpinor.ofInput]
      intro B
      apply nmfr_iteratedFDeriv_eq_zero_of_basis
      intro w
      have h := congrFun (congrFun harr_zero (Sum.elim (fun k => (w k).2) B)) (fun k => (w k).1)
      simpa [negMasslessArray] using h
  intro x hx B
  have hev_zero : (fun y => ψ y B) =ᶠ[𝓝 (0 : Point)] 0 := by
    obtain ⟨p, r₀, hp⟩ := hψ.2.1 B 0 (mem_ball_self hρ')
    have hdiag_zero : ∀ n : ℕ, ∀ y : Point, p n (fun _ => y) = 0 := by
      intro n y
      have hd := nmfr_iteratedFDeriv_eq_sum_perm hp.hasFPowerSeriesAt n (fun _ => y)
      rw [hall n B, zero_apply] at hd
      simp only [Function.comp_def, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul] at hd
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact (mul_eq_zero.mp hd.symm).resolve_left hfac
    filter_upwards [Metric.eball_mem_nhds (0 : Point) hp.r_pos] with y hy
    have hsum := hp.hasSum (by simpa [Metric.mem_eball] using hy)
    have hz : (fun n : ℕ => p n (fun _ => y)) = 0 := funext fun n => hdiag_zero n y
    rw [hz] at hsum
    simpa using hsum.unique hasSum_zero
  exact (hψ.2.1 B).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : Point) ρ').isPreconnected (mem_ball_self hρ') hev_zero hx

/-! ### Section 6: 1-Parameter linearization -/

private theorem nmfr_joint_coordPartial {R_t ρ : ℝ} {F : ℂ × Point → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ)) (m : Index) :
    AnalyticOnNhd ℂ (fun q : ℂ × Point => coordPartial m (fun y => F (q.1, y)) q.2)
      (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ) := by
  intro q hq
  have hopen : IsOpen (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ) := isOpen_ball.prod isOpen_ball
  have hev : (fun z : ℂ × Point => coordPartial m (fun y => F (z.1, y)) z.2) =ᶠ[𝓝 q]
      fun z => fderiv ℂ F z ((0 : ℂ), Pi.single m (1 : ℂ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hq) fun z hz => by
      have hFz : AnalyticAt ℂ F z := hF z hz
      have hsh : HasDerivAt (shift z.2 m) (Pi.single m (1 : ℂ)) 0 := by
        have heq : shift z.2 m = fun s : ℂ => z.2 + s • (Pi.single m (1 : ℂ) : Point) := by
          funext s j; by_cases hj : j = m
          · subst hj; simp [shift]
          · simp [shift, hj]
        rw [heq]
        have h1 := (hasDerivAt_const (0 : ℂ) z.2).fun_add
          ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single m (1 : ℂ) : Point))
        simpa using h1
      have hline : HasDerivAt (fun s : ℂ => (z.1, shift z.2 m s)) ((0 : ℂ), Pi.single m (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℂ) z.1).prodMk hsh
      have hFz' : HasFDerivAt F (fderiv ℂ F z) (z.1, shift z.2 m 0) := by
        rw [shift_zero]; exact hFz.differentiableAt.hasFDerivAt
      have hcomp := hFz'.comp_hasDerivAt (0 : ℂ) hline
      change deriv (F ∘ fun s : ℂ => (z.1, shift z.2 m s)) 0 = _
      exact hcomp.deriv
  exact (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single m (1 : ℂ) : Point))).analyticAt _).comp
    (hF q hq).fderiv).congr hev.symm

private theorem nmfr_linearization
    (hTaylor : T_7_2_framed_curvature_taylor)
    {Λ : ℂ} {R_t ρ : ℝ} {g : ℂ → MetricField} {E : ℂ → Point → Matrix Index Index ℂ}
    (hRt : 0 < R_t) (hρ : 0 < ρ)
    (hg_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => g q.1 q.2 i j)
      (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ))
    (hE_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => E q.1 q.2 i j)
      (ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ))
    (hME : ∀ t ∈ ball (0 : ℂ) R_t, IsMarkedNormalEinsteinOn Λ (g t) ρ ∧ IsRadialFrameOn (g t) ρ (E t))
    (hΨ0 : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ (g 0) (E 0) x A B C D = 0) :
    IsNegMasslessOn (g 0) (E 0) ρ (linearizedNegWeyl Λ g E) ∧
    ∀ (r : ℕ) (a : Fin (r + 1)) (j : Fin ((r + 4) + 1)),
      Spinor.mixedComponent ℂ r (r + 4) a j (negMasslessFreeRecord (linearizedNegWeyl Λ g E) r) =
        deriv (fun t : ℂ => Spinor.mixedComponent ℂ r (r + 4) a j (germMinusRecord Λ (g t) r)) 0 := by
  set Ω : Set (ℂ × Point) := ball (0 : ℂ) R_t ×ˢ ball (0 : Point) ρ
  have hginv_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point =>
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g q.1) q.2 i j) Ω := fun i j q hq =>
    nmfr_matrix_inv_analyticAt (fun p r => hg_an p r q hq) ((hME q.1 hq.1).1.2.2 q.2 hq.2).2.1 i j
  have hEinv_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => (E q.1 q.2)⁻¹ i j) Ω :=
    fun i j q hq =>
      nmfr_matrix_inv_analyticAt (fun p r => hE_an p r q hq)
        (nmfr_frame_det_ne_zero ((hME q.1 hq.1).2.2 q.2 hq.2).2.1) i j
  have hconn_an : ∀ a₁ b₁ c₁ : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point =>
      connection (g q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g q.1)) q.2 a₁ b₁ c₁) Ω := by
    intro a₁ b₁ c₁
    have hmf (i₁ j₁ k₁ : Index) : AnalyticOnNhd ℂ (fun q : ℂ × Point => metricFirst (g q.1) q.2 i₁ j₁ k₁) Ω :=
      nmfr_joint_coordPartial (hg_an j₁ k₁) i₁
    intro q hq
    unfold connection CoordinateCurvature.lowerConnection
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun k _ => (hginv_an c₁ k q hq).fun_mul ?_
    exact (((hmf a₁ b₁ k q hq).fun_add (hmf b₁ a₁ k q hq)).fun_sub (hmf k a₁ b₁ q hq)).div
      analyticAt_const (by norm_num)
  have hR0_an : ∀ a b c d : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point =>
      ActualFullRiemannJets.riemannJet (g q.1) 0 q.2 (Sum.elim Fin.elim0 ![a, b, c, d])) Ω := by
    intro a b c d q hq
    change AnalyticAt ℂ (fun z : ℂ × Point =>
      curvature (g z.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g z.1)) z.2 a b c d) q
    unfold curvature raisedCurvature
    refine Finset.analyticAt_fun_sum _ fun m _ => (hg_an d m q hq).fun_mul ?_
    refine (((nmfr_joint_coordPartial (hconn_an b c m) a q hq).fun_sub
      (nmfr_joint_coordPartial (hconn_an a c m) b q hq)).fun_add ?_)
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      ((hconn_an a n m q hq).fun_mul (hconn_an b c n q hq)).fun_sub
        ((hconn_an b n m q hq).fun_mul (hconn_an a c n q hq))
  have hΨ_an : ∀ B : Fin 4 → SpinIndex, AnalyticOnNhd ℂ (fun q : ℂ × Point =>
      negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B 0) (B 1) (B 2) (B 3)) Ω := by
    intro B q hq
    unfold negativeWeylSpinor OrderZeroCurvature.readMinus OrderZeroCurvature.weylPart framedCurvature
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun a' _ =>
      Finset.analyticAt_fun_sum _ fun b' _ => Finset.analyticAt_fun_sum _ fun c' _ =>
      Finset.analyticAt_fun_sum _ fun d' _ => analyticAt_const.fun_mul ?_)
    refine AnalyticAt.fun_sub ?_ analyticAt_const
    exact Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q' _ =>
      Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun s _ =>
        ((((hR0_an p q' r s q hq).fun_mul (hE_an p _ q hq)).fun_mul (hE_an q' _ q hq)).fun_mul
          (hE_an r _ q hq)).fun_mul (hE_an s _ q hq)
  have hBm_an : ∀ (A A' p' q' : SpinIndex), AnalyticOnNhd ℂ (fun q : ℂ × Point =>
      e1PrimedSpinConnDir (g q.1) (E q.1) q.2 (e1FrameVec (E q.1) q.2 A A') p' q') Ω := by
    intro A A' p' q' q hq
    unfold e1PrimedSpinConnDir e1PrimedSpinConn SpinConnectionAlgebra.beta e1FrameConnMatrix
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.add_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => ?_
    have hv_an : AnalyticAt ℂ (fun z : ℂ × Point => e1FrameVec (E z.1) z.2 A A' m) q := by
      unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an m k q hq).fun_mul analyticAt_const
    refine hv_an.fun_mul (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun c _ =>
      Finset.analyticAt_fun_sum _ fun k _ => (hEinv_an (c, p') k q hq).fun_mul ?_))
    refine (nmfr_joint_coordPartial (hE_an k (c, q')) m q hq).fun_add
      (Finset.analyticAt_fun_sum _ fun r' _ => ?_)
    exact (hconn_an m r' k q hq).fun_mul (hE_an r' (c, q') q hq)
  have hlin_eq : ∀ B : Fin 4 → SpinIndex, ∀ x ∈ ball (0 : Point) ρ,
      linearizedNegWeyl Λ g E x B =
        fderiv ℂ (fun q : ℂ × Point => negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B 0) (B 1) (B 2) (B 3))
          (0, x) ((1 : ℂ), (0 : Point)) := by
    intro B x hx
    have hq := hΨ_an B (0, x) ⟨mem_ball_self hRt, hx⟩
    have hd : HasDerivAt (fun t : ℂ => (t, x)) ((1 : ℂ), (0 : Point)) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) x)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd).deriv
  have hmassless : IsNegMasslessOn (g 0) (E 0) ρ (linearizedNegWeyl Λ g E) := by
    refine ⟨hρ, ?_, ?_, ?_⟩
    · intro B x hx
      have hev : (fun y => linearizedNegWeyl Λ g E y B) =ᶠ[𝓝 x]
          fun y => fderiv ℂ (fun q : ℂ × Point =>
            negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B 0) (B 1) (B 2) (B 3))
            (0, y) ((1 : ℂ), (0 : Point)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hlin_eq B y hy
      have hfd_an : AnalyticAt ℂ (fun y : Point =>
          fderiv ℂ (fun q : ℂ × Point =>
            negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B 0) (B 1) (B 2) (B 3))
            (0, y) ((1 : ℂ), (0 : Point))) x :=
        (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : Point))).analyticAt _).comp
          ((hΨ_an B (0, x) ⟨mem_ball_self hRt, hx⟩).fderiv)).comp_of_eq
            (analyticAt_const.prod analyticAt_id) rfl
      exact hfd_an.congr hev.symm
    · intro x hx B σ
      unfold linearizedNegWeyl
      have hev : (fun t : ℂ => negativeWeylSpinor Λ (g t) (E t) x (B (σ 0)) (B (σ 1)) (B (σ 2)) (B (σ 3))) =ᶠ[𝓝 (0 : ℂ)]
          fun t => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) fun t ht =>
          (nmfr_negativeWeyl_isNegMassless (hME t ht).1 (hME t ht).2).2.2.1 x hx B σ
      exact hev.deriv_eq
    · intro x hx A B
      have hdiv_t : (fun t : ℂ => e1MasslessDiv (g t) (E t)
          (fun y C => negativeWeylSpinor Λ (g t) (E t) y (C 0) (C 1) (C 2) (C 3)) x A B) =ᶠ[𝓝 (0 : ℂ)] 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) fun t ht =>
          (nmfr_negativeWeyl_isNegMassless (hME t ht).1 (hME t ht).2).2.2.2 x hx A B
      have hder_zero : deriv (fun t : ℂ => e1MasslessDiv (g t) (E t)
          (fun y C => negativeWeylSpinor Λ (g t) (E t) y (C 0) (C 1) (C 2) (C 3)) x A B) 0 = 0 := by
        rw [hdiv_t.deriv_eq]; simp
      have hcov_deriv : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
          HasDerivAt (fun t : ℂ => e1FrameCovDeriv (g t) (E t)
            (fun y C => negativeWeylSpinor Λ (g t) (E t) y (C 0) (C 1) (C 2) (C 3)) x A A' B')
            (e1FrameCovDeriv (g 0) (E 0) (linearizedNegWeyl Λ g E) x A A' B') 0 := by
        intro A' B'
        set F : ℂ × Point → ℂ := fun q =>
          negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B' 0) (B' 1) (B' 2) (B' 3)
        have hF_an : AnalyticOnNhd ℂ F Ω := hΨ_an B'
        have hF0_eq : ∀ y ∈ ball (0 : Point) ρ, F (0, y) = 0 :=
          fun y hy => hΨ0 y hy (B' 0) (B' 1) (B' 2) (B' 3)
        have hdF0_x : ∀ w : Point, fderiv ℂ (fun y => F (0, y)) x w = 0 := by
          intro w
          have hev : (fun y => F (0, y)) =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hF0_eq y hy
          rw [hev.fderiv_eq (𝕜 := ℂ)]; simp
        have hterm1 : HasDerivAt
            (fun t : ℂ => fderiv ℂ (fun y => F (t, y)) x (e1FrameVec (E t) x A A'))
            (fderiv ℂ (fun y => linearizedNegWeyl Λ g E y B') x (e1FrameVec (E 0) x A A')) 0 := by
          have hexp : ∀ t : ℂ, fderiv ℂ (fun y => F (t, y)) x (e1FrameVec (E t) x A A') =
              ∑ idx : Index, (e1FrameVec (E t) x A A' idx) *
                fderiv ℂ (fun y => F (t, y)) x (Pi.single idx (1 : ℂ)) := by
            intro t
            have hv : e1FrameVec (E t) x A A' =
                ∑ idx : Index, (e1FrameVec (E t) x A A' idx) • (Pi.single idx (1 : ℂ) : Point) := by
              ext j; simp [Pi.single_apply]
            conv_lhs => rw [hv]
            rw [map_sum]; apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
          have hexp0 : fderiv ℂ (fun y => linearizedNegWeyl Λ g E y B') x (e1FrameVec (E 0) x A A') =
              ∑ idx : Index, (e1FrameVec (E 0) x A A' idx) *
                fderiv ℂ (fun y => linearizedNegWeyl Λ g E y B') x (Pi.single idx (1 : ℂ)) := by
            have hv : e1FrameVec (E 0) x A A' =
                ∑ idx : Index, (e1FrameVec (E 0) x A A' idx) • (Pi.single idx (1 : ℂ) : Point) := by
              ext j; simp [Pi.single_apply]
            conv_lhs => rw [hv]
            rw [map_sum]; apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
          simp_rw [hexp, hexp0]
          refine HasDerivAt.fun_sum fun idx _ => ?_
          have hv_d : DifferentiableAt ℂ (fun t : ℂ => e1FrameVec (E t) x A A' idx) 0 := by
            have han : AnalyticAt ℂ (fun t : ℂ => e1FrameVec (E t) x A A' idx) 0 := by
              unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
              refine Finset.analyticAt_fun_sum _ fun k _ => ?_
              exact ((hE_an idx k (0, x) ⟨mem_ball_self hRt, hx⟩).comp_of_eq
                (analyticAt_id.prod analyticAt_const) rfl).fun_mul analyticAt_const
            exact han.differentiableAt
          have hfx_d : HasDerivAt (fun t : ℂ => fderiv ℂ (fun y => F (t, y)) x (Pi.single idx (1 : ℂ)))
              (fderiv ℂ (fun y => linearizedNegWeyl Λ g E y B') x (Pi.single idx (1 : ℂ))) 0 := by
            have hF0x : AnalyticAt ℂ F (0, x) := hF_an (0, x) ⟨mem_ball_self hRt, hx⟩
            have hsw : HasDerivAt (fun t : ℂ => fderiv ℂ F (t, x) ((0 : ℂ), Pi.single idx (1 : ℂ)))
                (iteratedFDeriv ℂ 2 F (0, x) ![((1 : ℂ), (0 : Point)), ((0 : ℂ), Pi.single idx (1 : ℂ))]) 0 := by
              let ev : ((ℂ × Point) →L[ℂ] ℂ) →L[ℂ] ℂ :=
                ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single idx (1 : ℂ) : Point))
              have hd_ev : HasFDerivAt (fun q => ev (fderiv ℂ F q))
                  (ev.comp (fderiv ℂ (fderiv ℂ F) (0, x))) (0, x) :=
                ev.hasFDerivAt.comp (0, x) hF0x.fderiv.differentiableAt.hasFDerivAt
              have hd_lin : HasDerivAt (fun t : ℂ => (t, x)) ((1 : ℂ), (0 : Point)) 0 :=
                (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) x)
              have hcomp := hd_ev.comp_hasDerivAt (0 : ℂ) hd_lin
              refine hcomp.congr_deriv ?_
              simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
              rw [iteratedFDeriv_two_apply]
              rfl
            have hev_t : (fun t : ℂ => fderiv ℂ (fun y => F (t, y)) x (Pi.single idx (1 : ℂ))) =ᶠ[𝓝 (0 : ℂ)]
                fun t => fderiv ℂ F (t, x) ((0 : ℂ), Pi.single idx (1 : ℂ)) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) fun t ht => by
                dsimp only
                have hFtx := hF_an (t, x) ⟨ht, hx⟩
                have hd : HasFDerivAt (fun y => F (t, y))
                    ((fderiv ℂ F (t, x)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ Point))) x :=
                  hFtx.differentiableAt.hasFDerivAt.comp x
                    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
                rw [hd.fderiv]
                simp
            have heq_rhs : fderiv ℂ (fun y => linearizedNegWeyl Λ g E y B') x (Pi.single idx (1 : ℂ)) =
                iteratedFDeriv ℂ 2 F (0, x) ![((1 : ℂ), (0 : Point)), ((0 : ℂ), Pi.single idx (1 : ℂ))] := by
              have hev_y : (fun y => linearizedNegWeyl Λ g E y B') =ᶠ[𝓝 x]
                  fun y => fderiv ℂ F (0, y) ((1 : ℂ), (0 : Point)) :=
                Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hlin_eq B' y hy
              rw [hev_y.fderiv_eq (𝕜 := ℂ)]
              let ev1 : ((ℂ × Point) →L[ℂ] ℂ) →L[ℂ] ℂ :=
                ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : Point))
              have hcomp : HasFDerivAt (fun y => fderiv ℂ F (0, y) ((1 : ℂ), (0 : Point)))
                  ((ev1.comp (fderiv ℂ (fderiv ℂ F) (0, x))).comp
                    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ Point))) x :=
                (ev1.hasFDerivAt.comp (0, x) hF0x.fderiv.differentiableAt.hasFDerivAt).comp
                  x ((hasFDerivAt_const (0 : ℂ) x).prodMk (hasFDerivAt_id x))
              rw [hcomp.fderiv]
              simp only [ev1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
                ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply]
              have h2 := nmfr_iteratedFDeriv_perm hF0x 2 (Equiv.swap 0 1)
                ![((1 : ℂ), (0 : Point)), ((0 : ℂ), Pi.single idx (1 : ℂ))]
              rw [← h2, iteratedFDeriv_two_apply]
              rfl
            rw [heq_rhs]
            exact hsw.congr_of_eventuallyEq hev_t
          have hmul := hv_d.hasDerivAt.mul hfx_d
          refine hmul.congr_deriv ?_
          rw [hdF0_x (Pi.single idx (1 : ℂ))]
          ring
        have hterm2 : HasDerivAt
            (fun t : ℂ => ∑ k : Fin 4, ∑ C' : SpinIndex,
              e1PrimedSpinConnDir (g t) (E t) x (e1FrameVec (E t) x A A') C' (B' k) *
                negativeWeylSpinor Λ (g t) (E t) x
                  (Function.update B' k C' 0) (Function.update B' k C' 1)
                  (Function.update B' k C' 2) (Function.update B' k C' 3))
            (∑ k : Fin 4, ∑ C' : SpinIndex,
              e1PrimedSpinConnDir (g 0) (E 0) x (e1FrameVec (E 0) x A A') C' (B' k) *
                linearizedNegWeyl Λ g E x (Function.update B' k C')) 0 := by
          refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun C' _ => ?_
          have hB_d : DifferentiableAt ℂ (fun t : ℂ =>
              e1PrimedSpinConnDir (g t) (E t) x (e1FrameVec (E t) x A A') C' (B' k)) 0 :=
            ((hBm_an A A' C' (B' k) (0, x) ⟨mem_ball_self hRt, hx⟩).comp_of_eq
              (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
          have hΨ_d : HasDerivAt (fun t : ℂ =>
              negativeWeylSpinor Λ (g t) (E t) x
                (Function.update B' k C' 0) (Function.update B' k C' 1)
                (Function.update B' k C' 2) (Function.update B' k C' 3))
              (linearizedNegWeyl Λ g E x (Function.update B' k C')) 0 :=
            ((hΨ_an (Function.update B' k C') (0, x) ⟨mem_ball_self hRt, hx⟩).comp_of_eq
              (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.hasDerivAt
          have hmul := hB_d.hasDerivAt.mul hΨ_d
          refine hmul.congr_deriv ?_
          rw [hΨ0 x hx]
          ring
        exact hterm1.sub hterm2
      have hdiv_d := (hcov_deriv 1 (Matrix.vecCons 0 B)).sub (hcov_deriv 0 (Matrix.vecCons 1 B))
      exact hdiv_d.deriv.symm.trans hder_zero
  refine ⟨hmassless, fun r a j => ?_⟩
  have hcomp_t : ∀ t ∈ ball (0 : ℂ) R_t,
      Spinor.mixedComponent ℂ r (r + 4) a j (germMinusRecord Λ (g t) r) =
        HighestSpinor.average
          (negMasslessArray (fun x B => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) r)
          (HighestSpinor.canonical j) (Spinor.canonicalSlots a) := by
    intro t ht
    rw [← nmfr_negMasslessFreeRecord_eq_germMinusRecord hTaylor (hME t ht).1 (hME t ht).2 r]
    have ha : a.val ≤ r := Nat.le_of_lt_succ a.isLt
    have hj : j.val ≤ r + 4 := Nat.le_of_lt_succ j.isLt
    have h1 := nmfr_residueMinusComp_eq_average
      (fun x B => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) r a.val j.val ha hj
    unfold residueMinusComp at h1
    rw [dite_eq_left ⟨ha, hj⟩] at h1
    exact h1
  have hcomp_lin :
      Spinor.mixedComponent ℂ r (r + 4) a j (negMasslessFreeRecord (linearizedNegWeyl Λ g E) r) =
        HighestSpinor.average (negMasslessArray (linearizedNegWeyl Λ g E) r)
          (HighestSpinor.canonical j) (Spinor.canonicalSlots a) := by
    have ha : a.val ≤ r := Nat.le_of_lt_succ a.isLt
    have hj : j.val ≤ r + 4 := Nat.le_of_lt_succ j.isLt
    have h1 := nmfr_residueMinusComp_eq_average (linearizedNegWeyl Λ g E) r a.val j.val ha hj
    unfold residueMinusComp at h1
    rw [dite_eq_left ⟨ha, hj⟩] at h1
    exact h1
  rw [hcomp_lin]
  have hev : (fun t : ℂ => Spinor.mixedComponent ℂ r (r + 4) a j (germMinusRecord Λ (g t) r)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => HighestSpinor.average
        (negMasslessArray (fun x B => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) r)
        (HighestSpinor.canonical j) (Spinor.canonicalSlots a) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) hcomp_t
  rw [hev.deriv_eq]
  unfold HighestSpinor.average
  have hterm_hd : ∀ (σ : Equiv.Perm (HighestSpinor.Slots r)) (τ : Equiv.Perm (Fin r)),
      HasDerivAt
        (fun t : ℂ => negMasslessArray
          (fun x B => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) r
          ((HighestSpinor.canonical j) ∘ σ) ((Spinor.canonicalSlots a) ∘ τ))
        (negMasslessArray (linearizedNegWeyl Λ g E) r
          ((HighestSpinor.canonical j) ∘ σ) ((Spinor.canonicalSlots a) ∘ τ)) 0 := by
    intro σ τ
    set u' : HighestSpinor.Slots r → SpinIndex := (HighestSpinor.canonical j) ∘ σ
    set p' : Fin r → SpinIndex := (Spinor.canonicalSlots a) ∘ τ
    set B : Fin 4 → SpinIndex := fun i => u' (Sum.inr i)
    set v : Fin r → Point := fun k => Pi.single (p' k, u' (Sum.inl k)) (1 : ℂ)
    set F : ℂ × Point → ℂ := fun q =>
      negativeWeylSpinor Λ (g q.1) (E q.1) q.2 (B 0) (B 1) (B 2) (B 3)
    have hF_an : AnalyticOnNhd ℂ F Ω := hΨ_an B
    have hsw := nmfr_deriv_iteratedFDeriv_swap hRt hρ hF_an r v
    have hdiff : DifferentiableAt ℂ (fun t : ℂ => iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v) 0 := by
      let ι₂ : Point →L[ℂ] ℂ × Point := ContinuousLinearMap.inr ℂ ℂ Point
      have hev' : (fun t : ℂ => iteratedFDeriv ℂ r (fun x => F (t, x)) 0 v) =ᶠ[𝓝 (0 : ℂ)]
          fun t => iteratedFDeriv ℂ r F (t, (0 : Point)) (ι₂ ∘ v) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hRt)) fun t ht => by
          dsimp only
          have hcomp : (fun x => F (t, x)) = (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) ∘ ι₂ := by
            funext x; simp [ι₂]
          rw [hcomp]
          have hshift : AnalyticAt ℂ (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) (ι₂ 0) := by
            rw [map_zero]
            exact (hF_an (t, 0) ⟨ht, mem_ball_self hρ⟩).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
          have h1 := nmfr_iteratedFDeriv_comp_clm_right ι₂ r (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) 0 hshift
          have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ => M v) h1
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at happ
          rw [happ]
          have hadd : iteratedFDeriv ℂ r (fun z : ℂ × Point => F ((t, (0 : Point)) + z)) (0 : ℂ × Point) =
              iteratedFDeriv ℂ r F (t, (0 : Point)) := by
            simpa using iteratedFDeriv_comp_add_left (𝕜 := ℂ) (f := F) r (t, (0 : Point)) (0 : ℂ × Point)
          rw [hadd]; rfl
      let ev : ContinuousMultilinearMap ℂ (fun _ : Fin r => ℂ × Point) ℂ →L[ℂ] ℂ :=
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => ℂ × Point) ℂ (ι₂ ∘ v)
      have han : AnalyticAt ℂ (fun t : ℂ => ev (iteratedFDeriv ℂ r F (t, (0 : Point)))) 0 :=
        ((ev.analyticAt _).comp ((hF_an.iteratedFDeriv r) (0, 0) ⟨mem_ball_self hRt, mem_ball_self hρ⟩)).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl
      exact han.differentiableAt.congr_of_eventuallyEq hev'
    have hhd := hdiff.hasDerivAt
    rw [hsw] at hhd
    exact hhd
  have hsum_hd : HasDerivAt
      (fun t : ℂ => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
          negMasslessArray
            (fun x B => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) r
            ((HighestSpinor.canonical j) ∘ σ) ((Spinor.canonicalSlots a) ∘ τ))
      ((((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
          negMasslessArray (linearizedNegWeyl Λ g E) r
            ((HighestSpinor.canonical j) ∘ σ) ((Spinor.canonicalSlots a) ∘ τ)) 0 :=
    (HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => hterm_hd σ τ).const_mul _
  exact hsum_hd.deriv.symm

/-! ### Section 7: Main theorem assembly -/

theorem S_7_3_neg_massless_free_records_v1
    (hT_7_2_framed_curvature_taylor : T_7_2_framed_curvature_taylor)
    (hT_3_1_residue_component_ev_bounds : T_3_1_residue_component_ev_bounds)
    (hT_3_1_residue_correspondence : T_3_1_residue_correspondence) :
    T_7_3_neg_massless_free_records := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ g ρ E hg hE
    have hml := nmfr_negativeWeyl_isNegMassless hg hE
    have hrec := fun r => nmfr_negMasslessFreeRecord_eq_germMinusRecord hT_7_2_framed_curvature_taylor hg hE r
    refine ⟨hml, hrec, ?_⟩
    intro h0 x hx A B C D
    have h0' : ∀ r : ℕ, negMasslessFreeRecord
        (fun y K => negativeWeylSpinor Λ g E y (K 0) (K 1) (K 2) (K 3)) r = 0 :=
      fun r => (hrec r).trans (h0 r)
    exact nmfr_massless_uniqueness hg hE hg.1 le_rfl hml h0' x hx ![A, B, C, D]
  · intro ρ' ψ hρ' hψ
    exact nmfr_factorial_and_cech hT_3_1_residue_component_ev_bounds
      hT_3_1_residue_correspondence hρ' hψ
  · intro Λ g ρ ρ' E ψ hg hE hρ' hρ'_le hψ h0
    exact nmfr_massless_uniqueness hg hE hρ' hρ'_le hψ h0
  · intro Λ R_t ρ g E hRt hρ hg_an hE_an hME hΨ0
    exact nmfr_linearization hT_7_2_framed_curvature_taylor hRt hρ hg_an hE_an hME hΨ0

end ProjectiveTwistorEinsteinGerms.Cards
