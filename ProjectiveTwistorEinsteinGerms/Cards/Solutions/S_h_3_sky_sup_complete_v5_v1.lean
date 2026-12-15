module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_sup_complete_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

/-- Cauchy on a common interior ball bounds differences of derivatives.
In particular, the limit is holomorphic even in two spin coordinates. -/
private theorem h3sup_scalar_closed (cb : T_holo_fderiv_cauchy_bound)
    (s : Set (ℂ × ℂ)) (hs : IsOpen s) (g : ℕ → ℂ × ℂ → ℂ) (f : ℂ × ℂ → ℂ)
    (hg : ∀ n y, y ∈ s → DifferentiableAt ℂ (g n) y)
    (hc : TendstoUniformlyOn g f atTop s) (z : ℂ × ℂ) (hz : z ∈ s) :
    DifferentiableAt ℂ f z := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs z hz
  let B := Metric.ball z (r/2)
  have h2 : 0 < r/2 := half_pos hr
  have hB : B ⊆ s := (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub
  let D := fun n => fderiv ℂ (g n)
  have hD : UniformCauchySeqOn D atTop B := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc.uniformCauchySeqOn
      ((ε / 2) * (r/2)) (mul_pos (half_pos hε) h2)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    have hyB : Metric.ball y (r/2) ⊆ s := by
      intro t ht
      apply hsub
      apply Metric.mem_ball.mpr
      have h1 : dist t y < r/2 := ht
      have h3 : dist y z < r/2 := hy
      exact (dist_triangle t y z).trans_lt (by linarith)
    have hb := cb (ℂ × ℂ) (fun w => g m w - g n w) y (r/2) ((ε/2) * (r/2)) h2
      (fun t ht => ((hg m t (hyB ht)).sub (hg n t (hyB ht))).differentiableWithinAt)
      (fun t ht => by rw [← dist_eq_norm]; exact (hN m hm n hn t (hyB ht)).le)
    rw [fderiv_fun_sub (hg m y (hB hy)) (hg n y (hB hy)), mul_div_cancel_right₀ _ h2.ne'] at hb
    rw [dist_eq_norm]
    exact hb.trans_lt (half_lt_self hε)
  choose! Dlim hlim using fun y (hy : y ∈ B) => cauchySeq_tendsto_of_complete (hD.cauchySeq hy)
  exact (hasFDerivAt_of_tendstoUniformlyOn (f := g) (g := f) (s := B) Metric.isOpen_ball
    (hD.tendstoUniformlyOn_of_tendsto hlim) (fun n y hy => (hg n y (hB hy)).hasFDerivAt)
    (fun _ hy => hc.tendsto_at (hB hy)) (Metric.mem_ball_self h2)).differentiableAt

/-- Point evaluation depending simultaneously on a bounded holomorphic
function and its argument. On the half ball, the mixed remainder is at
most the product of the two increments divided by the half radius. -/
private theorem h3sup_scalar_eval (cb : T_holo_fderiv_cauchy_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Set (ℂ × ℂ)) (hs : IsOpen s) (L : ℂ × ℂ → E →L[ℂ] ℂ)
    (hg : ∀ v y, y ∈ s → DifferentiableAt ℂ (fun w => L w v) y)
    (hb : ∀ v y, ‖L y v‖ ≤ ‖v‖) (u : E) (z : ℂ × ℂ) (hz : z ∈ s) :
    DifferentiableAt ℂ (fun p : E × (ℂ × ℂ) => L p.2 p.1) (u,z) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs z hz
  let B := Metric.ball z (r/2)
  have h2 : 0 < r/2 := half_pos hr
  have hB : B ⊆ s := (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub
  have hm (v : E) (y : ℂ × ℂ) (hy : y ∈ B) :
      ‖L y v - L z v‖ ≤ ‖v‖ / (r/2) * ‖y-z‖ := by
    apply (convex_ball z (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hg v w (hB hw)) _ (Metric.mem_ball_self h2) hy
    intro w hw
    apply cb (ℂ × ℂ) (fun w => L w v) w (r/2) ‖v‖ h2
    · intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply hg
      apply hsub
      apply Metric.mem_ball.mpr
      have h1 : dist t w < r/2 := ht
      have h3 : dist w z < r/2 := hw
      exact (dist_triangle t w z).trans_lt (by linarith)
    · exact fun t _ => hb v t
  let M := fun p : E × (ℂ × ℂ) => L p.2 (p.1-u) - L z (p.1-u)
  have hM : HasFDerivAt M (0 : (E × (ℂ × ℂ)) →L[ℂ] ℂ) (u,z) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hsmall : ∀ᶠ p : E × (ℂ × ℂ) in 𝓝 (u,z),
        p.2 ∈ B ∧ ‖p.2-z‖ < ε * (r/2) := by
      refine (continuous_snd.tendsto (u,z)).eventually
        (p := fun y : ℂ × ℂ => y ∈ B ∧ ‖y-z‖ < ε * (r/2)) ?_
      filter_upwards [Metric.ball_mem_nhds z h2,
        Metric.ball_mem_nhds z (mul_pos hε h2)] with y hy hy'
      exact ⟨hy, by simpa [Metric.mem_ball,dist_eq_norm] using hy'⟩
    filter_upwards [hsmall] with p hp
    simp only [M, sub_self, sub_zero, _root_.zero_apply]
    calc
      _ ≤ ‖p.1-u‖ / (r/2) * ‖p.2-z‖ := hm _ _ hp.1
      _ ≤ ‖p.1-u‖ / (r/2) * (ε * (r/2)) :=
        mul_le_mul_of_nonneg_left hp.2.le (div_nonneg (norm_nonneg _) h2.le)
      _ = ε * ‖p.1-u‖ := by rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ h2.ne', mul_comm]
      _ ≤ ε * ‖p-(u,z)‖ := mul_le_mul_of_nonneg_left (norm_fst_le (p-(u,z))) hε.le
  have h1 : DifferentiableAt ℂ (fun p : E × (ℂ × ℂ) => L p.2 u) (u,z) :=
    (hg u z hz).comp (f := (Prod.snd : E × (ℂ × ℂ) → ℂ × ℂ)) (u,z) differentiableAt_snd
  have h2' : DifferentiableAt ℂ (fun p : E × (ℂ × ℂ) => L z (p.1-u)) (u,z) :=
    (L z).differentiableAt.comp (u,z) (differentiableAt_fst.sub_const u)
  apply ((hM.differentiableAt.add h2').add h1).congr_of_eventuallyEq
  exact Eventually.of_forall fun p => by simp [M]

/-- Uniform control by the full sup norm gives uniform convergence
on every angular open, with no assumption on values at its boundary. -/
private theorem h3sup_closed (cb : T_holo_fderiv_cauchy_bound)
    (I : Type) (U : I → Opens SkySpinPoint) (d : ℕ) :
    IsClosed (h3SkySub U d : Set (H3Sample I →ᵇ (Fin d → ℂ))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro g f hg hgf
  have hlim (p : H3Sample I) : Tendsto (fun n => g n p) atTop (𝓝 (f p)) :=
    ((BoundedContinuousFunction.evalCLM ℂ p).continuous.tendsto f).comp hgf
  constructor
  · intro i x hx
    have hzero : (fun n => g n ⟨i,x⟩) = fun _ => (0 : Fin d → ℂ) :=
      funext fun n => (hg n).1 i x hx
    have ht := hlim ⟨i,x⟩
    rw [hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro i a b z hz
    apply differentiableAt_pi.mpr
    intro k
    refine h3sup_scalar_closed cb _ ((U i).isOpen a b)
      (fun n y => g n ⟨i,skySpinChart a b y⟩ k)
      (fun y => f ⟨i,skySpinChart a b y⟩ k)
      (fun n y hy => differentiableAt_pi.mp ((hg n).2 i a b y hy) k) ?_ z hz
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hgf ε hε] with n hn
    intro y _
    let p : H3Sample I := ⟨i,skySpinChart a b y⟩
    rw [dist_eq_norm]
    refine (norm_le_pi_norm ((f-g n) p) k).trans_lt ?_
    refine ((f-g n).norm_coe_le_norm p).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hn

theorem S_h_3_sky_sup_complete_v5_v1 (cb : T_holo_fderiv_cauchy_bound) :
    T_h_3_sky_sup_complete_v5 := by
  intro I U d
  refine ⟨(h3sup_closed cb I U d).completeSpace_coe, ?_⟩
  intro i a b u z hz
  refine (differentiableAt_pi (𝕜 := ℂ) (E := H3SkySup U d × (ℂ × ℂ)) (ι := Fin d)
    (F' := fun _ => ℂ) (x := (u,z))
    (Φ := fun p : H3SkySup U d × (ℂ × ℂ) =>
      H3SkySup.ev U d i (skySpinChart a b p.2) p.1)).mpr ?_
  intro k
  let L := fun y => (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ).comp
    (H3SkySup.ev U d i (skySpinChart a b y))
  exact h3sup_scalar_eval cb _ ((U i).isOpen a b) L
    (fun v y hy => (differentiableAt_pi (𝕜 := ℂ) (F' := fun _ : Fin d => ℂ)
      (Φ := fun w => H3SkySup.ev U d i (skySpinChart a b w) v)).mp
        (H3SkySup.hol i a b y hy v) k)
    (fun v y => (norm_le_pi_norm (H3SkySup.ev U d i (skySpinChart a b y) v) k).trans
      (H3SkySup.ev_le i _ v)) u z hz

end ProjectiveTwistorEinsteinGerms.Cards
