module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_paired_quantization_parents_v5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology
private lemma h3edge_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3edge_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3edge_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma small {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ0 : E) (q0 : H3ModQ) (A : E → F1PhasePt → Prop) (Y : E → H3ModQ → Prop)
    (ha : ∀ᶠ p : E × F1PhasePt in 𝓝 (μ0, (![0,q0 0,q0 1], ![1,0,0])), A p.1 p.2)
    (hy : ∀ᶠ p : E × H3ModQ in 𝓝 (μ0,q0), Y p.1 p.2)
    (hs : ∀ b t, A b t → ∀ c : ℂ, c ≠ 0 → A b (t.1,c • t.2)) :
    ∃ (Ω : Set E) (r : ℝ), IsOpen Ω ∧ μ0 ∈ Ω ∧ 0 < r ∧
      ∀ b ∈ Ω, (∀ t ∈ h3Tube (ball q0 r) r r, A b t) ∧ (∀ q ∈ ball q0 r, Y b q) := by
  set pt0 : F1PhasePt := (![0,q0 0,q0 1], ![1,0,0])
  obtain ⟨δ,hδ_p,hδ_sub⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨ε,hε_p,hε_sub⟩ := Metric.mem_nhds_iff.mp hy
  let ρ : ℝ := min δ ε
  have hρ_p : 0 < ρ := lt_min hδ_p hε_p
  have hρ_δ : ρ ≤ δ := min_le_left _ _
  refine ⟨ball μ0 ρ,ρ,isOpen_ball,mem_ball_self hρ_p,hρ_p,fun μ hμ => ⟨?_,?_⟩⟩
  · intro pt hpt
    set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
    have hpt'_dist : dist pt' pt0 < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
        intro i; fin_cases i
        · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
        · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
          simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
        · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
          simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
        intro i; fin_cases i
        · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
        · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
        · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
    have h' : A μ pt' := hδ_sub (Metric.mem_ball.mpr
      (by rw [Prod.dist_eq]; exact max_lt ((Metric.mem_ball.mp hμ).trans_le hρ_δ) hpt'_dist :
        dist (μ,pt') (μ0,pt0) < δ))
    have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
      Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
    rw [hpt_eq]
    exact hs μ _ h' _ hpt.1
  · intro q hq
    exact hε_sub (show (μ,q) ∈ ball (μ0,q0) ε from by
      rw [mem_ball, Prod.dist_eq]
      exact (max_lt (mem_ball.mp hμ) (mem_ball.mp hq)).trans_le (min_le_right _ _))


theorem S_h_3_paired_quantization_parents_v5_v1 : T_h_3_paired_quantization_parents_v5 := by
  intro E _ _ μ v w A B Y Z f u a ax hv hw hy hz ha hb cf hf hne eq cu equ
  obtain ⟨U,s,ou,mu,hs,snd⟩ := small μ w B Z hw hz hb
  let S := h3Tube (ball w s) s s
  have co : f1IsConic S := h3edge_isConic_h3Tube _ _ _
  have op : IsOpen S := h3edge_isOpen_h3Tube isOpen_ball _ _
  have f0 : f μ (ax v) ∈ S := by
    rw [eq]
    exact co _ (h3edge_axis_mem (mem_ball_self hs) hs hs one_ne_zero) a hne
  have u0 : u μ v ∈ ball w s := by rw [equ]; exact mem_ball_self hs
  obtain ⟨V,r,ov,mv,hr,fst⟩ := small μ v (fun b t => A b t ∧ f b t ∈ S)
    (fun b q => Y b q ∧ u b q ∈ ball w s)
    (hv.and (cf.eventually (op.mem_nhds f0))) (hy.and (cu.eventually (isOpen_ball.mem_nhds u0)))
    (fun b t h c hc => ⟨ha b t h.1 c hc, by rw [hf b t h.1 c hc]; exact co _ h.2 c hc⟩)
  exact ⟨U ∩ V,s,r,ou.inter ov,⟨mu,mv⟩,hs,hr,fun b m =>
    ⟨(snd b m.1).1,(snd b m.1).2,fst b m.2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
