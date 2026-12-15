module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_shared_beta_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h1_moving_canonical_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2_objectwise_beta_and_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a_rooted_op_quot_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a2_moving_curved_lt_nat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b_moving_actual_nat_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_clause_1b_transport_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_clause_3a_normalized_composite_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3e_clause_3b_finite_diagram_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4_shared_source_alpha_and_counit_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

-- Restrict the input neighborhood to force the Hom radius below the common
-- moving radius. A chart vector of norm exactly δ detects any larger radius.
private theorem j6e_hom_radius_le
    {Λ : ℂ} {g hN : MetricField} {ρ δ r : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ)
    (hδ : 0 < δ) (hr : r ≤ ρ)
    (hSub : ∀ x : MPt, ψ x ∈ Metric.ball (0 : Point) r → φ (ψ x) = x →
      ψ x ∈ Metric.ball (0 : Point) δ) : r ≤ δ := by
  by_contra! hlt
  let z : Point := fun _ => (δ : ℂ)
  have hz : ‖z‖ = δ := by
    change ‖fun _ : Index => (δ : ℂ)‖ = δ
    rw [pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hzr : z ∈ Metric.ball (0 : Point) r := by
    rwa [Metric.mem_ball, dist_zero_right, hz]
  have hψφ : ψ (φ z) = z :=
    (hNC.2.2.2.2.2.2.2.2.2.2 z (Metric.ball_subset_ball hr hzr)).2.2.1
  have hzδ := hSub (φ z) (by rwa [hψφ]) (by rw [hψφ])
  rw [hψφ, Metric.mem_ball, dist_zero_right, hz] at hzδ
  exact lt_irrefl _ hzδ

set_option maxHeartbeats 800000 in
/-- Fix Can and β once. Combine the two transport laws, the moving squares,
the normalized paste, finite diagrams and the two source comparisons.
For the Hom square use the same affine quotient to return from a smaller
target neighborhood to the given family of roots. -/
theorem S_j_6e_shared_beta_naturality_v1_v1
    (hh1 : T_j_6e_h1_moving_canonical_model_v1)
    (hh2 : T_j_6e_h2_objectwise_beta_and_transport_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3a1a : T_j_6e_h3a1a_rooted_op_quot_equiv_v1)
    (hh3a2 : T_j_6e_h3a2_moving_curved_lt_nat_v1)
    (hh3b : T_j_6e_h3b_moving_actual_nat_square_v1)
    (hh3c : T_j_6e_h3c_clause_1b_transport_square_v1)
    (hh3d : T_j_6e_h3d_clause_3a_normalized_composite_v2)
    (hh3e : T_j_6e_h3e_clause_3b_finite_diagram_v1)
    (hh4 : T_j_6e_h4_shared_source_alpha_and_counit_v1) :
    T_j_6e_shared_beta_naturality_v1 := by
  refine Exists.elim hh1 (fun Can hCG => ?_)
  have hCan := hCG.1
  have hGerm := hCG.2
  refine Exists.elim (hh2.2.2.2.1 Can hCan hGerm) (fun β hβ => ?_)
  refine ⟨Can, β, ⟨hCan, hGerm, hβ⟩, ?_, ?_,
    ⟨hh3d Can β hCan hβ, hh3e Can β hCan hβ⟩, hh4 Can β hCan hGerm hβ⟩
  · intro C₁ C₂ b₁ b₂ hC₁ hC₂ hb₁ hb₂
    exact ⟨hh2.2.2.2.2 C₁ C₂ b₁ b₂ hC₁ hC₂ hb₁ hb₂,
      hh3c C₁ C₂ b₁ b₂ hC₁ hC₂ hb₁ hb₂⟩
  intro Λ ι₂ α₂ _ _ O₂ root₂ hO₂ B₂ M₂ C_O₂ C_Qcan₂
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hT₂ := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNC₂ : IsCanonicalNormalChartOf Λ B₂.gE M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can :=
    hT₂.2.2.2.2.2.2.2.1.1
  refine Exists.elim (hh3a2 Can β hCan hβ Λ O₂ root₂ hO₂) (fun δa hA => ?_)
  refine Exists.elim (hh3a1.2 Can β hCan hβ Λ O₂ root₂ hO₂) (fun δb hB => ?_)
  refine Exists.elim (hh3b.2 Can β hCan hβ Λ O₂ root₂ hO₂) (fun δc hC => ?_)
  let δ := min δa δc
  have hδ : 0 < δ := lt_min hA.1 hC.1
  have hδa : δ ≤ δa := min_le_left _ _
  have hδc : δ ≤ δc := min_le_right _ _
  refine ⟨δ, hδ, hδa.trans hA.2.1,
    fun x hb hi => hA.2.2.1 x (Metric.ball_subset_ball hδa hb) hi, ?_, ?_, ?_⟩
  · intro ι₁ α₁ _ O₁ root₁ hO₁ comp B₁ M₁ C_O₁ C_Qcan₁ hArr hb
    exact hA.2.2.2 O₁ root₁ hO₁ comp hArr (Metric.ball_subset_ball hδa hb)
  · intro β₂ _ W₂ oldT₂ hW₂ h0
    have hψ : AnalyticAt ℂ M₂.ψ_can 0 := hNC₂.2.2.2.2.2.1
    have hψ0 : M₂.ψ_can 0 = 0 := hNC₂.2.2.2.2.2.2.1
    have hU : W₂ ∩ M₂.ψ_can ⁻¹' Metric.ball (0 : Point) δ ∈ 𝓝 (0 : MPt) :=
      inter_mem (hW₂.mem_nhds h0) (hψ.continuousAt.preimage_mem_nhds
        (by rw [hψ0]; exact Metric.ball_mem_nhds _ hδ))
    refine Exists.elim (_root_.mem_nhds_iff.mp hU) (fun W' hW₀ => ?_)
    have hsub := hW₀.1
    refine Exists.elim (hB.2.2.2.2 W' (fun x hx => oldT₂ x (hsub hx).1)
      hW₀.2.1 hW₀.2.2) (fun r hR => ?_)
    have hr_in := hR.2.2.1
    have hle := j6e_hom_radius_le hNC₂ hδ (hR.2.1.trans hB.2.1)
      (fun x hb hi => (hsub (hr_in x hb hi).1).2)
    refine ⟨r, hR.1, hle, fun x hb hi => ⟨(hsub (hr_in x hb hi).1).1, (hr_in x hb hi).2⟩, ?_⟩
    intro ι₁ α₁ _ O₁ root₁ hO₁
    refine Exists.elim (hR.2.2.2 O₁ root₁ hO₁) (fun h0₁ ex1 => ?_)
    refine Exists.elim (ex1) (fun e' ex2 => ?_)
    refine Exists.elim (ex2) (fun em ex3 => ?_)
    refine Exists.elim (ex3) (fun ec ex4 => ?_)
    refine Exists.elim (ex4) (fun post ex5 => ?_)
    refine Exists.elim (ex5) (fun pre ex6 => ?_)
    refine Exists.elim (ex6) (fun canR ex7 => ?_)
    refine Exists.elim (ex7) (fun po ex8 => ?_)
    refine Exists.elim (ex8) (fun pr ex9 => ?_)
    refine Exists.elim (ex9) (fun cr ex10 => ?_)
    have hDiag := ex10.2.2.2.2.2.2.1
    have hSep := ex10.2.2.2.2.2.2.2
    -- H3a1a characterizes the quotient on the prescribed W₂ and oldT₂.
    -- Both maps to the affine quotient keep the physical map and spin.
    refine Exists.elim (hh3a1a (ρ := r) (E := M₂.E_can) (φ := M₂.φ_can) (ψ := M₂.ψ_can)
      (root₁ := root₁) (oldT₂ := oldT₂) (W_beta := B₂.data.W_beta)
      hO₁ hO₂ hW₂ hT₂.1
      (fun x hx => ⟨(hT₂.2.2.2.2.1 x hx).1, (hT₂.2.2.2.2.1 x hx).2.1⟩)
      hT₂.2.2.2.1 (fun x hb hi => ⟨(hsub (hr_in x hb hi).1).1, (hr_in x hb hi).2.1⟩)) (fun e he => ?_)
    let changeW := e.trans e'.symm
    refine ⟨h0₁, e, em, ec, post, pre, canR, changeW.trans po, pr, changeW.trans cr,
      he, ex10.2.1, ex10.2.2.1, ex10.2.2.2.1, ex10.2.2.2.2.1, ex10.2.2.2.2.2.1, ?_, ?_⟩
    · intro z
      have hd := hDiag (changeW z)
      have hz : e' (changeW z) = e z := e'.apply_symm_apply _
      exact ⟨hd.1, hd.2.1.trans (congrArg post hz), hd.2.2.1.trans (congrArg canR hz), hd.2.2.2⟩
    · intro h h1 hC z1 zC
      have hne : z1 ≠ zC := fun heq => (hSep h h1 hC).1 (congrArg e'.symm (e.symm.injective heq))
      exact ⟨hne, (changeW.trans po).injective.ne hne, (changeW.trans cr).injective.ne hne⟩
  · intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ f oldO₂ C1 C2 C1_f C2_f B₁ M₁ x₂ hb hA1 hA2 hR
    refine Exists.elim (hC.2.2.2 O₁ root₁ hO₁ f oldO₂ C1_f C2_f (Metric.ball_subset_ball hδc hb) hA1 hA2 hR)
      (fun hF hF₁ => ?_)
    refine Exists.elim hF₁ (fun h0₁ hF₂ => ?_)
    refine Exists.elim hF₂ (fun hx₂ hF₃ => ?_)
    exact ⟨hF, h0₁, hx₂, Filter.Eventually.of_forall (congrFun hF₃.1), hF₃.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
