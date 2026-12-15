module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4c_source_alpha_moving_nat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4d_source_alpha_finite_diagram_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e4_cross_chart_alpha_arrows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_j_6e_h4d_source_alpha_finite_diagram_v1_v1
    (hc : T_j_6e_h4c_source_alpha_moving_nat_v1)
    (he : T_j_6e_h4e4_cross_chart_alpha_arrows_v1) :
    T_j_6e_h4d_source_alpha_finite_diagram_v1 := by
  intro Can β hCan hCanG hβ Λ V E _ _ src tgt ι _ α_r _ O root hO g hg η hCE hCEi hα hαi leg B Mr Mg hV
  have hcV := fun v : V => by
    obtain ⟨h1, h2, _, h4, _, _, h7, h8, h9, h10⟩ := hV v
    exact hc Can β hCan hCanG hβ Λ (O v) (root v) (hO v) (g v) (hg v)
      (η v) (hCE v) (hα v) (hαi v) (leg v) h1 h2 h4 h7 h8 h9 h10
  have heV := fun v : V => by
    obtain ⟨h1, h2, _, h4, _, _, h7, h8, _, _⟩ := hV v
    exact he Can β hCan hβ Λ (O v) (root v) (hO v) (g v) (hg v)
      (η v) (hCE v) (hα v) h1 h2 h4 h7 h8
  choose ρc δc hcpos hcle hcδpos hcδle hPath using hcV
  choose ρe δe _ _ heδpos _ _ hEdge using heV
  let δD : V → ℝ := fun v => min (δc v) (min (δe v) (ρc v))
  have hδc : ∀ v, δD v ≤ δc v := fun v => min_le_left _ _
  have hδe : ∀ v, δD v ≤ δe v := fun v => (min_le_right _ _).trans (min_le_left _ _)
  have hδr : ∀ v, δD v ≤ ρc v := fun v => (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρc, δD, fun v => ⟨hcpos v, hcle v, lt_min (hcδpos v) (lt_min (heδpos v) (hcpos v)),
    (hδc v).trans (hcδle v)⟩, ?_⟩
  intro h_e s_e hEdges
  have hPerEdge : ∀ e : E, ∃ F : CalibratedAffineHom (Fin (Mg (src e)).n_can) (Fin (Mg (tgt e)).n_can),
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine (Mg (src e)).Q_can) (opToCalibratedAffine (Mg (tgt e)).Q_can)
        (ρc (tgt e)) (Mg (tgt e)).E_can (Mg (tgt e)).φ_can (Mg (tgt e)).ψ_can F (s_e e) ∧
      F.base =ᶠ[𝓝 (0 : MPt)] (fun u => η (tgt e) ((h_e e).base ((hCEi (src e)).base u))) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine (O (src e)))
        (opToCalibratedAffine (Mg (tgt e)).Q_can)
        (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (hα (tgt e)), s_e e)
        (h4CompAffHom (opToCalibratedAffine (Mg (src e)).Q_can) (hα (src e)) F, s_e e) := by
    intro e
    obtain ⟨_, hs2, hs3, _, hs5, _, hs7, hs8, _, _⟩ := hV (src e)
    -- This local record carries only the affine and spin input. No operator claim is made for it.
    let carrier : OpPhysicalComparison (ι (src e)) (ι (tgt e)) :=
      ⟨h_e e, s_e e, fun _ _ => id, fun _ _ _ _ => f1ZOne, fun _ _ => id⟩
    obtain ⟨_, F, _, hFb, _, _, hψ, hPhys, _, _, hGerm⟩ :=
      hEdge (tgt e) (O (src e)) (root (src e)) (hO (src e)) (g (src e)) (hg (src e))
        (hCE (src e)) (hCEi (src e)) (hα (src e)) carrier hs2 hs3 hs5 hs7 hs8
        (hEdges e).1 (Metric.ball_subset_ball (hδe (tgt e)) (hEdges e).2)
    have hF0 := hGerm.1.1.self_of_nhds
    change (hα (tgt e)).base ((h_e e).base 0) = F.base ((hα (src e)).base 0) at hF0
    rw [hs8.2.1] at hF0
    have hBallF : (Mg (tgt e)).ψ_can (F.base 0) ∈ Metric.ball (0 : Point) (ρc (tgt e)) := by
      rw [← hF0, hψ]
      exact Metric.ball_subset_ball (hδr (tgt e)) (hEdges e).2
    exact ⟨F, ⟨hPhys.1, hBallF, hPhys.2.2⟩, hFb, hGerm⟩
  choose F hF using hPerEdge
  refine ⟨F, hF, ?_⟩
  intro vs vt k v e base spin hv0 hvlast hedges hb0 hs0 hsteps b1 s1 hbBall
    αt γ₁ γ₂ _ _ _ cp oldOt rs rt Cs Ct hcp_b hcp_s hAncS hAncT hRoot
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hV vs
  have hcpBall : (Mr vt).ψ_can (cp.affHom.base 0) ∈ Metric.ball (0 : Point) (δc vt) := by
    rw [hcp_b.self_of_nhds]
    exact Metric.ball_subset_ball (hδc vt) hbBall
  obtain ⟨_, Fc, h0, hy, _, hFcb, _, hSq⟩ :=
    hPath vt (O vs) (root vs) (hO vs) (g vs) (hg vs) (η vs) (hCE vs) (hCEi vs) (hα vs) (hαi vs)
      (leg vs) cp oldOt Cs Ct h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hcpBall hAncS hAncT hRoot
  have hT : Tendsto (hCEi vs).base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [h3.2.1] using h3.1.continuousAt.tendsto
  refine ⟨Fc, h0, hy, hFcb.trans ?_, hSq⟩
  filter_upwards [hT.eventually hcp_b] with u hu
  exact congrArg (η vt) hu

end ProjectiveTwistorEinsteinGerms.Cards

end
