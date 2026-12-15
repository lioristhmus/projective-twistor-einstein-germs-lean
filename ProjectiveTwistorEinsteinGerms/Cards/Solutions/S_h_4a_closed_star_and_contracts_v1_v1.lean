module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1

/-!
# Proof of Appendix H.4 Block A1 (`S_h_4a_closed_star_and_contracts_v1_v1`)

Constructive, 100% unconditional proof of `T_h_4a_closed_star_and_contracts_v1`:
1. Discharges all three Wave 2C contracts (`H2QuantTransportContract`, `H2RelInnerContract`,
   `H3TangentModContract`) definitionally from `T_f_4`, `T_f_8`, `T_g_1`, and `T_g_2`.
2. Proves compactness of `h4DiagramCore`, constructive metric Lebesgue-number closed-star
   refinements with `ρ = h4ClosedStarRadius λ d` (`≤ 6 ρ < λ`, pairwise/triple/quadruple
   containment), and finite composite preimage shrinking `h4IsCompositeShrink`.
3. Proves stalkwise linear extension for `h4AdUnit`, invariance of `IsIndependentOperatorObjectV2`
   under unitary cocycle twisting `h4TwistOpTuple`, validity of `h4IdOpComparison`, and reflexivity,
   symmetry, and transitivity of `OpPhysicalHomEquivV2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part 1: Unconditional Discharge of Wave 2C Contracts -/

private lemma h4a_discharge_h2_quant (hF4 : T_f_4_analytic_transport_and_unit_v1) :
    H2QuantTransportContract :=
  ⟨f4NormalTransportZ, hF4.2.2.2.2.2.1⟩

private lemma h4a_discharge_h2_rel_inner (hF8 : T_f_8_relative_normalized_inner_v1) :
    H2RelInnerContract :=
  ⟨fun E _ _ _ Ω_μ U ψ hOΩ hOU hCU hSU hAuto hFam => by
      have h4 := hF8.2.2.2.1 E Ω_μ U ψ hOΩ hOU hCU hSU hAuto hFam
      exact ⟨h4.1, h4.2.1, h4.2.2.1⟩,
   hF8.2.2.2.2.1.1⟩

private lemma h4a_discharge_h3_tangent_mod
    (hG1 : T_g_1_local_model_v1) (hG2 : T_g_2_tangent_transport_v1) :
    H3TangentModContract := by
  refine ⟨fun V rZ rTheta hOV hrZ hrT => ?_, ⟨g2TangentEvol, ?_⟩⟩
  · have h := hG1.2.2.2.1 V rZ rTheta hOV hrZ hrT
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1⟩
  · intro E_μ _ _ _ S_μ D_a V_0 V_1 V_2 V_B rZ rTheta B χ χInv lam J
      hOS hConv hrZ hrT U_B hBtan hBana hBgev hFlow hχ hχInv hlam hJ
    have h3 := hG2.2.2.1 E_μ S_μ D_a V_0 V_1 V_2 V_B rZ rTheta B χ χInv lam J
      hOS hConv hrZ hrT hBtan hBana hBgev hFlow hχ hχInv hlam hJ
    exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2⟩

/-! ### Part 2: Compact Core, Metric Closed-Star Refinement, and Composite Shrinking -/

private lemma h4a_diagram_core_compact
    (V : Type) [Fintype V] (Y_tot : Type) [TopologicalSpace Y_tot]
    (S F : V → Type) [∀ v, TopologicalSpace (S v)] [∀ v, TopologicalSpace (F v)]
    (p : ∀ v, F v → S v) (q : ∀ v, F v → Y_tot) (S0 : ∀ v, Set (S v))
    (hp : ∀ v, IsProperMap (p v)) (hq : ∀ v, Continuous (q v)) (hS0 : ∀ v, IsCompact (S0 v)) :
    IsCompact (h4DiagramCore S F p q S0) :=
  isCompact_iUnion fun v => ((hp v).isCompact_preimage (hS0 v)).image (hq v)

private lemma h4a_metric_buffer {Y : Type} [MetricSpace Y] {K U : Set Y}
    (hK : IsCompact K) (hOU : IsOpen U) (hKU : K ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, Metric.ball x d ⊆ U := by
  have hcov : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ U := fun x hx => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hOU x (hKU hx)
    exact ⟨δ / 2, half_pos hδ, by simpa [mul_div_cancel₀] using hsub⟩
  choose r hr_pos hr_sub using fun x : K => hcov x.1 x.2
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hopen_cov
  by_cases hne : s.Nonempty
  · let d : ℝ := s.inf' hne r
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hne).mpr fun x _ => hr_pos x
    refine ⟨d, hd_pos, fun y hy z hz => ?_⟩
    have hy' := hs hy
    simp only [Set.mem_iUnion] at hy'
    obtain ⟨x, hx_mem, hy_ball⟩ := hy'
    have hd_le : d ≤ r x := Finset.inf'_le r hx_mem
    have hdist : dist z x.1 < 2 * r x := by
      calc dist z x.1 ≤ dist z y + dist y x.1 := dist_triangle z y x.1
        _ < d + r x := add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hy_ball)
        _ ≤ r x + r x := by linarith
        _ = 2 * r x := by ring
    exact hr_sub x hdist
  · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    exfalso
    have hy' := hs hy
    simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false] at hy'

private lemma h4a_closed_star_refinement
    (Y ι : Type) [MetricSpace Y] [Fintype ι]
    (K Kplus : Set Y) (K_chart : ι → Set Y) (V_parent : Y → Set Y)
    (hK : IsCompact K) (hKp : IsCompact Kplus) (hKint : K ⊆ interior Kplus)
    (hKcl : ∀ i : ι, IsClosed (K_chart i)) (hKpcov : Kplus ⊆ ⋃ i : ι, K_chart i)
    (hVp : ∀ y ∈ Kplus, y ∈ V_parent y ∧ IsOpen (V_parent y)) :
    let V_nbhd : Y → Set Y := fun y =>
      V_parent y \ ⋃ (j : {j : ι // y ∉ K_chart j}), K_chart j.1
    ∃ (lam d : ℝ) (N : ℕ) (W : Fin N → Set Y) (idx : Fin N → ι),
      let ρ : ℝ := h4ClosedStarRadius lam d
      0 < lam ∧ 0 < d ∧ 0 < ρ ∧ ρ < lam / 8 ∧ ρ < d / 4 ∧ 6 * ρ < lam ∧ 4 * ρ < d ∧
      h4IsClosedStarRefinement K Kplus K_chart V_nbhd W idx ∧
      (∀ a : Fin N, ∀ x ∈ h4ClosedStar W a, ∀ z ∈ h4ClosedStar W a, dist x z ≤ 6 * ρ) ∧
      (∀ a b : Fin N, (W a ∩ W b).Nonempty →
        ∃ y ∈ Kplus, closure (W a) ∪ closure (W b) ⊆ V_nbhd y ∧
          y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b)) ∧
      (∀ a b c : Fin N, (W a ∩ W b ∩ W c).Nonempty →
        ∃ y ∈ Kplus, closure (W a) ∪ closure (W b) ∪ closure (W c) ⊆ V_nbhd y ∧
          y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b) ∧ y ∈ K_chart (idx c)) ∧
      (∀ a b c d_ : Fin N, (W a ∩ W b ∩ W c ∩ W d_).Nonempty →
        ∃ y ∈ Kplus,
          closure (W a) ∪ closure (W b) ∪ closure (W c) ∪ closure (W d_) ⊆ V_nbhd y ∧
          y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b) ∧
          y ∈ K_chart (idx c) ∧ y ∈ K_chart (idx d_)) := by
  intro V_nbhd
  have hV_open : ∀ y : Kplus, IsOpen (V_nbhd y.1) := fun y =>
    (hVp y.1 y.2).2.sdiff (isClosed_iUnion_of_finite fun j => hKcl j.1)
  have hV_mem : ∀ y : Kplus, y.1 ∈ V_nbhd y.1 := fun y => by
    refine ⟨(hVp y.1 y.2).1, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j => j.2
  have hV_cov : Kplus ⊆ ⋃ y : Kplus, V_nbhd y.1 := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hV_mem ⟨y, hy⟩⟩
  obtain ⟨lam, hlam_pos, hleb⟩ := lebesgue_number_lemma_of_metric hKp hV_open hV_cov
  obtain ⟨d, hd_pos, hbuf⟩ := h4a_metric_buffer hK isOpen_interior hKint
  let ρ : ℝ := h4ClosedStarRadius lam d
  have hρ_le_lam : ρ ≤ lam / 9 := min_le_left _ _
  have hρ_le_d : ρ ≤ d / 5 := min_le_right _ _
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lam8 : ρ < lam / 8 := by linarith
  have hρ_d4 : ρ < d / 4 := by linarith
  have h6ρ : 6 * ρ < lam := by linarith
  have h4ρ : 4 * ρ < d := by linarith
  have hK_cov_ball : K ⊆ ⋃ x : K, Metric.ball x.1 ρ := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hρ_pos⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 ρ)
    (fun _ => Metric.isOpen_ball) hK_cov_ball
  let e : Fin s.card ≃ {x : K // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ctr : Fin s.card → Y := fun a => (e a).1.1
  have hctr_K : ∀ a : Fin s.card, ctr a ∈ K := fun a => (e a).1.2
  let W : Fin s.card → Set Y := fun a => Metric.ball (ctr a) ρ
  have hidx_ex : ∀ a : Fin s.card, ∃ i : ι, ctr a ∈ K_chart i := fun a =>
    Set.mem_iUnion.mp (hKpcov (interior_subset (hKint (hctr_K a))))
  let idx : Fin s.card → ι := fun a => (hidx_ex a).choose
  have hidx_mem : ∀ a : Fin s.card, ctr a ∈ K_chart (idx a) := fun a => (hidx_ex a).choose_spec
  have hcl_sub : ∀ a : Fin s.card, closure (W a) ⊆ Metric.closedBall (ctr a) ρ := fun a =>
    Metric.closure_ball_subset_closedBall
  have hstar_ball : ∀ a : Fin s.card, ∀ x ∈ h4ClosedStar W a, dist x (ctr a) ≤ 3 * ρ := by
    intro a x hx
    simp only [h4ClosedStar, Set.mem_iUnion] at hx
    obtain ⟨b, hxb⟩ := hx
    by_cases hne : (closure (W a) ∩ closure (W b)).Nonempty
    · simp only [hne, ↓reduceIte] at hxb
      obtain ⟨z, hza, hzb⟩ := hne
      have h1 : dist x (ctr b) ≤ ρ := Metric.mem_closedBall.mp (hcl_sub b hxb)
      have h2 : dist (ctr b) z ≤ ρ := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (hcl_sub b hzb)
      have h3 : dist z (ctr a) ≤ ρ := Metric.mem_closedBall.mp (hcl_sub a hza)
      linarith [dist_triangle x (ctr b) (ctr a), dist_triangle (ctr b) z (ctr a)]
    · simp only [hne, ↓reduceIte] at hxb; exact hxb.elim
  have hstar_nbhd : ∀ a : Fin s.card, ∃ y ∈ Kplus, h4ClosedStar W a ⊆ V_nbhd y := fun a => by
    obtain ⟨⟨y, hyKp⟩, hy_sub⟩ := hleb (ctr a) (interior_subset (hKint (hctr_K a)))
    refine ⟨y, hyKp, fun x hx => hy_sub (Metric.mem_ball.mpr ?_)⟩
    have := hstar_ball a x hx
    linarith
  have h_in_star : ∀ a b : Fin s.card, (W a ∩ W b).Nonempty → closure (W b) ⊆ h4ClosedStar W a := by
    intro a b ⟨z, hza, hzb⟩ x hxb
    simp only [h4ClosedStar, Set.mem_iUnion]
    have hne : (closure (W a) ∩ closure (W b)).Nonempty := ⟨z, subset_closure hza, subset_closure hzb⟩
    exact ⟨b, by simp only [hne, ↓reduceIte]; exact hxb⟩
  have h_self_star : ∀ a : Fin s.card, closure (W a) ⊆ h4ClosedStar W a := fun a x hxa => by
    simp only [h4ClosedStar, Set.mem_iUnion]
    have hne : (closure (W a) ∩ closure (W a)).Nonempty :=
      ⟨ctr a, subset_closure (Metric.mem_ball_self hρ_pos), subset_closure (Metric.mem_ball_self hρ_pos)⟩
    exact ⟨a, by simp only [hne, ↓reduceIte]; exact hxa⟩
  have h_idx_of_sub : ∀ (a : Fin s.card) (y : Y), closure (W a) ⊆ V_nbhd y →
      y ∈ K_chart (idx a) := by
    intro a y hsub
    by_contra hnot
    have hmem : ctr a ∈ V_nbhd y := hsub (subset_closure (Metric.mem_ball_self hρ_pos))
    exact hmem.2 (Set.mem_iUnion.mpr ⟨⟨idx a, hnot⟩, hidx_mem a⟩)
  refine ⟨lam, d, s.card, W, idx, hlam_pos, hd_pos, hρ_pos, hρ_lam8, hρ_d4, h6ρ, h4ρ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => Metric.isOpen_ball, fun x hx => ?_, fun a x hx => ?_, fun a => ?_, hstar_nbhd⟩
    · have hx' := hs hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨x0, hx0s, hxb⟩ := hx'
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨x0, hx0s⟩, ?_⟩
      simpa [W, ctr] using hxb
    · have h1 : dist x (ctr a) ≤ ρ := Metric.mem_closedBall.mp (hcl_sub a hx)
      exact interior_subset (hbuf (ctr a) (hctr_K a) (Metric.mem_ball.mpr (by linarith)))
    · exact ⟨ctr a, ⟨Metric.mem_ball_self hρ_pos, hctr_K a⟩, hidx_mem a⟩
  · intro a x hx z hz
    have h1 := hstar_ball a x hx
    have h2 := hstar_ball a z hz
    calc dist x z ≤ dist x (ctr a) + dist (ctr a) z := dist_triangle _ _ _
      _ = dist x (ctr a) + dist z (ctr a) := by rw [dist_comm (ctr a) z]
      _ ≤ 3 * ρ + 3 * ρ := add_le_add h1 h2
      _ = 6 * ρ := by ring
  · intro a b hab
    obtain ⟨y, hyKp, hsub⟩ := hstar_nbhd a
    have ha_sub : closure (W a) ⊆ V_nbhd y := (h_self_star a).trans hsub
    have hb_sub : closure (W b) ⊆ V_nbhd y := (h_in_star a b hab).trans hsub
    exact ⟨y, hyKp, Set.union_subset ha_sub hb_sub, h_idx_of_sub a y ha_sub, h_idx_of_sub b y hb_sub⟩
  · intro a b c ⟨z, ⟨hza, hzb⟩, hzc⟩
    obtain ⟨y, hyKp, hsub⟩ := hstar_nbhd a
    have ha_sub : closure (W a) ⊆ V_nbhd y := (h_self_star a).trans hsub
    have hb_sub : closure (W b) ⊆ V_nbhd y := (h_in_star a b ⟨z, hza, hzb⟩).trans hsub
    have hc_sub : closure (W c) ⊆ V_nbhd y := (h_in_star a c ⟨z, hza, hzc⟩).trans hsub
    exact ⟨y, hyKp, Set.union_subset (Set.union_subset ha_sub hb_sub) hc_sub,
      h_idx_of_sub a y ha_sub, h_idx_of_sub b y hb_sub, h_idx_of_sub c y hc_sub⟩
  · intro a b c d_ ⟨z, ⟨⟨hza, hzb⟩, hzc⟩, hzd⟩
    obtain ⟨y, hyKp, hsub⟩ := hstar_nbhd a
    have ha_sub : closure (W a) ⊆ V_nbhd y := (h_self_star a).trans hsub
    have hb_sub : closure (W b) ⊆ V_nbhd y := (h_in_star a b ⟨z, hza, hzb⟩).trans hsub
    have hc_sub : closure (W c) ⊆ V_nbhd y := (h_in_star a c ⟨z, hza, hzc⟩).trans hsub
    have hd_sub : closure (W d_) ⊆ V_nbhd y := (h_in_star a d_ ⟨z, hza, hzd⟩).trans hsub
    exact ⟨y, hyKp,
      Set.union_subset (Set.union_subset (Set.union_subset ha_sub hb_sub) hc_sub) hd_sub,
      h_idx_of_sub a y ha_sub, h_idx_of_sub b y hb_sub,
      h_idx_of_sub c y hc_sub, h_idx_of_sub d_ y hd_sub⟩

private lemma h4a_composite_shrink
    (V E B : Type) [Fintype V] [Fintype E] [MetricSpace B]
    (X : V → Type) [∀ v, MetricSpace (X v)]
    (src tgt : E → V) (B0 : Set B) (S0 : ∀ v, Set (X v))
    (W_init : ∀ v, Set (B × X v))
    (f : ∀ e : E, B × X (src e) → B × X (tgt e))
    (hB0 : IsCompact B0) (hS0 : ∀ v, IsCompact (S0 v))
    (hW : ∀ v, IsOpen (W_init v) ∧ B0 ×ˢ S0 v ⊆ W_init v)
    (hf : ∀ e, ContinuousOn (f e) (W_init (src e)) ∧
      ∀ p ∈ B0 ×ˢ S0 (src e), f e p ∈ W_init (tgt e)) :
    ∃ W_shr : ∀ v, Set (B × X v),
      h4IsCompositeShrink X src tgt B0 S0 W_init W_shr f := by
  have hper_v : ∀ v : V, ∃ Wv : Set (B × X v),
      IsOpen Wv ∧ B0 ×ˢ S0 v ⊆ Wv ∧ closure Wv ⊆ W_init v ∧
      ∀ (e : E) (hsrc : src e = v), ∀ p ∈ Wv, f e (hsrc ▸ p) ∈ W_init (tgt e) := by
    intro v
    let edgePre : {e : E // src e = v} → Set (B × X v) := fun e =>
      e.2 ▸ (W_init (src e.1) ∩ (f e.1) ⁻¹' (W_init (tgt e.1)))
    let Uv : Set (B × X v) := W_init v ∩ ⋂ (e : {e : E // src e = v}), edgePre e
    have hOUv : IsOpen Uv := by
      refine (hW v).1.inter (isOpen_iInter_of_finite fun e => ?_)
      rcases e with ⟨e, rfl⟩
      exact (hf e).1.isOpen_inter_preimage (hW (src e)).1 (hW (tgt e)).1
    have hKsub : B0 ×ˢ S0 v ⊆ Uv := by
      intro p hp
      refine ⟨(hW v).2 hp, Set.mem_iInter.mpr fun ⟨e, hsrc⟩ => ?_⟩
      subst hsrc
      exact ⟨(hW (src e)).2 hp, (hf e).2 p hp⟩
    obtain ⟨d, hd_pos, hbuf⟩ := h4a_metric_buffer (hB0.prod (hS0 v)) hOUv hKsub
    have hcov : B0 ×ˢ S0 v ⊆ ⋃ p : (B0 ×ˢ S0 v), Metric.ball p.1 (d / 2) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos hd_pos)⟩
    obtain ⟨s, hs⟩ := (hB0.prod (hS0 v)).elim_finite_subcover
      (fun p : (B0 ×ˢ S0 v) => Metric.ball p.1 (d / 2)) (fun _ => Metric.isOpen_ball) hcov
    let Wv : Set (B × X v) := ⋃ p ∈ s, Metric.ball p.1 (d / 2)
    have hcl_Uv : closure Wv ⊆ Uv := by
      have hcl_eq : closure Wv = ⋃ p ∈ s, closure (Metric.ball p.1 (d / 2)) := by
        simpa [Wv] using s.finite_toSet.closure_biUnion (fun p => Metric.ball p.1 (d / 2))
      rw [hcl_eq]
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨p, _, hzp⟩ := hz
      have hle : dist z p.1 ≤ d / 2 := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hzp)
      exact hbuf p.1 p.2 (Metric.mem_ball.mpr (by linarith))
    refine ⟨Wv, isOpen_biUnion fun _ _ => Metric.isOpen_ball, hs,
      hcl_Uv.trans Set.inter_subset_left, fun e hsrc p hp => ?_⟩
    have hpUv : p ∈ Uv := hcl_Uv (subset_closure hp)
    have hmem := Set.mem_iInter.mp hpUv.2 ⟨e, hsrc⟩
    subst hsrc
    exact hmem.2
  choose W_shr hW_shr using hper_v
  refine ⟨W_shr, fun v => ⟨(hW_shr v).1, (hW_shr v).2.1, (hW_shr v).2.2.1⟩, fun e p hp => ?_⟩
  simpa using (hW_shr (src e)).2.2.2 e rfl p hp

/-! ### Part 3: Basic Analytic Symbol Algebra, Stalkwise Linear Extension, and `h4AdUnit` -/

private lemma h4a_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h4a_f1DropOne_eq : f1ToDrop 0 f1ZOne = f1DropOne :=
  h4a_f1ToDrop_ofDrop 0 f1DropOne

private lemma h4a_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private lemma h4a_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hPQ : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => (hPQ d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1, fun r => ?_,
    fun K hK hKU => ?_⟩
  · have hce : Set.EqOn (f1Piece (f1ToDrop m P) r) (f1Piece (f1ToDrop m Q) r) U :=
      fun q hq => hPQ (m - r) q hq
    exact ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, hce⟩),
      fun q hq c hc => by
        rw [← hce (hP.2.2.1 q hq c hc), ← hce hq]; exact (hP.2.2.2.1 r).2 q hq c hc⟩
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      simpa [f1ToDrop, hPQ (m - r) q (hKU hq)] using hG r q hq⟩

private lemma h4a_f1ZIsAnalytic_zero {m : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4a_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega], hOU, hCU,
    fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
        have hp : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
          funext q; simp [f1Piece, h4a_f1DropOne_eq, f1DropOne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
        have hp : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => (0 : ℂ) := by
          funext q; simp [f1Piece, h4a_f1DropOne_eq, f1DropOne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · cases r with
    | zero => simp [h4a_f1DropOne_eq, f1DropOne]
    | succ r => simp [h4a_f1DropOne_eq, f1DropOne]

private lemma h4a_f1DropIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1DropIsAnalytic 0 U f1DropOne :=
  h4a_f1DropOne_eq ▸ (h4a_f1ZIsAnalytic_one hOU hCU).2

private lemma h4a_f1ZIsAnalytic_shift_up {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set k : ℕ := (m' - m).toNat
  have hk : (k : ℤ) = m' - m := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      have hzero : Set.EqOn (fun _ : F1PhasePt => (0 : ℂ)) (f1Piece (f1ToDrop m' P) r) U :=
        fun q hq => (hP.1 (m' - r) hgt q hq).symm
      exact ⟨fun q hq => analyticAt_const.congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, hzero⟩),
        fun q hq c hc => by
          rw [← hzero (hP.2.2.1 q hq c hc), ← hzero hq, mul_zero]⟩
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have hpiece : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := by
        ext q; simp [f1Piece, f1ToDrop, hsub]
      rw [hpiece, hsub]
      exact hP.2.2.2.1 (r - k)
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    let A' := max A 1
    have hA'_pos : 0 < A' := lt_max_of_lt_right zero_lt_one
    have hA_le : A ≤ A' := le_max_left A 1
    have h1_le : (1 : ℝ) ≤ A' := le_max_right A 1
    refine ⟨M, A', hM, hA'_pos, fun r q hq => ?_⟩
    by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      rw [show f1ToDrop m' P r q.1 q.2 = 0 from hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have h1 : ‖f1ToDrop m' P r q.1 q.2‖ = ‖f1ToDrop m P (r - k) q.1 q.2‖ := by
        simp [f1ToDrop, hsub]
      rw [h1]
      have h2 := hG (r - k) q hq
      have hpow : A ^ (r - k) ≤ A' ^ r := by
        calc A ^ (r - k) ≤ A' ^ (r - k) := pow_le_pow_left₀ hA.le hA_le _
          _ ≤ A' ^ r := pow_le_pow_right₀ h1_le (Nat.sub_le r k)
      have hfac : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le r k))
      calc ‖f1ToDrop m P (r - k) q.1 q.2‖
          ≤ M * A ^ (r - k) * ((r - k).factorial : ℝ) := h2
        _ ≤ M * A' ^ r * (r.factorial : ℝ) := by gcongr

private lemma h4a_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1,
      fun q hq c hc => by
        have hp := (hP.2.2.2.1 r).2 q hq c hc
        have hq' := (hQ.2.2.2.1 r).2 q hq c hc
        simp only [f1Piece, f1ToDrop] at hp hq'
        simp only [f1Piece, f1ToDrop, f1ZAdd, hp, hq', mul_add]⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKU
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKU
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
  have h1 := hG1 r q hq
  have h2 := hG2 r q hq
  have hA1le : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
  have hA2le : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
    _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
        gcongr
    _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private lemma h4a_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1,
      fun q hq s hs => by
        have hp := (hP.2.2.2.1 r).2 q hq s hs
        simp only [f1Piece, f1ToDrop] at hp
        simp only [f1Piece, f1ToDrop, f1ZSmul, hp]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
  simpa [f1ToDrop, f1ZSmul, norm_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)

private lemma h4a_f1ZIsAnalytic_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hdrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.2.2
  have htd : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) :=
    h4a_f1ToDrop_ofDrop (m + n) _
  exact ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, show ¬ d ≤ m + n by omega],
    htd.symm ▸ hdrop⟩

private lemma h4a_f1ZIsAnalytic_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hdrop := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).1
  have htd : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) :=
    h4a_f1ToDrop_ofDrop m _
  exact ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, show ¬ d ≤ m by omega],
    htd.symm ▸ hdrop⟩

private lemma h4a_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · have h1 := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
      (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1) (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).1
      (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ZProd, f1OfDrop, zero_add, hd, ↓reduceIte, h4a_f1DropOne_eq]
    rw [h1]; simp only [f1ToDrop, hsub]
  · have hnot : ¬ d ≤ 0 + m := by omega
    simp only [f1ZProd, f1OfDrop, hnot, ↓reduceIte]
    exact (hP.1 d (by omega) q hq).symm

private lemma h4a_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · have h1 := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
      (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1) (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.1
      (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ZProd, f1OfDrop, add_zero, hd, ↓reduceIte, h4a_f1DropOne_eq]
    rw [h1]; simp only [f1ToDrop, hsub]
  · have hnot : ¬ d ≤ m + 0 := by omega
    simp only [f1ZProd, f1OfDrop, hnot, ↓reduceIte]
    exact (hP.1 d (by omega) q hq).symm

private lemma h4a_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n l : ℤ} {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  by_cases hd : d ≤ m + n + l
  · have hassoc := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
      hP.2 hQ.2 hR.2).2.2.1 (m + n + l - d).toNat q hq
    have hPQ : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) :=
      h4a_f1ToDrop_ofDrop (m + n) _
    have hQR : f1ToDrop (n + l) (f1ZProd n l Q R) = f1DropProd (f1ToDrop n Q) (f1ToDrop l R) :=
      h4a_f1ToDrop_ofDrop (n + l) _
    have hd' : d ≤ m + (n + l) := by omega
    have heq : (m + (n + l) - d).toNat = (m + n + l - d).toNat := by omega
    change (if d ≤ m + n + l then f1DropProd (f1ToDrop (m + n) (f1ZProd m n P Q)) (f1ToDrop l R) (m + n + l - d).toNat q.1 q.2 else 0) =
      (if d ≤ m + (n + l) then f1DropProd (f1ToDrop m P) (f1ToDrop (n + l) (f1ZProd n l Q R)) (m + (n + l) - d).toNat q.1 q.2 else 0)
    rw [hPQ, hQR, heq]
    simp only [hd, hd', ↓reduceIte]
    exact hassoc
  · have hd' : ¬ d ≤ m + (n + l) := by omega
    simp only [f1ZProd, f1OfDrop, hd, hd', ↓reduceIte]

private lemma h4a_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · have hadj := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
      (m + n - d).toNat q hq
    have hPQ : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) :=
      h4a_f1ToDrop_ofDrop (m + n) _
    have hPa : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) :=
      h4a_f1ToDrop_ofDrop m _
    have hQa : f1ToDrop n (f1ZAdjoint n Q) = f1DropAdjoint (f1ToDrop n Q) :=
      h4a_f1ToDrop_ofDrop n _
    have hd' : d ≤ n + m := by omega
    have heq : (n + m - d).toNat = (m + n - d).toNat := by omega
    change (if d ≤ m + n then f1DropAdjoint (f1ToDrop (m + n) (f1ZProd m n P Q)) (m + n - d).toNat q.1 q.2 else 0) =
      (if d ≤ n + m then f1DropProd (f1ToDrop n (f1ZAdjoint n Q)) (f1ToDrop m (f1ZAdjoint m P)) (n + m - d).toNat q.1 q.2 else 0)
    rw [hPQ, hPa, hQa, heq]
    simp only [hd, hd', ↓reduceIte]
    exact hadj
  · have hd' : ¬ d ≤ n + m := by omega
    simp only [f1ZAdjoint, f1ZProd, f1OfDrop, hd, hd', ↓reduceIte]

private lemma h4a_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · have hinv := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
      (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.2.1 (m - d).toNat q hq
    have hPa : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) :=
      h4a_f1ToDrop_ofDrop m _
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    change (if d ≤ m then f1DropAdjoint (f1ToDrop m (f1ZAdjoint m P)) (m - d).toNat q.1 q.2 else 0) = P d q.1 q.2
    rw [hPa]
    simp only [hd, ↓reduceIte]
    rw [hinv]; simp only [f1ToDrop, hsub]
  · simp only [f1ZAdjoint, f1OfDrop, hd, ↓reduceIte]
    exact (hP.1 d (by omega) q hq).symm

private lemma h4a_f1ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  intro d q hq
  by_cases hd : d ≤ 0
  · have h1 := (hF1.2.2.1 U 0 0 f1DropOne f1DropOne
      (h4a_f1DropIsAnalytic_one hOU hCU) (h4a_f1DropIsAnalytic_one hOU hCU)).2.1 (0 - d).toNat q hq
    change (if d ≤ 0 then f1DropAdjoint (f1ToDrop 0 f1ZOne) (0 - d).toNat q.1 q.2 else 0) =
      (if d ≤ 0 then f1DropOne (0 - d).toNat q.1 q.2 else 0)
    rw [h4a_f1DropOne_eq]
    simp only [hd, ↓reduceIte]
    exact h1
  · simp only [f1ZAdjoint, f1ZOne, f1OfDrop, hd, ↓reduceIte]

private lemma h4a_f1ZAdjoint_principal (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) {q : F1PhasePt} (hq : q ∈ U) :
    f1Principal m (f1ZAdjoint m P) q = (-1 : ℂ) ^ m * f1Principal m P q := by
  have h0 := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.2.2.2.1 q hq
  simpa [f1Principal, f1ZAdjoint, f1OfDrop, f1ToDrop] using h0

private lemma h4a_f1ZProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h4a_f1DY_congr {U : Set F1PhasePt} (hOU : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U := fun q hq => by
  have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, huv⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4a_f1DP_congr {U : Set F1PhasePt} (hOU : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U := fun q hq => by
  have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, huv⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4a_f1DY_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DY i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ), (0 : F1Coord))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4a_f1DP_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DP i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : F1Coord), Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4a_f1DY_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DY i (fun w => u w + v w)) (fun w => f1DY i u w + f1DY i v w) U := fun q hq => by
  simp only [f1DY]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]; rfl

private lemma h4a_f1DP_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DP i (fun w => u w + v w)) (fun w => f1DP i u w + f1DP i v w) U := fun q hq => by
  simp only [f1DP]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]; rfl

private lemma h4a_f1DY_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DY i (fun w => c * u w)) (fun w => c * f1DY i u w) U := fun q hq => by
  simp only [f1DY]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]; rfl

private lemma h4a_f1DP_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DP i (fun w => c * u w)) (fun w => c * f1DP i u w) U := fun q hq => by
  simp only [f1DP]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]; rfl

private lemma h4a_f1IterY_congr {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), Set.EqOn f g U →
      Set.EqOn ((f1DY i)^[k] f) ((f1DY i)^[k] g) U := by
    intro i k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro f g hfg; simpa [Function.iterate_succ_apply'] using h4a_f1DY_congr hOU i (ih f g hfg)
  exact hstep 2 _ _ _ (hstep 1 _ _ _ (hstep 0 _ _ _ huv))

private lemma h4a_f1IterP_congr {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), Set.EqOn f g U →
      Set.EqOn ((f1DP i)^[k] f) ((f1DP i)^[k] g) U := by
    intro i k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro f g hfg; simpa [Function.iterate_succ_apply'] using h4a_f1DP_congr hOU i (ih f g hfg)
  exact hstep 2 _ _ _ (hstep 1 _ _ _ (hstep 0 _ _ _ huv))

private lemma h4a_f1IterP_add {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (f1IterP α (fun q => f q + g q)) (fun q => f1IterP α f q + f1IterP α g q) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      AnalyticOnNhd ℂ ((f1DP i)^[k] u) U ∧ AnalyticOnNhd ℂ ((f1DP i)^[k] v) U ∧
      Set.EqOn ((f1DP i)^[k] (fun q => u q + v q))
        (fun q => (f1DP i)^[k] u q + (f1DP i)^[k] v q) U := by
    intro i k; induction k with
    | zero => intro u v hu hv; exact ⟨hu, hv, fun _ _ => rfl⟩
    | succ k ih =>
        intro u v hu hv; obtain ⟨hu', hv', heq⟩ := ih u v hu hv
        refine ⟨by simpa [Function.iterate_succ_apply'] using h4a_f1DP_ana i hu',
          by simpa [Function.iterate_succ_apply'] using h4a_f1DP_ana i hv', fun q hq => ?_⟩
        simp only [Function.iterate_succ_apply']
        exact (h4a_f1DP_congr hOU i heq hq).trans (h4a_f1DP_add i hu' hv' hq)
  obtain ⟨hf0, hg0, h0⟩ := hstep 0 (α 0) f g hf hg
  obtain ⟨hf1, hg1, h1⟩ := hstep 1 (α 1) _ _ hf0 hg0
  obtain ⟨_, _, h2⟩ := hstep 2 (α 2) _ _ hf1 hg1
  have hiter : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U →
      Set.EqOn ((f1DP i)^[k] u) ((f1DP i)^[k] v) U := fun i k => by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro u v huv; simpa [Function.iterate_succ_apply'] using h4a_f1DP_congr hOU i (ih u v huv)
  have h01 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] fun q => f q + g q))
      (fun q => (f1DP 1)^[α 1] ((f1DP 0)^[α 0] f) q + (f1DP 1)^[α 1] ((f1DP 0)^[α 0] g) q) U :=
    fun q hq => (hiter 1 (α 1) _ _ h0 hq).trans (h1 hq)
  exact fun q hq => (hiter 2 (α 2) _ _ h01 hq).trans (h2 hq)

private lemma h4a_f1IterY_add {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (f1IterY α (fun q => f q + g q)) (fun q => f1IterY α f q + f1IterY α g q) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      AnalyticOnNhd ℂ ((f1DY i)^[k] u) U ∧ AnalyticOnNhd ℂ ((f1DY i)^[k] v) U ∧
      Set.EqOn ((f1DY i)^[k] (fun q => u q + v q))
        (fun q => (f1DY i)^[k] u q + (f1DY i)^[k] v q) U := by
    intro i k; induction k with
    | zero => intro u v hu hv; exact ⟨hu, hv, fun _ _ => rfl⟩
    | succ k ih =>
        intro u v hu hv; obtain ⟨hu', hv', heq⟩ := ih u v hu hv
        refine ⟨by simpa [Function.iterate_succ_apply'] using h4a_f1DY_ana i hu',
          by simpa [Function.iterate_succ_apply'] using h4a_f1DY_ana i hv', fun q hq => ?_⟩
        simp only [Function.iterate_succ_apply']
        exact (h4a_f1DY_congr hOU i heq hq).trans (h4a_f1DY_add i hu' hv' hq)
  obtain ⟨hf0, hg0, h0⟩ := hstep 0 (α 0) f g hf hg
  obtain ⟨hf1, hg1, h1⟩ := hstep 1 (α 1) _ _ hf0 hg0
  obtain ⟨_, _, h2⟩ := hstep 2 (α 2) _ _ hf1 hg1
  have hiter : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U →
      Set.EqOn ((f1DY i)^[k] u) ((f1DY i)^[k] v) U := fun i k => by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro u v huv; simpa [Function.iterate_succ_apply'] using h4a_f1DY_congr hOU i (ih u v huv)
  have h01 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] fun q => f q + g q))
      (fun q => (f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) q + (f1DY 1)^[α 1] ((f1DY 0)^[α 0] g) q) U :=
    fun q hq => (hiter 1 (α 1) _ _ h0 hq).trans (h1 hq)
  exact fun q hq => (hiter 2 (α 2) _ _ h01 hq).trans (h2 hq)

private lemma h4a_f1IterP_smul {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    (c : ℂ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterP α (fun q => c * f q)) (fun q => c * f1IterP α f q) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U →
      AnalyticOnNhd ℂ ((f1DP i)^[k] u) U ∧
      Set.EqOn ((f1DP i)^[k] (fun q => c * u q)) (fun q => c * (f1DP i)^[k] u q) U := by
    intro i k; induction k with
    | zero => intro u hu; exact ⟨hu, fun _ _ => rfl⟩
    | succ k ih =>
        intro u hu; obtain ⟨hu', heq⟩ := ih u hu
        refine ⟨by simpa [Function.iterate_succ_apply'] using h4a_f1DP_ana i hu', fun q hq => ?_⟩
        simp only [Function.iterate_succ_apply']
        exact (h4a_f1DP_congr hOU i heq hq).trans (h4a_f1DP_smul i c hu' hq)
  obtain ⟨hf0, h0⟩ := hstep 0 (α 0) f hf
  obtain ⟨hf1, h1⟩ := hstep 1 (α 1) _ hf0
  obtain ⟨_, h2⟩ := hstep 2 (α 2) _ hf1
  have hiter : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U →
      Set.EqOn ((f1DP i)^[k] u) ((f1DP i)^[k] v) U := fun i k => by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro u v huv; simpa [Function.iterate_succ_apply'] using h4a_f1DP_congr hOU i (ih u v huv)
  have h01 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] fun q => c * f q))
      (fun q => c * (f1DP 1)^[α 1] ((f1DP 0)^[α 0] f) q) U :=
    fun q hq => (hiter 1 (α 1) _ _ h0 hq).trans (h1 hq)
  exact fun q hq => (hiter 2 (α 2) _ _ h01 hq).trans (h2 hq)

private lemma h4a_f1IterY_smul {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    (c : ℂ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY α (fun q => c * f q)) (fun q => c * f1IterY α f q) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U →
      AnalyticOnNhd ℂ ((f1DY i)^[k] u) U ∧
      Set.EqOn ((f1DY i)^[k] (fun q => c * u q)) (fun q => c * (f1DY i)^[k] u q) U := by
    intro i k; induction k with
    | zero => intro u hu; exact ⟨hu, fun _ _ => rfl⟩
    | succ k ih =>
        intro u hu; obtain ⟨hu', heq⟩ := ih u hu
        refine ⟨by simpa [Function.iterate_succ_apply'] using h4a_f1DY_ana i hu', fun q hq => ?_⟩
        simp only [Function.iterate_succ_apply']
        exact (h4a_f1DY_congr hOU i heq hq).trans (h4a_f1DY_smul i c hu' hq)
  obtain ⟨hf0, h0⟩ := hstep 0 (α 0) f hf
  obtain ⟨hf1, h1⟩ := hstep 1 (α 1) _ hf0
  obtain ⟨_, h2⟩ := hstep 2 (α 2) _ hf1
  have hiter : ∀ (i : Fin 3) (k : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U →
      Set.EqOn ((f1DY i)^[k] u) ((f1DY i)^[k] v) U := fun i k => by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro u v huv; simpa [Function.iterate_succ_apply'] using h4a_f1DY_congr hOU i (ih u v huv)
  have h01 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] fun q => c * f q))
      (fun q => c * (f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) q) U :=
    fun q hq => (hiter 1 (α 1) _ _ h0 hq).trans (h1 hq)
  exact fun q hq => (hiter 2 (α 2) _ _ h01 hq).trans (h2 hq)

private lemma h4a_f1ZProd_congr {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    · congr 1
      exact h4a_f1IterP_congr hOU _ (fun z hz => hP (m - r) z hz) hq
    · exact h4a_f1IterY_congr hOU _ (fun z hz => hQ (n - s) z hz) hq
  · simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte]

private lemma h4a_f1ZAdjoint_congr {m : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  by_cases hd : d ≤ m
  · simp only [f1ZAdjoint, f1OfDrop, hd, ↓reduceIte, f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    exact h4a_f1IterP_congr hOU _ (h4a_f1IterY_congr hOU _
      (fun z hz => hP (m - r) (z.1, -z.2) (by simpa [neg_one_smul] using hCU z hz (-1) (by norm_num)))) hq
  · simp only [f1ZAdjoint, f1OfDrop, hd, ↓reduceIte]

private lemma h4a_f1ZProd_add_left {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    {P1 P2 Q : F1ZSym} (hP1 : f1ZIsAnalytic m U P1) (hP2 : f1ZIsAnalytic m U P2) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZAdd, f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    have hadd := h4a_f1IterP_add hOU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hP1.2.2.2.1 r).1 (hP2.2.2.2.1 r).1 hq
    have hpiece : f1Piece (f1ToDrop m (f1ZAdd P1 P2)) r =
        fun x => f1Piece (f1ToDrop m P1) r x + f1Piece (f1ToDrop m P2) r x := rfl
    rw [hpiece, hadd]; ring
  · simp only [f1ZAdd, f1ZProd, f1OfDrop, hd, ↓reduceIte, add_zero]

private lemma h4a_f1ZProd_add_right {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    {P Q1 Q2 : F1ZSym} (hQ1 : f1ZIsAnalytic n U Q1) (hQ2 : f1ZIsAnalytic n U Q2) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2)) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZAdd, f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    have hadd := h4a_f1IterY_add hOU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hQ1.2.2.2.1 s).1 (hQ2.2.2.2.1 s).1 hq
    have hpiece : f1Piece (f1ToDrop n (f1ZAdd Q1 Q2)) s =
        fun x => f1Piece (f1ToDrop n Q1) s x + f1Piece (f1ToDrop n Q2) s x := rfl
    rw [hpiece, hadd]; ring
  · simp only [f1ZAdd, f1ZProd, f1OfDrop, hd, ↓reduceIte, add_zero]

private lemma h4a_f1ZProd_smul_left {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    (c : ℂ) {P Q : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZSmul, f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hs := h4a_f1IterP_smul hOU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] c (hP.2.2.2.1 r).1 hq
    have hpiece : f1Piece (f1ToDrop m (f1ZSmul c P)) r = fun x => c * f1Piece (f1ToDrop m P) r x := rfl
    rw [hpiece, hs]; ring
  · simp only [f1ZSmul, f1ZProd, f1OfDrop, hd, ↓reduceIte, mul_zero]

private lemma h4a_f1ZProd_smul_right {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    (c : ℂ) {P Q : F1ZSym} (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZSmul, f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hs := h4a_f1IterY_smul hOU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] c (hQ.2.2.2.1 s).1 hq
    have hpiece : f1Piece (f1ToDrop n (f1ZSmul c Q)) s = fun x => c * f1Piece (f1ToDrop n Q) s x := rfl
    rw [hpiece, hs]; ring
  · simp only [f1ZSmul, f1ZProd, f1OfDrop, hd, ↓reduceIte, mul_zero]

private lemma h4a_f1ZProd_order_indep (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m1 m2 n1 n2 : ℤ} {P Q : F1ZSym}
    (hP1 : f1ZIsAnalytic m1 U P) (hP2 : f1ZIsAnalytic m2 U P)
    (hQ1 : f1ZIsAnalytic n1 U Q) (hQ2 : f1ZIsAnalytic n2 U Q) :
    f1ZEqOn U (f1ZProd m1 n1 P Q) (f1ZProd m2 n2 P Q) := by
  let M := max m1 m2
  let N := max n1 n2
  have h1 := (hF1.2.1 U m1 M n1 N P Q (le_max_left _ _) (le_max_left _ _) hP1 hQ1).1
  have h2 := (hF1.2.1 U m2 M n2 N P Q (le_max_right _ _) (le_max_right _ _) hP2 hQ2).1
  exact fun d q hq => (h1 d q hq).symm.trans (h2 d q hq)

private lemma h4a_f1FirstUnit_prod {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) :=
  ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 + 0 := by omega
      simp only [f1ZProd, f1OfDrop, hnot, ↓reduceIte],
   fun q hq => by
     have hpr := h4a_f1ZProd_principal 0 0 P Q q
     simp only [add_zero, f1Principal] at hpr
     rw [hpr, hP.2 q hq, hQ.2 q hq, one_mul]⟩

private lemma h4a_f1FirstUnit_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hPa : f1ZIsAnalytic 0 U P) (hP : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) :=
  ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp only [f1ZAdjoint, f1OfDrop, hnot, ↓reduceIte],
   fun q hq => by
     have hpr := h4a_f1ZAdjoint_principal hF1 hPa hq
     simp only [zpow_zero, one_mul, f1Principal] at hpr
     rw [hpr, hP.2 q hq]⟩

/-- Universal stalkwise `ℂ`-linear sheaf extension: given any family `Qt : ℤ → F1ZSym → F1ZSym`
that is germ-local, order-independent, and `ℂ`-linear on analytic germs at `Φ q`, produces a
globally `ℂ`-linear, germ-local map `φ : F1ZSym → F1ZSym` agreeing with `Qt m P` on every conic
open sub-pair `(V_src, V_tgt)` with `MapsTo Φ V_tgt V_src` and `f1ZIsAnalytic m V_src P`. -/
private lemma h4a_stalk_linear_ext
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {Qt : ℤ → F1ZSym → F1ZSym}
    (hwd : ∀ (q : F1PhasePt), q ∈ D_tgt →
      ∀ (m1 m2 : ℤ) (V1 V2 W : Set F1PhasePt) (P1 P2 : F1ZSym),
        IsOpen V1 → f1IsConic V1 → V1 ⊆ D_src → Φ q ∈ V1 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ D_src → Φ q ∈ V2 →
        IsOpen W → Φ q ∈ W → W ⊆ V1 ∩ V2 →
        f1ZIsAnalytic m1 V1 P1 → f1ZIsAnalytic m2 V2 P2 → f1ZEqOn W P1 P2 →
        ∀ d : ℤ, Qt m1 P1 d q.1 q.2 = Qt m2 P2 d q.1 q.2)
    (hlin : ∀ (q : F1PhasePt), q ∈ D_tgt →
      ∀ (m : ℤ) (V : Set F1PhasePt) (c : ℂ) (P1 P2 : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V →
        f1ZIsAnalytic m V P1 → f1ZIsAnalytic m V P2 →
        (∀ d : ℤ, Qt m (f1ZAdd P1 P2) d q.1 q.2 = Qt m P1 d q.1 q.2 + Qt m P2 d q.1 q.2) ∧
        (∀ d : ℤ, Qt m (f1ZSmul c P1) d q.1 q.2 = c * Qt m P1 d q.1 q.2)) :
    ∃ φ : F1ZSym → F1ZSym,
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → V_src ⊆ D_src → V_tgt ⊆ D_tgt → Set.MapsTo Φ V_tgt V_src →
        (∀ P Q, f1ZEqOn V_src P Q → f1ZEqOn V_tgt (φ P) (φ Q)) ∧
        (∀ P Q, f1ZEqOn V_tgt (φ (f1ZAdd P Q)) (f1ZAdd (φ P) (φ Q))) ∧
        (∀ c P, f1ZEqOn V_tgt (φ (f1ZSmul c P)) (f1ZSmul c (φ P)))) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        V_tgt ⊆ D_tgt → Set.MapsTo Φ V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ P) (Qt m P)) := by
  have hpt : ∀ (q : F1PhasePt), q ∈ D_tgt → ∃ T : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
      (∀ (W : Set F1PhasePt) (P Q : F1ZSym), IsOpen W → Φ q ∈ W → f1ZEqOn W P Q → T P = T Q) ∧
      (∀ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P →
        ∀ d : ℤ, T P d = Qt m P d q.1 q.2) := by
    intro q hq
    by_cases hexV : ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V
    · obtain ⟨V0, hOV0, hCV0, hV0D, hqV0⟩ := hexV
      let N : Submodule ℂ F1ZSym :=
        { carrier := {P : F1ZSym | ∃ W : Set F1PhasePt, IsOpen W ∧ Φ q ∈ W ∧ f1ZEqOn W P f1ZZero}
          zero_mem' := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
          add_mem' := by
            rintro P1 P2 ⟨W1, hO1, hq1, h1⟩ ⟨W2, hO2, hq2, h2⟩
            exact ⟨W1 ∩ W2, hO1.inter hO2, ⟨hq1, hq2⟩, fun d z hz => by
              change P1 d z.1 z.2 + P2 d z.1 z.2 = 0
              rw [h1 d z hz.1, h2 d z hz.2]; simp [f1ZZero]⟩
          smul_mem' := by
            rintro c P ⟨W, hOW, hqW, hP⟩
            exact ⟨W, hOW, hqW, fun d z hz => by
              change c * P d z.1 z.2 = 0; rw [hP d z hz]; simp [f1ZZero]⟩ }
      let π : F1ZSym →ₗ[ℂ] (F1ZSym ⧸ N) := N.mkQ
      let S : Submodule ℂ (F1ZSym ⧸ N) :=
        { carrier := {x | ∃ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
            IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V ∧ f1ZIsAnalytic m V P ∧ π P = x}
          zero_mem' := ⟨0, V0, f1ZZero, hOV0, hCV0, hV0D, hqV0, h4a_f1ZIsAnalytic_zero hOV0 hCV0,
            map_zero π⟩
          add_mem' := by
            rintro x1 x2 ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, rfl⟩
              ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, rfl⟩
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            let M := max m1 m2
            have hP1' := h4a_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4a_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4a_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4a_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            exact ⟨M, V, f1ZAdd P1 P2, hOV, hCV, Set.inter_subset_left.trans hS1, ⟨hq1, hq2⟩,
              h4a_f1ZIsAnalytic_add hP1' hP2', map_add π P1 P2⟩
          smul_mem' := by
            rintro c x ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
            exact ⟨m, V, f1ZSmul c P, hOV, hCV, hSV, hqV, h4a_f1ZIsAnalytic_smul c hP,
              map_smul π c P⟩ }
      have hwdS : ∀ (x : S) (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
          IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P → π P = x.1 →
          ∀ d : ℤ, Qt (Classical.choose x.2) (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2)))
            d q.1 q.2 = Qt m P d q.1 q.2 := by
        intro x m V P hOV hCV hSV hqV hP hπ d
        set m0 := Classical.choose x.2
        set V0' := Classical.choose (Classical.choose_spec x.2)
        set P0 := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        obtain ⟨hO0', hC0', hS0', hq0', hP0, hπ0⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
        have hsub0 : P0 - P ∈ N := (Submodule.Quotient.eq N).mp (hπ0.trans hπ.symm)
        obtain ⟨W0, hOW0, hqW0, hW0z⟩ := hsub0
        let W := W0 ∩ (V0' ∩ V)
        exact hwd q hq m0 m V0' V W P0 P hO0' hC0' hS0' hq0' hOV hCV hSV hqV
          (hOW0.inter (hO0'.inter hOV)) ⟨hqW0, hq0', hqV⟩ Set.inter_subset_right hP0 hP
          (fun k z hz => sub_eq_zero.mp (hW0z k z hz.1)) d
      let T0 : S →ₗ[ℂ] (ℤ → ℂ) :=
        { toFun := fun x d =>
            Qt (Classical.choose x.2)
              (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))) d q.1 q.2
          map_add' := fun x1 x2 => by
            obtain ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, hπ1⟩ := x1.2
            obtain ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, hπ2⟩ := x2.2
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            have hSV : V ⊆ D_src := Set.inter_subset_left.trans hS1
            have hqV : Φ q ∈ V := ⟨hq1, hq2⟩
            let M := max m1 m2
            have hP1' := h4a_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4a_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4a_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4a_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            funext d
            have hπsum : π (f1ZAdd P1 P2) = (x1 + x2).1 := by
              change π (P1 + P2) = x1.1 + x2.1; rw [map_add, hπ1, hπ2]
            rw [hwdS (x1 + x2) M V (f1ZAdd P1 P2) hOV hCV hSV hqV
              (h4a_f1ZIsAnalytic_add hP1' hP2') hπsum d,
              (hlin q hq M V 1 P1 P2 hOV hCV hSV hqV hP1' hP2').1 d]
            change Qt M P1 d q.1 q.2 + Qt M P2 d q.1 q.2 =
              Qt _ _ d q.1 q.2 + Qt _ _ d q.1 q.2
            rw [hwdS x1 M V P1 hOV hCV hSV hqV hP1' hπ1 d,
              hwdS x2 M V P2 hOV hCV hSV hqV hP2' hπ2 d]
          map_smul' := fun c x => by
            obtain ⟨m, V, P, hOV, hCV, hSV, hqV, hP, hπ⟩ := x.2
            funext d
            have hπsm : π (f1ZSmul c P) = (c • x).1 := by
              change π (c • P) = c • x.1; rw [map_smul, hπ]
            rw [hwdS (c • x) m V (f1ZSmul c P) hOV hCV hSV hqV (h4a_f1ZIsAnalytic_smul c hP) hπsm d,
              (hlin q hq m V c P P hOV hCV hSV hqV hP hP).2 d]
            change c * Qt m P d q.1 q.2 = c * Qt _ _ d q.1 q.2
            rw [hwdS x m V P hOV hCV hSV hqV hP hπ d] }
      obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
      let T : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := (T0.comp (Submodule.projectionOnto S Rcomp hRcomp)).comp π
      refine ⟨T, fun W P Q hOW hqW hPQ => ?_, fun m V P hOV hCV hSV hqV hP d => ?_⟩
      · have hπeq : π P = π Q := (Submodule.Quotient.eq N).mpr
          ⟨W, hOW, hqW, fun d z hz => sub_eq_zero.mpr (hPQ d z hz)⟩
        simp only [T, LinearMap.comp_apply, hπeq]
      · have hmem : π P ∈ S := ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
        simp only [T, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_left hRcomp ⟨π P, hmem⟩]
        exact hwdS ⟨π P, hmem⟩ m V P hOV hCV hSV hqV hP rfl d
    · refine ⟨0, fun _ _ _ _ _ _ => rfl, fun m V P hOV hCV hSV hqV _ _ =>
        (hexV ⟨V, hOV, hCV, hSV, hqV⟩).elim⟩
  choose T hTloc hTeq using fun q : D_tgt => hpt q.1 q.2
  let φ : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ D_tgt then T ⟨(y, p), h⟩ P d else 0
  refine ⟨φ, fun V_src V_tgt hOs _ hSt hMaps => ⟨?_, ?_, ?_⟩, fun V_src V_tgt m P hOs hCs hSs hSt hMaps hP => ?_⟩
  · intro P Q hPQ d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact congrFun (hTloc ⟨q, hSt hq⟩ V_src P Q hOs (hMaps hq) hPQ) d
  · intro P Q d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZAdd]
    change T ⟨q, hSt hq⟩ (P + Q) d = T ⟨q, hSt hq⟩ P d + T ⟨q, hSt hq⟩ Q d
    rw [map_add]; rfl
  · intro c P d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZSmul]
    change T ⟨q, hSt hq⟩ (c • P) d = c * T ⟨q, hSt hq⟩ P d
    rw [map_smul]; rfl
  · intro d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact hTeq ⟨q, hSt hq⟩ m V_src P hOs hCs hSs (hMaps hq) hP d

private lemma h4a_adUnit_exists (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {D : Set F1PhasePt} {U : F1ZSym}
    (_hOD : IsOpen D) (_hCD : f1IsConic D) (_hSD : D ⊆ f1ConicSector)
    (hUa : f1ZIsAnalytic 0 D U) (hU1 : f1FirstUnitClass D U)
    (hUL : f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 U) U) f1ZOne)
    (hUR : f1ZEqOn D (f1ZProd 0 0 U (f1ZAdjoint 0 U)) f1ZOne) :
    ∃ φ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap D D φ id ∧
      ∀ (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m V P →
        f1ZEqOn V (φ P) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) := by
  have hUadj_a : f1ZIsAnalytic 0 D (f1ZAdjoint 0 U) := h4a_f1ZIsAnalytic_adjoint hF1 hUa
  have hUadj_1 : f1FirstUnitClass D (f1ZAdjoint 0 U) := h4a_f1FirstUnit_adjoint hF1 hUa hU1
  let Qt : ℤ → F1ZSym → F1ZSym := fun m P => f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)
  obtain ⟨φ, hφ_lin, hφ_eq⟩ := h4a_stalk_linear_ext (D_src := D) (D_tgt := D) (Φ := id) (Qt := Qt)
    (fun q hq m1 m2 V1 V2 W P1 P2 hO1 hC1 hS1 hq1 hO2 hC2 hS2 hq2 hOW hqW hW12 hP1 hP2 hEq d => by
      -- Build conic thickening of W inside V1 ∩ V2 where P1 = P2 by homogeneity
      let Wc : Set F1PhasePt := {z ∈ V1 ∩ V2 | ∃ c : ℂ, c ≠ 0 ∧ (z.1, c • z.2) ∈ W}
      have hOWc : IsOpen Wc := by
        have hEq_uni : Wc = (V1 ∩ V2) ∩ ⋃ (c : {c : ℂ // c ≠ 0}),
            (fun z : F1PhasePt => (z.1, c.1 • z.2)) ⁻¹' W := by
          ext z
          simp only [Wc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage,
            Subtype.exists, exists_prop]
        rw [hEq_uni]
        exact (hO1.inter hO2).inter (isOpen_iUnion fun c =>
          hOW.preimage (continuous_fst.prodMk ((continuous_const (y := c.1)).smul continuous_snd)))
      have hCWc : f1IsConic Wc := fun z ⟨hz12, c, hc, hzc⟩ s hs =>
        ⟨⟨hC1 z hz12.1 s hs, hC2 z hz12.2 s hs⟩, c * s⁻¹, mul_ne_zero hc (inv_ne_zero hs), by
          simpa [smul_smul, mul_assoc, inv_mul_cancel₀ hs] using hzc⟩
      have hWc1 : Wc ⊆ V1 := fun z hz => hz.1.1
      have hWc2 : Wc ⊆ V2 := fun z hz => hz.1.2
      have hqWc : q ∈ Wc := ⟨⟨hq1, hq2⟩, 1, one_ne_zero, by simpa using hqW⟩
      have hEqWc : f1ZEqOn Wc P1 P2 := by
        intro k z ⟨⟨hz1, hz2⟩, c, hc, hzc⟩
        have h1 : P1 k z.1 (c • z.2) = c ^ k * P1 k z.1 z.2 := by
          by_cases hk : k ≤ m1
          · have hsub : m1 - ((m1 - k).toNat : ℤ) = k := by omega
            have hhom := (hP1.2.2.2.1 (m1 - k).toNat).2 z hz1 c hc
            simp only [f1Piece, f1ToDrop] at hhom
            rwa [hsub] at hhom
          · rw [hP1.1 k (by omega) _ (hC1 z hz1 c hc), hP1.1 k (by omega) z hz1, mul_zero]
        have h2 : P2 k z.1 (c • z.2) = c ^ k * P2 k z.1 z.2 := by
          by_cases hk : k ≤ m2
          · have hsub : m2 - ((m2 - k).toNat : ℤ) = k := by omega
            have hhom := (hP2.2.2.2.1 (m2 - k).toNat).2 z hz2 c hc
            simp only [f1Piece, f1ToDrop] at hhom
            rwa [hsub] at hhom
          · rw [hP2.1 k (by omega) _ (hC2 z hz2 c hc), hP2.1 k (by omega) z hz2, mul_zero]
        have hce : c ^ k * P1 k z.1 z.2 = c ^ k * P2 k z.1 z.2 := by
          rw [← h1, ← h2]; exact hEq k _ hzc
        exact mul_left_cancel₀ (zpow_ne_zero k hc) hce
      have hUWc := h4a_f1ZIsAnalytic_mono hOWc hCWc (hWc1.trans hS1) hUa
      have hUaWc := h4a_f1ZIsAnalytic_mono hOWc hCWc (hWc1.trans hS1) hUadj_a
      have hP1Wc := h4a_f1ZIsAnalytic_mono hOWc hCWc hWc1 hP1
      have hP2Wc := h4a_f1ZIsAnalytic_mono hOWc hCWc hWc2 hP2
      have hP1as2 : f1ZIsAnalytic m2 Wc P1 := h4a_f1ZIsAnalytic_congr hP2Wc (fun k z hz => (hEqWc k z hz).symm)
      have hUP_ord : f1ZEqOn Wc (f1ZProd 0 m1 U P1) (f1ZProd 0 m2 U P1) :=
        h4a_f1ZProd_order_indep hF1 hUWc hUWc hP1Wc hP1as2
      have hUP1 : f1ZIsAnalytic m1 Wc (f1ZProd 0 m1 U P1) := by
        simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUWc hP1Wc
      have hUP2 : f1ZIsAnalytic m2 Wc (f1ZProd 0 m2 U P1) := by
        simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUWc hP1as2
      have hUP1as2 : f1ZIsAnalytic m2 Wc (f1ZProd 0 m1 U P1) :=
        h4a_f1ZIsAnalytic_congr hUP2 (fun k z hz => (hUP_ord k z hz).symm)
      have hs1 := h4a_f1ZProd_order_indep hF1 hUP1 hUP1as2 hUaWc hUaWc d q hqWc
      have hs2 : f1ZProd m2 0 (f1ZProd 0 m1 U P1) (f1ZAdjoint 0 U) d q.1 q.2 =
          f1ZProd m2 0 (f1ZProd 0 m2 U P1) (f1ZAdjoint 0 U) d q.1 q.2 :=
        h4a_f1ZProd_congr hOWc hUP_ord (fun _ _ _ => rfl) d q hqWc
      have hs3 : f1ZProd m2 0 (f1ZProd 0 m2 U P1) (f1ZAdjoint 0 U) d q.1 q.2 =
          f1ZProd m2 0 (f1ZProd 0 m2 U P2) (f1ZAdjoint 0 U) d q.1 q.2 :=
        h4a_f1ZProd_congr hOWc
          (h4a_f1ZProd_congr hOWc (fun _ _ _ => rfl) hEqWc) (fun _ _ _ => rfl) d q hqWc
      exact hs1.trans (hs2.trans hs3))
    (fun q hq m V c P1 P2 hOV hCV hSV hqV hP1 hP2 => by
      have hUV := h4a_f1ZIsAnalytic_mono hOV hCV hSV hUa
      refine ⟨fun d => ?_, fun d => ?_⟩
      · have h1 : f1ZProd m 0 (f1ZProd 0 m U (f1ZAdd P1 P2)) (f1ZAdjoint 0 U) d q.1 q.2 =
            f1ZProd m 0 (f1ZAdd (f1ZProd 0 m U P1) (f1ZProd 0 m U P2)) (f1ZAdjoint 0 U) d q.1 q.2 :=
          h4a_f1ZProd_congr hOV (h4a_f1ZProd_add_right hOV hP1 hP2) (fun _ _ _ => rfl) d q hqV
        have h2 : f1ZProd m 0 (f1ZAdd (f1ZProd 0 m U P1) (f1ZProd 0 m U P2)) (f1ZAdjoint 0 U) d q.1 q.2 =
            f1ZAdd (f1ZProd m 0 (f1ZProd 0 m U P1) (f1ZAdjoint 0 U))
              (f1ZProd m 0 (f1ZProd 0 m U P2) (f1ZAdjoint 0 U)) d q.1 q.2 :=
          h4a_f1ZProd_add_left hOV
            (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUV hP1)
            (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUV hP2) d q hqV
        exact h1.trans h2
      · have h1 : f1ZProd m 0 (f1ZProd 0 m U (f1ZSmul c P1)) (f1ZAdjoint 0 U) d q.1 q.2 =
            f1ZProd m 0 (f1ZSmul c (f1ZProd 0 m U P1)) (f1ZAdjoint 0 U) d q.1 q.2 :=
          h4a_f1ZProd_congr hOV (h4a_f1ZProd_smul_right hOV c hP1) (fun _ _ _ => rfl) d q hqV
        have h2 : f1ZProd m 0 (f1ZSmul c (f1ZProd 0 m U P1)) (f1ZAdjoint 0 U) d q.1 q.2 =
            f1ZSmul c (f1ZProd m 0 (f1ZProd 0 m U P1) (f1ZAdjoint 0 U)) d q.1 q.2 :=
          h4a_f1ZProd_smul_left hOV c
            (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUV hP1) d q hqV
        exact h1.trans h2)
  refine ⟨φ, ?_, fun V m P hOV hCV hVD hP => hφ_eq V V m P hOV hCV hVD hVD (fun _ h => h) hP⟩
  intro V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps
  have hUVt := h4a_f1ZIsAnalytic_mono hOt hCt hSt hUa
  have hUaVt := h4a_f1ZIsAnalytic_mono hOt hCt hSt hUadj_a
  have h1Vt := h4a_f1ZIsAnalytic_one hOt hCt
  have h1Vs := h4a_f1ZIsAnalytic_one hOs hCs
  obtain ⟨hcong, hadd, hsmul⟩ := hφ_lin V_src V_tgt hOs hSs hSt hMaps
  refine ⟨hcong, ?_, hadd, hsmul, ?_, ?_, ?_⟩
  · intro d q hq
    have h1 := hφ_eq V_src V_tgt 0 f1ZOne hOs hCs hSs hSt hMaps h1Vs d q hq
    have h2 : f1ZProd 0 0 (f1ZProd 0 0 U f1ZOne) (f1ZAdjoint 0 U) d q.1 q.2 =
        f1ZProd 0 0 U (f1ZAdjoint 0 U) d q.1 q.2 :=
      h4a_f1ZProd_congr hOt (h4a_f1ZProd_one_right hF1 hUVt) (fun _ _ _ => rfl) d q hq
    exact h1.trans (h2.trans (hUR d q (hSt hq)))
  · intro m P hP
    have hPt := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hP
    have hUPt : f1ZIsAnalytic m V_tgt (f1ZProd 0 m U P) := by
      simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUVt hPt
    have hQt_a : f1ZIsAnalytic m V_tgt (Qt m P) := by
      simpa [add_zero] using h4a_f1ZIsAnalytic_prod hF1 hUPt hUaVt
    have hEq := hφ_eq V_src V_tgt m P hOs hCs hSs hSt hMaps hP
    refine ⟨h4a_f1ZIsAnalytic_congr hQt_a (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
    have hp := hEq m q hq
    have hp1 : f1Principal m (Qt m P) q = f1Principal m P q := by
      have h_a : f1Principal (m + 0) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) q =
          f1Principal m (f1ZProd 0 m U P) q * f1Principal 0 (f1ZAdjoint 0 U) q :=
        h4a_f1ZProd_principal m 0 _ _ q
      have h_b : f1Principal (0 + m) (f1ZProd 0 m U P) q = f1Principal 0 U q * f1Principal m P q :=
        h4a_f1ZProd_principal 0 m U P q
      simp only [add_zero] at h_a; simp only [zero_add] at h_b
      change f1Principal m (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) q = _
      rw [h_a, h_b]
      have hU0 : f1Principal 0 U q = 1 := hU1.2 q (hSt hq)
      have hUa0 : f1Principal 0 (f1ZAdjoint 0 U) q = 1 := hUadj_1.2 q (hSt hq)
      rw [hU0, hUa0, one_mul, mul_one]
    exact hp.trans hp1
  · intro m n P Q hP hQ d q hq
    have hPt := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hP
    have hQt := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hQ
    have hPQ := h4a_f1ZIsAnalytic_prod hF1 hP hQ
    have hPQt := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hPQ
    have hUPt : f1ZIsAnalytic m V_tgt (f1ZProd 0 m U P) := by
      simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUVt hPt
    have hUQt : f1ZIsAnalytic n V_tgt (f1ZProd 0 n U Q) := by
      simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUVt hQt
    have hφP_eq := hφ_eq V_src V_tgt m P hOs hCs hSs hSt hMaps hP
    have hφQ_eq := hφ_eq V_src V_tgt n Q hOs hCs hSs hSt hMaps hQ
    have hφPQ_eq := hφ_eq V_src V_tgt (m + n) (f1ZProd m n P Q) hOs hCs hSs hSt hMaps hPQ
    have h1 := hφPQ_eq d q hq
    have h2 : f1ZProd m n (φ P) (φ Q) d q.1 q.2 = f1ZProd m n (Qt m P) (Qt n Q) d q.1 q.2 :=
      h4a_f1ZProd_congr hOt hφP_eq hφQ_eq d q hq
    rw [h1, h2]
    -- Algebraic associativity: (U (P Q)) U* = ((U P) U*) ((U Q) U*)
    have h_a1 : f1ZEqOn V_tgt (f1ZProd (m + 0) (n + 0) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U))
        (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U)))
        (f1ZProd m (0 + (n + 0)) (f1ZProd 0 m U P)
          (f1ZProd 0 (n + 0) (f1ZAdjoint 0 U) (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U)))) :=
      h4a_f1ZProd_assoc hF1 hUPt hUaVt (by simpa [add_zero] using h4a_f1ZIsAnalytic_prod hF1 hUQt hUaVt)
    have h_a2 : f1ZEqOn V_tgt
        (f1ZProd 0 (n + 0) (f1ZAdjoint 0 U) (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U)))
        (f1ZProd (0 + n) 0 (f1ZProd 0 n (f1ZAdjoint 0 U) (f1ZProd 0 n U Q)) (f1ZAdjoint 0 U)) :=
      fun k z hz => (h4a_f1ZProd_assoc hF1 hUaVt hUQt hUaVt k z hz).symm
    have h_a3 : f1ZEqOn V_tgt (f1ZProd 0 n (f1ZAdjoint 0 U) (f1ZProd 0 n U Q)) Q := by
      intro k z hz
      calc f1ZProd 0 n (f1ZAdjoint 0 U) (f1ZProd 0 n U Q) k z.1 z.2
          = f1ZProd 0 n (f1ZProd 0 0 (f1ZAdjoint 0 U) U) Q k z.1 z.2 := by
            simpa [zero_add] using (h4a_f1ZProd_assoc hF1 hUaVt hUVt hQt k z hz).symm
        _ = f1ZProd 0 n f1ZOne Q k z.1 z.2 :=
            h4a_f1ZProd_congr hOt (fun r w hw => hUL r w (hSt hw)) (fun _ _ _ => rfl) k z hz
        _ = Q k z.1 z.2 := h4a_f1ZProd_one_left hF1 hQt k z hz
    have h_a2' : f1ZEqOn V_tgt
        (f1ZProd 0 (n + 0) (f1ZAdjoint 0 U) (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U)))
        (f1ZProd n 0 Q (f1ZAdjoint 0 U)) := fun k z hz => by
      have h2' : f1ZProd 0 (n + 0) (f1ZAdjoint 0 U) (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U)) k z.1 z.2 =
          f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 U) (f1ZProd 0 n U Q)) (f1ZAdjoint 0 U) k z.1 z.2 := by
        simpa [zero_add] using h_a2 k z hz
      exact h2'.trans (h4a_f1ZProd_congr hOt h_a3 (fun _ _ _ => rfl) k z hz)
    have h_a4 : f1ZEqOn V_tgt
        (f1ZProd m (0 + (n + 0)) (f1ZProd 0 m U P)
          (f1ZProd 0 (n + 0) (f1ZAdjoint 0 U) (f1ZProd n 0 (f1ZProd 0 n U Q) (f1ZAdjoint 0 U))))
        (f1ZProd m (n + 0) (f1ZProd 0 m U P) (f1ZProd n 0 Q (f1ZAdjoint 0 U))) := by
      rw [zero_add]
      exact h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) h_a2'
    have h_a5 : f1ZEqOn V_tgt
        (f1ZProd m (n + 0) (f1ZProd 0 m U P) (f1ZProd n 0 Q (f1ZAdjoint 0 U)))
        (f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m U P) Q) (f1ZAdjoint 0 U)) :=
      fun k z hz => (h4a_f1ZProd_assoc hF1 hUPt hQt hUaVt k z hz).symm
    have h_a6 : f1ZEqOn V_tgt (f1ZProd (0 + m) n (f1ZProd 0 m U P) Q) (f1ZProd 0 (m + n) U (f1ZProd m n P Q)) :=
      h4a_f1ZProd_assoc hF1 hUVt hPt hQt
    have h_a7 : f1ZEqOn V_tgt
        (f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m U P) Q) (f1ZAdjoint 0 U))
        (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) U (f1ZProd m n P Q)) (f1ZAdjoint 0 U)) :=
      h4a_f1ZProd_congr hOt (by simpa [zero_add] using h_a6) (fun _ _ _ => rfl)
    have h_fin := ((h_a1 d q hq).trans (h_a4 d q hq)).trans ((h_a5 d q hq).trans (h_a7 d q hq))
    simpa [add_zero] using h_fin.symm
  · intro m P hP d q hq
    have hPt := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hP
    have hPa := h4a_f1ZIsAnalytic_adjoint hF1 hP
    have hPat := h4a_f1ZIsAnalytic_mono hOt hCt hMaps hPa
    have hUPt : f1ZIsAnalytic m V_tgt (f1ZProd 0 m U P) := by
      simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUVt hPt
    have h1 := hφ_eq V_src V_tgt m (f1ZAdjoint m P) hOs hCs hSs hSt hMaps hPa d q hq
    have h2 : f1ZAdjoint m (φ P) d q.1 q.2 = f1ZAdjoint m (Qt m P) d q.1 q.2 :=
      h4a_f1ZAdjoint_congr hOt hCt (hφ_eq V_src V_tgt m P hOs hCs hSs hSt hMaps hP) d q hq
    rw [h1, h2]
    have h3 : f1ZAdjoint m (Qt m P) d q.1 q.2 =
        f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 U)) (f1ZAdjoint m (f1ZProd 0 m U P)) d q.1 q.2 := by
      simpa [add_zero] using h4a_f1ZAdjoint_prod hF1 hUPt hUaVt d q hq
    have h4 : f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 U)) (f1ZAdjoint m (f1ZProd 0 m U P)) d q.1 q.2 =
        f1ZProd 0 m U (f1ZProd m 0 (f1ZAdjoint m P) (f1ZAdjoint 0 U)) d q.1 q.2 :=
      h4a_f1ZProd_congr hOt (h4a_f1ZAdjoint_invol hF1 hUVt)
        (by simpa [zero_add] using h4a_f1ZAdjoint_prod hF1 hUVt hPt) d q hq
    have h5 : f1ZProd 0 m U (f1ZProd m 0 (f1ZAdjoint m P) (f1ZAdjoint 0 U)) d q.1 q.2 =
        Qt m (f1ZAdjoint m P) d q.1 q.2 := by
      simpa [add_zero, zero_add] using (h4a_f1ZProd_assoc hF1 hUVt hPat hUaVt d q hq).symm
    exact (h3.trans (h4.trans h5)).symm

private lemma h4a_adUnit_props (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {D : Set F1PhasePt} {U : F1ZSym}
    (hOD : IsOpen D) (hCD : f1IsConic D) (hSD : D ⊆ f1ConicSector)
    (hUa : f1ZIsAnalytic 0 D U) (hU1 : f1FirstUnitClass D U)
    (hUL : f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 U) U) f1ZOne)
    (hUR : f1ZEqOn D (f1ZProd 0 0 U (f1ZAdjoint 0 U)) f1ZOne) :
    f1IsSheafLocalOpMap D D (h4AdUnit D U) id ∧
    (∀ (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m V P →
      f1ZEqOn V (h4AdUnit D U P) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) ∧
      f1ZEqOn V (h4AdUnit D (f1ZAdjoint 0 U) (h4AdUnit D U P)) P ∧
      f1ZEqOn V (h4AdUnit D U (h4AdUnit D (f1ZAdjoint 0 U) P)) P) := by
  have hexU := h4a_adUnit_exists hF1 hOD hCD hSD hUa hU1 hUL hUR
  have hU_eq : h4AdUnit D U = hexU.choose := by simp only [h4AdUnit, hexU, ↓reduceDIte]
  obtain ⟨hU_sheaf, hU_val⟩ := hexU.choose_spec
  rw [← hU_eq] at hU_sheaf hU_val
  have hUa_a := h4a_f1ZIsAnalytic_adjoint hF1 hUa
  have hUa_1 := h4a_f1FirstUnit_adjoint hF1 hUa hU1
  have hUa_inv := h4a_f1ZAdjoint_invol hF1 hUa
  have hUa_L : f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZAdjoint 0 U)) (f1ZAdjoint 0 U)) f1ZOne :=
    fun d q hq => (h4a_f1ZProd_congr hOD hUa_inv (fun _ _ _ => rfl) d q hq).trans (hUR d q hq)
  have hUa_R : f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 U) (f1ZAdjoint 0 (f1ZAdjoint 0 U))) f1ZOne :=
    fun d q hq => (h4a_f1ZProd_congr hOD (fun _ _ _ => rfl) hUa_inv d q hq).trans (hUL d q hq)
  have hexUa := h4a_adUnit_exists hF1 hOD hCD hSD hUa_a hUa_1 hUa_L hUa_R
  have hUa_eq : h4AdUnit D (f1ZAdjoint 0 U) = hexUa.choose := by simp only [h4AdUnit, hexUa, ↓reduceDIte]
  obtain ⟨hUa_sheaf, hUa_val⟩ := hexUa.choose_spec
  rw [← hUa_eq] at hUa_sheaf hUa_val
  refine ⟨hU_sheaf, fun V m P hOV hCV hVD hP => ?_⟩
  have hUV := h4a_f1ZIsAnalytic_mono hOV hCV hVD hUa
  have hUaV := h4a_f1ZIsAnalytic_mono hOV hCV hVD hUa_a
  have hUP := h4a_f1ZIsAnalytic_prod hF1 hUV hP
  have hUaP := h4a_f1ZIsAnalytic_prod hF1 hUaV hP
  have hAdP_a := (hU_sheaf V V hOV hCV hVD hOV hCV hVD (fun _ h => h)).2.2.2.2.1 m P hP
  have hAdaP_a := (hUa_sheaf V V hOV hCV hVD hOV hCV hVD (fun _ h => h)).2.2.2.2.1 m P hP
  refine ⟨hU_val V m P hOV hCV hVD hP, fun d q hq => ?_, fun d q hq => ?_⟩
  · have h1 := hUa_val V m (h4AdUnit D U P) hOV hCV hVD hAdP_a.1 d q hq
    have h2 : f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) (h4AdUnit D U P)) (f1ZAdjoint 0 (f1ZAdjoint 0 U)) d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U))) U d q.1 q.2 :=
      h4a_f1ZProd_congr hOV
        (h4a_f1ZProd_congr hOV (fun _ _ _ => rfl) (hU_val V m P hOV hCV hVD hP))
        (fun k z hz => hUa_inv k z (hVD hz)) d q hq
    have h3 : f1ZEqOn V (f1ZProd 0 m (f1ZAdjoint 0 U) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)))
        (f1ZProd m 0 P (f1ZAdjoint 0 U)) := by
      intro k z hz
      have hb1 := (h4a_f1ZProd_assoc hF1 hUaV (by simpa [zero_add] using hUP) hUaV k z hz).symm
      have hb2 : f1ZEqOn V (f1ZProd 0 (0 + m) (f1ZAdjoint 0 U) (f1ZProd 0 m U P)) P := fun r w hw =>
        ((h4a_f1ZProd_assoc hF1 hUaV hUV hP r w hw).symm.trans
          (h4a_f1ZProd_congr hOV (fun a b hb => hUL a b (hVD hb)) (fun _ _ _ => rfl) r w hw)).trans
          (h4a_f1ZProd_one_left hF1 hP r w hw)
      have hb3 : f1ZProd (0 + m) 0 (f1ZProd 0 m (f1ZAdjoint 0 U) (f1ZProd 0 m U P)) (f1ZAdjoint 0 U) k z.1 z.2 =
          f1ZProd (0 + m) 0 P (f1ZAdjoint 0 U) k z.1 z.2 :=
        h4a_f1ZProd_congr hOV (by simpa [zero_add] using hb2) (fun _ _ _ => rfl) k z hz
      simpa [zero_add] using hb1.trans hb3
    have h4 : f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U))) U d q.1 q.2 =
        f1ZProd m 0 (f1ZProd m 0 P (f1ZAdjoint 0 U)) U d q.1 q.2 :=
      h4a_f1ZProd_congr hOV h3 (fun _ _ _ => rfl) d q hq
    have h5 : f1ZProd m 0 (f1ZProd m 0 P (f1ZAdjoint 0 U)) U d q.1 q.2 =
        f1ZProd m 0 P (f1ZProd 0 0 (f1ZAdjoint 0 U) U) d q.1 q.2 := by
      simpa only [add_zero] using h4a_f1ZProd_assoc hF1 hP hUaV hUV d q hq
    have h6 : f1ZProd m 0 P (f1ZProd 0 0 (f1ZAdjoint 0 U) U) d q.1 q.2 =
        f1ZProd m 0 P f1ZOne d q.1 q.2 :=
      h4a_f1ZProd_congr hOV (fun _ _ _ => rfl) (fun k z hz => hUL k z (hVD hz)) d q hq
    have h7 := h4a_f1ZProd_one_right hF1 hP d q hq
    exact h1.trans (h2.trans (h4.trans (h5.trans (h6.trans h7))))
  · have h1 := hU_val V m (h4AdUnit D (f1ZAdjoint 0 U) P) hOV hCV hVD hAdaP_a.1 d q hq
    have h2 : f1ZProd m 0 (f1ZProd 0 m U (h4AdUnit D (f1ZAdjoint 0 U) P)) (f1ZAdjoint 0 U) d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m U (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) P) (f1ZAdjoint 0 (f1ZAdjoint 0 U))))
          (f1ZAdjoint 0 U) d q.1 q.2 :=
      h4a_f1ZProd_congr hOV
        (h4a_f1ZProd_congr hOV (fun _ _ _ => rfl) (hUa_val V m P hOV hCV hVD hP))
        (fun _ _ _ => rfl) d q hq
    have h3 : f1ZEqOn V (f1ZProd 0 m U (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) P) (f1ZAdjoint 0 (f1ZAdjoint 0 U))))
        (f1ZProd m 0 P U) := by
      intro k z hz
      have hUaaV := h4a_f1ZIsAnalytic_adjoint hF1 hUaV
      have hb1 := (h4a_f1ZProd_assoc hF1 hUV (by simpa [zero_add] using hUaP) hUaaV k z hz).symm
      have hb2 : f1ZEqOn V (f1ZProd 0 (0 + m) U (f1ZProd 0 m (f1ZAdjoint 0 U) P)) P := fun r w hw =>
        ((h4a_f1ZProd_assoc hF1 hUV hUaV hP r w hw).symm.trans
          (h4a_f1ZProd_congr hOV (fun a b hb => hUR a b (hVD hb)) (fun _ _ _ => rfl) r w hw)).trans
          (h4a_f1ZProd_one_left hF1 hP r w hw)
      have hb3 : f1ZProd (0 + m) 0 (f1ZProd 0 m U (f1ZProd 0 m (f1ZAdjoint 0 U) P)) (f1ZAdjoint 0 (f1ZAdjoint 0 U)) k z.1 z.2 =
          f1ZProd (0 + m) 0 P U k z.1 z.2 :=
        h4a_f1ZProd_congr hOV (by simpa [zero_add] using hb2)
          (fun r w hw => hUa_inv r w (hVD hw)) k z hz
      simpa [zero_add] using hb1.trans hb3
    have h4 : f1ZProd m 0 (f1ZProd 0 m U (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) P) (f1ZAdjoint 0 (f1ZAdjoint 0 U))))
          (f1ZAdjoint 0 U) d q.1 q.2 =
        f1ZProd m 0 (f1ZProd m 0 P U) (f1ZAdjoint 0 U) d q.1 q.2 :=
      h4a_f1ZProd_congr hOV h3 (fun _ _ _ => rfl) d q hq
    have h5 : f1ZProd m 0 (f1ZProd m 0 P U) (f1ZAdjoint 0 U) d q.1 q.2 =
        f1ZProd m 0 P (f1ZProd 0 0 U (f1ZAdjoint 0 U)) d q.1 q.2 := by
      simpa only [add_zero] using h4a_f1ZProd_assoc hF1 hP hUV hUaV d q hq
    have h6 : f1ZProd m 0 P (f1ZProd 0 0 U (f1ZAdjoint 0 U)) d q.1 q.2 =
        f1ZProd m 0 P f1ZOne d q.1 q.2 :=
      h4a_f1ZProd_congr hOV (fun _ _ _ => rfl) (fun k z hz => hUR k z (hVD hz)) d q hq
    have h7 := h4a_f1ZProd_one_right hF1 hP d q hq
    exact h1.trans (h2.trans (h4.trans (h5.trans (h6.trans h7))))

private lemma h4a_localOpMap_comp {U1 U2 U3 : Set F1PhasePt}
    {g1 g2 : F1ZSym → F1ZSym} {E1 E2 E3 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hg1 : f1IsLocalOpMap U1 U2 g1 E1) (hg2 : f1IsLocalOpMap U2 U3 g2 E2)
    (hE : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P → ∀ q ∈ U3,
      E2 (f1Principal m (g1 P)) q = E3 (f1Principal m P) q) :
    f1IsLocalOpMap U1 U3 (fun P => g2 (g1 P)) E3 :=
  ⟨fun P Q hPQ => hg2.1 _ _ (hg1.1 P Q hPQ),
   fun d q hq => (hg2.1 _ _ hg1.2.1 d q hq).trans (hg2.2.1 d q hq),
   fun P Q d q hq => (hg2.1 _ _ (hg1.2.2.1 P Q) d q hq).trans (hg2.2.2.1 _ _ d q hq),
   fun c P d q hq => (hg2.1 _ _ (hg1.2.2.2.1 c P) d q hq).trans (hg2.2.2.2.1 c _ d q hq),
   fun m P hP => ⟨(hg2.2.2.2.2.1 m _ (hg1.2.2.2.2.1 m P hP).1).1,
     fun q hq => ((hg2.2.2.2.2.1 m _ (hg1.2.2.2.2.1 m P hP).1).2 q hq).trans (hE m P hP q hq)⟩,
   fun m n P Q hP hQ d q hq =>
     (hg2.1 _ _ (hg1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (hg2.2.2.2.2.2.1 m n _ _ (hg1.2.2.2.2.1 m P hP).1 (hg1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (hg2.1 _ _ (hg1.2.2.2.2.2.2 m P hP) d q hq).trans
       (hg2.2.2.2.2.2.2 m _ (hg1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma h4a_f1ZProd_drop1 {U : Set F1PhasePt} (hOU : IsOpen U)
    {P Q : F1ZSym} (hP1 : f1FirstUnitClass U P) (hQ1 : f1FirstUnitClass U Q)
    {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd 0 0 P Q (-1) q.1 q.2 = P (-1) q.1 q.2 + Q (-1) q.1 q.2 := by
  have hDP0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun i => by
    have heq := h4a_f1DP_congr hOU i (u := f1Piece (f1ToDrop 0 P) 0) (v := fun _ => (1 : ℂ))
      (fun z hz => by simpa [f1Piece, f1ToDrop] using hP1.2 z hz) hq
    rw [heq]; simp [f1DP]
  have hle : (-1 : ℤ) ≤ 0 + 0 := by omega
  have h1 : (0 + 0 - (-1 : ℤ)).toNat = 1 := rfl
  change (if (-1 : ℤ) ≤ 0 + 0 then f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) (0 + 0 - (-1 : ℤ)).toNat q.1 q.2 else 0) = _
  simp only [hle, h1, ↓reduceIte]
  simp only [f1DropProd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.sub_zero, Nat.sub_self, zero_add]
  have hms1 : f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (f1Piece (f1ToDrop 0 P) 0) q * f1IterY α (f1Piece (f1ToDrop 0 Q) 0) q) = 0 := by
    simp [f1MultiSum, Finset.sum_range_succ, f1IterP, hDP0]
  have hms0a : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (f1Piece (f1ToDrop 0 P) 0) q * f1IterY α (f1Piece (f1ToDrop 0 Q) 1) q) = Q (-1) q.1 q.2 := by
    simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hP1.2 q hq]
  have hms0b : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (f1Piece (f1ToDrop 0 P) 1) q * f1IterY α (f1Piece (f1ToDrop 0 Q) 0) q) = P (-1) q.1 q.2 := by
    simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hQ1.2 q hq]
  change (f1MultiSum 1 _ + f1MultiSum 0 _) + f1MultiSum 0 _ = _
  rw [hms1, hms0a, hms0b, zero_add, add_comm]

private lemma h4a_f1ModFNeg2_ad_trivial (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {W A : F1ZSym}
    (hWa : f1ZIsAnalytic 0 U W) (hW1 : f1FirstUnitClass U W)
    (hWR : f1ZEqOn U (f1ZProd 0 0 W (f1ZAdjoint 0 W)) f1ZOne)
    (_hAa : f1ZIsAnalytic 0 U A) (hA1 : f1FirstUnitClass U A) :
    f1ModFNeg2 U (f1ZProd 0 0 (f1ZProd 0 0 W A) (f1ZAdjoint 0 W)) A := by
  have hOU := hWa.2.1
  have hWa1 := h4a_f1FirstUnit_adjoint hF1 hWa hW1
  have hWA1 := h4a_f1FirstUnit_prod hW1 hA1
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hp := h4a_f1ZProd_principal 0 0 (f1ZProd 0 0 W A) (f1ZAdjoint 0 W) q
    simp only [add_zero, f1Principal] at hp
    rw [hp, hWA1.2 q hq, hWa1.2 q hq, one_mul, hA1.2 q hq]
  · have hW_cancel : W (-1) q.1 q.2 + f1ZAdjoint 0 W (-1) q.1 q.2 = 0 := by
      have h1 := h4a_f1ZProd_drop1 hOU hW1 hWa1 hq
      have h2 := hWR (-1) q hq
      have h3 : f1ZOne (-1) q.1 q.2 = 0 := by simp [f1ZOne, f1OfDrop, f1DropOne]
      exact h1.symm.trans (h2.trans h3)
    have h1 := h4a_f1ZProd_drop1 hOU hWA1 hWa1 hq
    have h2 := h4a_f1ZProd_drop1 hOU hW1 hA1 hq
    rw [h1, h2]
    linear_combination hW_cancel

private lemma h4a_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun r hr pt hpt => by simp [opModAdd, h1.1 r hr pt hpt, h2.1 r hr pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ⟨(h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1,
      fun pt hpt c hc => by
        have hm1 := (h1.2.2.2.2.1 r).2 pt hpt c hc
        have hm2 := (h2.2.2.2.2.1 r).2 pt hpt c hc
        simp only [h3ModPiece, opModToH3Form, opModAdd] at hm1 hm2 ⊢
        rw [hm1, hm2, mul_add]⟩,
    fun K hK hKW => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hK hKW
      obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hK hKW
      refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r pt hpt => ?_⟩
      have hA1le : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
      have hA2le : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
      calc ‖opModToH3Form d (opModAdd m1 m2) r pt.1 pt.2‖
          ≤ ‖opModToH3Form d m1 r pt.1 pt.2‖ + ‖opModToH3Form d m2 r pt.1 pt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hG1 r pt hpt) (hG2 r pt hpt)
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4a_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun r hr pt hpt => by simp [opModSmul, hv.1 r hr pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1,
      fun pt hpt s hs => by
        have hmv := (hv.2.2.2.2.1 r).2 pt hpt s hs
        simp only [h3ModPiece, opModToH3Form, opModSmul] at hmv ⊢
        rw [hmv]; ring⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKW
      exact ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r pt hpt => by
        simpa [opModToH3Form, opModSmul, norm_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left (hG r pt hpt) (norm_nonneg c)⟩⟩

private lemma h4a_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (h1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) :
    opModIsAnalytic d W v2 := by
  refine ⟨fun k hk pt hpt => (heq k pt hpt).symm.trans (h1.1 k hk pt hpt),
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · have hce : Set.EqOn (h3ModPiece (opModToH3Form d v1) r) (h3ModPiece (opModToH3Form d v2) r)
        (opModToH3Set W) := fun pt hpt => heq (d - r) ((pt.1 0, pt.1 1), pt.2) hpt
    exact ⟨fun pt hpt => ((h1.2.2.2.2.1 r).1 pt hpt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, h1.2.1.mem_nhds hpt, hce⟩),
      fun pt hpt c hc => by
        rw [← hce (h1.2.2.1 pt hpt c hc), ← hce hpt]
        exact (h1.2.2.2.2.1 r).2 pt hpt c hc⟩
  · obtain ⟨M, A, hM, hA, hG⟩ := h1.2.2.2.2.2 K hK hKW
    exact ⟨M, A, hM, hA, fun r pt hpt => by
      have hpe := heq (d - r) ((pt.1 0, pt.1 1), pt.2) (hKW hpt)
      simpa [opModToH3Form, ← hpe] using hG r pt hpt⟩

private lemma h4a_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW1 : IsOpen W1) (hCW1 : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d W1 v :=
  ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
   hOW1.preimage (Continuous.prodMk
     (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
       ((continuous_apply 1).comp continuous_fst)) continuous_snd),
   fun _ hpt c hc => (hCW1 _ hpt).2 c hc,
   fun _ hpt => (hCW1 _ hpt).1,
   fun r => ⟨(hv.2.2.2.2.1 r).1.mono fun _ hpt => hsub hpt,
     fun pt hpt c hc => (hv.2.2.2.2.1 r).2 pt (hsub hpt) c hc⟩,
   fun K hK hKW => hv.2.2.2.2.2 K hK (hKW.trans fun _ hpt => hsub hpt)⟩

private lemma h4a_opModGen0_isAnalytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun k hk _ _ => by simp [opModGen0, show k ≠ 0 by omega],
    hOW.preimage (Continuous.prodMk
      (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
        ((continuous_apply 1).comp continuous_fst)) continuous_snd),
    fun _ hpt c hc => (hCW _ hpt).2 c hc,
    fun _ hpt => (hCW _ hpt).1,
    fun r => ?_, fun K _ _ => ?_⟩
  · cases r with
    | zero =>
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) (r + 1) = fun _ => (0 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0, hne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => ?_⟩
    cases r with
    | zero => simp [opModToH3Form, opModGen0]
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        simp [opModToH3Form, opModGen0, hne]

private lemma h4a_f1ContactToPhase_continuous :
    Continuous (fun yt : (Fin 5 → ℂ) × ℂ => f1ContactToPhase yt.1 yt.2) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 0
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 1
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 4
      exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2
      exact continuous_snd
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 2
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 3
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4a_p1p1_dom_isOpen (σ τ : P1P1Chart) :
    IsOpen {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  have h1 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} := by
    by_cases h : σ.1 = τ.1
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.1) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} := by
    by_cases h : σ.2 = τ.2
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.2) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_snd.comp continuous_fst)
  exact h1.inter h2

private lemma h4a_p1p1_continuousOn (σ τ : P1P1Chart) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2))
      {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
    by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.1 h
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
    by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.2 h

private lemma h4a_p1p1_continuousAt (σ τ : P1P1Chart) {pt : (ℂ × ℂ) × ℂ}
    (h1 : σ.1 ≠ τ.1 → pt.1.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → pt.1.2 ≠ 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt :=
  (h4a_p1p1_continuousOn σ τ).continuousAt ((h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨h1, h2⟩)

/-! ### Part 3b: Unitary Cocycle Twisting `h4TwistOpTuple` -/

private lemma h4a_twist_op_tuple (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {W : ι → ι → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hW : ∀ i j,
      f1ZIsAnalytic 0 (O.OOp i j) (W i j) ∧
      f1FirstUnitClass (O.OOp i j) (W i j) ∧
      f1ZEqOn (O.OOp i j) (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (W i j)) f1ZOne ∧
      f1ZEqOn (O.OOp i j) (f1ZProd 0 0 (W i j) (f1ZAdjoint 0 (W i j))) f1ZOne)
    (hWii : ∀ i, f1ZEqOn (O.OOp i i) (W i i) f1ZOne) :
    opToCalibratedAffine (h4TwistOpTuple O W) = opToCalibratedAffine O ∧
    IsIndependentOperatorObjectV2 Lam (h4TwistOpTuple O W) := by
  refine ⟨rfl, ?_⟩
  rcases hO with ⟨hSQ, hPhiSheaf, hTripleSheaf, hDarb, hUsub, hOsub, hO3sub, hO4sub,
    hSkyCov, hU1T, hU1Id, hU1Coc, hCalAff, hModV2, hMarg⟩
  have hAdW : ∀ i j,
      f1IsSheafLocalOpMap (O.OOp i j) (O.OOp i j) (h4AdUnit (O.OOp i j) (W i j)) id ∧
      ∀ (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ O.OOp i j → f1ZIsAnalytic m V P →
        f1ZEqOn V (h4AdUnit (O.OOp i j) (W i j) P)
          (f1ZProd m 0 (f1ZProd 0 m (W i j) P) (f1ZAdjoint 0 (W i j))) := fun i j => by
    have hp := h4a_adUnit_props hF1 (hSQ.2.1 i j).1 (hSQ.2.1 i j).2.1
      ((hSQ.2.1 i j).2.2.trans (hUsub i).1) (hW i j).1 (hW i j).2.1 (hW i j).2.2.1 (hW i j).2.2.2
    exact ⟨hp.1, fun V m P hOV hCV hV hP => (hp.2 V m P hOV hCV hV hP).1⟩
  let O' := h4TwistOpTuple O W
  have hPhi'Sheaf : ∀ i j,
      f1IsSheafLocalOpMap (O'.UOp j) (O'.OOp i j) (O'.phiOp i j)
        (f1ContactSymplect (O'.phiY i j) (O'.cY i j)) := by
    intro i j V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps
    have h1 := hPhiSheaf i j V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps
    have h2 := (hAdW i j).1 V_tgt V_tgt hOt hCt hSt hOt hCt hSt (fun _ h => h)
    exact h4a_localOpMap_comp
      (g1 := O.phiOp i j)
      (g2 := h4AdUnit (O.OOp i j) (W i j))
      (E1 := fun f q => f (f1ContactSymplect (O.phiY i j) (O.cY i j) q))
      (E2 := fun f q => f (id q))
      (E3 := fun f q => f (f1ContactSymplect (O'.phiY i j) (O'.cY i j) q))
      h1 h2 (fun m P hP q hq => (h1.2.2.2.2.1 m P hP).2 q hq)
  -- Analyticity, first-unit class, and unitarity of COp' i j k on O3Op i j k
  have hCOp' : ∀ i j k,
      f1ZIsAnalytic 0 (O.O3Op i j k) (O'.COp i j k) ∧
      f1FirstUnitClass (O.O3Op i j k) (O'.COp i j k) ∧
      f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (O'.COp i j k)) (O'.COp i j k)) f1ZOne ∧
      f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (O'.COp i j k) (f1ZAdjoint 0 (O'.COp i j k))) f1ZOne := by
    intro i j k
    have hO3O := (hSQ.2.2.1 i j k).1
    have hO3C := (hSQ.2.2.1 i j k).2.1
    have hO3ij := (hSQ.2.2.1 i j k).2.2.1
    have hO3ik := (hSQ.2.2.1 i j k).2.2.2
    have hWij := h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ij (hW i j).1
    have hWik := h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ik (hW i k).1
    have hWikA := h4a_f1ZIsAnalytic_adjoint hF1 hWik
    have hC := (hSQ.2.2.2.2.2.2.2.1 i j k).1
    have hphi_loc := hSQ.2.2.2.2.2.1 i j k
    have hphiWjk_a := (hphi_loc.2.2.2.2.1 0 (W j k) (hW j k).1).1
    have hphiWjk_1 : f1FirstUnitClass (O.O3Op i j k) (O.phiOp i j (W j k)) :=
      ⟨hphiWjk_a.1, fun q hq => by
        rw [show O.phiOp i j (W j k) 0 q.1 q.2 = f1Principal 0 (O.phiOp i j (W j k)) q from rfl,
          (hphi_loc.2.2.2.2.1 0 (W j k) (hW j k).1).2 q hq]
        exact (hW j k).2.1.2 _ (hO3sub i j k hq)⟩
    have hphiWjk_L : f1ZEqOn (O.O3Op i j k)
        (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp i j (W j k))) (O.phiOp i j (W j k))) f1ZOne := by
      intro d q hq
      have ha := hphi_loc.2.2.2.2.2.2 0 (W j k) (hW j k).1
      have hp := hphi_loc.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 (W j k)) (W j k)
        (h4a_f1ZIsAnalytic_adjoint hF1 (hW j k).1) (hW j k).1
      have h1 : f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp i j (W j k))) (O.phiOp i j (W j k)) d q.1 q.2 =
          f1ZProd 0 0 (O.phiOp i j (f1ZAdjoint 0 (W j k))) (O.phiOp i j (W j k)) d q.1 q.2 :=
        h4a_f1ZProd_congr hO3O (fun r z hz => (ha r z hz).symm) (fun _ _ _ => rfl) d q hq
      have h2 := (hp d q hq).symm
      have h3 := (hphi_loc.1 _ _ (hW j k).2.2.1 d q hq).trans (hphi_loc.2.1 d q hq)
      exact h1.trans (h2.trans h3)
    have hphiWjk_R : f1ZEqOn (O.O3Op i j k)
        (f1ZProd 0 0 (O.phiOp i j (W j k)) (f1ZAdjoint 0 (O.phiOp i j (W j k)))) f1ZOne := by
      intro d q hq
      have ha := hphi_loc.2.2.2.2.2.2 0 (W j k) (hW j k).1
      have hp := hphi_loc.2.2.2.2.2.1 0 0 (W j k) (f1ZAdjoint 0 (W j k))
        (hW j k).1 (h4a_f1ZIsAnalytic_adjoint hF1 (hW j k).1)
      have h1 : f1ZProd 0 0 (O.phiOp i j (W j k)) (f1ZAdjoint 0 (O.phiOp i j (W j k))) d q.1 q.2 =
          f1ZProd 0 0 (O.phiOp i j (W j k)) (O.phiOp i j (f1ZAdjoint 0 (W j k))) d q.1 q.2 :=
        h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl) (fun r z hz => (ha r z hz).symm) d q hq
      have h2 := (hp d q hq).symm
      have h3 := (hphi_loc.1 _ _ (hW j k).2.2.2 d q hq).trans (hphi_loc.2.1 d q hq)
      exact h1.trans (h2.trans h3)
    -- Product of unitary order-0 normalized symbols is unitary order-0 normalized
    have hUnitProd : ∀ A B : F1ZSym,
        f1ZIsAnalytic 0 (O.O3Op i j k) A → f1FirstUnitClass (O.O3Op i j k) A →
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne →
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 A (f1ZAdjoint 0 A)) f1ZOne →
        f1ZIsAnalytic 0 (O.O3Op i j k) B → f1FirstUnitClass (O.O3Op i j k) B →
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne →
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 B (f1ZAdjoint 0 B)) f1ZOne →
        f1ZIsAnalytic 0 (O.O3Op i j k) (f1ZProd 0 0 A B) ∧
        f1FirstUnitClass (O.O3Op i j k) (f1ZProd 0 0 A B) ∧
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne ∧
        f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) f1ZOne := by
      intro A B hAa hA1 hAL hAR hBa hB1 hBL hBR
      have hABa : f1ZIsAnalytic 0 (O.O3Op i j k) (f1ZProd 0 0 A B) := h4a_f1ZIsAnalytic_prod hF1 hAa hBa
      have hAa' := h4a_f1ZIsAnalytic_adjoint hF1 hAa
      have hBa' := h4a_f1ZIsAnalytic_adjoint hF1 hBa
      refine ⟨hABa, h4a_f1FirstUnit_prod hA1 hB1, fun d q hq => ?_, fun d q hq => ?_⟩
      · calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) (f1ZProd 0 0 A B) d q.1 q.2 :=
              h4a_f1ZProd_congr hO3O (h4a_f1ZAdjoint_prod hF1 hAa hBa) (fun _ _ _ => rfl) d q hq
          _ = f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hBa' hAa' hABa d q hq
          _ = f1ZProd 0 0 (f1ZAdjoint 0 B) B d q.1 q.2 :=
              h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl)
                (fun r z hz => ((h4a_f1ZProd_assoc hF1 hAa' hAa hBa r z hz).symm.trans
                  (h4a_f1ZProd_congr hO3O hAL (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hBa r z hz)) d q hq
          _ = f1ZOne d q.1 q.2 := hBL d q hq
      · calc f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B)) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) d q.1 q.2 :=
              h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl) (h4a_f1ZAdjoint_prod hF1 hAa hBa) d q hq
          _ = f1ZProd 0 0 A (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hAa hBa (h4a_f1ZIsAnalytic_prod hF1 hBa' hAa') d q hq
          _ = f1ZProd 0 0 A (f1ZAdjoint 0 A) d q.1 q.2 :=
              h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl)
                (fun r z hz => ((h4a_f1ZProd_assoc hF1 hBa hBa' hAa' r z hz).symm.trans
                  (h4a_f1ZProd_congr hO3O hBR (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hAa' r z hz)) d q hq
          _ = f1ZOne d q.1 q.2 := hAR d q hq
    have h1 := hUnitProd (W i j) (O.phiOp i j (W j k)) hWij
      ⟨fun d hd q hq => (hW i j).2.1.1 d hd q (hO3ij hq), fun q hq => (hW i j).2.1.2 q (hO3ij hq)⟩
      (fun d q hq => (hW i j).2.2.1 d q (hO3ij hq)) (fun d q hq => (hW i j).2.2.2 d q (hO3ij hq))
      hphiWjk_a hphiWjk_1 hphiWjk_L hphiWjk_R
    have h2 := hUnitProd _ (O.COp i j k) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      hC (hSQ.2.2.2.2.2.2.2.1 i j k).2.1 (hSQ.2.2.2.2.2.2.2.1 i j k).2.2.1 (hSQ.2.2.2.2.2.2.2.1 i j k).2.2.2
    have hWikA_inv := h4a_f1ZAdjoint_invol hF1 hWik
    have hWikA_L : f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZAdjoint 0 (W i k))) (f1ZAdjoint 0 (W i k))) f1ZOne :=
      fun d q hq => (h4a_f1ZProd_congr hO3O hWikA_inv (fun _ _ _ => rfl) d q hq).trans ((hW i k).2.2.2 d q (hO3ik hq))
    have hWikA_R : f1ZEqOn (O.O3Op i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (W i k)) (f1ZAdjoint 0 (f1ZAdjoint 0 (W i k)))) f1ZOne :=
      fun d q hq => (h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl) hWikA_inv d q hq).trans ((hW i k).2.2.1 d q (hO3ik hq))
    exact hUnitProd _ (f1ZAdjoint 0 (W i k)) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      hWikA (h4a_f1FirstUnit_adjoint hF1 hWik ⟨fun d hd q hq => (hW i k).2.1.1 d hd q (hO3ik hq), fun q hq => (hW i k).2.1.2 q (hO3ik hq)⟩)
      hWikA_L hWikA_R
  -- Sheaf-local triple conjugation for O'
  have hTriple' : ∀ i j k V_k V_i,
      IsOpen V_k → f1IsConic V_k → V_k ⊆ O'.UOp k →
      IsOpen V_i → f1IsConic V_i → V_i ⊆ O'.O3Op i j k →
      Set.MapsTo (f1ContactSymplect (O'.phiY i k) (O'.cY i k)) V_i V_k →
      ∀ m P, f1ZIsAnalytic m V_k P →
        f1ZEqOn V_i (O'.phiOp i j (O'.phiOp j k P))
          (f1ZProd m 0 (f1ZProd 0 m (O'.COp i j k) (O'.phiOp i k P)) (f1ZAdjoint 0 (O'.COp i j k))) := by
    intro i j k V_k V_i hOk hCk hSk hOi hCi hSi hMaps m P hP
    have hVi_ij : V_i ⊆ O.OOp i j := hSi.trans (hSQ.2.2.1 i j k).2.2.1
    have hVi_ik : V_i ⊆ O.OOp i k := hSi.trans (hSQ.2.2.1 i j k).2.2.2
    -- Intermediate open V_j := {z ∈ O.OOp j k | Φ_{jk} z ∈ V_k}
    have hΦjk_cont : ContinuousOn (f1ContactSymplect (O.phiY j k) (O.cY j k)) (O.OOp j k) := by
      have hHol := hCalAff.1.1
      have hCon := hCalAff.1.2.1
      have hphiC : ContinuousOn (O.phiY j k) (O.OY j k) := (hHol.2.2.2.1 j k).continuousOn
      have hcC : ContinuousOn (O.cY j k) (O.OY j k) := (hCon.1.1 j k).continuousOn
      have hpiC : ContinuousOn f1PhaseToContact (O.OOp j k) := by
        refine continuousOn_pi.mpr fun idx => ?_
        fin_cases idx
        · exact (continuous_apply 0).comp continuous_fst |>.continuousOn
        · exact (continuous_apply 1).comp continuous_fst |>.continuousOn
        · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn
            fun q hq => (hUsub j).1 ((hSQ.2.1 j k).2.2 hq)
        · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn
            fun q hq => (hUsub j).1 ((hSQ.2.1 j k).2.2 hq)
        · exact (continuous_apply 2).comp continuous_fst |>.continuousOn
      have hφpi : ContinuousOn (fun q => O.phiY j k (f1PhaseToContact q)) (O.OOp j k) :=
        hphiC.comp hpiC (hOsub j k).1
      have hcpi : ContinuousOn (fun q => (O.cY j k (f1PhaseToContact q))⁻¹ * q.2 0) (O.OOp j k) :=
        ((hcC.comp hpiC (hOsub j k).1).inv₀ fun q hq => by
          have hm := (hCon.1.2.2 j k j _ ((hOsub j k).1 hq)
            (hHol.2.2.2.2.1 j k ((hOsub j k).1 hq))).trans
            (hCon.1.2.1 j _ ((hHol.2.1 j k).2 ((hOsub j k).1 hq)))
          exact right_ne_zero_of_mul_eq_one hm).mul
          ((continuous_apply 0).comp continuous_snd).continuousOn
      exact h4a_f1ContactToPhase_continuous.continuousOn.comp (hφpi.prodMk hcpi) (fun _ _ => Set.mem_univ _)
    let V_j : Set F1PhasePt := {z ∈ O.OOp j k | f1ContactSymplect (O.phiY j k) (O.cY j k) z ∈ V_k}
    have hOj : IsOpen V_j := hΦjk_cont.isOpen_inter_preimage (hSQ.2.1 j k).1 hOk
    have hCj : f1IsConic V_j := fun z hz c hc => by
      refine ⟨(hSQ.2.1 j k).2.1 z hz.1 c hc, ?_⟩
      have hsc : f1ContactSymplect (O.phiY j k) (O.cY j k) (z.1, c • z.2) =
          ((f1ContactSymplect (O.phiY j k) (O.cY j k) z).1,
            c • (f1ContactSymplect (O.phiY j k) (O.cY j k) z).2) := by
        have hpi : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
          ext idx; fin_cases idx <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
        refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpi])
          (funext fun idx => by fin_cases idx <;> simp [f1ContactSymplect, f1ContactToPhase, hpi] <;> ring)
      rw [hsc]; exact hCk _ hz.2 c hc
    have hMaps_ij : Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) V_i V_j := by
      intro q hq
      have hq3 := hSi hq
      have h1 : f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ O.OOp j k := hO3sub i j k hq3
      refine ⟨h1, ?_⟩
      have hq0 : q.2 0 ≠ 0 := (hUsub i).1 ((hSQ.2.1 i j).2.2 (hVi_ij hq))
      have hpiq := (hOsub i j).1 (hVi_ij hq)
      have hpi_ij : f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
          O.phiY i j (f1PhaseToContact q) := by
        have hm := (hCalAff.1.2.1.1.2.2 i j i _ hpiq (hCalAff.1.1.2.2.2.2.1 i j hpiq)).trans
          (hCalAff.1.2.1.1.2.1 i _ ((hCalAff.1.1.2.1 i j).2 hpiq))
        have hcne : O.cY i j (f1PhaseToContact q) ≠ 0 := right_ne_zero_of_mul_eq_one hm
        have hscale : (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
          mul_ne_zero (inv_ne_zero hcne) hq0
        have hscale' : (O.cY i j ![q.1 0, q.1 1, q.2 1 / q.2 0, q.2 2 / q.2 0, q.1 2])⁻¹ * q.2 0 ≠ 0 := hscale
        ext idx; fin_cases idx <;>
          simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel_left₀ _ hscale']
      have hpi_in_jk : O.phiY i j (f1PhaseToContact q) ∈ O.OY j k := by
        rw [← hpi_ij]; exact (hOsub j k).1 h1
      have hcoc_phi : O.phiY j k (O.phiY i j (f1PhaseToContact q)) = O.phiY i k (f1PhaseToContact q) :=
        (hCalAff.1.1.2.2.2.2.2.2.1 i j k _ hpiq hpi_in_jk).2
      have hcoc_c : O.cY j k (O.phiY i j (f1PhaseToContact q)) * O.cY i j (f1PhaseToContact q) =
          O.cY i k (f1PhaseToContact q) :=
        hCalAff.1.2.1.1.2.2 i j k _ hpiq hpi_in_jk
      have hcomp_eq : f1ContactSymplect (O.phiY j k) (O.cY j k)
          (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
          f1ContactSymplect (O.phiY i k) (O.cY i k) q := by
        rw [f1ContactSymplect, hpi_ij, hcoc_phi]
        change f1ContactToPhase (O.phiY i k (f1PhaseToContact q))
            ((O.cY j k (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) =
          f1ContactToPhase (O.phiY i k (f1PhaseToContact q)) ((O.cY i k (f1PhaseToContact q))⁻¹ * q.2 0)
        congr 1
        rw [← mul_assoc, ← mul_inv_rev, mul_comm (O.cY i j _), hcoc_c]
      rw [hcomp_eq]; exact hMaps hq
    have hphi_jk := hPhiSheaf j k V_k V_j hOk hCk hSk hOj hCj (Set.sep_subset _ _) (fun _ h => h.2)
    have hphi_ij := hPhiSheaf i j V_j V_i hOj hCj ((Set.sep_subset _ _).trans (hSQ.2.1 j k).2.2)
      hOi hCi hVi_ij hMaps_ij
    have hphi_ik := hPhiSheaf i k V_k V_i hOk hCk hSk hOi hCi hVi_ik hMaps
    have hjkP_a := (hphi_jk.2.2.2.2.1 m P hP).1
    have hAdjkP_eq := (hAdW j k).2 V_j m (O.phiOp j k P) hOj hCj (Set.sep_subset _ _) hjkP_a
    have hAdjkP_a := ((hAdW j k).1 V_j V_j hOj hCj (Set.sep_subset _ _) hOj hCj (Set.sep_subset _ _)
      (fun _ h => h)).2.2.2.2.1 m (O.phiOp j k P) hjkP_a
    have hWjk_j := h4a_f1ZIsAnalytic_mono hOj hCj (Set.sep_subset _ _) (hW j k).1
    have hWjkA_j := h4a_f1ZIsAnalytic_adjoint hF1 hWjk_j
    have hphiWjk_i := (hphi_ij.2.2.2.2.1 0 (W j k) hWjk_j).1
    have hphiWjkA_i := (hphi_ij.2.2.2.2.1 0 (f1ZAdjoint 0 (W j k)) hWjkA_j).1
    have hWij_i := h4a_f1ZIsAnalytic_mono hOi hCi hVi_ij (hW i j).1
    have hWijA_i := h4a_f1ZIsAnalytic_adjoint hF1 hWij_i
    have hWik_i := h4a_f1ZIsAnalytic_mono hOi hCi hVi_ik (hW i k).1
    have hWikA_i := h4a_f1ZIsAnalytic_adjoint hF1 hWik_i
    have hC_i := h4a_f1ZIsAnalytic_mono hOi hCi hSi (hSQ.2.2.2.2.2.2.2.1 i j k).1
    have hCA_i := h4a_f1ZIsAnalytic_adjoint hF1 hC_i
    have hQ_i := (hphi_ik.2.2.2.2.1 m P hP).1
    have hT_i := (hphi_ij.2.2.2.2.1 m (O.phiOp j k P) hjkP_a).1
    have hTr := hTripleSheaf i j k V_k V_i hOk hCk hSk hOi hCi hSi hMaps m P hP
    -- Compute both sides on V_i as Ad(Wij * phi_ij(Wjk) * C_ijk) (phi_ik P)
    have hLHS1 := (hAdW i j).2 V_i m (O.phiOp i j (O'.phiOp j k P)) hOi hCi hVi_ij
      (hphi_ij.2.2.2.2.1 m _ hAdjkP_a.1).1
    have hphi_Ad : f1ZEqOn V_i (O.phiOp i j (O'.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k P)))
          (f1ZAdjoint 0 (O.phiOp i j (W j k)))) := by
      intro d q hq
      calc O.phiOp i j (O'.phiOp j k P) d q.1 q.2
          = O.phiOp i j (f1ZProd m 0 (f1ZProd 0 m (W j k) (O.phiOp j k P)) (f1ZAdjoint 0 (W j k))) d q.1 q.2 :=
            hphi_ij.1 _ _ hAdjkP_eq d q hq
        _ = f1ZProd m 0 (O.phiOp i j (f1ZProd 0 m (W j k) (O.phiOp j k P)))
              (O.phiOp i j (f1ZAdjoint 0 (W j k))) d q.1 q.2 :=
            hphi_ij.2.2.2.2.2.1 m 0 (f1ZProd 0 m (W j k) (O.phiOp j k P)) (f1ZAdjoint 0 (W j k))
              (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hWjk_j hjkP_a) hWjkA_j d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k P)))
              (f1ZAdjoint 0 (O.phiOp i j (W j k))) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi
              (hphi_ij.2.2.2.2.2.1 0 m (W j k) (O.phiOp j k P) hWjk_j hjkP_a)
              (hphi_ij.2.2.2.2.2.2 0 (W j k) hWjk_j) d q hq
    -- Let M := Wij * phi_ij(Wjk) * C_ijk on V_i; LHS = M * Q * M^*, RHS = (M * Wik^*) * (Wik * Q * Wik^*) * (M * Wik^*)^*
    let M0 := f1ZProd 0 0 (W i j) (O.phiOp i j (W j k))
    let M := f1ZProd 0 0 M0 (O.COp i j k)
    have hM0_i : f1ZIsAnalytic 0 V_i M0 := h4a_f1ZIsAnalytic_prod hF1 hWij_i hphiWjk_i
    have hM_i : f1ZIsAnalytic 0 V_i M := h4a_f1ZIsAnalytic_prod hF1 hM0_i hC_i
    have hMA_i := h4a_f1ZIsAnalytic_adjoint hF1 hM_i
    have hM0A_i := h4a_f1ZIsAnalytic_adjoint hF1 hM0_i
    have hAd_comp : ∀ (A B : F1ZSym),
        f1ZIsAnalytic 0 V_i A → f1ZIsAnalytic 0 V_i B →
        ∀ (X : F1ZSym), f1ZIsAnalytic m V_i X →
        f1ZEqOn V_i
          (f1ZProd m 0 (f1ZProd 0 m A (f1ZProd m 0 (f1ZProd 0 m B X) (f1ZAdjoint 0 B))) (f1ZAdjoint 0 A))
          (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 A B) X) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) := by
      intro A B hAa hBa X hXa d q hq
      have hAa' := h4a_f1ZIsAnalytic_adjoint hF1 hAa
      have hBa' := h4a_f1ZIsAnalytic_adjoint hF1 hBa
      have hBX : f1ZIsAnalytic m V_i (f1ZProd 0 m B X) := by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hBa hXa
      have hABX_a : f1ZIsAnalytic m V_i (f1ZProd 0 m A (f1ZProd 0 m B X)) := by
        simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hAa hBX
      calc f1ZProd m 0 (f1ZProd 0 m A (f1ZProd m 0 (f1ZProd 0 m B X) (f1ZAdjoint 0 B))) (f1ZAdjoint 0 A) d q.1 q.2
          = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m A (f1ZProd 0 m B X)) (f1ZAdjoint 0 B)) (f1ZAdjoint 0 A) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi
              (fun r z hz => by simpa [add_zero, zero_add] using (h4a_f1ZProd_assoc hF1 hAa hBX hBa' r z hz).symm)
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m A (f1ZProd 0 m B X)) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) d q.1 q.2 := by
            simpa [add_zero] using h4a_f1ZProd_assoc hF1 hABX_a hBa' hAa' d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 A B) X) (f1ZAdjoint 0 (f1ZProd 0 0 A B)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi
              (fun r z hz => by simpa [zero_add] using (h4a_f1ZProd_assoc hF1 hAa hBa hXa r z hz).symm)
              (fun r z hz => (h4a_f1ZAdjoint_prod hF1 hAa hBa r z hz).symm) d q hq
    have hLHS_M : f1ZEqOn V_i (O'.phiOp i j (O'.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m M (O.phiOp i k P)) (f1ZAdjoint 0 M)) := by
      intro d q hq
      calc O'.phiOp i j (O'.phiOp j k P) d q.1 q.2
          = f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j (O'.phiOp j k P))) (f1ZAdjoint 0 (W i j)) d q.1 q.2 :=
            hLHS1 d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (W i j)
              (f1ZProd m 0 (f1ZProd 0 m (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k P)))
                (f1ZAdjoint 0 (O.phiOp i j (W j k))))) (f1ZAdjoint 0 (W i j)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi (h4a_f1ZProd_congr hOi (fun _ _ _ => rfl) hphi_Ad) (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m M0 (O.phiOp i j (O.phiOp j k P))) (f1ZAdjoint 0 M0) d q.1 q.2 :=
            hAd_comp (W i j) (O.phiOp i j (W j k)) hWij_i hphiWjk_i (O.phiOp i j (O.phiOp j k P)) hT_i d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m M0
              (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k))))
              (f1ZAdjoint 0 M0) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi (h4a_f1ZProd_congr hOi (fun _ _ _ => rfl) hTr) (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m M (O.phiOp i k P)) (f1ZAdjoint 0 M) d q.1 q.2 :=
            hAd_comp M0 (O.COp i j k) hM0_i hC_i (O.phiOp i k P) hQ_i d q hq
    have hRHS_M : f1ZEqOn V_i
        (f1ZProd m 0 (f1ZProd 0 m (O'.COp i j k) (O'.phiOp i k P)) (f1ZAdjoint 0 (O'.COp i j k)))
        (f1ZProd m 0 (f1ZProd 0 m M (O.phiOp i k P)) (f1ZAdjoint 0 M)) := by
      intro d q hq
      have hAdik := (hAdW i k).2 V_i m (O.phiOp i k P) hOi hCi hVi_ik hQ_i
      have hCOp'_i := h4a_f1ZIsAnalytic_mono hOi hCi hSi (hCOp' i j k).1
      have hCW : f1ZEqOn V_i (f1ZProd 0 0 (O'.COp i j k) (W i k)) M := fun r z hz =>
        ((h4a_f1ZProd_assoc hF1 hM_i hWikA_i hWik_i r z hz).trans
          (h4a_f1ZProd_congr hOi (fun _ _ _ => rfl) (fun a b hb => (hW i k).2.2.1 a b (hVi_ik hb)) r z hz)).trans
          (h4a_f1ZProd_one_right hF1 hM_i r z hz)
      calc f1ZProd m 0 (f1ZProd 0 m (O'.COp i j k) (O'.phiOp i k P)) (f1ZAdjoint 0 (O'.COp i j k)) d q.1 q.2
          = f1ZProd m 0 (f1ZProd 0 m (O'.COp i j k)
              (f1ZProd m 0 (f1ZProd 0 m (W i k) (O.phiOp i k P)) (f1ZAdjoint 0 (W i k))))
              (f1ZAdjoint 0 (O'.COp i j k)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi (h4a_f1ZProd_congr hOi (fun _ _ _ => rfl) hAdik) (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (O'.COp i j k) (W i k)) (O.phiOp i k P))
              (f1ZAdjoint 0 (f1ZProd 0 0 (O'.COp i j k) (W i k))) d q.1 q.2 :=
            hAd_comp (O'.COp i j k) (W i k) hCOp'_i hWik_i (O.phiOp i k P) hQ_i d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m M (O.phiOp i k P)) (f1ZAdjoint 0 M) d q.1 q.2 :=
            h4a_f1ZProd_congr hOi (h4a_f1ZProd_congr hOi hCW (fun _ _ _ => rfl))
              (h4a_f1ZAdjoint_congr hOi hCi hCW) d q hq
    exact fun d q hq => (hLHS_M d q hq).trans (hRHS_M d q hq).symm
  -- Quadruple algebroid equation for O' on O4Op i j k l
  have hQuad' : ∀ i j k l,
      f1ZEqOn (O'.O4Op i j k l)
        (f1ZProd 0 0 (O'.COp i j k) (O'.COp i k l))
        (f1ZProd 0 0 (O'.phiOp i j (O'.COp j k l)) (O'.COp i j l)) := by
    intro i j k l
    have hO4O := (hSQ.2.2.2.1 i j k l).1
    have hO4C := (hSQ.2.2.2.1 i j k l).2.1
    have h4ijk := (hSQ.2.2.2.1 i j k l).2.2.1
    have h4ikl := (hSQ.2.2.2.1 i j k l).2.2.2.1
    have h4ijl := (hSQ.2.2.2.1 i j k l).2.2.2.2
    have h4ij := h4ijk.trans (hSQ.2.2.1 i j k).2.2.1
    have h4ik := h4ijk.trans (hSQ.2.2.1 i j k).2.2.2
    have h4il := h4ikl.trans (hSQ.2.2.1 i k l).2.2.2
    have hWij := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ij (hW i j).1
    have hWijA := h4a_f1ZIsAnalytic_adjoint hF1 hWij
    have hWik := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ik (hW i k).1
    have hWikA := h4a_f1ZIsAnalytic_adjoint hF1 hWik
    have hWil := h4a_f1ZIsAnalytic_mono hO4O hO4C h4il (hW i l).1
    have hWilA := h4a_f1ZIsAnalytic_adjoint hF1 hWil
    have hCijk := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ijk (hSQ.2.2.2.2.2.2.2.1 i j k).1
    have hCikl := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ikl (hSQ.2.2.2.2.2.2.2.1 i k l).1
    have hCijl := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ijl (hSQ.2.2.2.2.2.2.2.1 i j l).1
    have hphi_ij4 := hSQ.2.2.2.2.2.2.1 i j k l
    have hphi_ij3 := hSQ.2.2.2.2.2.1 i j k
    have hphi_ik3 := hSQ.2.2.2.2.2.1 i k l
    have hphi_ij3l := hSQ.2.2.2.2.2.1 i j l
    have hphiWjk := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ijk (hphi_ij3.2.2.2.2.1 0 (W j k) (hW j k).1).1
    have hphiWkl := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ikl (hphi_ik3.2.2.2.2.1 0 (W k l) (hW k l).1).1
    have hphiWjl := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ijl (hphi_ij3l.2.2.2.2.1 0 (W j l) (hW j l).1).1
    have hphiWjlA := h4a_f1ZIsAnalytic_adjoint hF1 hphiWjl
    have hphiCjkl := (hphi_ij4.2.2.2.2.1 0 (O.COp j k l) (hSQ.2.2.2.2.2.2.2.1 j k l).1).1
    have hCjkl'_a := (hCOp' j k l).1
    have hphiCjkl' := (hphi_ij4.2.2.2.2.1 0 (O'.COp j k l) hCjkl'_a).1
    -- Both sides equal Wij * phi_ij(Wjk * phi_jk(Wkl) * C_jkl) * C_ijl * Wil^*
    -- First: C_ijk * phi_ik(Wkl) = phi_ij(phi_jk(Wkl)) * C_ijk (from triple conjugation of Wkl)
    have hMaps_ik4 : Set.MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) (O.O4Op i j k l) (O.OOp k l) :=
      h4ikl.trans (hO3sub i k l)
    have hTrWkl : f1ZEqOn (O.O4Op i j k l)
        (f1ZProd 0 0 (O.COp i j k) (O.phiOp i k (W k l)))
        (f1ZProd 0 0 (O.phiOp i j (O.phiOp j k (W k l))) (O.COp i j k)) := by
      have htr := hTripleSheaf i j k (O.OOp k l) (O.O4Op i j k l)
        (hSQ.2.1 k l).1 (hSQ.2.1 k l).2.1 (hSQ.2.1 k l).2.2 hO4O hO4C h4ijk hMaps_ik4 0 (W k l) (hW k l).1
      intro d q hq
      symm
      calc f1ZProd 0 0 (O.phiOp i j (O.phiOp j k (W k l))) (O.COp i j k) d q.1 q.2
          = f1ZProd 0 0
              (f1ZProd 0 0 (f1ZProd 0 0 (O.COp i j k) (O.phiOp i k (W k l))) (f1ZAdjoint 0 (O.COp i j k)))
              (O.COp i j k) d q.1 q.2 :=
            h4a_f1ZProd_congr hO4O htr (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (O.COp i j k) (O.phiOp i k (W k l)))
              (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp i j k)) (O.COp i j k)) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1
              (h4a_f1ZIsAnalytic_prod hF1 hCijk hphiWkl) (h4a_f1ZIsAnalytic_adjoint hF1 hCijk) hCijk d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (O.COp i j k) (O.phiOp i k (W k l))) f1ZOne d q.1 q.2 :=
            h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl)
              (fun r z hz => (hSQ.2.2.2.2.2.2.2.1 i j k).2.2.1 r z (h4ijk hz)) d q hq
        _ = f1ZProd 0 0 (O.COp i j k) (O.phiOp i k (W k l)) d q.1 q.2 :=
            h4a_f1ZProd_one_right hF1 (h4a_f1ZIsAnalytic_prod hF1 hCijk hphiWkl) d q hq
    -- Analyticity of phi_ij(phi_jk(Wkl)) on O4Op
    have hphiWjkkl_a : f1ZIsAnalytic 0 (O.O4Op i j k l) (O.phiOp i j (O.phiOp j k (W k l))) :=
      (hphi_ij4.2.2.2.2.1 0 (O.phiOp j k (W k l))
        ((hSQ.2.2.2.2.2.1 j k l).2.2.2.2.1 0 (W k l) (hW k l).1).1).1
    -- Common target expression: ((((Wij * phi_ij(Wjk)) * phi_ij(phi_jk(Wkl))) * phi_ij(C_jkl)) * C_ijl) * Wil^*
    let M1 := f1ZProd 0 0 (W i j) (O.phiOp i j (W j k))
    have hM1 : f1ZIsAnalytic 0 (O.O4Op i j k l) M1 := h4a_f1ZIsAnalytic_prod hF1 hWij hphiWjk
    let M2 := f1ZProd 0 0 M1 (O.phiOp i j (O.phiOp j k (W k l)))
    have hM2 : f1ZIsAnalytic 0 (O.O4Op i j k l) M2 := h4a_f1ZIsAnalytic_prod hF1 hM1 hphiWjkkl_a
    let M3 := f1ZProd 0 0 M2 (O.phiOp i j (O.COp j k l))
    have hM3 : f1ZIsAnalytic 0 (O.O4Op i j k l) M3 := h4a_f1ZIsAnalytic_prod hF1 hM2 hphiCjkl
    let M4 := f1ZProd 0 0 M3 (O.COp i j l)
    have hM4 : f1ZIsAnalytic 0 (O.O4Op i j k l) M4 := h4a_f1ZIsAnalytic_prod hF1 hM3 hCijl
    let Target := f1ZProd 0 0 M4 (f1ZAdjoint 0 (W i l))
    have hLHS_T : f1ZEqOn (O.O4Op i j k l) (f1ZProd 0 0 (O'.COp i j k) (O'.COp i k l)) Target := by
      have hM1C : f1ZIsAnalytic 0 (O.O4Op i j k l) (f1ZProd 0 0 M1 (O.COp i j k)) :=
        h4a_f1ZIsAnalytic_prod hF1 hM1 hCijk
      have hphiWklC : f1ZIsAnalytic 0 (O.O4Op i j k l) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)) :=
        h4a_f1ZIsAnalytic_prod hF1 hphiWkl hCikl
      have hC_kl : f1ZIsAnalytic 0 (O.O4Op i j k l) (f1ZProd 0 0 (f1ZProd 0 0 (W i k) (O.phiOp i k (W k l))) (O.COp i k l)) :=
        h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hWik hphiWkl) hCikl
      -- Cancel Wik^* * Wik
      have hstep1 : f1ZEqOn (O.O4Op i j k l) (f1ZProd 0 0 (O'.COp i j k) (O'.COp i k l))
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k)) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l))) (f1ZAdjoint 0 (W i l))) := by
        intro d q hq
        have a1 := h4a_f1ZProd_assoc hF1 hM1C hWikA (h4a_f1ZIsAnalytic_prod hF1 hC_kl hWilA) d q hq
        have a2 : f1ZEqOn (O.O4Op i j k l)
            (f1ZProd 0 0 (f1ZAdjoint 0 (W i k)) (O'.COp i k l))
            (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)) (f1ZAdjoint 0 (W i l))) := by
          intro r z hz
          have b1 := (h4a_f1ZProd_assoc hF1 hWikA hC_kl hWilA r z hz).symm
          have b2 : f1ZEqOn (O.O4Op i j k l)
              (f1ZProd 0 0 (f1ZAdjoint 0 (W i k)) (f1ZProd 0 0 (f1ZProd 0 0 (W i k) (O.phiOp i k (W k l))) (O.COp i k l)))
              (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)) := fun k' w hw =>
            ((h4a_f1ZProd_assoc hF1 hWikA (h4a_f1ZIsAnalytic_prod hF1 hWik hphiWkl) hCikl k' w hw).symm.trans
              (h4a_f1ZProd_congr hO4O (fun a b hb =>
                ((h4a_f1ZProd_assoc hF1 hWikA hWik hphiWkl a b hb).symm.trans
                  (h4a_f1ZProd_congr hO4O (fun c x hx => (hW i k).2.2.1 c x (h4ik hx)) (fun _ _ _ => rfl) a b hb)).trans
                  (h4a_f1ZProd_one_left hF1 hphiWkl a b hb)) (fun _ _ _ => rfl) k' w hw))
          exact b1.trans (h4a_f1ZProd_congr hO4O b2 (fun _ _ _ => rfl) r z hz)
        calc f1ZProd 0 0 (O'.COp i j k) (O'.COp i k l) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k))
                (f1ZProd 0 0 (f1ZAdjoint 0 (W i k)) (O'.COp i k l)) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hM1C hWikA (h4a_f1ZIsAnalytic_prod hF1 hC_kl hWilA) d q hq
          _ = f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k))
                (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)) (f1ZAdjoint 0 (W i l))) d q.1 q.2 :=
              h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl) a2 d q hq
          _ = f1ZProd 0 0
                (f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k)) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)))
                (f1ZAdjoint 0 (W i l)) d q.1 q.2 :=
              (h4a_f1ZProd_assoc hF1 hM1C hphiWklC hWilA d q hq).symm
      -- Commute C_ijk past phi_ik(Wkl) and apply quadruple law C_ijk C_ikl = phi_ij(C_jkl) C_ijl
      have hstep2 : f1ZEqOn (O.O4Op i j k l)
          (f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k)) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l))) M4 := by
        intro d q hq
        calc f1ZProd 0 0 (f1ZProd 0 0 M1 (O.COp i j k)) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l)) d q.1 q.2
            = f1ZProd 0 0 M1 (f1ZProd 0 0 (O.COp i j k) (f1ZProd 0 0 (O.phiOp i k (W k l)) (O.COp i k l))) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hM1 hCijk hphiWklC d q hq
          _ = f1ZProd 0 0 M1 (f1ZProd 0 0 (O.phiOp i j (O.phiOp j k (W k l)))
                (f1ZProd 0 0 (O.phiOp i j (O.COp j k l)) (O.COp i j l))) d q.1 q.2 :=
              h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl)
                (fun r z hz => ((h4a_f1ZProd_assoc hF1 hCijk hphiWkl hCikl r z hz).symm.trans
                  (h4a_f1ZProd_congr hO4O hTrWkl (fun _ _ _ => rfl) r z hz)).trans
                  ((h4a_f1ZProd_assoc hF1 hphiWjkkl_a hCijk hCikl r z hz).trans
                    (h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl) (hSQ.2.2.2.2.2.2.2.2.2 i j k l) r z hz))) d q hq
          _ = f1ZProd 0 0 M2 (f1ZProd 0 0 (O.phiOp i j (O.COp j k l)) (O.COp i j l)) d q.1 q.2 :=
              (h4a_f1ZProd_assoc hF1 hM1 hphiWjkkl_a (h4a_f1ZIsAnalytic_prod hF1 hphiCjkl hCijl) d q hq).symm
          _ = M4 d q.1 q.2 :=
              (h4a_f1ZProd_assoc hF1 hM2 hphiCjkl hCijl d q hq).symm
      exact fun d q hq => (hstep1 d q hq).trans (h4a_f1ZProd_congr hO4O hstep2 (fun _ _ _ => rfl) d q hq)
    have hRHS_T : f1ZEqOn (O.O4Op i j k l) (f1ZProd 0 0 (O'.phiOp i j (O'.COp j k l)) (O'.COp i j l)) Target := by
      have hAd_eq := (hAdW i j).2 (O.O4Op i j k l) 0 (O.phiOp i j (O'.COp j k l)) hO4O hO4C h4ij hphiCjkl'
      -- Expand O.phiOp i j (O'.COp j k l)
      have hWjk_3 := h4a_f1ZIsAnalytic_mono (hSQ.2.2.1 j k l).1 (hSQ.2.2.1 j k l).2.1 (hSQ.2.2.1 j k l).2.2.1 (hW j k).1
      have hWjl_3 := h4a_f1ZIsAnalytic_mono (hSQ.2.2.1 j k l).1 (hSQ.2.2.1 j k l).2.1 (hSQ.2.2.1 j k l).2.2.2 (hW j l).1
      have hWjlA_3 := h4a_f1ZIsAnalytic_adjoint hF1 hWjl_3
      have hphiWkl_3 := ((hSQ.2.2.2.2.2.1 j k l).2.2.2.2.1 0 (W k l) (hW k l).1).1
      have hCjkl_3 := (hSQ.2.2.2.2.2.2.2.1 j k l).1
      have hexp : f1ZEqOn (O.O4Op i j k l) (O.phiOp i j (O'.COp j k l))
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k (W k l))))
            (O.phiOp i j (O.COp j k l))) (f1ZAdjoint 0 (O.phiOp i j (W j l)))) := by
        intro d q hq
        calc O.phiOp i j (O'.COp j k l) d q.1 q.2
            = f1ZProd 0 0
                (O.phiOp i j (f1ZProd 0 0 (f1ZProd 0 0 (W j k) (O.phiOp j k (W k l))) (O.COp j k l)))
                (O.phiOp i j (f1ZAdjoint 0 (W j l))) d q.1 q.2 :=
              hphi_ij4.2.2.2.2.2.1 0 0
                (f1ZProd 0 0 (f1ZProd 0 0 (W j k) (O.phiOp j k (W k l))) (O.COp j k l)) (f1ZAdjoint 0 (W j l))
                (h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hWjk_3 hphiWkl_3) hCjkl_3) hWjlA_3 d q hq
          _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k (W k l))))
                (O.phiOp i j (O.COp j k l))) (f1ZAdjoint 0 (O.phiOp i j (W j l))) d q.1 q.2 :=
              h4a_f1ZProd_congr hO4O
                (fun r z hz =>
                  (hphi_ij4.2.2.2.2.2.1 0 0 (f1ZProd 0 0 (W j k) (O.phiOp j k (W k l))) (O.COp j k l)
                    (h4a_f1ZIsAnalytic_prod hF1 hWjk_3 hphiWkl_3) hCjkl_3 r z hz).trans
                    (h4a_f1ZProd_congr hO4O (hphi_ij4.2.2.2.2.2.1 0 0 (W j k) (O.phiOp j k (W k l)) hWjk_3 hphiWkl_3)
                      (fun _ _ _ => rfl) r z hz))
                (hphi_ij4.2.2.2.2.2.2 0 (W j l) hWjl_3) d q hq
      -- Cancel Wij^* * Wij and phi_ij(Wjl)^* * phi_ij(Wjl)
      have hphiWjl_L : f1ZEqOn (O.O4Op i j k l)
          (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp i j (W j l))) (O.phiOp i j (W j l))) f1ZOne := fun d q hq => by
        have ha := hphi_ij3l.2.2.2.2.2.2 0 (W j l) (hW j l).1
        have hp := hphi_ij3l.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 (W j l)) (W j l)
          (h4a_f1ZIsAnalytic_adjoint hF1 (hW j l).1) (hW j l).1
        exact (h4a_f1ZProd_congr hO4O (fun r z hz => (ha r z (h4ijl hz)).symm) (fun _ _ _ => rfl) d q hq).trans
          ((hp d q (h4ijl hq)).symm.trans ((hphi_ij3l.1 _ _ (hW j l).2.2.1 d q (h4ijl hq)).trans (hphi_ij3l.2.1 d q (h4ijl hq))))
      intro d q hq
      have hCOp'ijl := h4a_f1ZIsAnalytic_mono hO4O hO4C h4ijl (hCOp' i j l).1
      have hWijA_C : f1ZEqOn (O.O4Op i j k l)
          (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (O'.COp i j l))
          (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) (f1ZAdjoint 0 (W i l))) := fun r z hz => by
        have hijl_pre := h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hWij hphiWjl) hCijl
        have b1 := (h4a_f1ZProd_assoc hF1 hWijA hijl_pre hWilA r z hz).symm
        have b2 : f1ZEqOn (O.O4Op i j k l)
            (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (W j l))) (O.COp i j l)))
            (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) := fun k' w hw =>
          (h4a_f1ZProd_assoc hF1 hWijA (h4a_f1ZIsAnalytic_prod hF1 hWij hphiWjl) hCijl k' w hw).symm.trans
            (h4a_f1ZProd_congr hO4O (fun a b hb =>
              ((h4a_f1ZProd_assoc hF1 hWijA hWij hphiWjl a b hb).symm.trans
                (h4a_f1ZProd_congr hO4O (fun c x hx => (hW i j).2.2.1 c x (h4ij hx)) (fun _ _ _ => rfl) a b hb)).trans
                (h4a_f1ZProd_one_left hF1 hphiWjl a b hb)) (fun _ _ _ => rfl) k' w hw)
        exact b1.trans (h4a_f1ZProd_congr hO4O b2 (fun _ _ _ => rfl) r z hz)
      have hInner : f1ZEqOn (O.O4Op i j k l)
          (f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l)))
            (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l))) M4 := by
        let X0 := f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i j (W j k)) (O.phiOp i j (O.phiOp j k (W k l))))
          (O.phiOp i j (O.COp j k l))
        have hX0 : f1ZIsAnalytic 0 (O.O4Op i j k l) X0 :=
          h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hphiWjk hphiWjkkl_a) hphiCjkl
        have hWX0 : f1ZEqOn (O.O4Op i j k l) (f1ZProd 0 0 (W i j) X0) M3 := fun r z hz =>
          ((h4a_f1ZProd_assoc hF1 hWij (h4a_f1ZIsAnalytic_prod hF1 hphiWjk hphiWjkkl_a) hphiCjkl r z hz).symm.trans
            (h4a_f1ZProd_congr hO4O (fun a b hb =>
              (h4a_f1ZProd_assoc hF1 hWij hphiWjk hphiWjkkl_a a b hb).symm) (fun _ _ _ => rfl) r z hz))
        intro r z hz
        calc f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l)))
              (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) r z.1 z.2
            = f1ZProd 0 0 (f1ZProd 0 0 (W i j) (f1ZProd 0 0 X0 (f1ZAdjoint 0 (O.phiOp i j (W j l)))))
                (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) r z.1 z.2 :=
              h4a_f1ZProd_congr hO4O (h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl) hexp) (fun _ _ _ => rfl) r z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (W i j) X0) (f1ZAdjoint 0 (O.phiOp i j (W j l))))
                (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) r z.1 z.2 :=
              h4a_f1ZProd_congr hO4O (fun a b hb => (h4a_f1ZProd_assoc hF1 hWij hX0 hphiWjlA a b hb).symm)
                (fun _ _ _ => rfl) r z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 (W i j) X0)
                (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp i j (W j l)))
                  (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l))) r z.1 z.2 :=
              h4a_f1ZProd_assoc hF1 (h4a_f1ZIsAnalytic_prod hF1 hWij hX0) hphiWjlA
                (h4a_f1ZIsAnalytic_prod hF1 hphiWjl hCijl) r z hz
          _ = M4 r z.1 z.2 :=
              h4a_f1ZProd_congr hO4O hWX0
                (fun a b hb => ((h4a_f1ZProd_assoc hF1 hphiWjlA hphiWjl hCijl a b hb).symm.trans
                  (h4a_f1ZProd_congr hO4O hphiWjl_L (fun _ _ _ => rfl) a b hb)).trans
                  (h4a_f1ZProd_one_left hF1 hCijl a b hb)) r z hz
      calc f1ZProd 0 0 (O'.phiOp i j (O'.COp j k l)) (O'.COp i j l) d q.1 q.2
          = f1ZProd 0 0
              (f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l))) (f1ZAdjoint 0 (W i j)))
              (O'.COp i j l) d q.1 q.2 :=
            h4a_f1ZProd_congr hO4O hAd_eq (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l)))
              (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (O'.COp i j l)) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1 (h4a_f1ZIsAnalytic_prod hF1 hWij hphiCjkl') hWijA hCOp'ijl d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l)))
              (f1ZProd 0 0 (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)) (f1ZAdjoint 0 (W i l))) d q.1 q.2 :=
            h4a_f1ZProd_congr hO4O (fun _ _ _ => rfl) hWijA_C d q hq
        _ = f1ZProd 0 0
              (f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (O'.COp j k l)))
                (f1ZProd 0 0 (O.phiOp i j (W j l)) (O.COp i j l)))
              (f1ZAdjoint 0 (W i l)) d q.1 q.2 :=
            (h4a_f1ZProd_assoc hF1 (h4a_f1ZIsAnalytic_prod hF1 hWij hphiCjkl')
              (h4a_f1ZIsAnalytic_prod hF1 hphiWjl hCijl) hWilA d q hq).symm
        _ = Target d q.1 q.2 :=
            h4a_f1ZProd_congr hO4O hInner (fun _ _ _ => rfl) d q hq
    exact fun d q hq => (hLHS_T d q hq).trans (hRHS_T d q hq).symm
  -- Now assemble all conjuncts of IsIndependentOperatorObjectV2 Lam O'
  refine ⟨⟨hSQ.1, hSQ.2.1, hSQ.2.2.1, hSQ.2.2.2.1,
    fun i j => hPhi'Sheaf i j (O.UOp j) (O.OOp i j) (hSQ.1 j).1 (hSQ.1 j).2 (subset_refl _)
      (hSQ.2.1 i j).1 (hSQ.2.1 i j).2.1 (subset_refl _) (fun q hq => (hSQ.2.1 j i).2.2 ((hOsub i j).2 hq)),
    fun i j k => hPhi'Sheaf i j (O.OOp j k) (O.O3Op i j k) (hSQ.2.1 j k).1 (hSQ.2.1 j k).2.1
      (hSQ.2.1 j k).2.2 (hSQ.2.2.1 i j k).1 (hSQ.2.2.1 i j k).2.1 (hSQ.2.2.1 i j k).2.2.1 (hO3sub i j k),
    fun i j k l => hPhi'Sheaf i j (O.O3Op j k l) (O.O4Op i j k l) (hSQ.2.2.1 j k l).1 (hSQ.2.2.1 j k l).2.1
      ((hSQ.2.2.1 j k l).2.2.1.trans (hSQ.2.1 j k).2.2) (hSQ.2.2.2.1 i j k l).1 (hSQ.2.2.2.1 i j k l).2.1
      ((hSQ.2.2.2.1 i j k l).2.2.1.trans (hSQ.2.2.1 i j k).2.2.1) (hO4sub i j k l),
    hCOp',
    fun i j k m P hP => hTriple' i j k (O.UOp k) (O.O3Op i j k) (hSQ.1 k).1 (hSQ.1 k).2 (subset_refl _)
      (hSQ.2.2.1 i j k).1 (hSQ.2.2.1 i j k).2.1 (subset_refl _)
      (fun q hq => (hSQ.2.1 k i).2.2 ((hOsub i k).2 ((hSQ.2.2.1 i j k).2.2.2 hq))) m P hP,
    hQuad'⟩,
    hPhi'Sheaf, hTriple', hDarb, hUsub, hOsub, hO3sub, hO4sub, hSkyCov, hU1T, hU1Id, ?_, hCalAff, ?_, ?_⟩
  · -- u1Torsor cocycle mod F_{-2}: Ad(W i j) acts trivially on 𝒰_1
    intro i j k
    have hO3O := (hSQ.2.2.1 i j k).1
    have hO3C := (hSQ.2.2.1 i j k).2.1
    have hO3ij := (hSQ.2.2.1 i j k).2.2.1
    have hphiU := ((hSQ.2.2.2.2.2.1 i j k).2.2.2.2.1 0 (O.u1Torsor j k) (hU1T j k).1)
    have hphiU1 : f1FirstUnitClass (O.O3Op i j k) (O.phiOp i j (O.u1Torsor j k)) :=
      ⟨hphiU.1.1, fun q hq => by
        rw [show O.phiOp i j (O.u1Torsor j k) 0 q.1 q.2 = f1Principal 0 (O.phiOp i j (O.u1Torsor j k)) q from rfl,
          hphiU.2 q hq]
        exact (hU1T j k).2.1.2 _ (hO3sub i j k hq)⟩
    have hAd_eq := (hAdW i j).2 (O.O3Op i j k) 0 (O.phiOp i j (O.u1Torsor j k)) hO3O hO3C hO3ij hphiU.1
    have htriv := h4a_f1ModFNeg2_ad_trivial hF1
      (h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ij (hW i j).1)
      ⟨fun d hd q hq => (hW i j).2.1.1 d hd q (hO3ij hq), fun q hq => (hW i j).2.1.2 q (hO3ij hq)⟩
      (fun d q hq => (hW i j).2.2.2 d q (hO3ij hq)) hphiU.1 hphiU1
    have hAd_mod : f1ModFNeg2 (O.O3Op i j k) (O'.phiOp i j (O.u1Torsor j k)) (O.phiOp i j (O.u1Torsor j k)) :=
      ⟨fun q hq => (hAd_eq 0 q hq).trans (htriv.1 q hq),
       fun q hq => (hAd_eq (-1) q hq).trans (htriv.2 q hq)⟩
    have h1 := hU1Coc i j k
    have hUij_1 : f1FirstUnitClass (O.O3Op i j k) (O.u1Torsor i j) :=
      ⟨fun d hd q hq => (hU1T i j).2.1.1 d hd q (hO3ij hq), fun q hq => (hU1T i j).2.1.2 q (hO3ij hq)⟩
    have hW_o3 := h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ij (hW i j).1
    have hAdP_a : f1ZIsAnalytic 0 (O.O3Op i j k) (O'.phiOp i j (O.u1Torsor j k)) :=
      h4a_f1ZIsAnalytic_congr
        (h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hW_o3 hphiU.1)
          (h4a_f1ZIsAnalytic_adjoint hF1 hW_o3))
        (fun d q hq => (hAd_eq d q hq).symm)
    have hAdP_1 : f1FirstUnitClass (O.O3Op i j k) (O'.phiOp i j (O.u1Torsor j k)) :=
      ⟨hAdP_a.1, fun q hq => (hAd_mod.1 q hq).trans (hphiU1.2 q hq)⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have ha := h1.1 q hq
      have hb : f1ZProd 0 0 (O'.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j) 0 q.1 q.2 = 1 :=
        (h4a_f1FirstUnit_prod hAdP_1 hUij_1).2 q hq
      have hc : f1ZProd 0 0 (O.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j) 0 q.1 q.2 = 1 :=
        (h4a_f1FirstUnit_prod hphiU1 hUij_1).2 q hq
      exact ha.trans (hc.trans hb.symm)
    · have ha := h1.2 q hq
      change O.u1Torsor i k (-1) q.1 q.2 =
        f1ZProd 0 0 (O'.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j) (-1) q.1 q.2
      rw [h4a_f1ZProd_drop1 hO3O hphiU1 hUij_1 hq] at ha
      rw [h4a_f1ZProd_drop1 hO3O hAdP_1 hUij_1 hq, hAd_mod.2 q hq]
      exact ha
  · -- OpIsLocallyStandardModuleV2 O'
    rcases hModV2 with ⟨Wm, hWm_nhds, hOWm, hModAt, hModRest⟩
    obtain ⟨W_hol, hWhol_nhds, hQhol⟩ := hCalAff.1.2.2.1
    obtain ⟨W_hol0, hWhol0_sub, hOWhol0, h0Whol0⟩ := mem_nhds_iff.mp hWhol_nhds
    obtain ⟨W_sky0, hWsky0_sub, hOWsky0, h0Wsky0⟩ := mem_nhds_iff.mp hCalAff.1.2.2.2
    let Wm' : Set MPt := Wm ∩ (W_hol0 ∩ W_sky0)
    have hOWm' : IsOpen Wm' := hOWm.inter (hOWhol0.inter hOWsky0)
    have hWm'_nhds : Wm' ∈ 𝓝 (0 : MPt) :=
      Filter.inter_mem hWm_nhds (Filter.inter_mem (hOWhol0.mem_nhds h0Whol0) (hOWsky0.mem_nhds h0Wsky0))
    have hWm'_sub : Wm' ⊆ Wm := Set.inter_subset_left
    have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCalAff.1.1
    have hCont : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCalAff.1.2.1
    refine ⟨Wm', hWm'_nhds, hOWm', fun x hx => ?_,
      fun i x hx => hModRest.1 i x (hWm'_sub hx),
      fun i j ab1 ab2 x hx => hModRest.2.1 i j ab1 ab2 x (hWm'_sub hx),
      fun i ab1 ab2 x hx => hModRest.2.2.1 i ab1 ab2 x (hWm'_sub hx),
      fun i j k ab1 ab2 x hx => hModRest.2.2.2.1 i j k ab1 ab2 x (hWm'_sub hx),
      fun i j x σ τ p hx => hModRest.2.2.2.2.1 i j x σ τ p (hWm'_sub hx),
      fun i j => ⟨(hModRest.2.2.2.2.2.1 i j).1.mono hWm'_sub, fun x hx => (hModRest.2.2.2.2.2.1 i j).2 x (hWm'_sub hx)⟩,
      fun i x hx => hModRest.2.2.2.2.2.2.1 i x (hWm'_sub hx),
      fun i j k x hx => hModRest.2.2.2.2.2.2.2.1 i j k x (hWm'_sub hx),
      fun x hx => hModRest.2.2.2.2.2.2.2.2.1 x (hWm'_sub hx),
      fun I J q hq => (hModRest.2.2.2.2.2.2.2.2.2.1 I J q hq).mono hWm'_sub,
      hModRest.2.2.2.2.2.2.2.2.2.2.1.mono hWm'_sub,
      fun x hx => hModRest.2.2.2.2.2.2.2.2.2.2.2.1 x (hWm'_sub hx),
      by
        obtain ⟨hcone, hc1, hc2, hc3⟩ := hModRest.2.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨hcone, fun x hx => hc1 x (hWm'_sub hx), fun I q hq => (hc2 I q hq).mono hWm'_sub,
          fun x hx => hc3 x (hWm'_sub hx)⟩⟩
    have hxSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := hWsky0_sub hx.2.2
    have hxHol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => O.Q y.1 a b y.2) := hQhol
    rcases hModAt x (hWm'_sub hx) with ⟨hD1, hD2, hD3, hD4,
      hActCong, hActAna, hActOne, hActProd, hActAddP, hActSmulP, hActAddV, hActSmulV, hActPrin,
      hLocSt, hTauBasic, hTauInv, hTauSemi, hTauId, hTauTriple, hTauPrin, hSkyA, hSkyT⟩
    -- Helper: P1P1Same for p1p1Coord, and AtlasSame symmetry/transitivity + phase conversion
    have hP1P1 : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
        (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
        P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := fun a b q h1 h2 => by
      refine ⟨?_, ?_⟩
      · by_cases he : a.1 = b.1
        · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
        · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · by_cases he : a.2 = b.2
        · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
        · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    have hSame_in : ∀ (p1 p2 : ι × (Fin 5 → ℂ)) (k : ι),
        AtlasSame O.OY O.phiY p1 p2 → AtlasInChart O.OY p2 k →
        AtlasInChart O.OY p1 k ∧ atlasCoord O.phiY p1 k = atlasCoord O.phiY p2 k := fun p1 p2 k hs hi => by
      have h7 := hAtlas.2.2.2.2.2.2.1 p1.1 p2.1 k p1.2 hs.1 (by simpa [AtlasInChart, hs.2] using hi)
      exact ⟨h7.1, by simpa [atlasCoord, hs.2] using h7.2.symm⟩
    have hSame_symm : ∀ (p1 p2 : ι × (Fin 5 → ℂ)),
        AtlasSame O.OY O.phiY p1 p2 → AtlasSame O.OY O.phiY p2 p1 := fun p1 p2 hs =>
      ⟨by simpa [hs.2] using hAtlas.2.2.2.2.1 p1.1 p2.1 hs.1,
       by simpa [hs.2] using hAtlas.2.2.2.2.2.1 p1.1 p2.1 p1.2 hs.1⟩
    have hPhase_contact : ∀ (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
        f1PhaseToContact (f1ContactToPhase y t) = y := fun y t ht => by
      ext r; fin_cases r <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
    have hPhase_scale : ∀ (y : Fin 5 → ℂ) (s t : ℂ),
        f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) := fun y s t => by
      refine Prod.ext rfl ?_
      ext r; fin_cases r <;> simp [f1ContactToPhase, mul_assoc]
    have hSymp_ov_rev : ∀ (i j : ι) (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
        y ∈ O.OY i j → f1ContactToPhase y t ∈ O.OOp i j →
        f1ContactToPhase (O.phiY i j y) t ∈ O.OOp j i := fun i j y t ht hy hq => by
      have hmap := (hOsub i j).2 hq
      have hsymp : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y t) =
          f1ContactToPhase (O.phiY i j y) ((O.cY i j y)⁻¹ * t) := by
        rw [f1ContactSymplect, hPhase_contact y t ht]; rfl
      rw [hsymp] at hmap
      have hmul1 : O.cY j i (O.phiY i j y) * O.cY i j y = 1 :=
        (hCont.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)).trans
          (hCont.1.2.1 i y ((hAtlas.2.1 i j).2 hy))
      have hcne : O.cY i j y ≠ 0 := right_ne_zero_of_mul_eq_one hmul1
      have hscaled := (hSQ.2.1 j i).2.1 _ hmap (O.cY i j y) hcne
      rw [← hPhase_scale, mul_inv_cancel_left₀ hcne] at hscaled
      exact hscaled
    have hcoord_inv : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
        (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
        p1p1Coord b a (p1p1Coord a b q) = q := fun a b q _ _ => by
      refine Prod.ext ?_ ?_
      · by_cases he : a.1 = b.1
        · simp [p1p1Coord, p1FactorCoord, he]
        · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
      · by_cases he : a.2 = b.2
        · simp [p1p1Coord, p1FactorCoord, he]
        · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
    have hcoord_comp : ∀ (a b c : P1P1Chart) (q : ℂ × ℂ),
        (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
        (b.1 ≠ c.1 → (p1p1Coord a b q).1 ≠ 0) → (b.2 ≠ c.2 → (p1p1Coord a b q).2 ≠ 0) →
        p1p1Coord b c (p1p1Coord a b q) = p1p1Coord a c q := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ q _ _ _ _ => by
      refine Prod.ext ?_ ?_
      · cases a1 <;> cases b1 <;> cases c1 <;> simp [p1p1Coord, p1FactorCoord, inv_inv]
      · cases a2 <;> cases b2 <;> cases c2 <;> simp [p1p1Coord, p1FactorCoord, inv_inv]
    have hcoord_ne : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
        (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
        (b.1 ≠ a.1 → (p1p1Coord a b q).1 ≠ 0) ∧ (b.2 ≠ a.2 → (p1p1Coord a b q).2 ≠ 0) := fun a b q h1 h2 =>
      ⟨fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h1 (Ne.symm h))],
       fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h2 (Ne.symm h))]⟩
    have hov_flip : ∀ (i j : ι) (pt : (ℂ × ℂ) × ℂ), pt ∈ opModDomOv O x i j →
        (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i := fun i j pt hpt => by
      let σ := O.modPatch i
      let τ := O.modPatch j
      have htne : pt.2 ≠ 0 := ((hD1 i).2 pt hpt.1).1
      have hsame : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 pt.1) (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) :=
        hxSky.1 σ.1 σ.2 pt.1 τ.1 τ.2 (p1p1Coord σ τ pt.1) (hP1P1 σ τ pt.1 hpt.2.1 hpt.2.2.1)
      have hin_i := hSame_in _ _ i (hSame_symm _ _ hsame) hpt.2.2.2.1
      have hin_j := hSame_in _ _ j (hSame_symm _ _ hsame) hpt.2.2.2.2.1
      have hy_ov : atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i ∈ O.OY i j := by
        simpa [hPhase_contact _ pt.2 htne] using (hOsub i j).1 hpt.2.2.2.2.2.1
      have hphi_eq : O.phiY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) =
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord σ τ pt.1)) j := by
        have h7 := hAtlas.2.2.2.2.2.2.1 (O.Q x σ.1 σ.2 pt.1).1 i j (O.Q x σ.1 σ.2 pt.1).2
          hpt.2.2.2.1 hy_ov
        exact h7.2.trans hin_j.2.symm
      refine ⟨hpt.2.2.2.2.2.2, (hcoord_ne σ τ pt.1 hpt.2.1 hpt.2.2.1).1,
        (hcoord_ne σ τ pt.1 hpt.2.1 hpt.2.2.1).2, hin_j.1, hin_i.1, ?_, by
          show (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ O.modDom x i
          rw [hcoord_inv σ τ pt.1 hpt.2.1 hpt.2.2.1]; exact hpt.1⟩
      rw [← hphi_eq]
      exact hSymp_ov_rev i j _ pt.2 htne hy_ov hpt.2.2.2.2.2.1
    have hLifts_ov : ∀ i j W_tgt,
        IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
        W_tgt ⊆ opModDomOv O x i j → OpModDomLiftsInto O x i (O.OOp i j) W_tgt :=
      fun i j W_tgt hOWt hCWt hsub =>
        ⟨(hSQ.2.1 i j).1, (hSQ.2.1 i j).2.1, (hSQ.2.1 i j).2.2, hOWt, hCWt,
          fun pt hpt => (hsub hpt).1, fun pt hpt => ⟨(hsub hpt).2.2.2.1, (hsub hpt).2.2.2.2.2.1⟩⟩
    have hLifts_3 : ∀ i j k W_3,
        IsOpen W_3 → (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_3) →
        W_3 ⊆ opModDom3 O x i j k → OpModDomLiftsInto O x i (O.O3Op i j k) W_3 :=
      fun i j k W_3 hOW3 hCW3 hsub =>
        ⟨(hSQ.2.2.1 i j k).1, (hSQ.2.2.1 i j k).2.1,
          (hSQ.2.2.1 i j k).2.2.1.trans (hSQ.2.1 i j).2.2, hOW3, hCW3,
          fun pt hpt => (hsub hpt).1.1.1,
          fun pt hpt => ⟨(hsub hpt).1.1.2.2.2.1, (hsub hpt).2.2.2.2.2.2.1⟩⟩
    have hContQ : ∀ (i : ι) (q0 : ℂ × ℂ), AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) i →
        ContinuousAt (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') i) q0 := by
      intro i q0 hq0
      obtain ⟨k, hk_ev, hk_diff⟩ := hxHol (O.modPatch i).1 (O.modPatch i).2 (x, q0) ⟨hWhol0_sub hx.2.1, trivial⟩
      have hk0 : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k := hk_ev.self_of_nhds
      have hki : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k ∈ O.OY k i := by
        have hsym := hAtlas.2.2.2.2.1 _ k hk0
        have hinv := hAtlas.2.2.2.2.2.1 _ k _ hk0
        have h7 := hAtlas.2.2.2.2.2.2.1 k (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0).1 i _ hsym
          (by simpa [AtlasInChart, hinv] using hq0)
        exact h7.1
      have hcont_k : ContinuousAt (fun q' : ℂ × ℂ =>
          atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k) q0 :=
        (hk_diff.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
      have hcont_phi : ContinuousAt (O.phiY k i)
          (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) k) :=
        ((hAtlas.2.2.2.1 k i).differentiableAt ((hAtlas.2.1 k i).1.mem_nhds hki)).continuousAt
      have hev_k : ∀ᶠ q' in 𝓝 q0, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k := by
        have hcomp : Filter.Tendsto (fun q' : ℂ × ℂ => (x, q')) (𝓝 q0) (𝓝 (x, q0)) :=
          continuousAt_const.prodMk continuousAt_id
        exact hcomp hk_ev
      have hev_ki : ∀ᶠ q' in 𝓝 q0, atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k ∈ O.OY k i :=
        hcont_k.eventually ((hAtlas.2.1 k i).1.mem_nhds hki)
      have hev_eq : (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') i) =ᶠ[𝓝 q0]
          (fun q' : ℂ × ℂ => O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k)) := by
        filter_upwards [hev_k, hev_ki] with q' h1 h2
        exact (hAtlas.2.2.2.2.2.2.1 _ k i _ h1 h2).2.symm
      exact (hcont_phi.comp
        (f := fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q') k)
        hcont_k).congr hev_eq.symm
    have hOpenOv : ∀ i j, IsOpen (opModDomOv O x i j) := fun i j => by
      let σ := O.modPatch i
      let τ := O.modPatch j
      rw [isOpen_iff_mem_nhds]
      intro pt hpt
      have h1 : O.modDom x i ∈ 𝓝 pt := (hD1 i).1.mem_nhds hpt.1
      have h2 : {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} ∈ 𝓝 pt :=
        (h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨hpt.2.1, hpt.2.2.1⟩
      have hp1_cont : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt :=
        h4a_p1p1_continuousAt σ τ hpt.2.1 hpt.2.2.1
      have h3 : (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) ⁻¹' (O.modDom x j) ∈ 𝓝 pt :=
        hp1_cont.preimage_mem_nhds ((hD1 j).1.mem_nhds hpt.2.2.2.2.2.2)
      have hphase_cont : ContinuousAt (fun p : (ℂ × ℂ) × ℂ =>
          f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) p.2) pt := by
        have hq_c : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) pt :=
          (hContQ i pt.1 hpt.2.2.2.1).comp continuousAt_fst
        exact h4a_f1ContactToPhase_continuous.continuousAt.comp (hq_c.prodMk continuousAt_snd)
      have h4 : (fun p : (ℂ × ℂ) × ℂ => f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 p.1) i) p.2) ⁻¹'
          (O.OOp i j) ∈ 𝓝 pt :=
        hphase_cont.preimage_mem_nhds ((hSQ.2.1 i j).1.mem_nhds hpt.2.2.2.2.2.1)
      filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
      have hin_i : AtlasInChart O.OY (O.Q x σ.1 σ.2 p.1) i := ((hD2 i p.1 p.2).mp hp1).2
      have hin_j' : AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)) j := ((hD2 j _ p.2).mp hp3).2
      have hsame := hxSky.1 σ.1 σ.2 p.1 τ.1 τ.2 (p1p1Coord σ τ p.1) (hP1P1 σ τ p.1 hp2.1 hp2.2)
      exact ⟨hp1, hp2.1, hp2.2, hin_i, (hSame_in _ _ j hsame hin_j').1, hp4, hp3⟩
    refine ⟨hD1, hD2, hD3, hD4,
      hActCong, hActAna, hActOne, hActProd, hActAddP, hActSmulP, hActAddV, hActSmulV, hActPrin,
      hLocSt, ?_, ?_, ?_, ?_, ?_, ?_, hSkyA, hSkyT⟩
    · -- tauMod' basic properties
      intro i j W_src W_tgt hOv
      have hLift := hLifts_ov i j W_tgt hOv.2.2.2.1 hOv.2.2.2.2.1 hOv.2.2.2.2.2.1
      have htb := hTauBasic i j W_src W_tgt hOv
      refine ⟨fun d m1 m2 h1 h2 hEq =>
        hActCong i (O.OOp i j) W_tgt 0 d (W i j) (W i j) _ _ hLift (hW i j).1 (hW i j).1
          (htb.2.2.2 d m1 h1) (htb.2.2.2 d m2 h2) (fun _ _ _ => rfl) (htb.1 d m1 m2 h1 h2 hEq),
        fun d m1 m2 h1 h2 =>
          fun k pt hpt =>
            (hActCong i (O.OOp i j) W_tgt 0 d (W i j) (W i j) _ _ hLift (hW i j).1 (hW i j).1
              (htb.2.2.2 d _ (h4a_opModIsAnalytic_add h1 h2))
              (h4a_opModIsAnalytic_add (htb.2.2.2 d m1 h1) (htb.2.2.2 d m2 h2))
              (fun _ _ _ => rfl) (htb.2.1 d m1 m2 h1 h2) k pt hpt).trans
              (hActAddV i (O.OOp i j) W_tgt 0 d (W i j) _ _ hLift (hW i j).1
                (htb.2.2.2 d m1 h1) (htb.2.2.2 d m2 h2) k pt hpt),
        fun d c v hv => fun k pt hpt =>
          (hActCong i (O.OOp i j) W_tgt 0 d (W i j) (W i j) _ _ hLift (hW i j).1 (hW i j).1
            (htb.2.2.2 d _ (h4a_opModIsAnalytic_smul c hv))
            (h4a_opModIsAnalytic_smul c (htb.2.2.2 d v hv))
            (fun _ _ _ => rfl) (htb.2.2.1 d c v hv) k pt hpt).trans
            (hActSmulV i (O.OOp i j) W_tgt 0 d c (W i j) _ hLift (hW i j).1 (htb.2.2.2 d v hv) k pt hpt),
        fun d v hv => by
          change opModIsAnalytic d W_tgt (O.modAct x i (W i j) (O.tauMod x i j v))
          simpa [zero_add] using hActAna i (O.OOp i j) W_tgt 0 d (W i j) _ hLift (hW i j).1 (htb.2.2.2 d v hv)⟩
    · -- tauMod' inverse: tauInv (W^* · v)
      intro i j
      obtain ⟨inv0, hinv0⟩ := hTauInv i j
      refine ⟨fun v => inv0 (O.modAct x i (f1ZAdjoint 0 (W i j)) v), fun W_src W_tgt hOv hOvR => ?_⟩
      have hLift := hLifts_ov i j W_tgt hOv.2.2.2.1 hOv.2.2.2.2.1 hOv.2.2.2.2.2.1
      have hW_adj := h4a_f1ZIsAnalytic_adjoint hF1 (hW i j).1
      have hi := hinv0 W_src W_tgt hOv hOvR
      have htb := hTauBasic i j W_src W_tgt hOv
      refine ⟨fun d m1 m2 h1 h2 hEq =>
        hi.1 d _ _ (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h1)
          (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h2)
          (hActCong i _ W_tgt 0 d _ _ _ _ hLift hW_adj hW_adj h1 h2 (fun _ _ _ => rfl) hEq),
        fun d m1 m2 h1 h2 => fun k pt hpt =>
          (hi.1 d _ _
            (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj (h4a_opModIsAnalytic_add h1 h2))
            (h4a_opModIsAnalytic_add
              (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h1)
              (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h2))
            (hActAddV i _ W_tgt 0 d _ _ _ hLift hW_adj h1 h2) k pt hpt).trans
            (hi.2.1 d _ _
              (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h1)
              (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj h2) k pt hpt),
        fun d c v hv => fun k pt hpt =>
          (hi.1 d _ _
            (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj (h4a_opModIsAnalytic_smul c hv))
            (h4a_opModIsAnalytic_smul c (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj hv))
            (hActSmulV i _ W_tgt 0 d c _ _ hLift hW_adj hv) k pt hpt).trans
            (hi.2.2.1 d c _ (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj hv) k pt hpt),
        fun d v hv => hi.2.2.2.1 d _ (by simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj hv),
        fun d v hv => fun k pt hpt => by
          have htv := htb.2.2.2 d v hv
          have hWtv : opModIsAnalytic d W_tgt (O.modAct x i (W i j) (O.tauMod x i j v)) := by
            simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift (hW i j).1 htv
          have hWaWtv : opModIsAnalytic d W_tgt
              (O.modAct x i (f1ZAdjoint 0 (W i j)) (O.modAct x i (W i j) (O.tauMod x i j v))) := by
            simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj hWtv
          have h1 := hi.1 d _ _ hWaWtv htv
            (fun r pt' hpt' =>
              ((hActProd i _ W_tgt 0 0 d _ _ _ hLift hW_adj (hW i j).1 htv r pt' hpt').symm.trans
                (hActCong i _ W_tgt 0 d _ f1ZOne _ _ hLift
                  (h4a_f1ZIsAnalytic_prod hF1 hW_adj (hW i j).1) (h4a_f1ZIsAnalytic_one (hSQ.2.1 i j).1 (hSQ.2.1 i j).2.1)
                  htv htv (hW i j).2.2.1 (fun _ _ _ => rfl) r pt' hpt')).trans
                (hActOne i _ W_tgt d _ hLift htv r pt' hpt')) k pt hpt
          exact h1.trans (hi.2.2.2.2.1 d v hv k pt hpt),
        fun d v hv => fun k pt hpt => by
          have hav : opModIsAnalytic d W_tgt (O.modAct x i (f1ZAdjoint 0 (W i j)) v) := by
            simpa [zero_add] using hActAna i _ W_tgt 0 d _ _ hLift hW_adj hv
          have h1 := hActCong i _ W_tgt 0 d (W i j) (W i j) _ _ hLift (hW i j).1 (hW i j).1
            (htb.2.2.2 d _ (hi.2.2.2.1 d _ hav)) hav (fun _ _ _ => rfl) (hi.2.2.2.2.2 d _ hav) k pt hpt
          have h2 := (hActProd i _ W_tgt 0 0 d (W i j) (f1ZAdjoint 0 (W i j)) v hLift (hW i j).1 hW_adj hv k pt hpt).symm
          have h3 := hActCong i _ W_tgt 0 d _ f1ZOne v v hLift
            (h4a_f1ZIsAnalytic_prod hF1 (hW i j).1 hW_adj) (h4a_f1ZIsAnalytic_one (hSQ.2.1 i j).1 (hSQ.2.1 i j).2.1)
            hv hv (hW i j).2.2.2 (fun _ _ _ => rfl) k pt hpt
          exact h1.trans (h2.trans (h3.trans (hActOne i _ W_tgt d v hLift hv k pt hpt)))⟩
    · -- tauMod' semilinearity
      intro i j U_src U_tgt W_src W_tgt hOv hLs hLt hUtO hMaps m d P v hP hv
      have hW_Ut := h4a_f1ZIsAnalytic_mono hLt.1 hLt.2.1 hUtO (hW i j).1
      have hWa_Ut := h4a_f1ZIsAnalytic_adjoint hF1 hW_Ut
      have hphiP_a := (hPhiSheaf i j U_src U_tgt hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUtO hMaps).2.2.2.2.1 m P hP
      have hAd_eq := (hAdW i j).2 U_tgt m (O.phiOp i j P) hLt.1 hLt.2.1 hUtO hphiP_a.1
      have htv := (hTauBasic i j W_src W_tgt hOv).2.2.2 d v hv
      have hWtv : opModIsAnalytic d W_tgt (O.modAct x i (W i j) (O.tauMod x i j v)) := by
        simpa [zero_add] using hActAna i U_tgt W_tgt 0 d (W i j) _ hLt hW_Ut htv
      have hWphiP : f1ZIsAnalytic m U_tgt (f1ZProd 0 m (W i j) (O.phiOp i j P)) := by
        simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hW_Ut hphiP_a.1
      have hWphiPWa : f1ZIsAnalytic m U_tgt (f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j P)) (f1ZAdjoint 0 (W i j))) := by
        simpa [add_zero] using h4a_f1ZIsAnalytic_prod hF1 hWphiP hWa_Ut
      have hAdP_a : f1ZIsAnalytic m U_tgt (O'.phiOp i j P) :=
        h4a_f1ZIsAnalytic_congr hWphiPWa (fun r z hz => (hAd_eq r z hz).symm)
      intro k pt hpt
      have h1 := hActCong i U_tgt W_tgt 0 (m + d) (W i j) (W i j) _ _ hLt hW_Ut hW_Ut
        ((hTauBasic i j W_src W_tgt hOv).2.2.2 (m + d) _ (hActAna j U_src W_src m d P v hLs hP hv))
        (hActAna i U_tgt W_tgt m d (O.phiOp i j P) _ hLt hphiP_a.1 htv)
        (fun _ _ _ => rfl) (hTauSemi i j U_src U_tgt W_src W_tgt hOv hLs hLt hUtO hMaps m d P v hP hv) k pt hpt
      have h2 := (hActProd i U_tgt W_tgt 0 m d (W i j) (O.phiOp i j P) _ hLt hW_Ut hphiP_a.1 htv k pt hpt).symm
      have h3 := hActCong i U_tgt W_tgt m d (O'.phiOp i j P) _ _ _ hLt hAdP_a hWphiPWa
        hWtv hWtv hAd_eq (fun _ _ _ => rfl) k pt hpt
      have h4 := (hActProd i U_tgt W_tgt m 0 d _ (W i j) _ hLt hWphiPWa hW_Ut htv k pt hpt).symm
      have h5 := hActCong i U_tgt W_tgt (m + 0) d _ (f1ZProd 0 m (W i j) (O.phiOp i j P)) _ _ hLt
        (h4a_f1ZIsAnalytic_prod hF1 hWphiPWa hW_Ut) (by simpa [add_zero] using hWphiP) htv htv
        (fun r z hz => by
          have ha : f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j P)) (f1ZAdjoint 0 (W i j))) (W i j) r z.1 z.2 =
              f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j P)) (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (W i j)) r z.1 z.2 := by
            simpa only [add_zero] using h4a_f1ZProd_assoc hF1 hWphiP hWa_Ut hW_Ut r z hz
          have hb : f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j P)) (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (W i j)) r z.1 z.2 =
              f1ZProd m 0 (f1ZProd 0 m (W i j) (O.phiOp i j P)) f1ZOne r z.1 z.2 :=
            h4a_f1ZProd_congr hLt.1 (fun _ _ _ => rfl) (fun a b hb => (hW i j).2.2.1 a b (hUtO hb)) r z hz
          exact ha.trans (hb.trans (h4a_f1ZProd_one_right hF1 hWphiP r z hz)))
        (fun _ _ _ => rfl) k pt hpt
      exact h1.trans (h2.trans (h3.trans (h4.trans (by simpa [add_zero] using h5))).symm)
    · -- tauMod' diagonal i = i
      intro i Wd d v hOv hv
      have hLift := hLifts_ov i i Wd hOv.2.2.2.1 hOv.2.2.2.2.1 hOv.2.2.2.2.2.1
      have htb := (hTauBasic i i Wd Wd hOv).2.2.2 d v hv
      intro k pt hpt
      exact (hActCong i (O.OOp i i) Wd 0 d (W i i) f1ZOne (O.tauMod x i i v) v hLift
        (hW i i).1 (h4a_f1ZIsAnalytic_one (hSQ.2.1 i i).1 (hSQ.2.1 i i).2.1) htb hv
        (hWii i) (hTauId i Wd d v hOv hv) k pt hpt).trans (hActOne i (O.OOp i i) Wd d v hLift hv k pt hpt)
    · -- tauMod' triple associator equation
      intro i j k W_k W_3 hWkC hWkSub hW3C hW3Sub hW3k d v hv
      let σ := O.modPatch i
      let τ := O.modPatch j
      let υ := O.modPatch k
      let W_j : Set ((ℂ × ℂ) × ℂ) :=
        {pt ∈ O.modDom x j |
          (τ.1 ≠ σ.1 → pt.1.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → pt.1.2 ≠ 0) ∧
          (p1p1Coord τ σ pt.1, pt.2) ∈ W_3}
      have hOWj : IsOpen W_j := by
        have hEq : W_j = O.modDom x j ∩ ({pt | (τ.1 ≠ σ.1 → pt.1.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → pt.1.2 ≠ 0)} ∩
            (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ pt.1, pt.2)) ⁻¹' W_3) := by
          ext pt
          exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩, fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
        rw [hEq]
        exact (hD1 j).1.inter ((h4a_p1p1_continuousOn τ σ).isOpen_inter_preimage (h4a_p1p1_dom_isOpen τ σ) hW3C.1)
      have hCWj : ∀ pt ∈ W_j, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_j :=
        fun pt hpt => ⟨((hD1 j).2 pt hpt.1).1, fun c hc =>
          ⟨((hD1 j).2 pt hpt.1).2 c hc, hpt.2.1, hpt.2.2.1, (hW3C.2 _ hpt.2.2.2).2 c hc⟩⟩
      have hWj_ov_jk : W_j ⊆ opModDomOv O x j k := fun pt hpt => by
        have h3 := hW3Sub hpt.2.2.2
        have h3_eq : p1p1Coord σ τ (p1p1Coord τ σ pt.1) = pt.1 := hcoord_inv τ σ pt.1 hpt.2.1 hpt.2.2.1
        have hjk : (p1p1Coord σ τ (p1p1Coord τ σ pt.1), pt.2) ∈ opModDomOv O x j k :=
          h3.2.2.2.2.2.2.2
        simpa [h3_eq] using hjk
      have hWj_ov_ji : W_j ⊆ opModDomOv O x j i := fun pt hpt => by
        have h3 := hW3Sub hpt.2.2.2
        have h3_eq : p1p1Coord σ τ (p1p1Coord τ σ pt.1) = pt.1 := hcoord_inv τ σ pt.1 hpt.2.1 hpt.2.2.1
        have hji : (p1p1Coord σ τ (p1p1Coord τ σ pt.1), pt.2) ∈ opModDomOv O x j i :=
          hov_flip i j (p1p1Coord τ σ pt.1, pt.2) h3.1.1
        simpa [h3_eq] using hji
      have hOv_ij : OpModOvPair O x i j W_j W_3 :=
        ⟨hOWj, hCWj, hWj_ov_ji, hW3C.1, hW3C.2, fun pt hpt => (hW3Sub hpt).1.1, fun pt hpt =>
          ⟨(hW3Sub hpt).1.1.2.2.2.2.2.2,
           (hcoord_ne σ τ pt.1 (hW3Sub hpt).1.1.2.1 (hW3Sub hpt).1.1.2.2.1).1,
           (hcoord_ne σ τ pt.1 (hW3Sub hpt).1.1.2.1 (hW3Sub hpt).1.1.2.2.1).2,
           by
             have hinv_st : p1p1Coord τ σ (p1p1Coord σ τ pt.1) = pt.1 :=
               hcoord_inv σ τ pt.1 (hW3Sub hpt).1.1.2.1 (hW3Sub hpt).1.1.2.2.1
             change (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ W_3
             simpa [hinv_st] using hpt⟩⟩
      have hOv_jk : OpModOvPair O x j k W_k W_j :=
        ⟨hWkC.1, hWkC.2, hWkSub.trans Set.inter_subset_left, hOWj, hCWj, hWj_ov_jk, fun pt hpt => by
          have h3 := hW3Sub hpt.2.2.2
          have h3_eq : p1p1Coord σ τ (p1p1Coord τ σ pt.1) = pt.1 := hcoord_inv τ σ pt.1 hpt.2.1 hpt.2.2.1
          have hcomp : p1p1Coord τ υ pt.1 = p1p1Coord σ υ (p1p1Coord τ σ pt.1) := by
            have hc := hcoord_comp σ τ υ (p1p1Coord τ σ pt.1)
              h3.1.1.2.1 h3.1.1.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1
            simpa [h3_eq] using hc
          rw [hcomp]
          exact hW3k _ hpt.2.2.2⟩
      have hOv_ik : OpModOvPair O x i k W_k W_3 :=
        ⟨hWkC.1, hWkC.2, hWkSub.trans Set.inter_subset_right, hW3C.1, hW3C.2,
          fun pt hpt => (hW3Sub hpt).1.2, hW3k⟩
      have hLift_j : OpModDomLiftsInto O x j (O.OOp j k) W_j := hLifts_ov j k W_j hOWj hCWj hWj_ov_jk
      have hLift_3 : OpModDomLiftsInto O x i (O.O3Op i j k) W_3 := hLifts_3 i j k W_3 hW3C.1 hW3C.2 hW3Sub
      have hO3O := (hSQ.2.2.1 i j k).1
      have hO3C := (hSQ.2.2.1 i j k).2.1
      have hO3ij := (hSQ.2.2.1 i j k).2.2.1
      have hO3ik := (hSQ.2.2.1 i j k).2.2.2
      have hWij3 := h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ij (hW i j).1
      have hWik3 := h4a_f1ZIsAnalytic_mono hO3O hO3C hO3ik (hW i k).1
      have hWik3A := h4a_f1ZIsAnalytic_adjoint hF1 hWik3
      have hphiWjk3 := ((hSQ.2.2.2.2.2.1 i j k).2.2.2.2.1 0 (W j k) (hW j k).1).1
      have hCijk3 := (hSQ.2.2.2.2.2.2.2.1 i j k).1
      have htv_jk : opModIsAnalytic d W_j (O.tauMod x j k v) := (hTauBasic j k W_k W_j hOv_jk).2.2.2 d v hv
      have htv_ik : opModIsAnalytic d W_3 (O.tauMod x i k v) := (hTauBasic i k W_k W_3 hOv_ik).2.2.2 d v hv
      have hWtv_jk : opModIsAnalytic d W_j (O.modAct x j (W j k) (O.tauMod x j k v)) := by
        simpa [zero_add] using hActAna j (O.OOp j k) W_j 0 d (W j k) _ hLift_j (hW j k).1 htv_jk
      have hWtv_ik : opModIsAnalytic d W_3 (O.modAct x i (W i k) (O.tauMod x i k v)) := by
        simpa [zero_add] using hActAna i (O.O3Op i j k) W_3 0 d (W i k) _ hLift_3 hWik3 htv_ik
      have htv_ij_jk : opModIsAnalytic d W_3 (O.tauMod x i j (O.tauMod x j k v)) :=
        (hTauBasic i j W_j W_3 hOv_ij).2.2.2 d _ htv_jk
      let M_prod : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (W i j) (O.phiOp i j (W j k))) (O.COp i j k)
      have hM_prod : f1ZIsAnalytic 0 (O.O3Op i j k) M_prod :=
        h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hWij3 hphiWjk3) hCijk3
      intro r pt hpt
      have hC_tv_ik : opModIsAnalytic d W_3 (O.modAct x i (O.COp i j k) (O.tauMod x i k v)) := by
        simpa [zero_add] using hActAna i (O.O3Op i j k) W_3 0 d (O.COp i j k) _ hLift_3 hCijk3 htv_ik
      have hPhi_C_tv : opModIsAnalytic d W_3
          (O.modAct x i (O.phiOp i j (W j k)) (O.modAct x i (O.COp i j k) (O.tauMod x i k v))) := by
        simpa [zero_add] using hActAna i (O.O3Op i j k) W_3 0 d (O.phiOp i j (W j k)) _ hLift_3 hphiWjk3 hC_tv_ik
      have hL1 := hActCong i (O.O3Op i j k) W_3 0 d (W i j) (W i j) _ _ hLift_3 hWij3 hWij3
        ((hTauBasic i j W_j W_3 hOv_ij).2.2.2 d _ hWtv_jk)
        (by simpa [zero_add] using hActAna i (O.O3Op i j k) W_3 0 d (O.phiOp i j (W j k)) _ hLift_3 hphiWjk3 htv_ij_jk)
        (fun _ _ _ => rfl)
        (hTauSemi i j (O.OOp j k) (O.O3Op i j k) W_j W_3 hOv_ij hLift_j hLift_3 hO3ij (hO3sub i j k) 0 d (W j k) _ (hW j k).1 htv_jk)
        r pt hpt
      have hL2 := hActCong i (O.O3Op i j k) W_3 0 d (W i j) (W i j) _ _ hLift_3 hWij3 hWij3
        (by simpa [zero_add] using hActAna i (O.O3Op i j k) W_3 0 d (O.phiOp i j (W j k)) _ hLift_3 hphiWjk3 htv_ij_jk)
        hPhi_C_tv
        (fun _ _ _ => rfl)
        (hActCong i (O.O3Op i j k) W_3 0 d (O.phiOp i j (W j k)) (O.phiOp i j (W j k)) _ _ hLift_3 hphiWjk3 hphiWjk3
          htv_ij_jk hC_tv_ik
          (fun _ _ _ => rfl) (hTauTriple i j k W_k W_3 hWkC hWkSub hW3C hW3Sub hW3k d v hv))
        r pt hpt
      have hL3 := (hActProd i (O.O3Op i j k) W_3 0 0 d (W i j) (O.phiOp i j (W j k)) _ hLift_3 hWij3 hphiWjk3
        hC_tv_ik r pt hpt).symm
      have hL4 := (hActProd i (O.O3Op i j k) W_3 0 0 d (f1ZProd 0 0 (W i j) (O.phiOp i j (W j k))) (O.COp i j k) _
        hLift_3 (h4a_f1ZIsAnalytic_prod hF1 hWij3 hphiWjk3) hCijk3 htv_ik r pt hpt).symm
      have hR1 := (hActProd i (O.O3Op i j k) W_3 0 0 d (O'.COp i j k) (W i k) _ hLift_3
        (h4a_f1ZIsAnalytic_prod hF1 hM_prod hWik3A) hWik3 htv_ik r pt hpt).symm
      have hR2 := hActCong i (O.O3Op i j k) W_3 0 d (f1ZProd 0 0 (O'.COp i j k) (W i k)) M_prod _ _ hLift_3
        (h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hM_prod hWik3A) hWik3) hM_prod htv_ik htv_ik
        (fun a z hz => ((h4a_f1ZProd_assoc hF1 hM_prod hWik3A hWik3 a z hz).trans
          (h4a_f1ZProd_congr hO3O (fun _ _ _ => rfl) (fun b w hw => (hW i k).2.2.1 b w (hO3ik hw)) a z hz)).trans
          (h4a_f1ZProd_one_right hF1 hM_prod a z hz))
        (fun _ _ _ => rfl) r pt hpt
      exact hL1.trans (hL2.trans (hL3.trans (hL4.trans (hR1.trans hR2).symm)))
    · -- tauMod' principal symbol on opModGen0
      intro i j q t hqt
      have hCOv : ∀ a b, ∀ pt ∈ opModDomOv O x a b,
          pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opModDomOv O x a b := fun a b pt hpt =>
        ⟨((hD1 a).2 pt hpt.1).1, fun c hc =>
          ⟨((hD1 a).2 pt hpt.1).2 c hc, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, by
            have hsc := (hSQ.2.1 a b).2.1 _ hpt.2.2.2.2.2.1 c hc
            rwa [← hPhase_scale] at hsc,
           ((hD1 b).2 _ hpt.2.2.2.2.2.2).2 c hc⟩⟩
      have hOv_ij : OpModOvPair O x i j (opModDomOv O x j i) (opModDomOv O x i j) :=
        ⟨hOpenOv j i, hCOv j i, subset_refl _, hOpenOv i j, hCOv i j, subset_refl _, hov_flip i j⟩
      have hGen0 : opModIsAnalytic 0 (opModDomOv O x j i) opModGen0 :=
        h4a_opModGen0_isAnalytic (hOpenOv j i) (hCOv j i)
      have htv0 : opModIsAnalytic 0 (opModDomOv O x i j) (O.tauMod x i j opModGen0) :=
        (hTauBasic i j _ _ hOv_ij).2.2.2 0 opModGen0 hGen0
      have hLift := hLifts_ov i j (opModDomOv O x i j) (hOpenOv i j) (hCOv i j) (subset_refl _)
      exact (hActPrin i (O.OOp i j) (opModDomOv O x i j) (W i j) (O.tauMod x i j opModGen0)
        hLift (hW i j).1 (hW i j).2.1 htv0 (q, t) hqt).trans (hTauPrin i j q t hqt)
  · -- OpHasSymbolAndRootMargins O'
    refine ⟨fun i j K hK hKO => ?_, hMarg.2⟩
    have hphi' := hPhi'Sheaf i j (O.UOp j) (O.OOp i j) (hSQ.1 j).1 (hSQ.1 j).2 (subset_refl _)
      (hSQ.2.1 i j).1 (hSQ.2.1 i j).2.1 (subset_refl _) (fun q hq => (hSQ.2.1 j i).2.2 ((hOsub i j).2 hq))
    have hY_a : ∀ a : Fin 3, f1ZIsAnalytic 0 (O.UOp j) (f1ZCoordY a) := fun a => by
      refine ⟨fun d hd _ _ => by simp [f1ZCoordY, f1OfDrop, show ¬ d ≤ 0 by omega],
        (hSQ.1 j).1, (hSQ.1 j).2, fun r => ?_, fun K' hK' _ => ?_⟩
      · cases r with
        | zero =>
            have hp : f1Piece (f1ToDrop 0 (f1ZCoordY a)) 0 = fun z : F1PhasePt => z.1 a := by
              funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
            rw [hp]
            exact ⟨fun z _ => ((ContinuousLinearMap.proj (R := ℂ) a).comp
              (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z,
              fun _ _ _ _ => by simp⟩
        | succ r =>
            have hp : f1Piece (f1ToDrop 0 (f1ZCoordY a)) (r + 1) = fun _ => (0 : ℂ) := by
              funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
            rw [hp]
            exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
      · obtain ⟨C, hC⟩ := (hK'.image ((continuous_apply a).comp continuous_fst)).isBounded.subset_closedBall 0
        refine ⟨max 0 C, 1, le_max_left _ _, zero_lt_one, fun r z hz => ?_⟩
        cases r with
        | zero =>
            have hle : ‖z.1 a‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨z, hz, rfl⟩
            simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_right 0 C)
        | succ r =>
            have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hne : ((0 : ℤ) - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
            simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
            positivity
    have hP_a : ∀ a : Fin 3, f1ZIsAnalytic 1 (O.UOp j) (f1ZCoordP a) := fun a => by
      refine ⟨fun d hd _ _ => by simp [f1ZCoordP, f1OfDrop, show ¬ d ≤ 1 by omega],
        (hSQ.1 j).1, (hSQ.1 j).2, fun r => ?_, fun K' hK' _ => ?_⟩
      · cases r with
        | zero =>
            have hp : f1Piece (f1ToDrop 1 (f1ZCoordP a)) 0 = fun z : F1PhasePt => z.2 a := by
              funext z; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
            rw [hp]
            exact ⟨fun z _ => ((ContinuousLinearMap.proj (R := ℂ) a).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z,
              fun _ _ _ _ => by simp⟩
        | succ r =>
            have hp : f1Piece (f1ToDrop 1 (f1ZCoordP a)) (r + 1) = fun _ => (0 : ℂ) := by
              have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
              have hne : ((1 : ℤ) - ((1 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
              funext z
              simp only [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte]
            rw [hp]
            exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
      · obtain ⟨C, hC⟩ := (hK'.image ((continuous_apply a).comp continuous_snd)).isBounded.subset_closedBall 0
        refine ⟨max 0 C, 1, le_max_left _ _, zero_lt_one, fun r z hz => ?_⟩
        cases r with
        | zero =>
            have hle : ‖z.2 a‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨z, hz, rfl⟩
            simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_right 0 C)
        | succ r =>
            have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
            have hne : ((1 : ℤ) - ((1 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
            simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
            positivity
    choose MY AY hGY using fun a : Fin 3 => (hphi'.2.2.2.2.1 0 _ (hY_a a)).1.2.2.2.2 K hK hKO
    choose MP AP hGP using fun a : Fin 3 => (hphi'.2.2.2.2.1 1 _ (hP_a a)).1.2.2.2.2 K hK hKO
    let M : ℝ := max (max (MY 0) (max (MY 1) (MY 2))) (max (MP 0) (max (MP 1) (MP 2)))
    let A : ℝ := max (max (AY 0) (max (AY 1) (AY 2))) (max (AP 0) (max (AP 1) (AP 2)))
    have hM0 : 0 ≤ M := (hGY 0).1.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hA0 : 0 < A := (hGY 0).2.1.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    have hMY_le : ∀ a : Fin 3, MY a ≤ M := fun a => by fin_cases a <;> simp [M]
    have hMP_le : ∀ a : Fin 3, MP a ≤ M := fun a => by fin_cases a <;> simp [M]
    have hAY_le : ∀ a : Fin 3, AY a ≤ A := fun a => by fin_cases a <;> simp [A]
    have hAP_le : ∀ a : Fin 3, AP a ≤ A := fun a => by fin_cases a <;> simp [A]
    refine ⟨M, A, fun a => ⟨hM0, hA0, fun r q hq => ?_⟩, fun a => ⟨hM0, hA0, fun r q hq => ?_⟩⟩
    · calc ‖f1ToDrop 0 (O'.phiOp i j (f1ZCoordY a)) r q.1 q.2‖
          ≤ MY a * (AY a) ^ r * (r.factorial : ℝ) := (hGY a).2.2 r q hq
        _ ≤ M * A ^ r * (r.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hMY_le a) (pow_le_pow_left₀ (hGY a).2.1.le (hAY_le a) r)
                (pow_nonneg (hGY a).2.1.le r) hM0)
              (Nat.cast_nonneg _)
    · calc ‖f1ToDrop 1 (O'.phiOp i j (f1ZCoordP a)) r q.1 q.2‖
          ≤ MP a * (AP a) ^ r * (r.factorial : ℝ) := (hGP a).2.2 r q hq
        _ ≤ M * A ^ r * (r.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hMP_le a) (pow_le_pow_left₀ (hGP a).2.1.le (hAP_le a) r)
                (pow_nonneg (hGP a).2.1.le r) hM0)
              (Nat.cast_nonneg _)

private lemma h4a_id_op_comparison (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (spin : FullSpinGroup.Spin)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
      rho2 E2 phi2 psi2 (idCalibratedAffineHom (opToCalibratedAffine O)) spin)
    (hOOp_eq : ∀ i j, O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j})
    (hO3Op_eq : ∀ i j k, O.O3Op i j k =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j ∧
        O.phiY i j (f1PhaseToContact q) ∈ O.OY j k ∧ f1PhaseToContact q ∈ O.OY i k})
    (hO4Op_eq : ∀ i j k l, O.O4Op i j k l =
      {q ∈ O.O3Op i j k | q ∈ O.O3Op i k l ∧ q ∈ O.O3Op i j l ∧
        f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ O.O3Op j k l}) :
    IsOpPhysicalComparisonV2 O O rho2 E2 phi2 psi2 (h4IdOpComparison O spin) := by
  rcases hO with ⟨hSQ, hPhiSheaf, hTriple, _, hUsub, hOsub, hO3sub, hO4sub, hSkyCov,
    _, _, _, hCalAff, hModV2, _⟩
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCalAff.1.1
  have hCont : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCalAff.1.2.1
  have hSky0 : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := hCalAff.1.2.2.2.self_of_nhds
  rcases hModV2 with ⟨Wm, hWm_nhds, _, hModAt, hModRest⟩
  have hMod0 : OpIsLocallyStandardModuleAtV2 O 0 := hModAt 0 (mem_of_mem_nhds hWm_nhds)
  rcases hSkyCov with ⟨Wsc, hWsc_nhds, _, hWsc⟩
  have hSkyCov0 := hWsc 0 (mem_of_mem_nhds hWsc_nhds)
  let h := idCalibratedAffineHom (opToCalibratedAffine O)
  have hc_inv : ∀ i j y, y ∈ O.OY i j → O.cY j i (O.phiY i j y) = (O.cY i j y)⁻¹ := fun i j y hy => by
    have hmul : O.cY j i (O.phiY i j y) * O.cY i j y = 1 :=
      (hCont.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)).trans
        (hCont.1.2.1 i y ((hAtlas.2.1 i j).2 hy))
    exact eq_inv_of_mul_eq_one_left hmul
  have hPhase_contact : ∀ (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
      f1PhaseToContact (f1ContactToPhase y t) = y := fun y t ht => by
    ext r; fin_cases r <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
  have hPhase_scale : ∀ (y : Fin 5 → ℂ) (s t : ℂ),
      f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) := fun y s t => by
    refine Prod.ext rfl ?_; ext r; fin_cases r <;> simp [f1ContactToPhase, mul_assoc]
  have hCompPhase_eq : ∀ i j q, f1PhaseToContact q ∈ O.OY j i →
      opCompPhaseMap O h i j q = f1ContactSymplect (O.phiY j i) (O.cY j i) q := fun i j q hq => by
    simp only [opCompPhaseMap, f1ContactSymplect, h, idCalibratedAffineHom, opToCalibratedAffine,
      id_eq, atlasCoord]
    rw [hc_inv j i (f1PhaseToContact q) hq]
  have hDtgt_sub : ∀ i j, opCompDtgt O O h i j ⊆ O.OOp j i := fun i j q hq => by
    rw [hOOp_eq j i]
    exact ⟨(hUsub j).1 hq.1, hq.2.2.1⟩
  have hSame_in : ∀ (p1 p2 : ι × (Fin 5 → ℂ)) (k : ι),
      AtlasSame O.OY O.phiY p1 p2 → AtlasInChart O.OY p2 k →
      AtlasInChart O.OY p1 k ∧ atlasCoord O.phiY p1 k = atlasCoord O.phiY p2 k := fun p1 p2 k hs hi => by
    have h7 := hAtlas.2.2.2.2.2.2.1 p1.1 p2.1 k p1.2 hs.1 (by simpa [AtlasInChart, hs.2] using hi)
    exact ⟨h7.1, by simpa [atlasCoord, hs.2] using h7.2.symm⟩
  have hSame_symm : ∀ (p1 p2 : ι × (Fin 5 → ℂ)),
      AtlasSame O.OY O.phiY p1 p2 → AtlasSame O.OY O.phiY p2 p1 := fun p1 p2 hs =>
    ⟨by simpa [hs.2] using hAtlas.2.2.2.2.1 p1.1 p2.1 hs.1,
     by simpa [hs.2] using hAtlas.2.2.2.2.2.1 p1.1 p2.1 p1.2 hs.1⟩
  have hSame_trans : ∀ (p1 p2 p3 : ι × (Fin 5 → ℂ)),
      AtlasSame O.OY O.phiY p1 p2 → AtlasSame O.OY O.phiY p2 p3 →
      AtlasSame O.OY O.phiY p1 p3 := fun p1 p2 p3 h12 h23 => by
    have h7 := hAtlas.2.2.2.2.2.2.1 p1.1 p2.1 p3.1 p1.2 h12.1 (by simpa [h12.2] using h23.1)
    exact ⟨h7.1, h7.2.symm.trans (by simpa [h12.2] using h23.2)⟩
  have hIdMaps : ∀ (p q : ι × (Fin 5 → ℂ)),
      AtlasMapsTo O.OY O.phiY O.OY O.phiY O.UY id p q → AtlasSame O.OY O.phiY p q := by
    rintro p q ⟨p0, h1, _, h2⟩; exact hSame_trans p p0 q h1 h2
  have hP1P1_coord : ∀ (a b : P1P1Chart) (q1 q2 : ℂ × ℂ),
      P1P1Same a.1 a.2 q1 b.1 b.2 q2 →
      (a.1 ≠ b.1 → q1.1 ≠ 0) ∧ (a.2 ≠ b.2 → q1.2 ≠ 0) ∧ q2 = p1p1Coord a b q1 := fun a b q1 q2 ⟨h1, h2⟩ => by
    have r1 : (a.1 ≠ b.1 → q1.1 ≠ 0) ∧ q2.1 = p1FactorCoord a.1 b.1 q1.1 := by
      rcases h1 with ⟨ha, hq⟩ | ⟨ha, hne, hq⟩
      · exact ⟨fun h => (h ha).elim, by simp [p1FactorCoord, ha, hq]⟩
      · exact ⟨fun _ => hne, by simp [p1FactorCoord, ha, hq]⟩
    have r2 : (a.2 ≠ b.2 → q1.2 ≠ 0) ∧ q2.2 = p1FactorCoord a.2 b.2 q1.2 := by
      rcases h2 with ⟨hb, hq⟩ | ⟨hb, hne, hq⟩
      · exact ⟨fun h => (h hb).elim, by simp [p1FactorCoord, hb, hq]⟩
      · exact ⟨fun _ => hne, by simp [p1FactorCoord, hb, hq]⟩
    exact ⟨r1.1, r2.1, Prod.ext r1.2 r2.2⟩
  have hP1P1_mk : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
      (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
      P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := fun a b q h1 h2 =>
    ⟨by by_cases he : a.1 = b.1; exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
        exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
     by by_cases he : a.2 = b.2; exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
        exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩
  have hcoord_inv : ∀ (a b : P1P1Chart) (q : ℂ × ℂ),
      (a.1 ≠ b.1 → q.1 ≠ 0) → (a.2 ≠ b.2 → q.2 ≠ 0) →
      p1p1Coord b a (p1p1Coord a b q) = q := fun a b q _ _ => by
    refine Prod.ext ?_ ?_
    · by_cases he : a.1 = b.1 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv]
    · by_cases he : a.2 = b.2 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv]
  have hSymp_cont : ∀ i j, ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := fun i j => by
    have hp_c : ContinuousOn f1PhaseToContact f1ConicSector := by
      refine continuousOn_pi.mpr fun r => ?_; fin_cases r
      · exact ((continuous_apply 0).comp continuous_fst).continuousOn
      · exact ((continuous_apply 1).comp continuous_fst).continuousOn
      · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq
      · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq
      · exact ((continuous_apply 2).comp continuous_fst).continuousOn
    have hp_o : ContinuousOn f1PhaseToContact (O.OOp i j) :=
      hp_c.mono ((hSQ.2.1 i j).2.2.trans (hUsub i).1)
    have hphi_c : ContinuousOn (fun q => O.phiY i j (f1PhaseToContact q)) (O.OOp i j) :=
      (hAtlas.2.2.2.1 i j).continuousOn.comp hp_o (hOsub i j).1
    have hc_c : ContinuousOn (fun q => (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) (O.OOp i j) := by
      have hcc := (hCont.1.1 i j).continuousOn.comp hp_o (hOsub i j).1
      exact (hcc.inv₀ fun q hq => by
        have hm := (hCont.1.2.2 i j i _ ((hOsub i j).1 hq) (hAtlas.2.2.2.2.1 i j ((hOsub i j).1 hq))).trans
          (hCont.1.2.1 i _ ((hAtlas.2.1 i j).2 ((hOsub i j).1 hq)))
        exact right_ne_zero_of_mul_eq_one hm).mul ((continuous_apply 0).comp continuous_snd).continuousOn
    exact h4a_f1ContactToPhase_continuous.continuousOn.comp (hphi_c.prodMk hc_c) (fun _ _ => Set.mem_univ _)
  have hSymp_comp_eq : ∀ i j k q, q ∈ O.O3Op i j k →
      f1ContactSymplect (O.phiY j k) (O.cY j k) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
        f1ContactSymplect (O.phiY i k) (O.cY i k) q := fun i j k q hq => by
    have hq3 := (hO3Op_eq i j k ▸ hq)
    have hq0 : q.2 0 ≠ 0 := hq3.1
    have hmul : O.cY j i (O.phiY i j (f1PhaseToContact q)) * O.cY i j (f1PhaseToContact q) = 1 :=
      (hCont.1.2.2 i j i _ hq3.2.1 (hAtlas.2.2.2.2.1 i j hq3.2.1)).trans
        (hCont.1.2.1 i _ ((hAtlas.2.1 i j).2 hq3.2.1))
    have hcijne : O.cY i j (f1PhaseToContact q) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have htne : (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcijne) hq0
    have h7 := hAtlas.2.2.2.2.2.2.1 i j k (f1PhaseToContact q) hq3.2.1 hq3.2.2.1
    have hc7 := hCont.1.2.2 i j k (f1PhaseToContact q) hq3.2.1 hq3.2.2.1
    have hpi_ij : f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
        O.phiY i j (f1PhaseToContact q) := hPhase_contact _ _ htne
    rw [f1ContactSymplect, hpi_ij, h7.2]
    change f1ContactToPhase (O.phiY i k (f1PhaseToContact q))
        ((O.cY j k (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) =
      f1ContactToPhase (O.phiY i k (f1PhaseToContact q)) ((O.cY i k (f1PhaseToContact q))⁻¹ * q.2 0)
    congr 1
    rw [← mul_assoc, ← mul_inv_rev, mul_comm (O.cY i j _), hc7]
  -- Start assembling IsOpPhysicalComparisonV2
  refine ⟨hArr, hMod0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab1 ab2 z i hin
    exact (hAtlas.2.1 i _).2 (hAtlas.2.2.2.2.1 _ i hin)
  · intro ab1' ab2' z' j hin
    exact ⟨(hAtlas.2.1 j _).2 (hAtlas.2.2.2.2.1 _ j hin), fun t' ht' => (hSkyCov0 ab1' ab2' z' t' ht').1 j hin⟩
  · -- (1) Sheaf-local kOp i j = O.phiOp j i
    intro i j V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps
    have hMaps' : Set.MapsTo (f1ContactSymplect (O.phiY j i) (O.cY j i)) V_tgt V_src := fun q hq => by
      rw [← hCompPhase_eq i j q (hSt hq).2.2.1]; exact hMaps hq
    have hloc := hPhiSheaf j i V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans (hDtgt_sub i j)) hMaps'
    refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, fun m P hP => ?_, hloc.2.2.2.2.2.1, hloc.2.2.2.2.2.2⟩
    obtain ⟨hPa, hPp⟩ := hloc.2.2.2.2.1 m P hP
    exact ⟨hPa, fun q hq => (hPp q hq).trans (by
      change f1Principal m P (f1ContactSymplect (O.phiY j i) (O.cY j i) q) =
        f1Principal m P (opCompPhaseMap O h i j q)
      rw [hCompPhase_eq i j q (hSt hq).2.2.1])⟩
  · -- (2) Normalized unitary TOp and sheaf-local pairwise overlap descent
    intro i1 i2 j1 j2
    let Dov := opCompDov O O h i1 i2 j1 j2
    have hDov_sub1 : Dov ⊆ O.O3Op j1 i1 i2 := fun q hq => by
      have hq_ij : q ∈ O.OOp j1 j2 := hq.1
      have hq_sec : q ∈ f1ConicSector := ((hSQ.2.1 j1 j2).2.2.trans (hUsub j1).1) hq_ij
      have hy1 : f1PhaseToContact q ∈ O.OY j1 i1 := hq.2.2.2.1
      have hy2 : O.phiY j1 j2 (f1PhaseToContact q) ∈ O.OY j2 i2 := hq.2.2.2.2.1
      have h7 := hAtlas.2.2.2.2.2.2.1 j1 j2 i2 (f1PhaseToContact q) ((hOsub j1 j2).1 hq_ij) hy2
      have h12 : O.phiY j1 i1 (f1PhaseToContact q) ∈ O.OY i1 i2 := by
        have hm := (hOsub i1 i2).1 hq.2.2.2.2.2.1
        rw [hCompPhase_eq i1 j1 q hy1] at hm
        have hcj1i1 : O.cY j1 i1 (f1PhaseToContact q) ≠ 0 := by
          have hm1 := (hCont.1.2.2 j1 i1 j1 _ hy1 (hAtlas.2.2.2.2.1 j1 i1 hy1)).trans
            (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 i1).2 hy1))
          exact right_ne_zero_of_mul_eq_one hm1
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1i1) hq_sec)] using hm
      rw [hO3Op_eq j1 i1 i2]
      exact ⟨hq_sec, hy1, h12, h7.1⟩
    have hDov_sub2 : Dov ⊆ O.O3Op j1 j2 i2 := fun q hq => by
      have hq_ij : q ∈ O.OOp j1 j2 := hq.1
      have hq_sec : q ∈ f1ConicSector := ((hSQ.2.1 j1 j2).2.2.trans (hUsub j1).1) hq_ij
      have hy12 : f1PhaseToContact q ∈ O.OY j1 j2 := (hOsub j1 j2).1 hq_ij
      have hy2 : O.phiY j1 j2 (f1PhaseToContact q) ∈ O.OY j2 i2 := hq.2.2.2.2.1
      have h7 := hAtlas.2.2.2.2.2.2.1 j1 j2 i2 (f1PhaseToContact q) hy12 hy2
      rw [hO3Op_eq j1 j2 i2]
      exact ⟨hq_sec, hy12, hy2, h7.1⟩
    have hODov : IsOpen Dov := by
      rw [isOpen_iff_mem_nhds]
      intro q hq
      have hsec : q ∈ f1ConicSector := ((hSQ.2.1 j1 j2).2.2.trans (hUsub j1).1) hq.1
      have hq_o : O.OOp j1 j2 ∈ 𝓝 q := (hSQ.2.1 j1 j2).1.mem_nhds hq.1
      have hp_c : ContinuousAt f1PhaseToContact q := by
        refine continuousAt_pi.mpr fun r => ?_; fin_cases r
        · exact ((continuous_apply 0).comp continuous_fst).continuousAt
        · exact ((continuous_apply 1).comp continuous_fst).continuousAt
        · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
            ((continuous_apply 0).comp continuous_snd).continuousAt hsec
        · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
            ((continuous_apply 0).comp continuous_snd).continuousAt hsec
        · exact ((continuous_apply 2).comp continuous_fst).continuousAt
      have hphi12_c : ContinuousAt (fun z => O.phiY j1 j2 (f1PhaseToContact z)) q :=
        (((hAtlas.2.2.2.1 j1 j2).differentiableAt ((hAtlas.2.1 j1 j2).1.mem_nhds
          ((hOsub j1 j2).1 hq.1))).continuousAt).comp hp_c
      have h1 : (fun z => f1PhaseToContact z) ⁻¹' (O.OY j1 i1) ∈ 𝓝 q :=
        hp_c.preimage_mem_nhds ((hAtlas.2.1 j1 i1).1.mem_nhds hq.2.2.2.1)
      have h2 : (fun z => O.phiY j1 j2 (f1PhaseToContact z)) ⁻¹' (O.OY j2 i2) ∈ 𝓝 q :=
        hphi12_c.preimage_mem_nhds ((hAtlas.2.1 j2 i2).1.mem_nhds hq.2.2.2.2.1)
      have hq_j1i1 : q ∈ O.OOp j1 i1 := by rw [hOOp_eq j1 i1]; exact ⟨hsec, hq.2.2.2.1⟩
      have hsymp1_c : ContinuousAt (f1ContactSymplect (O.phiY j1 i1) (O.cY j1 i1)) q :=
        (hSymp_cont j1 i1).continuousAt ((hSQ.2.1 j1 i1).1.mem_nhds hq_j1i1)
      have h3 : (f1ContactSymplect (O.phiY j1 i1) (O.cY j1 i1)) ⁻¹' (O.OOp i1 i2) ∈ 𝓝 q :=
        hsymp1_c.preimage_mem_nhds ((hSQ.2.1 i1 i2).1.mem_nhds (by
          rw [← hCompPhase_eq i1 j1 q hq.2.2.2.1]; exact hq.2.2.2.2.2.1))
      have hsymp12_c : ContinuousAt (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2)) q :=
        (hSymp_cont j1 j2).continuousAt hq_o
      have hq2_j2i2 : f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q ∈ O.OOp j2 i2 := by
        rw [hOOp_eq j2 i2]
        have hq2_sec : f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q ∈ f1ConicSector :=
          ((hSQ.2.1 j2 j1).2.2.trans (hUsub j2).1) ((hOsub j1 j2).2 hq.1)
        have hcj1j2 : O.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
          have hm := (hCont.1.2.2 j1 j2 j1 _ ((hOsub j1 j2).1 hq.1) (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 hq.1))).trans
            (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 hq.1)))
          exact right_ne_zero_of_mul_eq_one hm
        refine ⟨hq2_sec, ?_⟩
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1j2) hsec),
          AtlasInChart, h, idCalibratedAffineHom, opToCalibratedAffine] using hq.2.2.2.2.1
      have hsymp2_c : ContinuousAt (fun z => f1ContactSymplect (O.phiY j2 i2) (O.cY j2 i2)
          (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) z)) q :=
        ((hSymp_cont j2 i2).continuousAt ((hSQ.2.1 j2 i2).1.mem_nhds hq2_j2i2)).comp hsymp12_c
      have h4 : (fun z => f1ContactSymplect (O.phiY j2 i2) (O.cY j2 i2)
          (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) z)) ⁻¹' (O.UOp i2) ∈ 𝓝 q := by
        refine hsymp2_c.preimage_mem_nhds ((hSQ.1 i2).1.mem_nhds ?_)
        have hcj1j2 : O.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
          have hm := (hCont.1.2.2 j1 j2 j1 _ ((hOsub j1 j2).1 hq.1) (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 hq.1))).trans
            (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 hq.1)))
          exact right_ne_zero_of_mul_eq_one hm
        have hpt2 : f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q) ∈ O.OY j2 i2 := by
          simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1j2) hsec),
            AtlasInChart, h, idCalibratedAffineHom, opToCalibratedAffine] using hq.2.2.2.2.1
        rw [← hCompPhase_eq i2 j2 _ hpt2]; exact hq.2.2.2.2.2.2
      filter_upwards [hq_o, h1, h2, h3, h4] with z hz0 hz1 hz2 hz3 hz4
      have hz_sec : z ∈ f1ConicSector := ((hSQ.2.1 j1 j2).2.2.trans (hUsub j1).1) hz0
      have hcz : O.cY j1 j2 (f1PhaseToContact z) ≠ 0 := by
        have hm := (hCont.1.2.2 j1 j2 j1 _ ((hOsub j1 j2).1 hz0) (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 hz0))).trans
          (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 hz0)))
        exact right_ne_zero_of_mul_eq_one hm
      have hpt2z : f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) z) ∈ O.OY j2 i2 := by
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcz) hz_sec)] using hz2
      refine ⟨hz0, (hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 hz0),
        (hAtlas.2.1 j2 j1).2 (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 hz0)), hz1, hz2, ?_, ?_⟩
      · rw [hCompPhase_eq i1 j1 z hz1]; exact hz3
      · rw [hCompPhase_eq i2 j2 _ hpt2z]; exact hz4
    have hCDov : f1IsConic Dov := fun q hq c hc => by
      have hp_sc : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
        ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
      have hsec : q ∈ f1ConicSector := ((hSQ.2.1 j1 j2).2.2.trans (hUsub j1).1) hq.1
      have hcs : ∀ Φ cl z, f1ContactSymplect Φ cl (z.1, c • z.2) =
          ((f1ContactSymplect Φ cl z).1, c • (f1ContactSymplect Φ cl z).2) := fun Φ cl z => by
        have hpz : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
          ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
        simp only [f1ContactSymplect, hpz, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, hPhase_scale]
      have hcz : O.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
        have hm := (hCont.1.2.2 j1 j2 j1 _ ((hOsub j1 j2).1 hq.1) (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 hq.1))).trans
          (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 hq.1)))
        exact right_ne_zero_of_mul_eq_one hm
      have hpt2 : f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q) ∈ O.OY j2 i2 := by
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcz) hsec),
          AtlasInChart, h, idCalibratedAffineHom, opToCalibratedAffine] using hq.2.2.2.2.1
      refine ⟨(hSQ.2.1 j1 j2).2.1 q hq.1 c hc, by simpa [hp_sc] using hq.2.1,
        by simpa [hp_sc] using hq.2.2.1, by simpa [hp_sc] using hq.2.2.2.1,
        by simpa [hp_sc] using hq.2.2.2.2.1, ?_, ?_⟩
      · rw [hCompPhase_eq i1 j1 _ (by simpa [hp_sc, AtlasInChart, h, idCalibratedAffineHom, opToCalibratedAffine] using hq.2.2.2.1), hcs]
        exact (hSQ.2.1 i1 i2).2.1 _ (by rw [← hCompPhase_eq i1 j1 q hq.2.2.2.1]; exact hq.2.2.2.2.2.1) c hc
      · rw [hcs]
        have hpt2c : f1PhaseToContact ((f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q).1,
            c • (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q).2) ∈ O.OY j2 i2 := by
          have hp2 : f1PhaseToContact ((f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q).1,
              c • (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q).2) =
              f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q) := by
            ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simpa [hp2] using hpt2
        rw [hCompPhase_eq i2 j2 _ hpt2c, hcs]
        exact (hSQ.1 i2).2 _ (by rw [← hCompPhase_eq i2 j2 _ hpt2]; exact hq.2.2.2.2.2.2) c hc
    have hC1_a := h4a_f1ZIsAnalytic_mono hODov hCDov hDov_sub1 (hSQ.2.2.2.2.2.2.2.1 j1 i1 i2).1
    have hC2_a := h4a_f1ZIsAnalytic_mono hODov hCDov hDov_sub2 (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).1
    have hC1_A := h4a_f1ZIsAnalytic_adjoint hF1 hC1_a
    have hC2_A := h4a_f1ZIsAnalytic_adjoint hF1 hC2_a
    have hC1_1 : f1FirstUnitClass Dov (O.COp j1 i1 i2) :=
      ⟨hC1_a.1, fun q hq => (hSQ.2.2.2.2.2.2.2.1 j1 i1 i2).2.1.2 q (hDov_sub1 hq)⟩
    have hC2_1 : f1FirstUnitClass Dov (O.COp j1 j2 i2) :=
      ⟨hC2_a.1, fun q hq => (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).2.1.2 q (hDov_sub2 hq)⟩
    have hC1_L : f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 i1 i2)) (O.COp j1 i1 i2)) f1ZOne :=
      fun d q hq => (hSQ.2.2.2.2.2.2.2.1 j1 i1 i2).2.2.1 d q (hDov_sub1 hq)
    have hC1_R : f1ZEqOn Dov (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2))) f1ZOne :=
      fun d q hq => (hSQ.2.2.2.2.2.2.2.1 j1 i1 i2).2.2.2 d q (hDov_sub1 hq)
    have hC2_L : f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 j2 i2)) (O.COp j1 j2 i2)) f1ZOne :=
      fun d q hq => (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).2.2.1 d q (hDov_sub2 hq)
    have hC2_R : f1ZEqOn Dov (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))) f1ZOne :=
      fun d q hq => (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).2.2.2 d q (hDov_sub2 hq)
    have hT_adj : f1ZEqOn Dov (f1ZAdjoint 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))))
        (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2))) := fun d q hq =>
      (h4a_f1ZAdjoint_prod hF1 hC1_a hC2_A d q hq).trans
        (h4a_f1ZProd_congr hODov (h4a_f1ZAdjoint_invol hF1 hC2_a) (fun _ _ _ => rfl) d q hq)
    refine ⟨h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A,
      h4a_f1FirstUnit_prod hC1_1 (h4a_f1FirstUnit_adjoint hF1 hC2_a hC2_1), ?_, ?_, ?_⟩
    · intro d q hq
      calc f1ZProd 0 0
            (f1ZAdjoint 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))))
            (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))) d q.1 q.2
          = f1ZProd 0 0
              (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2)))
              (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))) d q.1 q.2 :=
            h4a_f1ZProd_congr hODov hT_adj (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (O.COp j1 j2 i2)
              (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 i1 i2))
                (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1 hC2_a hC1_A (h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A) d q hq
        _ = f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)) d q.1 q.2 :=
            h4a_f1ZProd_congr hODov (fun _ _ _ => rfl)
              (fun r z hz => ((h4a_f1ZProd_assoc hF1 hC1_A hC1_a hC2_A r z hz).symm.trans
                (h4a_f1ZProd_congr hODov hC1_L (fun _ _ _ => rfl) r z hz)).trans
                (h4a_f1ZProd_one_left hF1 hC2_A r z hz)) d q hq
        _ = f1ZOne d q.1 q.2 := hC2_R d q hq
    · intro d q hq
      calc f1ZProd 0 0
            (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (f1ZAdjoint 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))) d q.1 q.2
          = f1ZProd 0 0
              (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
              (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2))) d q.1 q.2 :=
            h4a_f1ZProd_congr hODov (fun _ _ _ => rfl) hT_adj d q hq
        _ = f1ZProd 0 0 (O.COp j1 i1 i2)
              (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 j2 i2))
                (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2)))) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1 hC1_a hC2_A (h4a_f1ZIsAnalytic_prod hF1 hC2_a hC1_A) d q hq
        _ = f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2)) d q.1 q.2 :=
            h4a_f1ZProd_congr hODov (fun _ _ _ => rfl)
              (fun r z hz => ((h4a_f1ZProd_assoc hF1 hC2_A hC2_a hC1_A r z hz).symm.trans
                (h4a_f1ZProd_congr hODov hC2_L (fun _ _ _ => rfl) r z hz)).trans
                (h4a_f1ZProd_one_left hF1 hC1_A r z hz)) d q hq
        _ = f1ZOne d q.1 q.2 := hC1_R d q hq
    · intro V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps m P hP
      have hMaps_j1i2 : Set.MapsTo (f1ContactSymplect (O.phiY j1 i2) (O.cY j1 i2)) V_tgt V_src := fun q hq => by
        have hq2 := hDov_sub2 (hSt hq)
        have hsec := (hO3Op_eq j1 j2 i2 ▸ hq2).1
        have hcz : O.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
          have hm := (hCont.1.2.2 j1 j2 j1 _ ((hOsub j1 j2).1 (hSt hq).1) (hAtlas.2.2.2.2.1 j1 j2 ((hOsub j1 j2).1 (hSt hq).1))).trans
            (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 ((hOsub j1 j2).1 (hSt hq).1)))
          exact right_ne_zero_of_mul_eq_one hm
        have hpt2 : f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q) ∈ O.OY j2 i2 := by
          simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcz) hsec),
            AtlasInChart, h4IdOpComparison, idCalibratedAffineHom, opToCalibratedAffine] using (hSt hq).2.2.2.2.1
        have heq := (hCompPhase_eq i2 j2 _ hpt2).trans (hSymp_comp_eq j1 j2 i2 q hq2)
        rw [← heq]; exact hMaps hq
      have hL := hTriple j1 i1 i2 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans hDov_sub1) hMaps_j1i2 m P hP
      have hR := hTriple j1 j2 i2 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans hDov_sub2) hMaps_j1i2 m P hP
      have hphi_a := (hPhiSheaf j1 i2 V_src V_tgt hOs hCs hSs hOt hCt
        ((hSt.trans hDov_sub1).trans (hSQ.2.2.1 j1 i1 i2).2.2.2) hMaps_j1i2).2.2.2.2.1 m P hP |>.1
      have hC1V := h4a_f1ZIsAnalytic_mono hOt hCt hSt hC1_a
      have hC2V := h4a_f1ZIsAnalytic_mono hOt hCt hSt hC2_a
      have hC1AV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hC1_A
      have hC2AV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hC2_A
      have hTV := h4a_f1ZIsAnalytic_prod hF1 hC1V hC2AV
      have hTAV := h4a_f1ZIsAnalytic_adjoint hF1 hTV
      have hC2PC2A : f1ZIsAnalytic m V_tgt (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))) := by
        simpa [add_zero, zero_add] using h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hC2V hphi_a) hC2AV
      intro d q hq
      have hLeft : f1ZEqOn V_tgt
          (f1ZProd 0 m (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))))
          (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))) := fun r z hz => by
        have a2 : f1ZEqOn V_tgt
            (f1ZProd 0 m (f1ZAdjoint 0 (O.COp j1 j2 i2))
              (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))))
            (f1ZProd m 0 (O.phiOp j1 i2 P) (f1ZAdjoint 0 (O.COp j1 j2 i2))) := fun k w hw => by
          calc f1ZProd 0 m (f1ZAdjoint 0 (O.COp j1 j2 i2))
                (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))) k w.1 w.2
              = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (O.COp j1 j2 i2))
                  (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P))) (f1ZAdjoint 0 (O.COp j1 j2 i2)) k w.1 w.2 := by
                simpa [zero_add, add_zero] using
                  (h4a_f1ZProd_assoc hF1 hC2AV (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hC2V hphi_a) hC2AV k w hw).symm
            _ = f1ZProd m 0 (O.phiOp j1 i2 P) (f1ZAdjoint 0 (O.COp j1 j2 i2)) k w.1 w.2 :=
                h4a_f1ZProd_congr hOt (fun a b hb => by
                  have h0 : f1ZProd 0 m (f1ZAdjoint 0 (O.COp j1 j2 i2))
                      (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) a b.1 b.2 =
                      f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 j2 i2)) (O.COp j1 j2 i2))
                        (O.phiOp j1 i2 P) a b.1 b.2 := by
                    simpa [zero_add] using (h4a_f1ZProd_assoc hF1 hC2AV hC2V hphi_a a b hb).symm
                  exact (h0.trans
                    (h4a_f1ZProd_congr hOt (fun c x hx => hC2_L c x (hSt hx)) (fun _ _ _ => rfl) a b hb)).trans
                    (h4a_f1ZProd_one_left hF1 hphi_a a b hb)) (fun _ _ _ => rfl) k w hw
        calc f1ZProd 0 m (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
              (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))) r z.1 z.2
            = f1ZProd 0 m (O.COp j1 i1 i2)
                (f1ZProd 0 m (f1ZAdjoint 0 (O.COp j1 j2 i2))
                  (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2)))) r z.1 z.2 := by
              simpa [zero_add] using h4a_f1ZProd_assoc hF1 hC1V hC2AV hC2PC2A r z hz
          _ = f1ZProd 0 m (O.COp j1 i1 i2)
                (f1ZProd m 0 (O.phiOp j1 i2 P) (f1ZAdjoint 0 (O.COp j1 j2 i2))) r z.1 z.2 :=
              h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) a2 r z hz
          _ = f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P))
                (f1ZAdjoint 0 (O.COp j1 j2 i2)) r z.1 z.2 := by
              simpa [zero_add, add_zero] using (h4a_f1ZProd_assoc hF1 hC1V hphi_a hC2AV r z hz).symm
      have hRHS : f1ZProd m 0
          (f1ZProd 0 m (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (O.phiOp j1 j2 (O.phiOp j2 i2 P)))
          (f1ZAdjoint 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))) d q.1 q.2 =
          f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 i1 i2)) d q.1 q.2 := by
        calc f1ZProd m 0
              (f1ZProd 0 m (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
                (O.phiOp j1 j2 (O.phiOp j2 i2 P)))
              (f1ZAdjoint 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))) d q.1 q.2
            = f1ZProd m 0
                (f1ZProd 0 m (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
                  (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 j2 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2))))
                (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2))) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) hR)
                (fun r z hz => hT_adj r z (hSt hz)) d q hq
          _ = f1ZProd m 0
                (f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P)) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
                (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2))) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt hLeft (fun _ _ _ => rfl) d q hq
          _ = f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P))
                (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 j2 i2))
                  (f1ZProd 0 0 (O.COp j1 j2 i2) (f1ZAdjoint 0 (O.COp j1 i1 i2)))) d q.1 q.2 := by
              simpa [add_zero] using
                h4a_f1ZProd_assoc hF1 (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hC1V hphi_a)
                  hC2AV (h4a_f1ZIsAnalytic_prod hF1 hC2V hC1AV) d q hq
          _ = f1ZProd m 0 (f1ZProd 0 m (O.COp j1 i1 i2) (O.phiOp j1 i2 P))
                (f1ZAdjoint 0 (O.COp j1 i1 i2)) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) (fun r z hz =>
                ((h4a_f1ZProd_assoc hF1 hC2AV hC2V hC1AV r z hz).symm.trans
                  (h4a_f1ZProd_congr hOt (fun c x hx => hC2_L c x (hSt hx)) (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hC1AV r z hz)) d q hq
      exact (hL d q hq).trans hRHS.symm
  · -- (3) Triple overlap associator descent on opCompD3 via 3 quadruple algebroid equations
    intro i1 i2 i3 j1 j2 j3
    let U4 : Set F1PhasePt := O.O4Op j1 i1 i2 i3 ∩ (O.O4Op j1 j2 i2 i3 ∩ O.O4Op j1 j2 j3 i3)
    have hOU4 : IsOpen U4 :=
      (hSQ.2.2.2.1 j1 i1 i2 i3).1.inter ((hSQ.2.2.2.1 j1 j2 i2 i3).1.inter (hSQ.2.2.2.1 j1 j2 j3 i3).1)
    have hCU4 : f1IsConic U4 := fun q hq c hc =>
      ⟨(hSQ.2.2.2.1 j1 i1 i2 i3).2.1 q hq.1 c hc,
       (hSQ.2.2.2.1 j1 j2 i2 i3).2.1 q hq.2.1 c hc,
       (hSQ.2.2.2.1 j1 j2 j3 i3).2.1 q hq.2.2 c hc⟩
    have hD3_sub : opCompD3 O O h i1 i2 i3 j1 j2 j3 ⊆ U4 := fun q hq => by
      have hq_3j := hO3Op_eq j1 j2 j3 ▸ hq.1
      have hsec := hq_3j.1
      have hj1j2 := hq_3j.2.1
      have hj2j3 := hq_3j.2.2.1
      have hj1j3 := hq_3j.2.2.2
      have hj1i1 : f1PhaseToContact q ∈ O.OY j1 i1 := hq.2.2.2.2.1
      have hj2i2 : O.phiY j1 j2 (f1PhaseToContact q) ∈ O.OY j2 i2 := hq.2.2.2.2.2.1
      have hj3i3 : O.phiY j1 j3 (f1PhaseToContact q) ∈ O.OY j3 i3 := hq.2.2.2.2.2.2.1
      have hq_i123 := hO3Op_eq i1 i2 i3 ▸ hq.2.2.2.2.2.2.2
      have hq_i1 : opCompPhaseMap O h i1 j1 q = f1ContactSymplect (O.phiY j1 i1) (O.cY j1 i1) q :=
        hCompPhase_eq i1 j1 q hj1i1
      have hcj1i1 : O.cY j1 i1 (f1PhaseToContact q) ≠ 0 := by
        have hm := (hCont.1.2.2 j1 i1 j1 _ hj1i1 (hAtlas.2.2.2.2.1 j1 i1 hj1i1)).trans
          (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 i1).2 hj1i1))
        exact right_ne_zero_of_mul_eq_one hm
      have hcj1j2 : O.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
        have hm := (hCont.1.2.2 j1 j2 j1 _ hj1j2 (hAtlas.2.2.2.2.1 j1 j2 hj1j2)).trans
          (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 j2).2 hj1j2))
        exact right_ne_zero_of_mul_eq_one hm
      have hi1i2 : O.phiY j1 i1 (f1PhaseToContact q) ∈ O.OY i1 i2 := by
        have h1 := hq_i123.2.1; rw [hq_i1] at h1
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1i1) hsec)] using h1
      have hi2i3 : O.phiY i1 i2 (O.phiY j1 i1 (f1PhaseToContact q)) ∈ O.OY i2 i3 := by
        have h1 := hq_i123.2.2.1; rw [hq_i1] at h1
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1i1) hsec)] using h1
      have hi1i3 : O.phiY j1 i1 (f1PhaseToContact q) ∈ O.OY i1 i3 := by
        have h1 := hq_i123.2.2.2; rw [hq_i1] at h1
        simpa [f1ContactSymplect, hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1i1) hsec)] using h1
      have hj1i2_7 := hAtlas.2.2.2.2.2.2.1 j1 j2 i2 (f1PhaseToContact q) hj1j2 hj2i2
      have hj1i3_7 := hAtlas.2.2.2.2.2.2.1 j1 j3 i3 (f1PhaseToContact q) hj1j3 hj3i3
      have hj1i2_a := hAtlas.2.2.2.2.2.2.1 j1 i1 i2 (f1PhaseToContact q) hj1i1 hi1i2
      have hj2i3_7 : O.phiY j1 j2 (f1PhaseToContact q) ∈ O.OY j2 i3 := by
        have h := hAtlas.2.2.2.2.2.2.1 j2 j3 i3 (O.phiY j1 j2 (f1PhaseToContact q)) hj2j3
          (by rwa [(hAtlas.2.2.2.2.2.2.1 j1 j2 j3 (f1PhaseToContact q) hj1j2 hj2j3).2])
        exact h.1
      have hi2i3_j2 : O.phiY j2 i2 (O.phiY j1 j2 (f1PhaseToContact q)) ∈ O.OY i2 i3 := by
        rw [hj1i2_7.2, ← hj1i2_a.2]; exact hi2i3
      have hsec_j1j2 : f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q ∈ f1ConicSector :=
        mul_ne_zero (inv_ne_zero hcj1j2) hsec
      have hpc_j1j2 : f1PhaseToContact (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2) q) =
          O.phiY j1 j2 (f1PhaseToContact q) :=
        hPhase_contact _ _ hsec_j1j2
      refine ⟨?_, ?_, ?_⟩
      · rw [hO4Op_eq j1 i1 i2 i3, hO3Op_eq j1 i1 i2, hO3Op_eq j1 i2 i3, hO3Op_eq j1 i1 i3]
        exact ⟨⟨hsec, hj1i1, hi1i2, hj1i2_a.1⟩,
          ⟨hsec, hj1i2_a.1, by rw [← hj1i2_a.2]; exact hi2i3, hj1i3_7.1⟩,
          ⟨hsec, hj1i1, hi1i3, hj1i3_7.1⟩,
          by rw [← hq_i1]; exact hq.2.2.2.2.2.2.2⟩
      · rw [hO4Op_eq j1 j2 i2 i3, hO3Op_eq j1 j2 i2, hO3Op_eq j1 i2 i3, hO3Op_eq j1 j2 i3, hO3Op_eq j2 i2 i3]
        exact ⟨⟨hsec, hj1j2, hj2i2, hj1i2_7.1⟩,
          ⟨hsec, hj1i2_a.1, by rw [← hj1i2_a.2]; exact hi2i3, hj1i3_7.1⟩,
          ⟨hsec, hj1j2, hj2i3_7, hj1i3_7.1⟩,
          ⟨hsec_j1j2, by rw [hpc_j1j2]; exact hj2i2, by rw [hpc_j1j2]; exact hi2i3_j2, by rw [hpc_j1j2]; exact hj2i3_7⟩⟩
      · rw [hO4Op_eq j1 j2 j3 i3, hO3Op_eq j1 j2 j3, hO3Op_eq j1 j3 i3, hO3Op_eq j1 j2 i3, hO3Op_eq j2 j3 i3]
        exact ⟨⟨hsec, hj1j2, hj2j3, hj1j3⟩,
          ⟨hsec, hj1j3, hj3i3, hj1i3_7.1⟩,
          ⟨hsec, hj1j2, hj2i3_7, hj1i3_7.1⟩,
          ⟨hsec_j1j2, by rw [hpc_j1j2]; exact hj2j3,
            by rw [hpc_j1j2, (hAtlas.2.2.2.2.2.2.1 j1 j2 j3 (f1PhaseToContact q) hj1j2 hj2j3).2]; exact hj3i3,
            by rw [hpc_j1j2]; exact hj2i3_7⟩⟩
    -- Prove equality on U4
    have h4a : U4 ⊆ O.O4Op j1 i1 i2 i3 := Set.inter_subset_left
    have h4b : U4 ⊆ O.O4Op j1 j2 i2 i3 := Set.inter_subset_right.trans Set.inter_subset_left
    have h4c : U4 ⊆ O.O4Op j1 j2 j3 i3 := Set.inter_subset_right.trans Set.inter_subset_right
    have hU4_j1j2 : U4 ⊆ O.OOp j1 j2 := h4c.trans ((hSQ.2.2.2.1 j1 j2 j3 i3).2.2.1.trans (hSQ.2.2.1 j1 j2 j3).2.2.1)
    have hU4_j1i1 : U4 ⊆ O.OOp j1 i1 := h4a.trans ((hSQ.2.2.2.1 j1 i1 i2 i3).2.2.1.trans (hSQ.2.2.1 j1 i1 i2).2.2.1)
    have hC := fun a b c (hsub : U4 ⊆ O.O3Op a b c) =>
      h4a_f1ZIsAnalytic_mono hOU4 hCU4 hsub (hSQ.2.2.2.2.2.2.2.1 a b c).1
    have hU4_j1i1i2 : U4 ⊆ O.O3Op j1 i1 i2 := h4a.trans (hSQ.2.2.2.1 j1 i1 i2 i3).2.2.1
    have hU4_j1i2i3 : U4 ⊆ O.O3Op j1 i2 i3 := h4a.trans (hSQ.2.2.2.1 j1 i1 i2 i3).2.2.2.1
    have hU4_j1i1i3 : U4 ⊆ O.O3Op j1 i1 i3 := h4a.trans (hSQ.2.2.2.1 j1 i1 i2 i3).2.2.2.2
    have hU4_j1j2i2 : U4 ⊆ O.O3Op j1 j2 i2 := h4b.trans (hSQ.2.2.2.1 j1 j2 i2 i3).2.2.1
    have hU4_j1j2i3 : U4 ⊆ O.O3Op j1 j2 i3 := h4b.trans (hSQ.2.2.2.1 j1 j2 i2 i3).2.2.2.2
    have hU4_j1j2j3 : U4 ⊆ O.O3Op j1 j2 j3 := h4c.trans (hSQ.2.2.2.1 j1 j2 j3 i3).2.2.1
    have hU4_j1j3i3 : U4 ⊆ O.O3Op j1 j3 i3 := h4c.trans (hSQ.2.2.2.1 j1 j2 j3 i3).2.2.2.1
    have hC_j1i1i2 := hC j1 i1 i2 hU4_j1i1i2
    have hC_j1i2i3 := hC j1 i2 i3 hU4_j1i2i3
    have hC_j1i1i3 := hC j1 i1 i3 hU4_j1i1i3
    have hC_j1j2i2 := hC j1 j2 i2 hU4_j1j2i2
    have hC_j1j2i2A := h4a_f1ZIsAnalytic_adjoint hF1 hC_j1j2i2
    have hC_j1j2i3 := hC j1 j2 i3 hU4_j1j2i3
    have hC_j1j2j3 := hC j1 j2 j3 hU4_j1j2j3
    have hC_j1j3i3 := hC j1 j3 i3 hU4_j1j3i3
    have hC_j1j3i3A := h4a_f1ZIsAnalytic_adjoint hF1 hC_j1j3i3
    let Vj2 : Set F1PhasePt := O.O3Op j2 i2 i3 ∩ O.O3Op j2 j3 i3
    have hOVj2 : IsOpen Vj2 := (hSQ.2.2.1 j2 i2 i3).1.inter (hSQ.2.2.1 j2 j3 i3).1
    have hCVj2 : f1IsConic Vj2 := fun q hq c hc =>
      ⟨(hSQ.2.2.1 j2 i2 i3).2.1 q hq.1 c hc, (hSQ.2.2.1 j2 j3 i3).2.1 q hq.2 c hc⟩
    have hMaps_j1j2 : Set.MapsTo (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2)) U4 Vj2 := fun q hq =>
      ⟨hO4sub j1 j2 i2 i3 (h4b hq), hO4sub j1 j2 j3 i3 (h4c hq)⟩
    have hphi_j1j2 := hPhiSheaf j1 j2 Vj2 U4 hOVj2 hCVj2
      (Set.inter_subset_left.trans ((hSQ.2.2.1 j2 i2 i3).2.2.1.trans (hSQ.2.1 j2 i2).2.2))
      hOU4 hCU4 hU4_j1j2 hMaps_j1j2
    have hC_j2i2i3_V := h4a_f1ZIsAnalytic_mono hOVj2 hCVj2 Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 j2 i2 i3).1
    have hC_j2j3i3_V := h4a_f1ZIsAnalytic_mono hOVj2 hCVj2 Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 j2 j3 i3).1
    have hC_j2j3i3A_V := h4a_f1ZIsAnalytic_adjoint hF1 hC_j2j3i3_V
    have hphi_C223 := (hphi_j1j2.2.2.2.2.1 0 _ hC_j2i2i3_V).1
    have hphi_C233 := (hphi_j1j2.2.2.2.2.1 0 _ hC_j2j3i3_V).1
    have hphi_C233A := h4a_f1ZIsAnalytic_adjoint hF1 hphi_C233
    have hphi_T2 := (hphi_j1j2.2.2.2.2.1 0 _ (h4a_f1ZIsAnalytic_prod hF1 hC_j2i2i3_V hC_j2j3i3A_V)).1
    have hphi_T2_exp : f1ZEqOn U4
        (O.phiOp j1 j2 (f1ZProd 0 0 (O.COp j2 i2 i3) (f1ZAdjoint 0 (O.COp j2 j3 i3))))
        (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 i2 i3)) (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3)))) :=
      fun d q hq => (hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hC_j2i2i3_V hC_j2j3i3A_V d q hq).trans
        (h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl) (hphi_j1j2.2.2.2.2.2.2 0 _ hC_j2j3i3_V) d q hq)
    have hphi_C233_L : f1ZEqOn U4
        (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.phiOp j1 j2 (O.COp j2 j3 i3))) f1ZOne :=
      fun d q hq =>
        (h4a_f1ZProd_congr hOU4 (fun r z hz => (hphi_j1j2.2.2.2.2.2.2 0 _ hC_j2j3i3_V r z hz).symm)
          (fun _ _ _ => rfl) d q hq).trans
          ((hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hC_j2j3i3A_V hC_j2j3i3_V d q hq).symm.trans
            ((hphi_j1j2.1 _ _ (fun r z hz => (hSQ.2.2.2.2.2.2.2.1 j2 j3 i3).2.2.1 r z hz.2) d q hq).trans
              (hphi_j1j2.2.1 d q hq)))
    -- Identity 1: phi(C_j2j3i3)^* * C_j1j2j3 = C_j1j2i3 * C_j1j3i3^*
    have hId1 : f1ZEqOn U4
        (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.COp j1 j2 j3))
        (f1ZProd 0 0 (O.COp j1 j2 i3) (f1ZAdjoint 0 (O.COp j1 j3 i3))) := fun d q hq => by
      have q1 : f1ZEqOn U4 (f1ZProd 0 0 (O.COp j1 j2 j3) (O.COp j1 j3 i3))
          (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 j3 i3)) (O.COp j1 j2 i3)) :=
        fun r z hz => hSQ.2.2.2.2.2.2.2.2.2 j1 j2 j3 i3 r z (h4c hz)
      calc f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.COp j1 j2 j3) d q.1 q.2
          = f1ZProd 0 0
              (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.COp j1 j2 j3))
              f1ZOne d q.1 q.2 :=
            (h4a_f1ZProd_one_right hF1 (h4a_f1ZIsAnalytic_prod hF1 hphi_C233A hC_j1j2j3) d q hq).symm
        _ = f1ZProd 0 0
              (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.COp j1 j2 j3))
              (f1ZProd 0 0 (O.COp j1 j3 i3) (f1ZAdjoint 0 (O.COp j1 j3 i3))) d q.1 q.2 :=
            h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl)
              (fun r z hz => ((hSQ.2.2.2.2.2.2.2.1 j1 j3 i3).2.2.2 r z (hU4_j1j3i3 hz)).symm) d q hq
        _ = f1ZProd 0 0
              (f1ZProd 0 0
                (f1ZProd 0 0 (f1ZAdjoint 0 (O.phiOp j1 j2 (O.COp j2 j3 i3))) (O.COp j1 j2 j3))
                (O.COp j1 j3 i3))
              (f1ZAdjoint 0 (O.COp j1 j3 i3)) d q.1 q.2 :=
            (h4a_f1ZProd_assoc hF1 (h4a_f1ZIsAnalytic_prod hF1 hphi_C233A hC_j1j2j3)
              hC_j1j3i3 hC_j1j3i3A d q hq).symm
        _ = f1ZProd 0 0 (O.COp j1 j2 i3) (f1ZAdjoint 0 (O.COp j1 j3 i3)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOU4
              (fun r z hz => ((h4a_f1ZProd_assoc hF1 hphi_C233A hC_j1j2j3 hC_j1j3i3 r z hz).trans
                (h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl) q1 r z hz)).trans
                (((h4a_f1ZProd_assoc hF1 hphi_C233A hphi_C233 hC_j1j2i3 r z hz).symm.trans
                  (h4a_f1ZProd_congr hOU4 hphi_C233_L (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hC_j1j2i3 r z hz)))
              (fun _ _ _ => rfl) d q hq
    -- Identity 2: C_j1j2i2^* * (phi(C_j2i2i3) * C_j1j2i3) = C_j1i2i3
    have hId2 : f1ZEqOn U4
        (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp j1 j2 i2))
          (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 i2 i3)) (O.COp j1 j2 i3)))
        (O.COp j1 i2 i3) := fun d q hq => by
      have q2 : f1ZEqOn U4 (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 i2 i3)) (O.COp j1 j2 i3))
          (f1ZProd 0 0 (O.COp j1 j2 i2) (O.COp j1 i2 i3)) :=
        fun r z hz => (hSQ.2.2.2.2.2.2.2.2.2 j1 j2 i2 i3 r z (h4b hz)).symm
      exact (h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl) q2 d q hq).trans
        (((h4a_f1ZProd_assoc hF1 hC_j1j2i2A hC_j1j2i2 hC_j1i2i3 d q hq).symm.trans
          (h4a_f1ZProd_congr hOU4 (fun r z hz => (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).2.2.1 r z (hU4_j1j2i2 hz))
            (fun _ _ _ => rfl) d q hq)).trans
          (h4a_f1ZProd_one_left hF1 hC_j1i2i3 d q hq))
    dsimp only
    intro d q hqD3
    have hq : q ∈ U4 := hD3_sub hqD3
    have hT12 := h4a_f1ZIsAnalytic_prod hF1 hC_j1i1i2 hC_j1j2i2A
    have hphi_Ci123 := (hPhiSheaf j1 i1 (O.O3Op i1 i2 i3) U4
      (hSQ.2.2.1 i1 i2 i3).1 (hSQ.2.2.1 i1 i2 i3).2.1
      ((hSQ.2.2.1 i1 i2 i3).2.2.1.trans (hSQ.2.1 i1 i2).2.2)
      hOU4 hCU4 hU4_j1i1 (fun z hz => hO4sub j1 i1 i2 i3 (h4a hz))).2.2.2.2.1
      0 (O.COp i1 i2 i3) (hSQ.2.2.2.2.2.2.2.1 i1 i2 i3).1 |>.1
    change f1ZProd 0 0
        (f1ZProd 0 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
          (O.phiOp j1 j2 (f1ZProd 0 0 (O.COp j2 i2 i3) (f1ZAdjoint 0 (O.COp j2 j3 i3)))))
        (O.COp j1 j2 j3) d q.1 q.2 =
      f1ZProd 0 0 (O.phiOp j1 i1 (O.COp i1 i2 i3))
        (f1ZProd 0 0 (O.COp j1 i1 i3) (f1ZAdjoint 0 (O.COp j1 j3 i3))) d q.1 q.2
    calc f1ZProd 0 0
          (f1ZProd 0 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (O.phiOp j1 j2 (f1ZProd 0 0 (O.COp j2 i2 i3) (f1ZAdjoint 0 (O.COp j2 j3 i3)))))
          (O.COp j1 j2 j3) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (f1ZProd 0 0
              (O.phiOp j1 j2 (f1ZProd 0 0 (O.COp j2 i2 i3) (f1ZAdjoint 0 (O.COp j2 j3 i3))))
              (O.COp j1 j2 j3)) d q.1 q.2 :=
          h4a_f1ZProd_assoc hF1 hT12 hphi_T2 hC_j1j2j3 d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
            (f1ZProd 0 0
              (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 i2 i3)) (O.COp j1 j2 i3))
              (f1ZAdjoint 0 (O.COp j1 j3 i3))) d q.1 q.2 :=
          h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl)
            (fun r z hz => ((h4a_f1ZProd_congr hOU4 hphi_T2_exp (fun _ _ _ => rfl) r z hz).trans
              (h4a_f1ZProd_assoc hF1 hphi_C223 hphi_C233A hC_j1j2j3 r z hz)).trans
              ((h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl) hId1 r z hz).trans
                (h4a_f1ZProd_assoc hF1 hphi_C223 hC_j1j2i3 hC_j1j3i3A r z hz).symm)) d q hq
      _ = f1ZProd 0 0
            (f1ZProd 0 0 (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
              (f1ZProd 0 0 (O.phiOp j1 j2 (O.COp j2 i2 i3)) (O.COp j1 j2 i3)))
            (f1ZAdjoint 0 (O.COp j1 j3 i3)) d q.1 q.2 :=
          (h4a_f1ZProd_assoc hF1 hT12 (h4a_f1ZIsAnalytic_prod hF1 hphi_C223 hC_j1j2i3)
            hC_j1j3i3A d q hq).symm
      _ = f1ZProd 0 0
            (f1ZProd 0 0 (O.phiOp j1 i1 (O.COp i1 i2 i3)) (O.COp j1 i1 i3))
            (f1ZAdjoint 0 (O.COp j1 j3 i3)) d q.1 q.2 :=
          h4a_f1ZProd_congr hOU4
            (fun r z hz => (h4a_f1ZProd_assoc hF1 hC_j1i1i2 hC_j1j2i2A
              (h4a_f1ZIsAnalytic_prod hF1 hphi_C223 hC_j1j2i3) r z hz).trans
              ((h4a_f1ZProd_congr hOU4 (fun _ _ _ => rfl) hId2 r z hz).trans
                (hSQ.2.2.2.2.2.2.2.2.2 j1 i1 i2 i3 r z (h4a hz))))
            (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0 (O.phiOp j1 i1 (O.COp i1 i2 i3))
            (f1ZProd 0 0 (O.COp j1 i1 i3) (f1ZAdjoint 0 (O.COp j1 j3 i3))) d q.1 q.2 :=
          h4a_f1ZProd_assoc hF1 hphi_Ci123 hC_j1i1i3 hC_j1j3i3A d q hq
  · -- (4) Module comparison FMod i j = O.tauMod 0 j i
    rcases hMod0 with ⟨hD1, hD2, _, _, _, _, _, _, _, _, _, _, _, _,
      hTauBasic, hTauInv, hTauSemi, _, _, _, _, _⟩
    have hPair_to_Ov : ∀ i j W_src W_tgt, OpCompModPair O O h i j W_src W_tgt →
        OpModOvPair O 0 j i W_src W_tgt := fun i j W_src W_tgt hP => by
      refine ⟨hP.1, hP.2.1, fun pt hpt => ?_, hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => ?_, fun pt' hpt' => ?_⟩
      · have hsrc := hP.2.2.1 hpt
        obtain ⟨q', hq't, hmaps⟩ := hsrc.2
        have hsame := hIdMaps _ _ hmaps
        have hp1 := hP1P1_coord (O.modPatch i) (O.modPatch j) pt.1 q' (hSky0.2.1.1 _ _ _ _ _ _ hsame)
        have hin_j := (hSame_in _ _ j hsame hq't.2.1).1
        have hq_o : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ O.OOp i j := by
          rw [hOOp_eq i j]
          have hsec : pt.2 ≠ 0 := (hP.2.1 pt hpt).1
          have hyij : atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∈ O.OY i j := by
            have hsym := hAtlas.2.2.2.2.1 _ i hsrc.1.2.1
            have hinv := hAtlas.2.2.2.2.2.1 _ i _ hsrc.1.2.1
            exact (hAtlas.2.2.2.2.2.2.1 i _ j _ hsym (by simpa [AtlasInChart, hinv] using hin_j)).1
          exact ⟨hsec, by simpa [hPhase_contact _ pt.2 hsec] using hyij⟩
        exact ⟨hsrc.1.1, hp1.1, hp1.2.1, hsrc.1.2.1, hin_j, hq_o,
          by simpa [hp1.2.2, h, idCalibratedAffineHom, id_eq] using hq't.1⟩
      · have htgt := hP.2.2.2.2.2.1 hpt'
        obtain ⟨q, hqs, hmaps⟩ := htgt.2
        have hsame := hSame_symm _ _ (hIdMaps _ _ hmaps)
        have hp1 := hP1P1_coord (O.modPatch j) (O.modPatch i) pt'.1 q (hSky0.2.1.1 _ _ _ _ _ _ hsame)
        have hin_i := (hSame_in _ _ i hsame hqs.2.1).1
        exact ⟨htgt.1.1, hp1.1, hp1.2.1, htgt.1.2.1, hin_i, hDtgt_sub i j htgt.1.2.2,
          by simpa [hp1.2.2, h, idCalibratedAffineHom, id_eq] using hqs.1⟩
      · obtain ⟨q, hqs, hmaps⟩ := hP.2.2.2.2.2.2 pt' hpt'
        have hsame := hSame_symm _ _ (hIdMaps _ _ hmaps)
        have hp1 := hP1P1_coord (O.modPatch j) (O.modPatch i) pt'.1 q (hSky0.2.1.1 _ _ _ _ _ _ hsame)
        simpa [hp1.2.2] using hqs
    have hBi_to_OvR : ∀ i j W_src W_tgt, OpCompModBiPair O O h i j W_src W_tgt →
        OpModOvPair O 0 i j W_tgt W_src := fun i j W_src W_tgt hB => by
      have h1 := hPair_to_Ov i j W_src W_tgt hB.1
      refine ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, fun pt hpt => ?_⟩
      obtain ⟨q', hq't, hmaps⟩ := hB.2 pt hpt
      have hsame := hIdMaps _ _ hmaps
      have hp1 := hP1P1_coord (O.modPatch i) (O.modPatch j) pt.1 q' (hSky0.2.1.1 _ _ _ _ _ _ hsame)
      simpa [hp1.2.2] using hq't
    intro i j
    refine ⟨fun W_src W_tgt hP => hTauBasic j i W_src W_tgt (hPair_to_Ov i j W_src W_tgt hP), ?_, ?_⟩
    · obtain ⟨inv0, hinv0⟩ := hTauInv j i
      exact ⟨inv0, fun W_src W_tgt hB =>
        hinv0 W_src W_tgt (hPair_to_Ov i j W_src W_tgt hB.1) (hBi_to_OvR i j W_src W_tgt hB)⟩
    · intro U_src U_tgt W_src W_tgt hP hLs hLt hUtD hMaps m d P v hP_a hv_a
      have hMaps' : Set.MapsTo (f1ContactSymplect (O.phiY j i) (O.cY j i)) U_tgt U_src := fun q hq => by
        rw [← hCompPhase_eq i j q (hUtD hq).2.2.1]; exact hMaps hq
      exact hTauSemi j i U_src U_tgt W_src W_tgt (hPair_to_Ov i j W_src W_tgt hP) hLs hLt
        (hUtD.trans (hDtgt_sub i j)) hMaps' m d P v hP_a hv_a
  · -- (5) Module overlap descent on W_ov
    rcases hMod0 with ⟨hD1, _, _, _, hActCong, hActAna, hActOne, hActProd, _, _, _, _, _, _,
      hTauBasic, _, _, _, hTauTriple, _, _, _⟩
    intro i1 i2 j1 j2 W_src W_ov hWsrcC hWsrcSub hWovC hWovSub hMapsOv d v hv
    let σ1 := O.modPatch j1
    let σ2 := O.modPatch j2
    let τ1 := O.modPatch i1
    let τ2 := O.modPatch i2
    -- Shrink W_src to W_k = {pt ∈ W_src | (p1p1Coord τ2 σ1 pt.1, pt.2) ∈ W_ov}
    let W_k : Set ((ℂ × ℂ) × ℂ) :=
      {pt ∈ W_src | (τ2.1 ≠ σ1.1 → pt.1.1 ≠ 0) ∧ (τ2.2 ≠ σ1.2 → pt.1.2 ≠ 0) ∧
        (p1p1Coord τ2 σ1 pt.1, pt.2) ∈ W_ov}
    have hOWk : IsOpen W_k := by
      have hEq : W_k = W_src ∩ ({pt | (τ2.1 ≠ σ1.1 → pt.1.1 ≠ 0) ∧ (τ2.2 ≠ σ1.2 → pt.1.2 ≠ 0)} ∩
          (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord τ2 σ1 pt.1, pt.2)) ⁻¹' W_ov) := by
        ext pt
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩, fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [hEq]
      exact hWsrcC.1.inter ((h4a_p1p1_continuousOn τ2 σ1).isOpen_inter_preimage (h4a_p1p1_dom_isOpen τ2 σ1) hWovC.1)
    have hCWk : ∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_k :=
      fun pt hpt => ⟨(hWsrcC.2 pt hpt.1).1, fun c hc =>
        ⟨(hWsrcC.2 pt hpt.1).2 c hc, hpt.2.1, hpt.2.2.1, (hWovC.2 _ hpt.2.2.2).2 c hc⟩⟩
    have hv_k : opModIsAnalytic d W_k v := h4a_opModIsAnalytic_mono hOWk hCWk Set.inter_subset_left hv
    have hOv_info : ∀ pt' ∈ W_ov,
        pt' ∈ opModDom3 O 0 j1 i1 i2 ∧ pt' ∈ opModDom3 O 0 j1 j2 i2 ∧
        (p1p1Coord σ1 τ2 pt'.1, pt'.2) ∈ W_k ∧
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2 ∈
          O.O3Op j1 i1 i2 ∩ O.O3Op j1 j2 i2 := fun pt' hpt' => by
      have hov := hWovSub hpt'
      have htgt1 := hov.2.1
      have htgt2 := hov.2.2
      obtain ⟨q1, hq1_s, hmaps1⟩ := htgt1.2
      obtain ⟨q2, hq2_s, hmaps2⟩ := htgt2.2
      have hsame1 := hSame_symm _ _ (hIdMaps _ _ hmaps1)
      have hp1_1 := hP1P1_coord σ1 τ1 pt'.1 q1 (hSky0.2.1.1 _ _ _ _ _ _ hsame1)
      have hq1_Wk_src : (p1p1Coord τ1 τ2 q1, pt'.2) ∈ W_src := hMapsOv pt' hpt' q1 hmaps1
      have hq1_i2i1 : (p1p1Coord τ1 τ2 q1, pt'.2) ∈ opModDomOv O 0 i2 i1 := (hWsrcSub hq1_Wk_src).2
      have hq1_same : AtlasSame O.OY O.phiY (O.Q 0 τ1.1 τ1.2 q1) (O.Q 0 τ2.1 τ2.2 (p1p1Coord τ1 τ2 q1)) := by
        have h21 := hSame_symm _ _ (hSky0.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 q1) τ1.1 τ1.2
          (p1p1Coord τ2 τ1 (p1p1Coord τ1 τ2 q1)) (hP1P1_mk τ2 τ1 _ hq1_i2i1.2.1 hq1_i2i1.2.2.1))
        have hinv : p1p1Coord τ2 τ1 (p1p1Coord τ1 τ2 q1) = q1 := by
          refine Prod.ext ?_ ?_
          · by_cases he : τ1.1 = τ2.1
            · simp [p1p1Coord, p1FactorCoord, he]
            · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
          · by_cases he : τ1.2 = τ2.2
            · simp [p1p1Coord, p1FactorCoord, he]
            · simp [p1p1Coord, p1FactorCoord, he, Ne.symm he, inv_inv]
        simpa [hinv] using h21
      have hsame_σ1τ2 := hSame_trans _ _ _ hsame1 hq1_same
      have hp1_12 := hP1P1_coord σ1 τ2 pt'.1 (p1p1Coord τ1 τ2 q1) (hSky0.2.1.1 _ _ _ _ _ _ hsame_σ1τ2)
      have hsame_σ1σ2 := hSky0.1 σ1.1 σ1.2 pt'.1 σ2.1 σ2.2 (p1p1Coord σ1 σ2 pt'.1)
        (hP1P1_mk σ1 σ2 pt'.1 hov.1.2.1 hov.1.2.2.1)
      have hsame_σ2τ2 := hSame_symm _ _ (hIdMaps _ _ hmaps2)
      have hp1_22 := hP1P1_coord σ2 τ2 (p1p1Coord σ1 σ2 pt'.1) q2 (hSky0.2.1.1 _ _ _ _ _ _ hsame_σ2τ2)
      have hq2_eq : q2 = p1p1Coord σ1 τ2 pt'.1 := by
        have hs := hSame_trans _ _ _ hsame_σ1σ2 hsame_σ2τ2
        exact (hP1P1_coord σ1 τ2 pt'.1 q2 (hSky0.2.1.1 _ _ _ _ _ _ hs)).2.2
      have hsec : pt'.2 ≠ 0 := (hWovC.2 pt' hpt').1
      have hpt'_dov : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2 ∈
          opCompDov O O h i1 i2 j1 j2 := hov.1.2.2.2.2.2
      have hpt'_o3_1 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2 ∈ O.O3Op j1 i1 i2 := by
        have hy1 : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2) ∈ O.OY j1 i1 := hpt'_dov.2.2.2.1
        have hy2 : O.phiY j1 j2 (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2)) ∈ O.OY j2 i2 := hpt'_dov.2.2.2.2.1
        have h7 := hAtlas.2.2.2.2.2.2.1 j1 j2 i2 _ ((hOsub j1 j2).1 hpt'_dov.1) hy2
        have h12 : O.phiY j1 i1 (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2)) ∈ O.OY i1 i2 := by
          have hm := (hOsub i1 i2).1 hpt'_dov.2.2.2.2.2.1
          rw [hCompPhase_eq i1 j1 _ hy1] at hm
          have hcj1i1 : O.cY j1 i1 (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2)) ≠ 0 := by
            have hm1 := (hCont.1.2.2 j1 i1 j1 _ hy1 (hAtlas.2.2.2.2.1 j1 i1 hy1)).trans
              (hCont.1.2.1 j1 _ ((hAtlas.2.1 j1 i1).2 hy1))
            exact right_ne_zero_of_mul_eq_one hm1
          change f1PhaseToContact (f1ContactToPhase
            (O.phiY j1 i1 (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2)))
            ((O.cY j1 i1 (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2)))⁻¹ * pt'.2)) ∈
            O.OY i1 i2 at hm
          rwa [hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcj1i1) hsec)] at hm
        rw [hO3Op_eq j1 i1 i2]; exact ⟨hsec, hy1, h12, h7.1⟩
      have hpt'_o3_2 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) pt'.2 ∈ O.O3Op j1 j2 i2 := by
        have hy12 := (hOsub j1 j2).1 hpt'_dov.1
        have hy2 := hpt'_dov.2.2.2.2.1
        have h7 := hAtlas.2.2.2.2.2.2.1 j1 j2 i2 _ hy12 hy2
        rw [hO3Op_eq j1 j2 i2]; exact ⟨hsec, hy12, hy2, h7.1⟩
      have hin_j1 : AtlasInChart O.OY (O.Q 0 σ1.1 σ1.2 pt'.1) j1 := htgt1.1.2.1
      have hin_i1 : AtlasInChart O.OY (O.Q 0 σ1.1 σ1.2 pt'.1) i1 := (hSame_in _ _ i1 hsame1 hq1_s.2.1).1
      have hin_i2 : AtlasInChart O.OY (O.Q 0 σ1.1 σ1.2 pt'.1) i2 := (hSame_in _ _ i2 hsame_σ1τ2 hq1_i2i1.2.2.2.1).1
      have hin_j2 : AtlasInChart O.OY (O.Q 0 σ1.1 σ1.2 pt'.1) j2 := hov.1.2.2.2.1
      have hov_j1i1 : pt' ∈ opModDomOv O 0 j1 i1 :=
        ⟨htgt1.1.1, hp1_1.1, hp1_1.2.1, hin_j1, hin_i1, hDtgt_sub i1 j1 htgt1.1.2.2,
          by simpa [hp1_1.2.2, h, idCalibratedAffineHom, id_eq] using hq1_s.1⟩
      have hov_j1j2 : pt' ∈ opModDomOv O 0 j1 j2 :=
        ⟨htgt1.1.1, hov.1.2.1, hov.1.2.2.1, hin_j1, hin_j2, hpt'_dov.1, htgt2.1.1⟩
      have hov_j1i2 : pt' ∈ opModDomOv O 0 j1 i2 :=
        ⟨htgt1.1.1, hp1_12.1, hp1_12.2.1, hin_j1, hin_i2, (hSQ.2.2.1 j1 i1 i2).2.2.2 hpt'_o3_1,
          by simpa [hp1_12.2.2, h, idCalibratedAffineHom, id_eq] using hq1_i2i1.1⟩
      have hov_i1i2 : (p1p1Coord σ1 τ1 pt'.1, pt'.2) ∈ opModDomOv O 0 i1 i2 := by
        have hq1_eq : p1p1Coord σ1 τ1 pt'.1 = q1 := hp1_1.2.2.symm
        rw [hq1_eq]
        have hne1 : (τ1.1 ≠ τ2.1 → q1.1 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → q1.2 ≠ 0) :=
          (hP1P1_coord τ1 τ2 q1 (p1p1Coord τ1 τ2 q1) (hSky0.2.1.1 _ _ _ _ _ _ hq1_same)) |> fun x => ⟨x.1, x.2.1⟩
        have hq1_o : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ1.1 τ1.2 q1) i1) pt'.2 ∈ O.OOp i1 i2 := by
          have hyi1 : atlasCoord O.phiY (O.Q 0 τ1.1 τ1.2 q1) i1 =
              O.phiY j1 i1 (atlasCoord O.phiY (O.Q 0 σ1.1 σ1.2 pt'.1) j1) := by
            have h7 := hAtlas.2.2.2.2.2.2.1 (O.Q 0 σ1.1 σ1.2 pt'.1).1 j1 i1 (O.Q 0 σ1.1 σ1.2 pt'.1).2
              hin_j1 (by simpa [atlasCoord, hPhase_contact _ pt'.2 hsec, AtlasInChart,
                h, idCalibratedAffineHom, opToCalibratedAffine] using hpt'_dov.2.2.2.1)
            exact (hSame_in _ _ i1 hsame1 hq1_s.2.1).2.symm.trans h7.2.symm
          rw [hyi1, hOOp_eq i1 i2]
          have h12' := (hO3Op_eq j1 i1 i2 ▸ hpt'_o3_1).2.2.1
          rw [hPhase_contact _ pt'.2 hsec] at h12'
          exact ⟨hsec, by simpa [hPhase_contact _ pt'.2 hsec] using h12'⟩
        exact ⟨hq1_s.1, hne1.1, hne1.2, hq1_s.2.1, (hSame_in _ _ i2 hq1_same hq1_i2i1.2.2.2.1).1,
          hq1_o, hq1_i2i1.1⟩
      have hov_j2i2 : (p1p1Coord σ1 σ2 pt'.1, pt'.2) ∈ opModDomOv O 0 j2 i2 :=
        ⟨htgt2.1.1, hp1_22.1, hp1_22.2.1, htgt2.1.2.1, (hSame_in _ _ i2 hsame_σ2τ2 hq2_s.2.1).1,
          hDtgt_sub i2 j2 htgt2.1.2.2, by simpa [hp1_22.2.2, h, idCalibratedAffineHom, id_eq] using hq2_s.1⟩
      have hpt'_in_Wk : (p1p1Coord σ1 τ2 pt'.1, pt'.2) ∈ W_k := by
        refine ⟨by simpa [hp1_12.2.2] using hq1_Wk_src, ?_, ?_, ?_⟩
        · intro hne; simp [p1p1Coord, p1FactorCoord, Ne.symm hne, inv_ne_zero (hp1_12.1 (Ne.symm hne))]
        · intro hne; simp [p1p1Coord, p1FactorCoord, Ne.symm hne, inv_ne_zero (hp1_12.2.1 (Ne.symm hne))]
        · simpa [hcoord_inv σ1 τ2 pt'.1 hp1_12.1 hp1_12.2.1] using hpt'
      refine ⟨⟨⟨hov_j1i1, hov_j1i2⟩, hp1_12.1, hp1_12.2.1, hov_i1i2.2.1, hov_i1i2.2.2.1,
          hin_i2, hpt'_o3_1, hov_i1i2⟩,
        ⟨⟨hov_j1j2, hov_j1i2⟩, hp1_12.1, hp1_12.2.1, hp1_22.1, hp1_22.2.1,
          hin_i2, hpt'_o3_2, hov_j2i2⟩,
        hpt'_in_Wk, ⟨hpt'_o3_1, hpt'_o3_2⟩⟩
    have hWk_sub_j1 : W_k ⊆ opModDomOv O 0 i2 j1 := fun pt hpt => by
      have hi := (hOv_info _ hpt.2.2.2).1.1.2
      have hinv := hcoord_inv τ2 σ1 pt.1 hpt.2.1 hpt.2.2.1
      have hsec : pt.2 ≠ 0 := (hCWk pt hpt).1
      have hsame := hSky0.1 τ2.1 τ2.2 pt.1 σ1.1 σ1.2 (p1p1Coord τ2 σ1 pt.1) (hP1P1_mk τ2 σ1 pt.1 hpt.2.1 hpt.2.2.1)
      have hin_i2 : AtlasInChart O.OY (O.Q 0 τ2.1 τ2.2 pt.1) i2 := (hWsrcSub hpt.1).2.2.2.2.1
      have hin_j1 : AtlasInChart O.OY (O.Q 0 τ2.1 τ2.2 pt.1) j1 := (hSame_in _ _ j1 hsame hi.2.2.2.1).1
      have ho_i2j1 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ2.1 τ2.2 pt.1) i2) pt.2 ∈ O.OOp i2 j1 := by
        rw [hOOp_eq i2 j1]
        have hsym := hAtlas.2.2.2.2.1 _ i2 hin_i2
        have hinv_a := hAtlas.2.2.2.2.2.1 _ i2 _ hin_i2
        have h7 := hAtlas.2.2.2.2.2.2.1 i2 _ j1 _ hsym (by simpa [AtlasInChart, hinv_a] using hin_j1)
        exact ⟨hsec, by simpa [atlasCoord, hPhase_contact _ pt.2 hsec] using h7.1⟩
      exact ⟨(hWsrcSub hpt.1).2.1, hpt.2.1, hpt.2.2.1, hin_i2, hin_j1, ho_i2j1, hi.1⟩
    have hWk_sub_j2 : W_k ⊆ opModDomOv O 0 i2 j2 := fun pt hpt => by
      have hsrc := (hWsrcSub hpt.1).1
      obtain ⟨q', hq't, hmaps⟩ := hsrc.2
      have hsame := hIdMaps _ _ hmaps
      have hp1 := hP1P1_coord τ2 σ2 pt.1 q' (hSky0.2.1.1 _ _ _ _ _ _ hsame)
      have hin_j2 := (hSame_in _ _ j2 hsame hq't.2.1).1
      have hsec : pt.2 ≠ 0 := (hCWk pt hpt).1
      have ho_i2j2 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ2.1 τ2.2 pt.1) i2) pt.2 ∈ O.OOp i2 j2 := by
        rw [hOOp_eq i2 j2]
        have hsym := hAtlas.2.2.2.2.1 _ i2 hsrc.1.2.1
        have hinv_a := hAtlas.2.2.2.2.2.1 _ i2 _ hsrc.1.2.1
        have h7 := hAtlas.2.2.2.2.2.2.1 i2 _ j2 _ hsym (by simpa [AtlasInChart, hinv_a] using hin_j2)
        exact ⟨hsec, by simpa [atlasCoord, τ2, hPhase_contact _ pt.2 hsec] using h7.1⟩
      exact ⟨hsrc.1.1, hp1.1, hp1.2.1, hsrc.1.2.1, hin_j2, ho_i2j2,
        by simpa [hp1.2.2, τ2, σ2, h4IdOpComparison, idCalibratedAffineHom, id_eq] using hq't.1⟩
    have hL := hTauTriple j1 i1 i2 W_k W_ov ⟨hOWk, hCWk⟩
      (fun pt hpt => ⟨(hWsrcSub hpt.1).2, hWk_sub_j1 hpt⟩)
      hWovC (fun pt' hpt' => (hOv_info pt' hpt').1) (fun pt' hpt' => (hOv_info pt' hpt').2.2.1) d v hv_k
    have hR := hTauTriple j1 j2 i2 W_k W_ov ⟨hOWk, hCWk⟩
      (fun pt hpt => ⟨hWk_sub_j2 hpt, hWk_sub_j1 hpt⟩)
      hWovC (fun pt' hpt' => (hOv_info pt' hpt').2.1) (fun pt' hpt' => (hOv_info pt' hpt').2.2.1) d v hv_k
    let U3 : Set F1PhasePt := O.O3Op j1 i1 i2 ∩ O.O3Op j1 j2 i2
    have hOU3 : IsOpen U3 := (hSQ.2.2.1 j1 i1 i2).1.inter (hSQ.2.2.1 j1 j2 i2).1
    have hCU3 : f1IsConic U3 := fun q hq c hc =>
      ⟨(hSQ.2.2.1 j1 i1 i2).2.1 q hq.1 c hc, (hSQ.2.2.1 j1 j2 i2).2.1 q hq.2 c hc⟩
    have hLift : OpModDomLiftsInto O 0 j1 U3 W_ov :=
      ⟨hOU3, hCU3, Set.inter_subset_left.trans ((hSQ.2.2.1 j1 i1 i2).2.2.1.trans (hSQ.2.1 j1 i1).2.2),
        hWovC.1, hWovC.2, fun pt' hpt' => (hWovSub hpt').2.1.1.1,
        fun pt' hpt' => ⟨(hWovSub hpt').2.1.1.2.1, (hOv_info pt' hpt').2.2.2⟩⟩
    have hC1_a := h4a_f1ZIsAnalytic_mono hOU3 hCU3 Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 j1 i1 i2).1
    have hC2_a := h4a_f1ZIsAnalytic_mono hOU3 hCU3 Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).1
    have hC2_A := h4a_f1ZIsAnalytic_adjoint hF1 hC2_a
    have hOv_j1i2 : OpModOvPair O 0 j1 i2 W_k W_ov :=
      ⟨hOWk, hCWk, hWk_sub_j1, hWovC.1, hWovC.2,
        fun pt' hpt' => (hOv_info pt' hpt').1.1.2, fun pt' hpt' => (hOv_info pt' hpt').2.2.1⟩
    have htv_j1i2 : opModIsAnalytic d W_ov (O.tauMod 0 j1 i2 v) :=
      (hTauBasic j1 i2 W_k W_ov hOv_j1i2).2.2.2 d v hv_k
    have hC2_tv : opModIsAnalytic d W_ov (O.modAct 0 j1 (O.COp j1 j2 i2) (O.tauMod 0 j1 i2 v)) := by
      simpa [zero_add] using hActAna j1 U3 W_ov 0 d (O.COp j1 j2 i2) _ hLift hC2_a htv_j1i2
    intro r pt hpt
    have hTau_ana : opModIsAnalytic d W_ov (O.tauMod 0 j1 j2 (O.tauMod 0 j2 i2 v)) :=
      h4a_opModIsAnalytic_congr hC2_tv (fun k pt' hpt' => (hR k pt' hpt').symm)
    have s1 := hActCong j1 U3 W_ov 0 d _ _ _ _ hLift
      (h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A) (h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A)
      hTau_ana hC2_tv (fun _ _ _ => rfl) hR r pt hpt
    have s2 := (hActProd j1 U3 W_ov 0 0 d (f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2)))
      (O.COp j1 j2 i2) (O.tauMod 0 j1 i2 v) hLift (h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A) hC2_a htv_j1i2 r pt hpt).symm
    have s3 := hActCong j1 U3 W_ov 0 d _ (O.COp j1 i1 i2) _ _ hLift
      (h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hC1_a hC2_A) hC2_a) hC1_a htv_j1i2 htv_j1i2
      (fun a z hz => ((h4a_f1ZProd_assoc hF1 hC1_a hC2_A hC2_a a z hz).trans
        (h4a_f1ZProd_congr hOU3 (fun _ _ _ => rfl)
          (fun b w hw => (hSQ.2.2.2.2.2.2.2.1 j1 j2 i2).2.2.1 b w hw.2) a z hz)).trans
        (h4a_f1ZProd_one_right hF1 hC1_a a z hz))
      (fun _ _ _ => rfl) r pt hpt
    exact (hL r pt hpt).trans (s1.trans (s2.trans s3)).symm
  · -- (6) Universal cone/sky half-form framing with hF = 1
    rcases hMod0 with ⟨hD1, hD2, _, hD4, _, _, _, _, _, _, _, _, _, _, hTauBasic, _, _, _, _, hTauPrin, _, hSkyT⟩
    refine ⟨fun _ _ _ => 1, ?_, ?_, ?_⟩
    · filter_upwards [hWm_nhds] with x hx
      refine ⟨hModRest.2.2.2.2.2.2.2.2.2.2.2.1 x hx, hModRest.2.2.2.2.2.2.2.2.2.2.2.1 x hx, ?_, one_mul _⟩
      exact ⟨fun I x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩,
        fun _ _ _ => one_ne_zero,
        fun _ _ _ _ => by simp [h4IdOpComparison, idCalibratedAffineHom]⟩
    · obtain ⟨i, _, _, hin⟩ := hD4 false false (0, 0)
      let σ := O.modPatch i
      let q0 := p1p1Coord (false, false) σ (0, 0)
      refine ⟨i, i, q0, q0, hin, (hAtlas.2.1 i _).2 (hAtlas.2.2.2.2.1 _ i hin), ?_, ?_⟩
      · refine ⟨O.Q 0 σ.1 σ.2 q0, ⟨(hAtlas.2.2.1 _).1 ▸ (hAtlas.2.1 _ i).2 hin,
          (hAtlas.2.2.1 _).2 _ ((hAtlas.2.1 _ i).2 hin)⟩, (hAtlas.2.1 _ i).2 hin,
          ⟨(hAtlas.2.2.1 _).1 ▸ (hAtlas.2.1 _ i).2 hin, (hAtlas.2.2.1 _).2 _ ((hAtlas.2.1 _ i).2 hin)⟩⟩
      · have hmd : (q0, (1 : ℂ)) ∈ O.modDom 0 i := (hD2 i q0 1).mpr ⟨one_ne_zero, hin⟩
        have hph : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1 ∈ O.UOp i :=
          (hSkyCov0 σ.1 σ.2 q0 1 one_ne_zero).1 i hin
        have hdt : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1 ∈ opCompDtgt O O h i i := by
          have hyi : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i ∈ O.UY i :=
            (hAtlas.2.1 i _).2 (hAtlas.2.2.2.2.1 _ i hin)
          have hcii : O.cY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) = 1 := hCont.1.2.1 i _ hyi
          have hpii : O.phiY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) =
              atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i := (hAtlas.2.2.1 i).2 _ hyi
          have hyi_ii : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1) ∈ O.OY i i := by
            simpa [hPhase_contact _ 1 one_ne_zero, (hAtlas.2.2.1 i).1] using hyi
          have hph_eq : opCompPhaseMap O h i i
              (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1) =
              f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1 := by
            rw [hCompPhase_eq i i _ hyi_ii]
            change f1ContactToPhase
              (O.phiY i i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1)))
              ((O.cY i i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) 1)))⁻¹ * 1) = _
            rw [hPhase_contact _ 1 one_ne_zero, hpii, hcii, inv_one, mul_one]
          refine ⟨hph,
            by simpa [h, idCalibratedAffineHom, opToCalibratedAffine, hPhase_contact _ 1 one_ne_zero] using hyi,
            by simpa [AtlasInChart, h, idCalibratedAffineHom, opToCalibratedAffine,
              hPhase_contact _ 1 one_ne_zero, (hAtlas.2.2.1 i).1] using hyi,
            by rwa [hph_eq]⟩
        refine ⟨⟨hmd, hin, hdt⟩, q0, ?_, ?_⟩
        · have hyi : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i ∈ O.UY i :=
            (hAtlas.2.1 i _).2 (hAtlas.2.2.2.2.1 _ i hin)
          have hcii : O.cY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) = 1 := hCont.1.2.1 i _ hyi
          have hpii : O.phiY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i) =
              atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i := (hAtlas.2.2.1 i).2 _ hyi
          exact ⟨hmd, hin, hyi,
            by simpa [AtlasInChart, h4IdOpComparison, idCalibratedAffineHom, opToCalibratedAffine,
              (hAtlas.2.2.1 i).1] using hyi,
            by
              change f1ContactToPhase (O.phiY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i))
                ((O.cY i i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i))⁻¹ * 1) ∈ opCompDtgt O O h i i
              rw [hpii, hcii, inv_one, mul_one]
              exact hdt⟩
        · exact ⟨O.Q 0 σ.1 σ.2 q0, ⟨(hAtlas.2.2.1 _).1 ▸ (hAtlas.2.1 _ i).2 hin,
            (hAtlas.2.2.1 _).2 _ ((hAtlas.2.1 _ i).2 hin)⟩, (hAtlas.2.1 _ i).2 hin,
            ⟨(hAtlas.2.2.1 _).1 ▸ (hAtlas.2.1 _ i).2 hin, (hAtlas.2.2.1 _).2 _ ((hAtlas.2.1 _ i).2 hin)⟩⟩
    · intro i j q0 q0'
      dsimp only
      intro hin_i _ hmaps htgt
      let σ := O.modPatch i
      let τ := O.modPatch j
      have hsame := hSame_symm _ _ (hIdMaps _ _ hmaps)
      have hp1 := hP1P1_coord τ σ q0' q0 (hSky0.2.1.1 _ _ _ _ _ _ hsame)
      have hov_ji : (q0', (1 : ℂ)) ∈ opModDomOv O 0 j i := by
        refine ⟨htgt.1.1, hp1.1, hp1.2.1, htgt.1.2.1, (hSame_in _ _ i hsame hin_i).1,
          hDtgt_sub i j htgt.1.2.2, by simpa [hp1.2.2] using (hD2 i q0 1).mpr ⟨one_ne_zero, hin_i⟩⟩
      -- Get open conic W_src, W_tgt around (q0, 1) and (q0', 1) inside opModDomOv
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hD1 j).1 (q0', 1) htgt.1.1
      -- Use smul linearity of O.tauMod 0 j i on a small conic open pair
      obtain ⟨W_hol, hWhol_nhds, hQhol⟩ := hCalAff.1.2.2.1
      have hContQ : ∀ (a : ι) (q : ℂ × ℂ), AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q) a →
          ContinuousAt (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') a) q := by
        intro a q hq
        obtain ⟨k, hk_ev, hk_diff⟩ := hQhol (O.modPatch a).1 (O.modPatch a).2 (0, q) ⟨mem_of_mem_nhds hWhol_nhds, trivial⟩
        have hk0 : AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q) k := hk_ev.self_of_nhds
        have hka : atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q) k ∈ O.OY k a :=
          (hAtlas.2.2.2.2.2.2.1 k _ a _ (hAtlas.2.2.2.2.1 _ k hk0)
            (by simpa [AtlasInChart, hAtlas.2.2.2.2.2.1 _ k _ hk0] using hq)).1
        have hcont_k : ContinuousAt (fun q' : ℂ × ℂ =>
            atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') k) q :=
          (hk_diff.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
        have hcont_phi := ((hAtlas.2.2.2.1 k a).differentiableAt ((hAtlas.2.1 k a).1.mem_nhds hka)).continuousAt
        have hev_k : ∀ᶠ q' in 𝓝 q, AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') k := by
          have hcomp : Filter.Tendsto (fun q' : ℂ × ℂ => ((0 : MPt), q')) (𝓝 q) (𝓝 ((0 : MPt), q)) :=
            continuousAt_const.prodMk continuousAt_id
          exact hcomp hk_ev
        have hev_ka := hcont_k.eventually ((hAtlas.2.1 k a).1.mem_nhds hka)
        have hev_eq : (fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') a) =ᶠ[𝓝 q]
            (fun q' : ℂ × ℂ => O.phiY k a (atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') k)) := by
          filter_upwards [hev_k, hev_ka] with q' h1 h2
          exact (hAtlas.2.2.2.2.2.2.1 _ k a _ h1 h2).2.symm
        exact (hcont_phi.comp
          (f := fun q' : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 q') k)
          hcont_k).congr hev_eq.symm
      have hOpenOv : ∀ a b, IsOpen (opModDomOv O 0 a b) := fun a b => by
        let σa := O.modPatch a; let σb := O.modPatch b
        rw [isOpen_iff_mem_nhds]; intro pt hpt
        have hph_c := h4a_f1ContactToPhase_continuous.continuousAt.comp
          (((hContQ a pt.1 hpt.2.2.2.1).comp continuousAt_fst).prodMk continuousAt_snd)
        filter_upwards [(hD1 a).1.mem_nhds hpt.1, (h4a_p1p1_dom_isOpen σa σb).mem_nhds ⟨hpt.2.1, hpt.2.2.1⟩,
          (h4a_p1p1_continuousAt σa σb hpt.2.1 hpt.2.2.1).preimage_mem_nhds ((hD1 b).1.mem_nhds hpt.2.2.2.2.2.2),
          hph_c.preimage_mem_nhds ((hSQ.2.1 a b).1.mem_nhds hpt.2.2.2.2.2.1)] with p hp1 hp2 hp3 hp4
        have hin_a := ((hD2 a p.1 p.2).mp hp1).2
        have hin_b' := ((hD2 b _ p.2).mp hp3).2
        have hsm := hSky0.1 σa.1 σa.2 p.1 σb.1 σb.2 (p1p1Coord σa σb p.1) (hP1P1_mk σa σb p.1 hp2.1 hp2.2)
        exact ⟨hp1, hp2.1, hp2.2, hin_a, (hSame_in _ _ b hsm hin_b').1, hp4, hp3⟩
      have hCOv : ∀ a b, ∀ pt ∈ opModDomOv O 0 a b,
          pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opModDomOv O 0 a b := fun a b pt hpt =>
        ⟨((hD1 a).2 pt hpt.1).1, fun c hc =>
          ⟨((hD1 a).2 pt hpt.1).2 c hc, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1,
           by have hsc := (hSQ.2.1 a b).2.1 _ hpt.2.2.2.2.2.1 c hc; rwa [← hPhase_scale] at hsc,
           ((hD1 b).2 _ hpt.2.2.2.2.2.2).2 c hc⟩⟩
      have hov_flip : ∀ pt ∈ opModDomOv O 0 j i, (p1p1Coord τ σ pt.1, pt.2) ∈ opModDomOv O 0 i j := fun pt hpt => by
        have htne : pt.2 ≠ 0 := (hCOv j i pt hpt).1
        have hsm := hSky0.1 τ.1 τ.2 pt.1 σ.1 σ.2 (p1p1Coord τ σ pt.1) (hP1P1_mk τ σ pt.1 hpt.2.1 hpt.2.2.1)
        have hin_a := (hSame_in _ _ j (hSame_symm _ _ hsm) hpt.2.2.2.1).1
        have hin_b := (hSame_in _ _ i (hSame_symm _ _ hsm) hpt.2.2.2.2.1).1
        have hy_ov : atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j ∈ O.OY j i := by
          simpa [hPhase_contact _ pt.2 htne] using (hOsub j i).1 hpt.2.2.2.2.2.1
        have hphi_eq : O.phiY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) =
            atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (p1p1Coord τ σ pt.1)) i :=
          (hAtlas.2.2.2.2.2.2.1 _ j i _ hpt.2.2.2.1 hy_ov).2.trans
            (hSame_in _ _ i (hSame_symm _ _ hsm) hpt.2.2.2.2.1).2.symm
        have hmap := (hOsub j i).2 hpt.2.2.2.2.2.1
        have hcjine : O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) ≠ 0 := by
          have hm := (hCont.1.2.2 j i j _ hy_ov (hAtlas.2.2.2.2.1 j i hy_ov)).trans
            (hCont.1.2.1 j _ ((hAtlas.2.1 j i).2 hy_ov))
          exact right_ne_zero_of_mul_eq_one hm
        have hsc := (hSQ.2.1 i j).2.1 _ hmap (O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j)) hcjine
        have hph_ij : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (p1p1Coord τ σ pt.1)) i) pt.2 ∈ O.OOp i j := by
          have hsc_eq : f1ContactToPhase (O.phiY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j)) pt.2 =
              ((f1ContactSymplect (O.phiY j i) (O.cY j i)
                (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)).1,
               O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) •
                 (f1ContactSymplect (O.phiY j i) (O.cY j i)
                   (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)).2) := by
            change f1ContactToPhase (O.phiY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j)) pt.2 =
              ((f1ContactToPhase
                  (O.phiY j i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)))
                  ((O.cY j i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)))⁻¹ * pt.2)).1,
               O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) •
                 (f1ContactToPhase
                    (O.phiY j i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)))
                    ((O.cY j i (f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 pt.1) j) pt.2)))⁻¹ * pt.2)).2)
            rw [← hPhase_scale, hPhase_contact _ pt.2 htne, mul_inv_cancel_left₀ hcjine]
          rw [← hphi_eq, hsc_eq]; exact hsc
        exact ⟨hpt.2.2.2.2.2.2,
          fun hne => by
            have hne' : τ.1 ≠ σ.1 := Ne.symm hne
            have hnz := hpt.2.1 hne'
            change (p1FactorCoord τ.1 σ.1 pt.1.1) ≠ 0
            simp [p1FactorCoord, hne', inv_ne_zero hnz],
          fun hne => by
            have hne' : τ.2 ≠ σ.2 := Ne.symm hne
            have hnz := hpt.2.2.1 hne'
            change (p1FactorCoord τ.2 σ.2 pt.1.2) ≠ 0
            simp [p1FactorCoord, hne', inv_ne_zero hnz],
          hin_b, hin_a, hph_ij,
          by
            have hinv_τσ : p1p1Coord σ τ (p1p1Coord τ σ pt.1) = pt.1 := hcoord_inv τ σ pt.1 hpt.2.1 hpt.2.2.1
            change (p1p1Coord σ τ (p1p1Coord τ σ pt.1), pt.2) ∈ O.modDom 0 j
            simpa [hinv_τσ] using hpt.1⟩
      have hOvPair : OpModOvPair O 0 j i (opModDomOv O 0 i j) (opModDomOv O 0 j i) :=
        ⟨hOpenOv i j, hCOv i j, subset_refl _, hOpenOv j i, hCOv j i, subset_refl _, hov_flip⟩
      have hsm := (hTauBasic j i _ _ hOvPair).2.2.1 0 (O.coneFrame 0 * O.skyFrame 0 i q0) opModGen0
        (h4a_opModGen0_isAnalytic (hOpenOv i j) (hCOv i j)) 0 (q0', 1) hov_ji
      change O.tauMod 0 j i (opModSmul (O.coneFrame 0 * O.skyFrame 0 i q0) opModGen0) 0 q0' 1 = _
      rw [hsm]
      change (O.coneFrame 0 * O.skyFrame 0 i q0) * opModPrincipal 0 (O.tauMod 0 j i opModGen0) q0' 1 = _
      rw [hTauPrin j i q0' 1 hov_ji]
      have hst : O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j) * O.skyFrame 0 j q0' =
          O.rootTrans j i 0 τ.1 τ.2 q0' * O.skyFrame 0 i (p1p1Coord τ σ q0') := hSkyT j i (q0', 1) hov_ji
      rw [← hp1.2.2] at hst
      have hy_j : atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j ∈ O.OY j i := by
        simpa [hPhase_contact _ 1 one_ne_zero] using (hOsub j i).1 hov_ji.2.2.2.2.2.1
      have hy_i_eq : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i =
          O.phiY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j) :=
        (hSame_in _ _ i hsame hin_i).2.symm.trans
          (hAtlas.2.2.2.2.2.2.1 _ j i _ htgt.1.2.1 hy_j).2.symm
      have hc_rel : (O.cY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i))⁻¹ =
          O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j) := by
        rw [hy_i_eq, hc_inv j i _ hy_j, inv_inv]
      change O.coneFrame 0 * O.skyFrame 0 i q0 * O.rootTrans j i 0 τ.1 τ.2 q0' =
        (O.cY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q0) i))⁻¹ * (1 * O.coneFrame 0 * O.skyFrame 0 j q0')
      rw [hc_rel, one_mul]
      calc O.coneFrame 0 * O.skyFrame 0 i q0 * O.rootTrans j i 0 τ.1 τ.2 q0'
          = O.coneFrame 0 * (O.rootTrans j i 0 τ.1 τ.2 q0' * O.skyFrame 0 i q0) := by ring
        _ = O.coneFrame 0 * (O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j) * O.skyFrame 0 j q0') := by rw [← hst]
        _ = O.cY j i (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 q0') j) * (O.coneFrame 0 * O.skyFrame 0 j q0') := by ring

private lemma h4a_op_hom_equiv (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2) :
    (∀ c : OpPhysicalComparison ι κ,
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c →
      OpPhysicalHomEquivV2 O1 O2 c c) ∧
    (∀ c1 c2 : OpPhysicalComparison ι κ,
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
    (∀ c1 c2 c3 : OpPhysicalComparison ι κ,
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
      IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c3) := by
  rcases hO1 with ⟨hSQ1, _, _, _, hUsub1, _, _, _, hSkyCov1, _, _, _, hCalAff1, _, _⟩
  rcases hO2 with ⟨hSQ2, hPhi2, _, _, hUsub2, hOsub2, _, _, _, _, _, _, hCalAff2, _, _⟩
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCalAff1.1.1
  have hCo1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCalAff1.1.2.1
  have hTor1 : IsCalibratedAffineTorsor O1.UY O1.OY O1.phiY O1.cY O1.u1Shift := hCalAff1.2.2.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCalAff2.1.1
  have hCo2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCalAff2.1.2.1
  have hTor2 : IsCalibratedAffineTorsor O2.UY O2.OY O2.phiY O2.cY O2.u1Shift := hCalAff2.2.2.2.1
  have hSame1_symm : ∀ p q, AtlasSame O1.OY O1.phiY p q → AtlasSame O1.OY O1.phiY q p := fun p q h =>
    ⟨by simpa [h.2] using hAt1.2.2.2.2.1 p.1 q.1 h.1, by simpa [h.2] using hAt1.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
  have hSame1_trans : ∀ p q r, AtlasSame O1.OY O1.phiY p q → AtlasSame O1.OY O1.phiY q r →
      AtlasSame O1.OY O1.phiY p r := fun p q r h1 h2 => by
    have h7 := hAt1.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by simpa [h1.2] using h2.1)
    exact ⟨h7.1, h7.2.symm.trans (by simpa [h1.2] using h2.2)⟩
  have hSame2_symm : ∀ p q, AtlasSame O2.OY O2.phiY p q → AtlasSame O2.OY O2.phiY q p := fun p q h =>
    ⟨by simpa [h.2] using hAt2.2.2.2.2.1 p.1 q.1 h.1, by simpa [h.2] using hAt2.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
  have hSame2_trans : ∀ p q r, AtlasSame O2.OY O2.phiY p q → AtlasSame O2.OY O2.phiY q r →
      AtlasSame O2.OY O2.phiY p r := fun p q r h1 h2 => by
    have h7 := hAt2.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by simpa [h1.2] using h2.1)
    exact ⟨h7.1, h7.2.symm.trans (by simpa [h1.2] using h2.2)⟩
  have hAtlasIn_same : ∀ W p q, AtlasSame O1.OY O1.phiY p q → AtlasIn O1.OY O1.phiY W p →
      AtlasIn O1.OY O1.phiY W q := fun W p q hs ⟨r, hpr, hrW⟩ => ⟨r, hSame1_trans q p r (hSame1_symm p q hs) hpr, hrW⟩
  have hPhase_contact : ∀ (y : Fin 5 → ℂ) (t : ℂ), t ≠ 0 →
      f1PhaseToContact (f1ContactToPhase y t) = y := fun y t ht => by
    ext r; fin_cases r <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
  have hPhase_scale : ∀ (y : Fin 5 → ℂ) (s t : ℂ),
      f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) := fun y s t => by
    refine Prod.ext rfl ?_; ext r; fin_cases r <;> simp [f1ContactToPhase, mul_assoc]
  have hSymp_c2 : ∀ j1 j2, ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := fun j1 j2 => by
    have hp_c : ContinuousOn f1PhaseToContact (O2.OOp j1 j2) := by
      refine (continuousOn_pi.mpr fun r => ?_).mono ((hSQ2.2.1 j1 j2).2.2.trans (hUsub2 j1).1)
      fin_cases r
      · exact ((continuous_apply 0).comp continuous_fst).continuousOn
      · exact ((continuous_apply 1).comp continuous_fst).continuousOn
      · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq
      · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq
      · exact ((continuous_apply 2).comp continuous_fst).continuousOn
    have hphi_c := (hAt2.2.2.2.1 j1 j2).continuousOn.comp hp_c (hOsub2 j1 j2).1
    have hc_c := (((hCo2.1.1 j1 j2).continuousOn.comp hp_c (hOsub2 j1 j2).1).inv₀ fun q hq => by
      have hm := (hCo2.1.2.2 j1 j2 j1 _ ((hOsub2 j1 j2).1 hq)
        (hAt2.2.2.2.2.1 j1 j2 ((hOsub2 j1 j2).1 hq))).trans
        (hCo2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 ((hOsub2 j1 j2).1 hq)))
      exact right_ne_zero_of_mul_eq_one hm).mul ((continuous_apply 0).comp continuous_snd).continuousOn
    exact h4a_f1ContactToPhase_continuous.continuousOn.comp (hphi_c.prodMk hc_c) (fun _ _ => Set.mem_univ _)
  -- (A) Reflexivity, symmetry, transitivity of CalibratedAffineComparisonGermEq
  have hAffRefl : ∀ (h : CalibratedAffineHom ι κ) (spin : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h spin →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h h := by
    intro h spin hA
    rcases hA with ⟨_, _, _, _, hVsrc, _, _, _, _, _, _, _, hTrans, _⟩
    refine ⟨Filter.EventuallyEq.rfl, h.Vsrc, hVsrc, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, ?_⟩
    intro i i2 j y y2 hy hy2 _ hsame hj1 hj2
    have htr := hTrans i i2 j j y y2 hy hy2 hsame hj1 hj2
    have hy' : atlasCoord O2.phiY (h.f (i, y)) j ∈ O2.UY j := (hAt2.2.1 j _).2 (hAt2.2.2.2.2.1 _ j hj1)
    have hcj : O2.cY j j (atlasCoord O2.phiY (h.f (i, y)) j) = 1 := hCo2.1.2.1 j _ hy'
    have haj : O2.u1Shift j j (atlasCoord O2.phiY (h.f (i, y)) j) = 0 := hTor2.2.1 j _ hy'
    exact ⟨by simpa [opToCalibratedAffine, hcj] using htr.1,
      by simpa [opToCalibratedAffine, hcj, haj] using htr.2⟩
  have hAffSymm : ∀ (h1 h2 : CalibratedAffineHom ι κ) (s1 s2 : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h2 s2 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2 h1 := by
    intro h1 h2 _ _ hA1 hA2 ⟨hbase, W, hW, hWin, hWmap, hWus⟩
    rcases hA1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull1, _, _⟩
    rcases hA2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull2, _, _⟩
    refine ⟨hbase.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm, ?_⟩
    intro i i2 j y y2 hy hy2 hinW hsame hj2 hj1
    have hsame' := hSame1_symm (i, y) (i2, y2) hsame
    have hinW' := hAtlasIn_same W (i, y) (i2, y2) hsame hinW
    have hrev := hWus i2 i j y2 y hy2 hy hinW' hsame' hj1 hj2
    dsimp only [opToCalibratedAffine] at hrev
    have hphi_eq : O1.phiY i i2 y = y2 := hsame.2
    have hc_mul : O1.cY i2 i y2 * O1.cY i i2 y = 1 := by
      have h := hCo1.1.2.2 i i2 i y hsame.1 (by simpa [hphi_eq] using hsame'.1)
      simpa [hphi_eq] using h.trans (hCo1.1.2.1 i y ((hAt1.2.1 i i2).2 hsame.1))
    have hc_ne : O1.cY i i2 y ≠ 0 := right_ne_zero_of_mul_eq_one hc_mul
    have hc_inv : O1.cY i2 i y2 = (O1.cY i i2 y)⁻¹ := eq_inv_of_mul_eq_one_left hc_mul
    have ha_sum : O1.u1Shift i2 i y2 + (O1.cY i2 i y2)⁻¹ * O1.u1Shift i i2 y = 0 := by
      have h := hTor1.2.2 i i2 i y hsame.1 (by simpa [hphi_eq] using hsame'.1)
      rw [hTor1.2.1 i y ((hAt1.2.1 i i2).2 hsame.1), hphi_eq] at h; exact h.symm
    have hunit : h1.unit i2 j y2 * O1.cY i i2 y = h2.unit i j y := by
      rw [← hrev.1, hc_inv, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
    have hu1_ne : h1.unit i2 j y2 ≠ 0 := (hPull1 i2 y2 j hy2 hj1).1
    have hu2_ne : h2.unit i j y ≠ 0 := (hPull2 i y j hy hj2).1
    refine ⟨hunit, ?_⟩
    have hu1_inv : (h1.unit i2 j y2)⁻¹ = (h2.unit i j y)⁻¹ * O1.cY i i2 y := by
      apply mul_left_cancel₀ hu1_ne
      rw [mul_inv_cancel₀ hu1_ne, ← mul_assoc, mul_comm (h1.unit i2 j y2),
        mul_assoc, hunit, inv_mul_cancel₀ hu2_ne]
    calc (h1.unit i2 j y2)⁻¹ * O1.u1Shift i i2 y + h1.shift i2 j y2
        = (h2.unit i j y)⁻¹ * O1.cY i i2 y * O1.u1Shift i i2 y +
            ((h2.unit i j y)⁻¹ * O1.u1Shift i2 i y2 + h2.shift i j y) := by rw [hu1_inv, ← hrev.2]
      _ = (h2.unit i j y)⁻¹ * (O1.u1Shift i2 i y2 + (O1.cY i2 i y2)⁻¹ * O1.u1Shift i i2 y) +
            h2.shift i j y := by rw [hc_inv, inv_inv]; ring
      _ = h2.shift i j y := by rw [ha_sum, mul_zero, zero_add]
  have hAffTrans : ∀ (h1 h2 h3 : CalibratedAffineHom ι κ) (s1 s2 s3 : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h2 s2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h3 s3 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2 h3 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h3 := by
    intro h1 h2 h3 _ _ _ hA1 hA2 hA3 ⟨hb12, W12, hW12, hWin12, hWmap12, hWus12⟩
      ⟨hb23, W23, hW23, hWin23, hWmap23, hWus23⟩
    rcases hA1 with ⟨_, _, _, _, hVsrc1, _, _, _, _, _, _, _, _, _⟩
    rcases hA2 with ⟨_, _, _, _, _, _, hMap2, _, _, _, _, _, _, _⟩
    rcases hA3 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull3, _, _⟩
    let W13 : ι → Set (Fin 5 → ℂ) := fun i =>
      {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W12 (i, y) ∧ AtlasIn O1.OY O1.phiY W23 (i, y)}
    have hOpenIn : ∀ W : ι → Set (Fin 5 → ℂ), (∀ k, IsOpen (W k)) → ∀ i,
        IsOpen {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)} := fun W hOW i => by
      have hEq : {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)} =
          ⋃ k : ι, (O1.OY i k ∩ (O1.phiY i k) ⁻¹' (W k)) := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, AtlasIn, AtlasSame]
        constructor
        · rintro ⟨_, ⟨⟨k, z⟩, ⟨hyk, hEq⟩, hzW⟩⟩; rw [← hEq] at hzW; exact ⟨k, hyk, hzW⟩
        · rintro ⟨k, hyk, hzk⟩; exact ⟨(hAt1.2.1 i k).2 hyk, ⟨(k, O1.phiY i k y), ⟨hyk, rfl⟩, hzk⟩⟩
      rw [hEq]
      exact isOpen_iUnion fun k =>
        (hAt1.2.2.2.1 i k).continuousOn.isOpen_inter_preimage (hAt1.2.1 i k).1 (hOW k)
    have hW13_nbhd : IsAtlasNbhd O1.UY O1.OY O1.phiY W13 {p | ∃ ab1 ab2 z, p = O1.Q 0 ab1 ab2 z} := by
      refine ⟨fun i => ⟨?_, fun y hy => hy.1⟩, fun p hp => ?_⟩
      · have hEq : W13 i = {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W12 (i, y)} ∩
            {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W23 (i, y)} := by ext y; simp [W13, and_assoc]
        rw [hEq]; exact (hOpenIn W12 (fun k => (hW12.1 k).1) i).inter (hOpenIn W23 (fun k => (hW23.1 k).1) i)
      · obtain ⟨q, hq_same, hq_W12⟩ := hW12.2 p hp
        have hq_in12 : AtlasIn O1.OY O1.phiY W12 q :=
          ⟨q, ⟨(hAt1.2.2.1 q.1).1 ▸ (hW12.1 q.1).2 hq_W12, (hAt1.2.2.1 q.1).2 q.2 ((hW12.1 q.1).2 hq_W12)⟩, hq_W12⟩
        have hq_in23 : AtlasIn O1.OY O1.phiY W23 q := hAtlasIn_same W23 p q hq_same (hW23.2 p hp)
        exact ⟨q, hq_same, (hW12.1 q.1).2 hq_W12, hq_in12, hq_in23⟩
    have hIn13_12 : ∀ p, AtlasIn O1.OY O1.phiY W13 p → AtlasIn O1.OY O1.phiY W12 p := by
      rintro p ⟨q, hq_same, _, hq12, _⟩; exact hAtlasIn_same W12 q p (hSame1_symm p q hq_same) hq12
    have hIn13_23 : ∀ p, AtlasIn O1.OY O1.phiY W13 p → AtlasIn O1.OY O1.phiY W23 p := by
      rintro p ⟨q, hq_same, _, _, hq23⟩; exact hAtlasIn_same W23 q p (hSame1_symm p q hq_same) hq23
    refine ⟨hb12.trans hb23, W13, hW13_nbhd,
      fun p hp => ⟨(hWin12 p (hIn13_12 p hp)).1, (hWin23 p (hIn13_23 p hp)).2⟩,
      fun p q hp => (hWmap12 p q (hIn13_12 p hp)).trans (hWmap23 p q (hIn13_23 p hp)), ?_⟩
    intro i i2 j y y2 hy hy2 hin13 hsame hj1 hj3
    have hin12 := hIn13_12 (i, y) hin13
    have hin23 := hIn13_23 (i, y) hin13
    obtain ⟨⟨i', y'⟩, hsame_i', hy'_V2⟩ := (hWin12 (i, y) hin12).2
    have hsame_i'i2 : AtlasSame O1.OY O1.phiY (i', y') (i2, y2) :=
      hSame1_trans (i', y') (i, y) (i2, y2) (hSame1_symm _ _ hsame_i') hsame
    have hmaps1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h1.Vsrc h1.f (i, y) (h1.f (i, y)) :=
      ⟨(i, y), ⟨(hAt1.2.2.1 i).1 ▸ (hVsrc1.1 i).2 hy, (hAt1.2.2.1 i).2 y ((hVsrc1.1 i).2 hy)⟩, hy,
       ⟨(hAt2.2.2.1 _).1 ▸ (hAt2.2.1 _ j).2 hj1, (hAt2.2.2.1 _).2 _ ((hAt2.2.1 _ j).2 hj1)⟩⟩
    have hmaps2 := (hWmap12 (i, y) (h1.f (i, y)) hin12).mp hmaps1
    obtain ⟨p0, hp0_same, hp0_V2, hf2_same⟩ := hmaps2
    have hf2_eq : AtlasSame O2.OY O2.phiY (h2.f (i', y')) (h1.f (i, y)) :=
      hSame2_trans _ _ _ (hMap2.1 (i', y') p0 hy'_V2 hp0_V2
        (hSame1_trans _ (i, y) _ (hSame1_symm _ _ hsame_i') hp0_same)) hf2_same
    have hj1' : AtlasInChart O2.OY (h1.f (i, y)) j := hj1
    have hj2 : AtlasInChart O2.OY (h2.f (i', y')) j :=
      (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_eq.1 (by simpa [AtlasInChart, hf2_eq.2] using hj1')).1
    have h12 := hWus12 i i' j y y' hy hy'_V2 hin12 hsame_i' hj1 hj2
    have h23 := hWus23 i' i2 j y' y2 hy'_V2 hy2 (hAtlasIn_same W23 (i, y) (i', y') hsame_i' hin23) hsame_i'i2 hj2 hj3
    dsimp only [opToCalibratedAffine] at h12 h23
    have hphi_eq : O1.phiY i i' y = y' := hsame_i'.2
    have hc_coc : O1.cY i' i2 y' * O1.cY i i' y = O1.cY i i2 y := by
      have h := hCo1.1.2.2 i i' i2 y hsame_i'.1 (by simpa [hphi_eq] using hsame_i'i2.1)
      simpa [hphi_eq] using h
    have ha_coc : O1.u1Shift i i2 y = O1.u1Shift i' i2 y' + (O1.cY i' i2 y')⁻¹ * O1.u1Shift i i' y := by
      have h := hTor1.2.2 i i' i2 y hsame_i'.1 (by simpa [hphi_eq] using hsame_i'i2.1)
      simpa [hphi_eq] using h
    have hc_ne : O1.cY i' i2 y' ≠ 0 := by
      have hm := (hCo1.1.2.2 i' i2 i' y' hsame_i'i2.1 (hAt1.2.2.2.2.1 i' i2 hsame_i'i2.1)).trans
        (hCo1.1.2.1 i' y' ((hAt1.2.1 i' i2).2 hsame_i'i2.1))
      exact right_ne_zero_of_mul_eq_one hm
    have hu3_ne : h3.unit i2 j y2 ≠ 0 := (hPull3 i2 y2 j hy2 hj3).1
    dsimp only [opToCalibratedAffine]
    refine ⟨by rw [← hc_coc, ← mul_assoc, h23.1, h12.1], ?_⟩
    calc (h3.unit i2 j y2)⁻¹ * O1.u1Shift i i2 y + h3.shift i2 j y2
        = ((h3.unit i2 j y2)⁻¹ * O1.u1Shift i' i2 y' + h3.shift i2 j y2) +
            (h3.unit i2 j y2 * O1.cY i' i2 y')⁻¹ * O1.u1Shift i i' y := by
          rw [ha_coc, mul_inv_rev, mul_comm (O1.cY i' i2 y')⁻¹]; ring
      _ = h2.shift i' j y' + (h2.unit i' j y')⁻¹ * O1.u1Shift i i' y := by rw [h23.2, h23.1]
      _ = h1.shift i j y := by rw [add_comm]; exact h12.2
  -- (B) Reflexivity, symmetry, transitivity of OpPhysicalHomEquivV2
  refine ⟨?_, ?_, ?_⟩
  · -- Reflexivity
    intro c hc
    rcases hc with ⟨hArr, hModx2, _, hCovTgt, hkOp, hTOp, _, hFMod, _, _⟩
    have hArr' := hArr
    rcases hArr' with ⟨_, _, _, _, hVsrc, hVtgt, hMapF, hMapFInv, hMapsFwd, _, hDiffUS, hPullUS, _, _⟩
    refine ⟨fun _ _ => f1ZOne, ⟨hAffRefl c.affHom c.spin hArr, rfl⟩, ?_⟩
    let W_op : ι → κ → Set F1PhasePt := fun i j =>
      {q ∈ opCompDtgt O1 O2 c.affHom i j |
        let y := atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact q)) i
        y ∈ c.affHom.Vsrc i ∧ AtlasInChart O2.OY (c.affHom.f (i, y)) j}
    have hW_op_OC : ∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) := fun i j => by
      have hO : IsOpen (W_op i j) := by
        rw [isOpen_iff_mem_nhds]; intro q hq
        have hsec : q ∈ f1ConicSector := (hUsub2 j).1 hq.1.1
        have hp_c : ContinuousAt f1PhaseToContact q := by
          refine continuousAt_pi.mpr fun r => ?_; fin_cases r
          · exact ((continuous_apply 0).comp continuous_fst).continuousAt
          · exact ((continuous_apply 1).comp continuous_fst).continuousAt
          · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
              ((continuous_apply 0).comp continuous_snd).continuousAt hsec
          · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
              ((continuous_apply 0).comp continuous_snd).continuousAt hsec
          · exact ((continuous_apply 2).comp continuous_fst).continuousAt
        have hy'0 : f1PhaseToContact q ∈ c.affHom.Vtgt j := hq.1.2.1
        obtain ⟨k1, hk1_ev, hk1_diff⟩ := hMapFInv.2 (j, f1PhaseToContact q) hy'0
        have hk1_0 := hk1_ev.self_of_nhds
        have hk1_i : atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact q)) k1 ∈ O1.OY k1 i :=
          (hAt1.2.2.2.2.2.2.1 k1 _ i _ (hAt1.2.2.2.2.1 _ k1 hk1_0)
            (by simpa [AtlasInChart, hAt1.2.2.2.2.2.1 _ k1 _ hk1_0] using hq.1.2.2.1)).1
        have hy_c_k1 : ContinuousAt (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1) q :=
          ContinuousAt.comp (f := f1PhaseToContact) hk1_diff.continuousAt hp_c
        have hev_k1 : ∀ᶠ z in 𝓝 q, AtlasInChart O1.OY (c.affHom.fInv (j, f1PhaseToContact z)) k1 :=
          hp_c.eventually hk1_ev
        have hev_k1i : ∀ᶠ z in 𝓝 q, atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1 ∈ O1.OY k1 i :=
          hy_c_k1.eventually ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)
        have hev_in_i : ∀ᶠ z in 𝓝 q, AtlasInChart O1.OY (c.affHom.fInv (j, f1PhaseToContact z)) i := by
          filter_upwards [hev_k1, hev_k1i] with z h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ k1 i _ h1 h2).1
        have hy_c : ContinuousAt (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i) q := by
          have hev_eq : (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i) =ᶠ[𝓝 q]
              (fun z => O1.phiY k1 i (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1)) := by
            filter_upwards [hev_k1, hev_k1i] with z h1 h2
            exact (hAt1.2.2.2.2.2.2.1 _ k1 i _ h1 h2).2.symm
          exact (ContinuousAt.comp
            (f := fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1)
            (((hAt1.2.2.2.1 k1 i).differentiableAt ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)).continuousAt)
            hy_c_k1).congr hev_eq.symm
        have hopen_dom : IsOpen {y | y ∈ c.affHom.Vsrc i ∧ AtlasInChart O2.OY (c.affHom.f (i, y)) j} := by
          rw [isOpen_iff_mem_nhds]; intro y hy
          obtain ⟨k, hk_ev, hk_diff⟩ := hMapF.2 (i, y) hy.1
          have hk0 := hk_ev.self_of_nhds
          have hkj : atlasCoord O2.phiY (c.affHom.f (i, y)) k ∈ O2.OY k j :=
            (hAt2.2.2.2.2.2.2.1 k _ j _ (hAt2.2.2.2.2.1 _ k hk0)
              (by simpa [AtlasInChart, hAt2.2.2.2.2.2.1 _ k _ hk0] using hy.2)).1
          filter_upwards [(hVsrc.1 i).1.mem_nhds hy.1, hk_ev,
            hk_diff.continuousAt.eventually ((hAt2.2.1 k j).1.mem_nhds hkj)] with y' h1 h2 h3
          exact ⟨h1, (hAt2.2.2.2.2.2.2.1 _ k j _ h2 h3).1⟩
        have hunit_c : ContinuousAt (fun z => c.affHom.unit i j
            (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i)) q :=
          ContinuousAt.comp
            (f := fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i)
            (((hDiffUS i j).1.differentiableAt (hopen_dom.mem_nhds ⟨hq.2.1, hq.2.2⟩)).continuousAt) hy_c
        have hpm_c : ContinuousAt (opCompPhaseMap O1 c.affHom i j) q :=
          h4a_f1ContactToPhase_continuous.continuousAt.comp
            (hy_c.prodMk (hunit_c.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
        filter_upwards [(hSQ2.1 j).1.mem_nhds hq.1.1,
          hp_c.preimage_mem_nhds ((hVtgt.1 j).1.mem_nhds hy'0),
          hev_in_i,
          hpm_c.preimage_mem_nhds ((hSQ1.1 i).1.mem_nhds hq.1.2.2.2),
          hy_c.preimage_mem_nhds (hopen_dom.mem_nhds ⟨hq.2.1, hq.2.2⟩)] with z hz1 hz2 hz3 hz4 hz5
        exact ⟨⟨hz1, hz2, hz3, hz4⟩, hz5.1, hz5.2⟩
      have hC : f1IsConic (W_op i j) := fun q hq s hs => by
        have hp_sc : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
          ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
        have hpm_sc : opCompPhaseMap O1 c.affHom i j (q.1, s • q.2) =
            ((opCompPhaseMap O1 c.affHom i j q).1, s • (opCompPhaseMap O1 c.affHom i j q).2) := by
          simp only [opCompPhaseMap, hp_sc, Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, hPhase_scale]
        exact ⟨⟨(hSQ2.1 j).2 q hq.1.1 s hs, by simpa [hp_sc] using hq.1.2.1,
          by simpa [hp_sc] using hq.1.2.2.1, by rw [hpm_sc]; exact (hSQ1.1 i).2 _ hq.1.2.2.2 s hs⟩,
          by simpa [hp_sc] using hq.2.1, by simpa [hp_sc] using hq.2.2⟩
      exact ⟨hO, hC⟩
    refine ⟨W_op, fun i j => ⟨(hW_op_OC i j).1, (hW_op_OC i j).2, fun _ hq => ⟨hq.1, hq.1⟩, fun _ _ => rfl⟩,
      ?_, ?_, ?_⟩
    · intro i j ab1 ab2 z ab1' ab2' z' t' ht'
      dsimp only
      intro hin1 hin2 hVs _ hVt _ hmaps _
      let p := O1.Q 0 ab1 ab2 z
      let p' := O2.Q (c.affHom.base 0) ab1' ab2' z'
      let y := atlasCoord O1.phiY p i
      let y' := atlasCoord O2.phiY p' j
      obtain ⟨q0, hq0_s, hq0_V, hfInv_s⟩ := hMapsFwd p p' hmaps
      have hsame_p' : AtlasSame O2.OY O2.phiY (j, y') q0 :=
        hSame2_trans (j, y') p' q0
          ⟨hAt2.2.2.2.2.1 _ j hin2, hAt2.2.2.2.2.2.1 _ j _ hin2⟩ hq0_s
      have hfInv_p : AtlasSame O1.OY O1.phiY (c.affHom.fInv (j, y')) p :=
        hSame1_trans _ _ _ (hMapFInv.1 (j, y') q0 hVt hq0_V hsame_p') hfInv_s
      have hin_i_inv : AtlasInChart O1.OY (c.affHom.fInv (j, y')) i :=
        (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv_p.1 (by simpa [AtlasInChart, hfInv_p.2] using hin1)).1
      have hy_eq : atlasCoord O1.phiY (c.affHom.fInv (j, y')) i = y :=
        (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv_p.1 (by simpa [AtlasInChart, hfInv_p.2] using hin1)).2.symm.trans
          (by simp [atlasCoord, hfInv_p.2, y])
      obtain ⟨p0, hp0_s, hp0_V, hf_s⟩ := hmaps
      have hsame_p : AtlasSame O1.OY O1.phiY (i, y) p0 :=
        hSame1_trans (i, y) p p0 ⟨hAt1.2.2.2.2.1 _ i hin1, hAt1.2.2.2.2.2.1 _ i _ hin1⟩ hp0_s
      have hf_p' : AtlasSame O2.OY O2.phiY (c.affHom.f (i, y)) p' :=
        hSame2_trans _ _ _ (hMapF.1 (i, y) p0 hVs hp0_V hsame_p) hf_s
      have hin_j_f : AtlasInChart O2.OY (c.affHom.f (i, y)) j :=
        (hAt2.2.2.2.2.2.2.1 _ _ j _ hf_p'.1 (by simpa [AtlasInChart, hf_p'.2] using hin2)).1
      have hu_ne : c.affHom.unit i j y ≠ 0 := (hPullUS i y j hVs hin_j_f).1
      rcases hSkyCov1 with ⟨Wsc1, hWsc1_nhds, _, hWsc1⟩
      have hU1_mem : f1ContactToPhase y (c.affHom.unit i j y * t') ∈ O1.UOp i :=
        (hWsc1 0 (mem_of_mem_nhds hWsc1_nhds) ab1 ab2 z _ (mul_ne_zero hu_ne ht')).1 i hin1
      have hU2_mem : f1ContactToPhase y' t' ∈ O2.UOp j := (hCovTgt ab1' ab2' z' j hin2).2 t' ht'
      refine ⟨⟨hU2_mem, by simpa [hPhase_contact _ t' ht'] using hVt,
        by simpa [hPhase_contact _ t' ht'] using hin_i_inv, ?_⟩,
        by
          change atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i ∈ c.affHom.Vsrc i
          rw [hPhase_contact _ t' ht', hy_eq]
          exact hVs,
        by
          change AtlasInChart O2.OY (c.affHom.f (i, atlasCoord O1.phiY
            (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i)) j
          rw [hPhase_contact _ t' ht', hy_eq]
          exact hin_j_f⟩
      change f1ContactToPhase
        (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i)
        (c.affHom.unit i j (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i) * t') ∈ O1.UOp i
      rw [hPhase_contact _ t' ht', hy_eq]
      exact hU1_mem
    · intro i j
      have hO1_a := h4a_f1ZIsAnalytic_one (hW_op_OC i j).1 (hW_op_OC i j).2
      have h1_adj := h4a_f1ZAdjoint_one hF1 (hW_op_OC i j).1 (hW_op_OC i j).2
      refine ⟨hO1_a, ⟨hO1_a.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
        fun d q hq => (h4a_f1ZProd_congr (hW_op_OC i j).1 h1_adj (fun _ _ _ => rfl) d q hq).trans
          (h4a_f1ZProd_one_left hF1 hO1_a d q hq),
        fun d q hq => (h4a_f1ZProd_congr (hW_op_OC i j).1 (fun _ _ _ => rfl) h1_adj d q hq).trans
          (h4a_f1ZProd_one_right hF1 hO1_a d q hq),
        fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps _ m A hA => by
          have hkA := (hkOp i j V_src V_tgt hOs hCs hSs hOt hCt
            (hSt.trans fun _ hq => hq.1) hMaps).2.2.2.2.1 m A hA |>.1
          have h1kA : f1ZIsAnalytic m V_tgt (f1ZProd 0 m f1ZOne (c.kOp i j A)) := by
            simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_one hOt hCt) hkA
          intro d q hq
          symm
          calc f1ZProd m 0 (f1ZProd 0 m f1ZOne (c.kOp i j A)) (f1ZAdjoint 0 f1ZOne) d q.1 q.2
              = f1ZProd m 0 (f1ZProd 0 m f1ZOne (c.kOp i j A)) f1ZOne d q.1 q.2 :=
                h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) (fun r z hz => h1_adj r z (hSt hz)) d q hq
            _ = f1ZProd 0 m f1ZOne (c.kOp i j A) d q.1 q.2 :=
                h4a_f1ZProd_one_right hF1 h1kA d q hq
            _ = c.kOp i j A d q.1 q.2 := h4a_f1ZProd_one_left hF1 hkA d q hq,
        fun W_src W_tgt hP _ hWt d v hv => by
          have hfv := (hFMod i j).1 W_src W_tgt hP |>.2.2.2 d v hv
          have hLift : OpModDomLiftsInto O2 (c.affHom.base 0) j (W_op i j) W_tgt :=
            ⟨(hW_op_OC i j).1, (hW_op_OC i j).2, fun _ hq => hq.1.1,
              hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => (hP.2.2.2.2.2.1 hpt').1.1,
              fun pt' hpt' => ⟨(hP.2.2.2.2.2.1 hpt').1.2.1, (hWt hpt').2⟩⟩
          exact fun r pt hpt => (hModx2.2.2.2.2.2.2.1 j (W_op i j) W_tgt d _ hLift hfv r pt hpt).symm⟩
    · intro i1 i2 j1 j2
      let W_ov : Set F1PhasePt :=
        {q ∈ opCompDov O1 O2 c.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c.affHom i1 i2 j1 j2 |
          q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
      have hDov_a := (hTOp i1 i2 j1 j2).1
      have hOWov : IsOpen W_ov := by
        have hEq : W_ov = opCompDov O1 O2 c.affHom i1 i2 j1 j2 ∩
            (W_op i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W_op i2 j2))) := by
          ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨⟨h1, h1⟩, h2, h3⟩⟩
        rw [hEq]
        exact hDov_a.2.1.inter
          ((hW_op_OC i1 j1).1.inter ((hSymp_c2 j1 j2).isOpen_inter_preimage (hSQ2.2.1 j1 j2).1 (hW_op_OC i2 j2).1))
      have hCWov : f1IsConic W_ov := fun q hq s hs => by
        have hcs : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, s • q.2) =
            ((f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).1,
              s • (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2) := by
          have hpz : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
            ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
          simp only [f1ContactSymplect, hpz, Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, hPhase_scale]
        exact ⟨⟨hDov_a.2.2.1 q hq.1.1 s hs, hDov_a.2.2.1 q hq.1.2 s hs⟩,
          (hW_op_OC i1 j1).2 q hq.2.1 s hs, by rw [hcs]; exact (hW_op_OC i2 j2).2 _ hq.2.2 s hs⟩
      have hphi1 := (hPhi2 j1 j2 (W_op i2 j2) W_ov (hW_op_OC i2 j2).1 (hW_op_OC i2 j2).2
        (fun _ hz => hz.1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)).2.1
      have hT_ov := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov_a
      dsimp only
      intro d q hq
      exact (h4a_f1ZProd_congr hOWov (fun _ _ _ => rfl) hphi1 d q hq).trans
        ((h4a_f1ZProd_one_right hF1 hT_ov d q hq).trans (h4a_f1ZProd_one_left hF1 hT_ov d q hq).symm)
  · -- Symmetry
    intro c1 c2 hc1 hc2 ⟨P, hAffEq, W_op, hW_op, hSky_op, hP_props, hTOp_eq⟩
    rcases hc1 with ⟨hArr1, hMod1, _, _, hkOp1, hTOp1, _, hFMod1, _, _⟩
    rcases hc2 with ⟨hArr2, _, _, _, _, hTOp2, _, hFMod2, _, _⟩
    have hbase0 : c1.affHom.base 0 = c2.affHom.base 0 := hAffEq.1.1.eq_of_nhds
    refine ⟨fun i j => f1ZAdjoint 0 (P i j),
      ⟨hAffSymm c1.affHom c2.affHom c1.spin c2.spin hArr1 hArr2 hAffEq.1, hAffEq.2.symm⟩,
      W_op, fun i j => ⟨(hW_op i j).1, (hW_op i j).2.1, fun q hq => ((hW_op i j).2.2.1 hq).symm,
        fun q hq => ((hW_op i j).2.2.2 q hq).symm⟩,
      fun i j ab1 ab2 z ab1' ab2' z' t' ht' => by
        dsimp only
        intro hin1 hin2 hVs2 hVs1 hVt2 hVt1 hm2 hm1
        rw [← hbase0] at hin2 hVt2 hVt1 hm2 hm1 ⊢
        exact hSky_op i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs1 hVs2 hVt1 hVt2 hm1 hm2,
      ?_, ?_⟩
    · intro i j
      have hPa := (hP_props i j).1
      have hP1 := (hP_props i j).2.1
      have hPL := (hP_props i j).2.2.1
      have hPR := (hP_props i j).2.2.2.1
      have hPk := (hP_props i j).2.2.2.2.1
      have hPF := (hP_props i j).2.2.2.2.2
      have hPA := h4a_f1ZIsAnalytic_adjoint hF1 hPa
      have hPAA := h4a_f1ZAdjoint_invol hF1 hPa
      refine ⟨hPA, h4a_f1FirstUnit_adjoint hF1 hPa hP1,
        fun d q hq => (h4a_f1ZProd_congr (hW_op i j).1 hPAA (fun _ _ _ => rfl) d q hq).trans (hPR d q hq),
        fun d q hq => (h4a_f1ZProd_congr (hW_op i j).1 (fun _ _ _ => rfl) hPAA d q hq).trans (hPL d q hq),
        fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps2 hMaps1 m A hA => ?_,
        fun W_src W_tgt hP2 hP1' hWt d v hv => ?_⟩
      · have hkeq := hPk V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps1 hMaps2 m A hA
        have hk1 := (hkOp1 i j V_src V_tgt hOs hCs hSs hOt hCt
          (hSt.trans fun _ hq => ((hW_op i j).2.2.1 hq).1) hMaps1).2.2.2.2.1 m A hA |>.1
        have hPV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hPa
        have hPAV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hPA
        intro d q hq
        symm
        calc f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (c2.kOp i j A)) (f1ZAdjoint 0 (f1ZAdjoint 0 (P i j))) d q.1 q.2
            = f1ZProd m 0
                (f1ZProd 0 m (f1ZAdjoint 0 (P i j))
                  (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))))
                (P i j) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) hkeq)
                (fun r z hz => hPAA r z (hSt hz)) d q hq
          _ = f1ZProd m 0 (f1ZProd m 0 (c1.kOp i j A) (f1ZAdjoint 0 (P i j))) (P i j) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (fun r z hz => by
                have h0 : f1ZProd 0 m (f1ZAdjoint 0 (P i j))
                    (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))) r z.1 z.2 =
                    f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (f1ZProd 0 m (P i j) (c1.kOp i j A)))
                      (f1ZAdjoint 0 (P i j)) r z.1 z.2 := by
                  simpa [zero_add, add_zero] using
                    (h4a_f1ZProd_assoc hF1 hPAV (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hPV hk1) hPAV r z hz).symm
                exact h0.trans (h4a_f1ZProd_congr hOt (fun a b hb => by
                  have h1 : f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (f1ZProd 0 m (P i j) (c1.kOp i j A)) a b.1 b.2 =
                      f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) (c1.kOp i j A) a b.1 b.2 := by
                    simpa [zero_add] using (h4a_f1ZProd_assoc hF1 hPAV hPV hk1 a b hb).symm
                  exact (h1.trans
                    (h4a_f1ZProd_congr hOt (fun c x hx => hPL c x (hSt hx)) (fun _ _ _ => rfl) a b hb)).trans
                    (h4a_f1ZProd_one_left hF1 hk1 a b hb)) (fun _ _ _ => rfl) r z hz)) (fun _ _ _ => rfl) d q hq
          _ = f1ZProd m 0 (c1.kOp i j A) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) d q.1 q.2 := by
              simpa [add_zero] using h4a_f1ZProd_assoc hF1 hk1 hPAV hPV d q hq
          _ = f1ZProd m 0 (c1.kOp i j A) f1ZOne d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) (fun r z hz => hPL r z (hSt hz)) d q hq
          _ = c1.kOp i j A d q.1 q.2 := h4a_f1ZProd_one_right hF1 hk1 d q hq
      · have hWt' : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
            f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
              pt'.2 ∈ W_op i j} := fun pt' hpt' =>
          ⟨⟨(hWt hpt').1.2, (hWt hpt').1.1⟩, by simpa [hbase0] using (hWt hpt').2⟩
        have hFeq := hPF W_src W_tgt hP1' hP2 hWt' d v hv
        have hF1v := (hFMod1 i j).1 W_src W_tgt hP1' |>.2.2.2 d v hv
        have hF2v := (hFMod2 i j).1 W_src W_tgt hP2 |>.2.2.2 d v hv
        have hLift : OpModDomLiftsInto O2 (c1.affHom.base 0) j (W_op i j) W_tgt :=
          ⟨(hW_op i j).1, (hW_op i j).2.1, fun _ hq => ((hW_op i j).2.2.1 hq).1.1,
            hP1'.2.2.2.1, hP1'.2.2.2.2.1, fun pt' hpt' => (hP1'.2.2.2.2.2.1 hpt').1.1,
            fun pt' hpt' => ⟨(hP1'.2.2.2.2.2.1 hpt').1.2.1, (hWt' hpt').2⟩⟩
        rcases hMod1 with ⟨_, _, _, _, hActCong, hActAna, hActOne, hActProd, _⟩
        intro r pt hpt
        rw [← hbase0]
        have s1 := hActCong j (W_op i j) W_tgt 0 d (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _ hLift
          hPA hPA hF2v (by simpa [zero_add] using hActAna j (W_op i j) W_tgt 0 d (P i j) _ hLift hPa hF1v)
          (fun _ _ _ => rfl) hFeq r pt hpt
        have s2 := (hActProd j (W_op i j) W_tgt 0 0 d (f1ZAdjoint 0 (P i j)) (P i j) _ hLift hPA hPa hF1v r pt hpt).symm
        have s3 := hActCong j (W_op i j) W_tgt 0 d _ f1ZOne _ _ hLift
          (h4a_f1ZIsAnalytic_prod hF1 hPA hPa) (h4a_f1ZIsAnalytic_one (hW_op i j).1 (hW_op i j).2.1)
          hF1v hF1v hPL (fun _ _ _ => rfl) r pt hpt
        exact (s1.trans (s2.trans (s3.trans (hActOne j (W_op i j) W_tgt d _ hLift hF1v r pt hpt)))).symm
    · intro i1 i2 j1 j2
      let W_ov : Set F1PhasePt :=
        {q ∈ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 |
          q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
      have hDov1_a := (hTOp1 i1 i2 j1 j2).1
      have hDov2_a := (hTOp2 i1 i2 j1 j2).1
      have hOWov : IsOpen W_ov := by
        have hEq : W_ov = (opCompDov O1 O2 c2.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c1.affHom i1 i2 j1 j2) ∩
            (W_op i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W_op i2 j2))) := by
          ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [hEq]
        exact (hDov2_a.2.1.inter hDov1_a.2.1).inter
          ((hW_op i1 j1).1.inter ((hSymp_c2 j1 j2).isOpen_inter_preimage (hSQ2.2.1 j1 j2).1 (hW_op i2 j2).1))
      have hCWov : f1IsConic W_ov := fun q hq c hc => by
        have hcs : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, c • q.2) =
            ((f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).1,
              c • (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2) := by
          have hpz : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
            ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simp only [f1ContactSymplect, hpz, Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, hPhase_scale]
        exact ⟨⟨hDov2_a.2.2.1 q hq.1.1 c hc, hDov1_a.2.2.1 q hq.1.2 c hc⟩,
          (hW_op i1 j1).2.1 q hq.2.1 c hc, by rw [hcs]; exact (hW_op i2 j2).2.1 _ hq.2.2 c hc⟩
      have hphi_j1j2 := hPhi2 j1 j2 (W_op i2 j2) W_ov (hW_op i2 j2).1 (hW_op i2 j2).2.1
        (fun _ hz => ((hW_op i2 j2).2.2.1 hz).1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)
      have hT1_a := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.2) hDov1_a
      have hT2_a := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov2_a
      have hP1_a := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1) (hP_props i1 j1).1
      have hP1A_a := h4a_f1ZIsAnalytic_adjoint hF1 hP1_a
      have hP2_a := (hP_props i2 j2).1
      have hP2A_a := h4a_f1ZIsAnalytic_adjoint hF1 hP2_a
      have hphiP2 := (hphi_j1j2.2.2.2.2.1 0 (P i2 j2) hP2_a).1
      have hphiP2A := (hphi_j1j2.2.2.2.2.1 0 (f1ZAdjoint 0 (P i2 j2)) hP2A_a).1
      have hphiP2_R : f1ZEqOn W_ov (f1ZProd 0 0 (O2.phiOp j1 j2 (P i2 j2))
          (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) f1ZOne := fun d q hq =>
        (hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hP2_a hP2A_a d q hq).symm.trans
          ((hphi_j1j2.1 _ _ (hP_props i2 j2).2.2.2.1 d q hq).trans (hphi_j1j2.2.1 d q hq))
      have hTeq_ov : f1ZEqOn W_ov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
          (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)) :=
        fun d q hq => hTOp_eq i1 i2 j1 j2 d q ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, hq.2.2⟩
      dsimp only
      intro d q hq
      calc f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2))) d q.1 q.2
          = f1ZProd 0 0 f1ZOne
              (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) d q.1 q.2 :=
            (h4a_f1ZProd_one_left hF1 (h4a_f1ZIsAnalytic_prod hF1 hT1_a hphiP2A) d q hq).symm
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1)) (P i1 j1))
              (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) d q.1 q.2 :=
            h4a_f1ZProd_congr hOWov (fun r z hz => ((hP_props i1 j1).2.2.1 r z hz.2.1).symm)
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1))
              (f1ZProd 0 0 (P i1 j1)
                (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2))))) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1 hP1A_a hP1_a (h4a_f1ZIsAnalytic_prod hF1 hT1_a hphiP2A) d q hq
        _ = f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1)) (c2.TOp i1 i2 j1 j2) d q.1 q.2 :=
            h4a_f1ZProd_congr hOWov (fun _ _ _ => rfl) (fun r z hz =>
              ((h4a_f1ZProd_assoc hF1 hP1_a hT1_a hphiP2A r z hz).symm.trans
                (h4a_f1ZProd_congr hOWov (fun a b hb => (hTeq_ov a b hb).symm) (fun _ _ _ => rfl) r z hz)).trans
                ((h4a_f1ZProd_assoc hF1 hT2_a hphiP2 hphiP2A r z hz).trans
                  ((h4a_f1ZProd_congr hOWov (fun _ _ _ => rfl) hphiP2_R r z hz).trans
                    (h4a_f1ZProd_one_right hF1 hT2_a r z hz)))) d q hq
  · -- Transitivity
    intro c1 c2 c3 hc1 hc2 hc3 ⟨P12, hAff12, W12, hW12, hSky12, hP12, hT12⟩
      ⟨P23, hAff23, W23, hW23, hSky23, hP23, hT23⟩
    rcases hc1 with ⟨hArr1, hMod1, _, _, hkOp1, hTOp1, _, hFMod1, _, _⟩
    rcases hc2 with ⟨hArr2, _, hCovSrc2, hCovTgt2, _, hTOp2, _, hFMod2, _, _⟩
    rcases hc3 with ⟨hArr3, _, _, _, _, hTOp3, _, _, _, _⟩
    have hArr2' := hArr2
    rcases hArr2' with ⟨_, _, _, _, _, _, hMapF2, hMapFInv2, hMapsFwd2, _, _, hPullUS2, _, _⟩
    have hb12 : c1.affHom.base 0 = c2.affHom.base 0 := hAff12.1.1.eq_of_nhds
    let W13 : ι → κ → Set F1PhasePt := fun i j => W12 i j ∩ W23 i j
    refine ⟨fun i j => f1ZProd 0 0 (P23 i j) (P12 i j),
      ⟨hAffTrans c1.affHom c2.affHom c3.affHom c1.spin c2.spin c3.spin hArr1 hArr2 hArr3 hAff12.1 hAff23.1,
       hAff12.2.trans hAff23.2⟩,
      W13, fun i j => ⟨(hW12 i j).1.inter (hW23 i j).1,
        fun q hq s hs => ⟨(hW12 i j).2.1 q hq.1 s hs, (hW23 i j).2.1 q hq.2 s hs⟩,
        fun q hq => ⟨((hW12 i j).2.2.1 hq.1).1, ((hW23 i j).2.2.1 hq.2).2⟩,
        fun q hq => ((hW12 i j).2.2.2 q hq.1).trans ((hW23 i j).2.2.2 q hq.2)⟩,
      ?_, ?_, ?_⟩
    · intro i j ab1 ab2 z ab1' ab2' z' t' ht'
      dsimp only
      intro hin1 hin2 hVs1 hVs3 hVt1 hVt3 hm1 hm3
      have hVs2 : atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ c2.affHom.Vsrc i := hCovSrc2 ab1 ab2 z i hin1
      have hVt2 : atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j ∈ c2.affHom.Vtgt j := by
        rw [hb12] at hin2 ⊢; exact (hCovTgt2 ab1' ab2' z' j hin2).1
      rcases hAff12.1 with ⟨_, Waff12, hWaff12, _, hWmap12, _⟩
      have hm2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
          (O1.Q 0 ab1 ab2 z) (O2.Q (c1.affHom.base 0) ab1' ab2' z') :=
        (hWmap12 (O1.Q 0 ab1 ab2 z) _ (hWaff12.2 _ ⟨ab1, ab2, z, rfl⟩)).mp hm1
      refine ⟨hSky12 i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs1 hVs2 hVt1 hVt2 hm1 hm2, ?_⟩
      rw [hb12] at hin2 hVt2 hVt3 hm2 hm3 ⊢
      exact hSky23 i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs2 hVs3 hVt2 hVt3 hm2 hm3
    · intro i j
      have hO13 := (hW12 i j).1.inter (hW23 i j).1
      have hC13 : f1IsConic (W13 i j) := fun q hq s hs => ⟨(hW12 i j).2.1 q hq.1 s hs, (hW23 i j).2.1 q hq.2 s hs⟩
      have hP12a := h4a_f1ZIsAnalytic_mono hO13 hC13 Set.inter_subset_left (hP12 i j).1
      have hP23a := h4a_f1ZIsAnalytic_mono hO13 hC13 Set.inter_subset_right (hP23 i j).1
      have hP12A := h4a_f1ZIsAnalytic_adjoint hF1 hP12a
      have hP23A := h4a_f1ZIsAnalytic_adjoint hF1 hP23a
      have hP12_1 : f1FirstUnitClass (W13 i j) (P12 i j) := ⟨hP12a.1, fun q hq => (hP12 i j).2.1.2 q hq.1⟩
      have hP23_1 : f1FirstUnitClass (W13 i j) (P23 i j) := ⟨hP23a.1, fun q hq => (hP23 i j).2.1.2 q hq.2⟩
      have hP13A : f1ZEqOn (W13 i j) (f1ZAdjoint 0 (f1ZProd 0 0 (P23 i j) (P12 i j)))
          (f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (f1ZAdjoint 0 (P23 i j))) :=
        h4a_f1ZAdjoint_prod hF1 hP23a hP12a
      refine ⟨h4a_f1ZIsAnalytic_prod hF1 hP23a hP12a, h4a_f1FirstUnit_prod hP23_1 hP12_1, ?_, ?_, ?_, ?_⟩
      · intro d q hq
        calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 (P23 i j) (P12 i j))) (f1ZProd 0 0 (P23 i j) (P12 i j)) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (f1ZAdjoint 0 (P23 i j)))
                (f1ZProd 0 0 (P23 i j) (P12 i j)) d q.1 q.2 :=
              h4a_f1ZProd_congr hO13 hP13A (fun _ _ _ => rfl) d q hq
          _ = f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j))
                (f1ZProd 0 0 (f1ZAdjoint 0 (P23 i j)) (f1ZProd 0 0 (P23 i j) (P12 i j))) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hP12A hP23A (h4a_f1ZIsAnalytic_prod hF1 hP23a hP12a) d q hq
          _ = f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (P12 i j) d q.1 q.2 :=
              h4a_f1ZProd_congr hO13 (fun _ _ _ => rfl) (fun r z hz =>
                ((h4a_f1ZProd_assoc hF1 hP23A hP23a hP12a r z hz).symm.trans
                  (h4a_f1ZProd_congr hO13 (fun a b hb => (hP23 i j).2.2.1 a b hb.2) (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hP12a r z hz)) d q hq
          _ = f1ZOne d q.1 q.2 := (hP12 i j).2.2.1 d q hq.1
      · intro d q hq
        calc f1ZProd 0 0 (f1ZProd 0 0 (P23 i j) (P12 i j)) (f1ZAdjoint 0 (f1ZProd 0 0 (P23 i j) (P12 i j))) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 (P23 i j) (P12 i j))
                (f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (f1ZAdjoint 0 (P23 i j))) d q.1 q.2 :=
              h4a_f1ZProd_congr hO13 (fun _ _ _ => rfl) hP13A d q hq
          _ = f1ZProd 0 0 (P23 i j)
                (f1ZProd 0 0 (P12 i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (f1ZAdjoint 0 (P23 i j)))) d q.1 q.2 :=
              h4a_f1ZProd_assoc hF1 hP23a hP12a (h4a_f1ZIsAnalytic_prod hF1 hP12A hP23A) d q hq
          _ = f1ZProd 0 0 (P23 i j) (f1ZAdjoint 0 (P23 i j)) d q.1 q.2 :=
              h4a_f1ZProd_congr hO13 (fun _ _ _ => rfl) (fun r z hz =>
                ((h4a_f1ZProd_assoc hF1 hP12a hP12A hP23A r z hz).symm.trans
                  (h4a_f1ZProd_congr hO13 (fun a b hb => (hP12 i j).2.2.2.1 a b hb.1) (fun _ _ _ => rfl) r z hz)).trans
                  (h4a_f1ZProd_one_left hF1 hP23A r z hz)) d q hq
          _ = f1ZOne d q.1 q.2 := (hP23 i j).2.2.2.1 d q hq.2
      · intro V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps1 hMaps3 m A hA
        have hMaps2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) V_tgt V_src := fun q hq => by
          rw [← (hW12 i j).2.2.2 q (hSt hq).1]; exact hMaps1 hq
        have h12 := (hP12 i j).2.2.2.2.1 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans Set.inter_subset_left) hMaps1 hMaps2 m A hA
        have h23 := (hP23 i j).2.2.2.2.1 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans Set.inter_subset_right) hMaps2 hMaps3 m A hA
        have hk1 := (hkOp1 i j V_src V_tgt hOs hCs hSs hOt hCt
          (hSt.trans fun _ hz => ((hW12 i j).2.2.1 hz.1).1) hMaps1).2.2.2.2.1 m A hA |>.1
        have hP12V := h4a_f1ZIsAnalytic_mono hOt hCt hSt hP12a
        have hP23V := h4a_f1ZIsAnalytic_mono hOt hCt hSt hP23a
        have hP12AV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hP12A
        have hP23AV := h4a_f1ZIsAnalytic_mono hOt hCt hSt hP23A
        have hP2312k : f1ZIsAnalytic m V_tgt (f1ZProd 0 m (f1ZProd 0 0 (P23 i j) (P12 i j)) (c1.kOp i j A)) := by
          simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 (h4a_f1ZIsAnalytic_prod hF1 hP23V hP12V) hk1
        intro d q hq
        calc c3.kOp i j A d q.1 q.2
            = f1ZProd m 0 (f1ZProd 0 m (P23 i j) (c2.kOp i j A)) (f1ZAdjoint 0 (P23 i j)) d q.1 q.2 :=
              h23 d q hq
          _ = f1ZProd m 0
                (f1ZProd 0 m (P23 i j) (f1ZProd m 0 (f1ZProd 0 m (P12 i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P12 i j))))
                (f1ZAdjoint 0 (P23 i j)) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) h12) (fun _ _ _ => rfl) d q hq
          _ = f1ZProd m 0
                (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (P23 i j) (P12 i j)) (c1.kOp i j A)) (f1ZAdjoint 0 (P12 i j)))
                (f1ZAdjoint 0 (P23 i j)) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (fun r z hz => by
                have h0 : f1ZProd 0 m (P23 i j)
                    (f1ZProd m 0 (f1ZProd 0 m (P12 i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P12 i j))) r z.1 z.2 =
                    f1ZProd m 0 (f1ZProd 0 m (P23 i j) (f1ZProd 0 m (P12 i j) (c1.kOp i j A)))
                      (f1ZAdjoint 0 (P12 i j)) r z.1 z.2 := by
                  simpa [zero_add, add_zero] using
                    (h4a_f1ZProd_assoc hF1 hP23V (by simpa [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hP12V hk1) hP12AV r z hz).symm
                exact h0.trans
                  (h4a_f1ZProd_congr hOt (fun a b hb => by simpa [zero_add] using (h4a_f1ZProd_assoc hF1 hP23V hP12V hk1 a b hb).symm)
                    (fun _ _ _ => rfl) r z hz))
                (fun _ _ _ => rfl) d q hq
          _ = f1ZProd m 0
                (f1ZProd 0 m (f1ZProd 0 0 (P23 i j) (P12 i j)) (c1.kOp i j A))
                (f1ZProd 0 0 (f1ZAdjoint 0 (P12 i j)) (f1ZAdjoint 0 (P23 i j))) d q.1 q.2 := by
              simpa [add_zero] using h4a_f1ZProd_assoc hF1 hP2312k hP12AV hP23AV d q hq
          _ = f1ZProd m 0
                (f1ZProd 0 m (f1ZProd 0 0 (P23 i j) (P12 i j)) (c1.kOp i j A))
                (f1ZAdjoint 0 (f1ZProd 0 0 (P23 i j) (P12 i j))) d q.1 q.2 :=
              h4a_f1ZProd_congr hOt (fun _ _ _ => rfl) (fun r z hz => (hP13A r z (hSt hz)).symm) d q hq
      · intro W_src W_tgt hPair1 hPair3 hWt d v hv
        rcases hAff12.1 with ⟨_, Waff12, hWaff12, _, hWmap12, _⟩
        -- Show OpCompModPair c2 W_src W_tgt using sky coverage of c2 and c1 ~ c2
        have hPair2 : OpCompModPair O1 O2 c2.affHom i j W_src W_tgt := by
          have hDsrc_sub : W_src ⊆ opCompModDsrcV2 O1 O2 c2.affHom i j := fun pt hpt => by
            have h1 := hPair1.2.2.1 hpt
            obtain ⟨q', hq't, hmaps1⟩ := h1.2
            let p := O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1
            let p' := O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q'
            have hmaps2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' :=
              (hWmap12 p p' (hWaff12.2 p ⟨_, _, _, rfl⟩)).mp hmaps1
            have hin1 : AtlasInChart O1.OY p i := h1.1.2.1
            have hin2 : AtlasInChart O2.OY p' j := hq't.2.1
            have hVs2 : atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i := hCovSrc2 _ _ _ i hin1
            have hVt2 : atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j := by
              dsimp only [p'] at hin2 ⊢; rw [hb12] at hin2 ⊢; exact (hCovTgt2 _ _ _ j hin2).1
            have ⟨p0, hp0_s, hp0_V, hf2_s⟩ := hmaps2
            have hsame_p := hSame1_trans (i, atlasCoord O1.phiY p i) p p0
              ⟨hAt1.2.2.2.2.1 _ i hin1, hAt1.2.2.2.2.2.1 _ i _ hin1⟩ hp0_s
            have hf2_p' := hSame2_trans _ _ _ (hMapF2.1 _ p0 hVs2 hp0_V hsame_p) hf2_s
            have hin_f2 : AtlasInChart O2.OY (c2.affHom.f (i, atlasCoord O1.phiY p i)) j :=
              (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_p'.1 (by simpa [AtlasInChart, hf2_p'.2] using hin2)).1
            have hf2_eq : atlasCoord O2.phiY (c2.affHom.f (i, atlasCoord O1.phiY p i)) j =
                atlasCoord O2.phiY p' j :=
              (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_p'.1 (by simpa [AtlasInChart, hf2_p'.2] using hin2)).2.symm.trans
                (by dsimp only [atlasCoord] at hf2_p' ⊢; rw [hf2_p'.2])
            obtain ⟨q0, hq0_s, hq0_V, hfInv2_s⟩ := hMapsFwd2 p p' hmaps2
            have hsame_p' := hSame2_trans (j, atlasCoord O2.phiY p' j) p' q0
              ⟨hAt2.2.2.2.2.1 _ j hin2, hAt2.2.2.2.2.2.1 _ j _ hin2⟩ hq0_s
            have hfInv2_p := hSame1_trans _ _ _ (hMapFInv2.1 _ q0 hVt2 hq0_V hsame_p') hfInv2_s
            have hin_fInv2 : AtlasInChart O1.OY (c2.affHom.fInv (j, atlasCoord O2.phiY p' j)) i :=
              (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv2_p.1 (by simpa [AtlasInChart, hfInv2_p.2] using hin1)).1
            have hfInv2_eq : atlasCoord O1.phiY (c2.affHom.fInv (j, atlasCoord O2.phiY p' j)) i =
                atlasCoord O1.phiY p i :=
              (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv2_p.1 (by simpa [AtlasInChart, hfInv2_p.2] using hin1)).2.symm.trans
                (by dsimp only [atlasCoord] at hfInv2_p ⊢; rw [hfInv2_p.2])
            have hu2_ne : c2.affHom.unit i j (atlasCoord O1.phiY p i) ≠ 0 :=
              (hPullUS2 i _ j hVs2 hin_f2).1
            have ht_ne : pt.2 ≠ 0 := (hPair1.2.1 pt hpt).1
            rcases hSkyCov1 with ⟨Wsc1, hWsc1_nhds, _, hWsc1⟩
            have hdt_any : ∀ t' : ℂ, t' ≠ 0 →
                f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ opCompDtgt O1 O2 c2.affHom i j := fun t' ht' => by
              refine ⟨by dsimp only [p'] at hin2 ⊢; rw [hb12] at hin2 ⊢; exact (hCovTgt2 _ _ _ j hin2).2 t' ht',
                by simpa [hPhase_contact _ t' ht'] using hVt2,
                by simpa [hPhase_contact _ t' ht'] using hin_fInv2, ?_⟩
              change f1ContactToPhase
                (atlasCoord O1.phiY (c2.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY p' j) t'))) i)
                (c2.affHom.unit i j (atlasCoord O1.phiY (c2.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY p' j) t'))) i) * t') ∈ O1.UOp i
              rw [hPhase_contact _ t' ht', hfInv2_eq]
              exact (hWsc1 0 (mem_of_mem_nhds hWsc1_nhds) _ _ _ _ (mul_ne_zero hu2_ne ht')).1 i hin1
            refine ⟨⟨h1.1.1, hin1, hVs2, hin_f2, ?_⟩, q', ?_, by simpa [p', hb12] using hmaps2⟩
            · rw [hf2_eq]; exact hdt_any _ (mul_ne_zero (inv_ne_zero hu2_ne) ht_ne)
            · refine ⟨by simpa [hb12] using hq't.1, by simpa [p', hb12] using hin2,
                by simpa [p', hb12] using hdt_any pt.2 ht_ne⟩
          have hDtgt_sub : W_tgt ⊆ opCompModDtgtV2 O1 O2 c2.affHom i j := fun pt' hpt' => by
            have h1 := hPair1.2.2.2.2.2.1 hpt'
            obtain ⟨q, hqs, hmaps1⟩ := hPair1.2.2.2.2.2.2 pt' hpt'
            have hq_in2 := hDsrc_sub hqs
            have hmaps2 := (hWmap12 _ _ (hWaff12.2 _ ⟨_, _, _, rfl⟩)).mp hmaps1
            dsimp only [opToCalibratedAffine] at hmaps2
            exact ⟨⟨by simpa [hb12] using h1.1.1, by simpa [hb12] using h1.1.2.1,
              by simpa [hb12] using ((hW12 i j).2.2.1 (hWt hpt').2.1).2⟩,
              q, hq_in2.1, by simpa [hb12] using hmaps2⟩
          refine ⟨hPair1.1, hPair1.2.1, hDsrc_sub, hPair1.2.2.2.1, hPair1.2.2.2.2.1, hDtgt_sub, fun pt' hpt' => ?_⟩
          obtain ⟨q, hqs, hmaps1⟩ := hPair1.2.2.2.2.2.2 pt' hpt'
          have hmaps2 := (hWmap12 _ _ (hWaff12.2 _ ⟨_, _, _, rfl⟩)).mp hmaps1
          dsimp only [opToCalibratedAffine] at hmaps2
          exact ⟨q, hqs, by simpa [hb12] using hmaps2⟩
        have hWt12 : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
            f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
              pt'.2 ∈ W12 i j} := fun pt' hpt' =>
          ⟨⟨(hWt hpt').1.1, hPair2.2.2.2.2.2.1 hpt'⟩, (hWt hpt').2.1⟩
        have hWt23 : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c2.affHom i j ∩ opCompModDtgtV2 O1 O2 c3.affHom i j |
            f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
              pt'.2 ∈ W23 i j} := fun pt' hpt' =>
          ⟨⟨hPair2.2.2.2.2.2.1 hpt', (hWt hpt').1.2⟩, by simpa [hb12] using (hWt hpt').2.2⟩
        have hF12 := (hP12 i j).2.2.2.2.2 W_src W_tgt hPair1 hPair2 hWt12 d v hv
        have hF23 := (hP23 i j).2.2.2.2.2 W_src W_tgt hPair2 hPair3 hWt23 d v hv
        have hF1v := (hFMod1 i j).1 W_src W_tgt hPair1 |>.2.2.2 d v hv
        have hF2v := (hFMod2 i j).1 W_src W_tgt hPair2 |>.2.2.2 d v hv
        have hLift : OpModDomLiftsInto O2 (c1.affHom.base 0) j (W13 i j) W_tgt :=
          ⟨hO13, hC13, fun _ hq => ((hW12 i j).2.2.1 hq.1).1.1,
            hPair1.2.2.2.1, hPair1.2.2.2.2.1, fun pt' hpt' => (hPair1.2.2.2.2.2.1 hpt').1.1,
            fun pt' hpt' => ⟨(hPair1.2.2.2.2.2.1 hpt').1.2.1, (hWt hpt').2⟩⟩
        rcases hMod1 with ⟨_, _, _, _, hActCong, hActAna, _, hActProd, _⟩
        intro r pt hpt
        have s1 := hF23 r pt hpt
        rw [← hb12] at s1
        have s2 := hActCong j (W13 i j) W_tgt 0 d (P23 i j) (P23 i j) _ _ hLift hP23a hP23a
          hF2v (by simpa [zero_add] using hActAna j (W13 i j) W_tgt 0 d (P12 i j) _ hLift hP12a hF1v)
          (fun _ _ _ => rfl) hF12 r pt hpt
        have s3 := (hActProd j (W13 i j) W_tgt 0 0 d (P23 i j) (P12 i j) _ hLift hP23a hP12a hF1v r pt hpt).symm
        exact s1.trans (s2.trans s3)
    · intro i1 i2 j1 j2
      let W_ov : Set F1PhasePt :=
        {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c3.affHom i1 i2 j1 j2 |
          q ∈ W13 i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W13 i2 j2}
      have hDov1_a := (hTOp1 i1 i2 j1 j2).1
      have hDov2_a := (hTOp2 i1 i2 j1 j2).1
      have hDov3_a := (hTOp3 i1 i2 j1 j2).1
      have hOWov : IsOpen W_ov := by
        have hEq : W_ov = (opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c3.affHom i1 i2 j1 j2) ∩
            (W13 i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W13 i2 j2))) := by
          ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [hEq]
        exact (hDov1_a.2.1.inter hDov3_a.2.1).inter
          (((hW12 i1 j1).1.inter (hW23 i1 j1).1).inter
            ((hSymp_c2 j1 j2).isOpen_inter_preimage (hSQ2.2.1 j1 j2).1 ((hW12 i2 j2).1.inter (hW23 i2 j2).1)))
      have hCWov : f1IsConic W_ov := fun q hq c hc => by
        have hcs : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, c • q.2) =
            ((f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).1,
              c • (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2) := by
          have hpz : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
            ext r; fin_cases r <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simp only [f1ContactSymplect, hpz, Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, hPhase_scale]
        exact ⟨⟨hDov1_a.2.2.1 q hq.1.1 c hc, hDov3_a.2.2.1 q hq.1.2 c hc⟩,
          ⟨(hW12 i1 j1).2.1 q hq.2.1.1 c hc, (hW23 i1 j1).2.1 q hq.2.1.2 c hc⟩,
          by rw [hcs]; exact ⟨(hW12 i2 j2).2.1 _ hq.2.2.1 c hc, (hW23 i2 j2).2.1 _ hq.2.2.2 c hc⟩⟩
      have hWov_in2 : W_ov ⊆ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 := fun q hq => by
        have hd1 := ((hW12 i1 j1).2.2.1 hq.2.1.1).2
        have hd2 := ((hW12 i2 j2).2.2.1 hq.2.2.1).2
        have hsec : q ∈ f1ConicSector := ((hSQ2.2.1 j1 j2).2.2.trans (hUsub2 j1).1) hq.1.1.1
        have hcz : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
          have hm := (hCo2.1.2.2 j1 j2 j1 _ ((hOsub2 j1 j2).1 hq.1.1.1)
            (hAt2.2.2.2.2.1 j1 j2 ((hOsub2 j1 j2).1 hq.1.1.1))).trans
            (hCo2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 ((hOsub2 j1 j2).1 hq.1.1.1)))
          exact right_ne_zero_of_mul_eq_one hm
        have hpc2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
            O2.phiY j1 j2 (f1PhaseToContact q) :=
          hPhase_contact _ _ (mul_ne_zero (inv_ne_zero hcz) hsec)
        exact ⟨hq.1.1.1, hd1.2.1, by simpa [hpc2] using hd2.2.1, hd1.2.2.1,
          by simpa [hpc2] using hd2.2.2.1,
          by rw [← (hW12 i1 j1).2.2.2 q hq.2.1.1]; exact hq.1.1.2.2.2.2.2.1, hd2.2.2.2⟩
      have hphi_j1j2 := hPhi2 j1 j2 (W13 i2 j2) W_ov
        ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
        (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
        (fun _ hz => ((hW12 i2 j2).2.2.1 hz.1).1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)
      have hP12_2 := h4a_f1ZIsAnalytic_mono ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
        (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
        Set.inter_subset_left (hP12 i2 j2).1
      have hP23_2 := h4a_f1ZIsAnalytic_mono ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
        (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
        Set.inter_subset_right (hP23 i2 j2).1
      have hT1_a := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov1_a
      have hT2_a := h4a_f1ZIsAnalytic_mono hOWov hCWov hWov_in2 hDov2_a
      have hT3_a := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.2) hDov3_a
      have hP12_1 := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1.1) (hP12 i1 j1).1
      have hP23_1 := h4a_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1.2) (hP23 i1 j1).1
      have hphiP12 := (hphi_j1j2.2.2.2.2.1 0 _ hP12_2).1
      have hphiP23 := (hphi_j1j2.2.2.2.2.1 0 _ hP23_2).1
      dsimp only
      intro d q hq
      calc f1ZProd 0 0 (c3.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZProd 0 0 (P23 i2 j2) (P12 i2 j2))) d q.1 q.2
          = f1ZProd 0 0 (c3.TOp i1 i2 j1 j2)
              (f1ZProd 0 0 (O2.phiOp j1 j2 (P23 i2 j2)) (O2.phiOp j1 j2 (P12 i2 j2))) d q.1 q.2 :=
            h4a_f1ZProd_congr hOWov (fun _ _ _ => rfl)
              (hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hP23_2 hP12_2) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (c3.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P23 i2 j2)))
              (O2.phiOp j1 j2 (P12 i2 j2)) d q.1 q.2 :=
            (h4a_f1ZProd_assoc hF1 hT3_a hphiP23 hphiP12 d q hq).symm
        _ = f1ZProd 0 0 (f1ZProd 0 0 (P23 i1 j1) (c2.TOp i1 i2 j1 j2))
              (O2.phiOp j1 j2 (P12 i2 j2)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOWov
              (fun r z hz => hT23 i1 i2 j1 j2 r z ⟨⟨hWov_in2 hz, hz.1.2⟩, hz.2.1.2, hz.2.2.2⟩)
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (P23 i1 j1)
              (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P12 i2 j2))) d q.1 q.2 :=
            h4a_f1ZProd_assoc hF1 hP23_1 hT2_a hphiP12 d q hq
        _ = f1ZProd 0 0 (P23 i1 j1)
              (f1ZProd 0 0 (P12 i1 j1) (c1.TOp i1 i2 j1 j2)) d q.1 q.2 :=
            h4a_f1ZProd_congr hOWov (fun _ _ _ => rfl)
              (fun r z hz => hT12 i1 i2 j1 j2 r z ⟨⟨hz.1.1, hWov_in2 hz⟩, hz.2.1.1, hz.2.2.1⟩) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (P23 i1 j1) (P12 i1 j1)) (c1.TOp i1 i2 j1 j2) d q.1 q.2 :=
            (h4a_f1ZProd_assoc hF1 hP23_1 hP12_1 hT1_a d q hq).symm

theorem S_h_4a_closed_star_and_contracts_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2 : T_g_2_tangent_transport_v1) :
    T_h_4a_closed_star_and_contracts_v1 :=
  ⟨⟨h4a_discharge_h2_quant hF4, h4a_discharge_h2_rel_inner hF8, h4a_discharge_h3_tangent_mod hG1 hG2⟩,
   ⟨h4a_diagram_core_compact, h4a_closed_star_refinement, h4a_composite_shrink⟩,
   ⟨fun _ _ hOD hCD hSD hUa hU1 hUL hUR => h4a_adUnit_props hF1 hOD hCD hSD hUa hU1 hUL hUR,
    fun _ _ _ _ hO hW hWii => h4a_twist_op_tuple hF1 hO hW hWii,
    fun _ _ O rho2 E2 phi2 psi2 spin hO hArr hOOp hO3Op hO4Op =>
      h4a_id_op_comparison hF1 O rho2 E2 phi2 psi2 spin hO hArr hOOp hO3Op hO4Op,
    fun _ _ _ O1 O2 rho2 E2 phi2 psi2 hO1 hO2 =>
      h4a_op_hom_equiv hF1 O1 O2 rho2 E2 phi2 psi2 hO1 hO2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
