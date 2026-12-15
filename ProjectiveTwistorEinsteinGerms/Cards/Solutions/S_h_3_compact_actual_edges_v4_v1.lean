module
public import Mathlib.Tactic.Linarith

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_compact_actual_edges_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

private lemma h3compact_factor {a b : Bool} {u : ℂ} (h : a ≠ b → u ≠ 0) :
    P1Same a u b (p1FactorCoord a b u) := by
  by_cases e : a = b
  · exact .inl ⟨e, by simp [p1FactorCoord,e]⟩
  · exact .inr ⟨e,h e,by simp [p1FactorCoord,e]⟩

private lemma h3compact_commonGraph {ι : Type} {O : IndependentOperatorTuple ι}
    {β : P1P1Chart} {u : H3ModQ} {I : Fin 3 → ι}
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O 0 β.1 β.2 u (I a))
    (V : Fin 3 → Set G1Q) (hV : ∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a) :
    ∃ A : Set H3ModQ, IsOpen A ∧ u ∈ A ∧
    ∀ᶠ δ : ℝ in 𝓝 0,
    ∀ z ∈ closedBall (0 : MPt) (2 * δ), ∀ w ∈ A, ∀ a : Fin 3,
      let q := ((G a).point z w).2.1
      z ∈ (G a).W ∧ w ∈ (G a).VOld ∧
      AtlasInChart O.OY (O.Q z β.1 β.2 (w 0,w 1)) (I a) ∧
      q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (z,q) = w := by
  have hp : ∀ᶠ p : MPt × H3ModQ in 𝓝 (0,u), ∀ a : Fin 3,
      let q := ((G a).point p.1 p.2).2.1
      p.1 ∈ (G a).W ∧ p.2 ∈ (G a).VOld ∧
      AtlasInChart O.OY (O.Q p.1 β.1 β.2 (p.2 0,p.2 1)) (I a) ∧
      q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (p.1,q) = p.2 := by
    refine eventually_all.mpr fun a => ?_
    let g := G a
    have hz : (g.point 0 u).2.1 = 0 := by
      unfold H4CentralLabelledSkyGraphV1.point
      rw [← g.at_center, g.left_inv g.contact_center_new]
      rfl
    have hc : ContinuousAt (fun p : MPt × H3ModQ => (g.point p.1 p.2).2.1) (0,u) :=
      (g.angle_analytic (0,u) ⟨g.center_W,g.center_old⟩).continuousAt
    have hA : ∀ᶠ p : MPt × H3ModQ in 𝓝 (0,u),
        (g.point p.1 p.2).2.1 ∈ V a ∩ g.VNew :=
      hc.preimage_mem_nhds (((hV a).1.inter g.open_new).mem_nhds
        (show (g.point 0 u).2.1 ∈ V a ∩ g.VNew from hz.symm ▸
          (show (0 : G1Q) ∈ V a ∩ g.VNew from ⟨(hV a).2,g.center_new⟩)))
    filter_upwards [hA,(g.open_W.prod g.open_old).mem_nhds
      (show ((0 : MPt),u) ∈ g.W ×ˢ g.VOld from ⟨g.center_W,g.center_old⟩)] with p hq hm
    exact ⟨hm.1,hm.2,(g.visible p.1 hm.1 p.2 hm.2).1,hq.1,hq.2,
      (g.graph_inv p.1 hm.1 p.2 hm.2 hq.2).1⟩
  obtain ⟨U,A,hu,hz,ha,hw,hsub⟩ := mem_nhds_prod_iff'.mp hp
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hu _ hz
  refine ⟨A,ha,hw,?_⟩
  filter_upwards [Iio_mem_nhds (half_pos hr)] with δ hd
  change δ < r / 2 at hd
  intro z h w hw'
  exact hsub (show (z,w) ∈ U ×ˢ A from
    ⟨hr' (closedBall_subset_ball (by linarith : 2 * δ < r) h),hw'⟩)

private lemma h3compact_finite {J : Type} [Fintype J] (K : J → Set H3ModQ)
    (hK : ∀ j, IsCompact (K j))
    (good : J → H3ModQ → Set H3ModQ → ℝ → Prop)
    (h : ∀ j, ∀ u ∈ K j, ∃ A, IsOpen A ∧ u ∈ A ∧
      ∀ᶠ δ : ℝ in 𝓝 0, good j u A δ) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ j, ∃ (s : Finset (K j)) (A : K j → Set H3ModQ),
      (K j ⊆ ⋃ u ∈ s, A u) ∧
      ∀ u ∈ s, IsOpen (A u) ∧ u.val ∈ A u ∧ good j u (A u) δ := by
  classical
  refine eventually_all.mpr fun j => ?_
  choose A ho hc hδ using fun u : K j => h j u.val u.property
  obtain ⟨s,hs⟩ := (hK j).elim_finite_subcover A ho fun w hw =>
    mem_iUnion.mpr ⟨⟨w,hw⟩,hc ⟨w,hw⟩⟩
  have H : ∀ᶠ δ : ℝ in 𝓝 0, ∀ u : s, good j u.val.val (A u.val) δ :=
    eventually_all.mpr fun u => hδ u.val
  exact H.mono fun _ h' => ⟨s,A,hs,fun u hu => ⟨ho u,hc u,h' ⟨u,hu⟩⟩⟩

set_option maxHeartbeats 1600000 in
theorem S_h_3_compact_actual_edges_v4_v1 : T_h_3_compact_actual_edges_v4 := by
  classical
  intro ι O hQ hM hT x site
  constructor
  · intro β u
    obtain ⟨i,ha,hb,hi⟩ := hM.2.2.2.1 β.1 β.2 (u 0,u 1)
    have he := hQ.2.2.2.self_of_nhds.1 β.1 β.2 (u 0,u 1)
      (O.modPatch i).1 (O.modPatch i).2 (p1p1Coord β (O.modPatch i) (u 0,u 1))
      ⟨h3compact_factor ha,h3compact_factor hb⟩
    refine ⟨i,fun _ => ?_,fun _ => ⟨ha,hb⟩,fun _ =>
      (hM.2.1 i _ 1).mpr ⟨one_ne_zero,hi⟩⟩
    exact (hQ.1.2.2.2.2.2.2.1 _ _ i _ he.1 (by rw [he.2]; exact hi)).1
  intro Rcal R hR patch J _ β K I hK hI
  have hf := h3compact_finite K hK (fun j u => patch (β j) u (I j u))
  have hr : ∀ j, ∀ u ∈ K j, ∃ A, IsOpen A ∧ u ∈ A ∧
      ∀ᶠ δ : ℝ in 𝓝 0, patch (β j) u (I j u) A δ := by
    intro j u hu
    obtain ⟨hx,hy,hz⟩ := hI j u hu
    obtain ⟨G,U,X,Par,Q,F,FInv,Clk,fr,Ω,r,V,Vout,χ,η,lam,Jc,N,rN,MI,V₀,V₁,V₂,VB,
      A₀,C₀,D₀,H⟩ := hT Rcal (β j) u (I j u) Rcal.base_zero hx hy hz R hR
    have hv := H.2.2.2.2.1
    obtain ⟨A,ho,hm,ha⟩ := h3compact_commonGraph (β := β j) (u := u) (I := I j u)
      G V fun a => ⟨(hv a).1,(hv a).2.1⟩
    obtain ⟨d,hd,hΩ⟩ := Metric.isOpen_iff.mp H.1 _ H.2.1
    have h1 : 1 < r := H.2.2.1
    refine ⟨A,ho,hm,?_⟩
    filter_upwards [ha,Iio_mem_nhds hd,Iio_mem_nhds (sub_pos.mpr h1)] with δ hδ hd' hr'
    change δ < r - 1 at hr'
    exact ⟨G,U,X,Par,Q,F,FInv,Clk,fr,Ω,r,V,Vout,χ,η,lam,Jc,N,rN,MI,V₀,V₁,V₂,VB,
      A₀,C₀,D₀,⟨by linarith,(closedBall_subset_ball hd').trans hΩ,hδ⟩,H⟩
  have hR' : ∀ᶠ z : ℝ in 𝓝 0, z < R - 1 := Iio_mem_nhds (sub_pos.mpr hR)
  have hZ : ∀ᶠ z : ℝ in 𝓝 0, z < 1 := Iio_mem_nhds zero_lt_one
  have hsmall := (hf hr).and (hR'.and hZ)
  obtain ⟨δ,⟨hδ,hδR,hδ'⟩,hpos⟩ :=
    ((hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioi 0)).exists
  refine ⟨δ,hpos,by linarith,?_,hδ⟩
  intro μ hμ t ht
  rw [mem_closedBall,dist_zero_right] at hμ ht
  change 0 < δ at hpos
  change 0 + t • μ ∈ closedBall (0 : MPt) (2*δ)
  rw [zero_add,mem_closedBall,dist_zero_right,norm_smul]
  exact mul_le_mul (ht.trans (by linarith)) hμ (norm_nonneg _) (by norm_num)

end ProjectiveTwistorEinsteinGerms.Cards
end
