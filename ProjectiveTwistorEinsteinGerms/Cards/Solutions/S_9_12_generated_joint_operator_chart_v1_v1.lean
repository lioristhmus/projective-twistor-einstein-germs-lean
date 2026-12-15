module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_joint_operator_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_common_calibrated_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_straightened_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_calibrated_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_same_packet_admission_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix



set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

theorem S_9_12_generated_joint_operator_chart_v1_v1
    (start : T_9_12_generated_common_calibrated_sky_v1)
    (cover : T_h_1_uniform_straightened_cover_v1)
    (refineC : T_h_1_joint_calibrated_refinement_v1)
    (quant : T_h_1_same_packet_admission_v1) :
    T_9_12_generated_joint_operator_chart_v1 := by
  intro P hP src k a ha u v B D Ω F N M X φ α c aff I E Sp Φ Ψ H b lift G Assoc
  obtain ⟨W,δ,r,V,L,C,Y,hW,hMW,hWN,hδ,hr,hV,hmodel,hchart,hL,hC,han,hs,hj,hleg,hclock⟩ :=
    start hP src a ha u v
  have hM : IsCompact M := ha.2.1.prod (isCompact_closedBall _ _)
  have hMne : M.Nonempty := ha.2.2.1.prod ⟨0,mem_closedBall_self zero_le_one⟩
  have hl : MapsTo (fun q : ℂ × ℂ => (![0,0,q.1,0,q.2] : P9Pt)) I V := by
    intro q hq
    change q ∈ closedBall (0 : ℂ × ℂ) 1 at hq
    rw [mem_closedBall,dist_zero_right,Prod.norm_def] at hq
    exact hmodel ⟨⟨rfl,rfl,rfl⟩,(max_le_iff.mp hq).1,(max_le_iff.mp hq).2⟩
  obtain ⟨n,ref,U,K,A,d,hao,hMA,hAW,hd,hle,hcover,hcell,hstraight⟩ :=
    cover F M W δ r V Y hM hW hMW hδ hr hV hl
      (fun i => (han i).1) (fun i s hm => (han i).2.1 s (hMW hm)) hleg
  let B₀ := ball (0 : MPt) d
  let Pt := A ×ˢ B₀
  have hPt : IsOpen Pt := hao.prod isOpen_ball
  have hPS : Pt ⊆ W ×ˢ ball (0 : MPt) δ :=
    Set.prod_mono hAW (ball_subset_ball hle)
  obtain ⟨Z,frame,hZ,hvis,hjoint,hframe,_,hf,hft⟩ :=
    refineC F A r d V Y C (fun s => s.2 * a.label s.1) ref U K hao
      (hMne.mono hMA) hd hr hcover hcell (by
        intro s h
        obtain ⟨ho,hdd,hu,_,_,_,_,_,_,_,_,_,_,hhol,hsky⟩ := hC s (hAW h)
        exact ⟨ho,hdd,hu,fun l m y hy => hhol l m y ⟨ball_subset_ball hle hy.1,hy.2⟩,
          fun x hx => hsky x (ball_subset_ball hle hx)⟩)
      (fun t h => (hs t (hPS h)).2.2) (by
        intro l m i
        obtain ⟨ho,hh⟩ := hj l m i
        refine ⟨?_,hh.mono (fun _ hz => ⟨hPS hz.1,hz.2⟩)⟩
        change IsOpen (({z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ Pt ∧
          AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 l m z.2) i}))
        have heq : {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ Pt ∧
            AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 l m z.2) i} =
            Prod.fst ⁻¹' Pt ∩ {z | z.1 ∈ W ×ˢ ball (0 : MPt) δ ∧
              AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 l m z.2) i} :=
          Set.ext fun _ => ⟨fun h => ⟨h.1,hPS h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
        rw [heq]
        exact (hPt.preimage continuous_fst).inter ho)
  obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hsp := tracedRootedSourceOverlapSpec src a ha u v
  have hop := fun (s : F) (h : s ∈ A) =>
    quant a u v B D ha hNorm.1 hTc hsp s.1 s.2 ⟨(hWN (hAW h)).2,(hWN (hAW h)).1⟩
      (C s) (by rw [(hC _ (hAW h)).2.2.1]; exact hchart)
      (hC _ (hAW h)).2.2.2.2.1 (hC _ (hAW h)).2.2.2.2.2.2.1
      (by
        obtain ⟨_,_,_,hO,_,_,_,_,_,_,_,hh,_⟩ := hC _ (hAW h)
        rw [hO]; exact hh)
      (by
        obtain ⟨_,_,_,hO,_,_,_,_,_,_,_,_,hh,_⟩ := hC _ (hAW h)
        rw [hO]; exact hh)
      n ref (Z s) B₀ (frame s)
      (by
        obtain ⟨_,_,_,_,he,_⟩ := hZ s h
        rw [he,(hC _ (hAW h)).2.2.1]
        exact fun j => (hcell j).2.1)
      (by
        obtain ⟨_,_,_,_,_,he,_⟩ := hZ s h
        intro i j
        rw [he]
        exact fun _ y => y.1)
      (by obtain ⟨_,_,_,_,_,_,he,_⟩ := hZ s h; exact he)
      (by obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ := hZ s h; exact he)
      (fun i x q hx => hf s x ⟨h,hx⟩ i q)
      (fun x i j q hx => hft s x ⟨h,hx⟩ i j q)
      r (fun j x => Y (ref j) (s,x))
      (by obtain ⟨_,_,ho,_⟩ := hZ s h; exact ho)
      (by obtain ⟨_,_,_,ho,_⟩ := hZ s h; exact ho)
      (ball_mem_nhds _ hd) isOpen_ball hr
      (by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hZ s h; exact hh)
      (by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hZ s h; exact hh)
      (by
        obtain ⟨_,_,_,_,he,_⟩ := hZ s h
        rw [he]
        exact fun x hx => hvis (s,x) ⟨h,hx⟩)
      (by
        obtain ⟨_,_,_,_,he,_⟩ := hZ s h
        rw [he]
        exact hstraight s h)
  classical
  obtain ⟨s₀,hs₀⟩ := hMne
  let inst : Nonempty (IndependentOperatorTuple (Fin n)) :=
    ⟨Classical.choose (hop s₀ (hMA hs₀))⟩
  have hop₁ := hop
  choose! Op hsOp using hop₁
  refine ⟨A,d,r,V,L,C,Y,n,ref,U,K,Z,frame,Op,hao,hMA,hAW.trans hWN,hd,hr,hcover,
    hcell,?_,?_,hclock,hZ,hvis,hjoint,hframe,hsOp⟩
  · exact fun i j => ⟨(hL i j).1,(hL i j).2.2.2⟩
  intro s h
  obtain ⟨ha',hd',hu,ho,hφ,hα,hc,hd₁,he,hβ,hg,_⟩ := hC s (hAW h)
  exact ⟨ha',hd',hu,ho,hφ,hα,hc,hd₁,he,hβ,hg⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
