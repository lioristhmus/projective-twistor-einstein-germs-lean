module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_transverse_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Topology

private theorem angular_same_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  refine ⟨?_,?_⟩
  · rw [← he]
    exact ha.2.2.2.2.1 _ _ hm
  · rw [← he]
    exact ha.2.2.2.2.2.1 _ _ _ hm

private theorem angular_same_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r} (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

private theorem angular_normal (a : Bool) (z : ℂ) :
    P1Same a z (p1Normal a z).1 (p1Normal a z).2 ∧ ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl,rfl⟩,h⟩
  · have hz : z ≠ 0 := fun hz => h (by simp [hz])
    refine ⟨Or.inr ⟨by change a ≠ !a; cases a <;> decide,hz,rfl⟩,?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp h).le

private def angular_rechart (a b : Bool) (z : ℂ) : ℂ := if a = b then z else z⁻¹

private theorem angular_rechart_spec {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    angular_rechart a b z = w ∧ ContinuousAt (angular_rechart a b) z ∧
      ∀ᶠ v in 𝓝 z, P1Same a v b (angular_rechart a b v) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hab,hz,rfl⟩
  · refine ⟨by simp [angular_rechart], ?_, ?_⟩
    · have he : angular_rechart a a = (id : ℂ → ℂ) := by
        funext v
        simp [angular_rechart]
      rw [he]
      exact continuousAt_id
    · exact Eventually.of_forall fun v => Or.inl ⟨rfl, by simp [angular_rechart]⟩
  · refine ⟨by simp [angular_rechart,hab], ?_, ?_⟩
    · have he : angular_rechart a b = (id : ℂ → ℂ)⁻¹ := by
        funext v
        simp [angular_rechart,hab]
      rw [he]
      exact continuousAt_id.inv₀ hz
    · have he : ∀ᶠ v in 𝓝 z, v ≠ (0 : ℂ) := isOpen_ne.mem_nhds hz
      exact he.mono fun v hv => Or.inr ⟨hab,hv,by simp [angular_rechart,hab]⟩

private theorem angular_keep_chart (hSep : T_4_3_atlas_separation)
    {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (N : Set MPt) {x : MPt} (hN : N ∈ 𝓝 x)
    (hHol : ∀ v ∈ N, ∀ a b z, ∃ i, IsAtlasHolAt O φ (fun t : MPt × (ℂ × ℂ) =>
      Q t.1 a b t.2) (v,z) i)
    (hCmp : ∀ v ∈ N, IsSkyChartCompatible O φ (Q v))
    (hEmb : IsSkyEmbedding O φ (Q x))
    {a b : Bool} {z : ℂ × ℂ} {j : ι} {y : Fin 5 → ℂ}
    (hCenter : AtlasSame O φ (Q x a b z) (j,y))
    (D : Set (MPt × (ℂ × ℂ))) (hD : D ∈ 𝓝 (x,z)) :
    ∀ᶠ p : MPt × (Fin 5 → ℂ) in 𝓝 (x,y),
      (∃ a' b' z', AtlasSame O φ (Q p.1 a' b' z') (j,p.2)) →
      ∃ w, (p.1,w) ∈ D ∧ AtlasSame O φ (Q p.1 a b w) (j,p.2) := by
  let K := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hxN := mem_of_mem_nhds hN
  have hyU : y ∈ U j := (ha.2.1 j _).2 (angular_same_symm ha hCenter).1
  have hId : IsAtlasHolAt O φ (fun v : (Fin 5 → ℂ) => (j,v)) y j := by
    have hU : ∀ᶠ v in 𝓝 y, v ∈ U j := (ha.1 j).mem_nhds hyU
    have hIdEq : (fun v => atlasCoord φ (j,v) j) =ᶠ[𝓝 y] (id : (Fin 5 → ℂ) → _) :=
      hU.mono fun v hv => (ha.2.2.1 j).2 v hv
    exact ⟨hU.mono (fun v hv => by simpa only [AtlasInChart,(ha.2.2.1 j).1] using hv),
      differentiableAt_id.congr_of_eventuallyEq hIdEq⟩
  let P := fun (d : Bool × Bool) (p : MPt × (Fin 5 → ℂ)) (w : ℂ × ℂ) =>
    AtlasSame O φ (Q p.1 d.1 d.2 w) (j,p.2) →
      ∃ w', (p.1,w') ∈ D ∧ AtlasSame O φ (Q p.1 a b w') (j,p.2)
  have hAll (d : Bool × Bool) : ∀ᶠ p in 𝓝 (x,y), ∀ w ∈ K, P d p w := by
    apply hK.eventually_forall_of_forall_eventually
    intro w _
    by_cases h : AtlasSame O φ (Q x d.1 d.2 w) (j,y)
    · have he := hEmb.1 d.1 d.2 w a b z (angular_same_trans ha h (angular_same_symm ha hCenter))
      obtain ⟨hre1,hc1,he1⟩ := angular_rechart_spec he.1
      obtain ⟨hre2,hc2,he2⟩ := angular_rechart_spec he.2
      let re := fun v : ℂ × ℂ => (angular_rechart d.1 a v.1, angular_rechart d.2 b v.2)
      have hr : re w = z := Prod.ext hre1 hre2
      have hc : ContinuousAt re w :=
        (hc1.comp continuous_fst.continuousAt).prodMk (hc2.comp continuous_snd.continuousAt)
      have hsnd : ContinuousAt (Prod.snd : (MPt × (Fin 5 → ℂ)) × (ℂ × ℂ) → ℂ × ℂ)
          ((x,y),w) := continuous_snd.continuousAt
      have hf : ContinuousAt (fun t : (MPt × (Fin 5 → ℂ)) × (ℂ × ℂ) => (t.1.1,re t.2)) ((x,y),w) :=
        continuous_fst.fst.continuousAt.prodMk (hc.comp' hsnd)
      have hDF := hf.tendsto.eventually (show D ∈ 𝓝 (x,re w) by rwa [hr])
      have hnF := (continuous_fst.continuousAt.comp continuous_fst.continuousAt
        (x := ((x,y),w))).tendsto.eventually hN
      have h1 := (continuous_fst.continuousAt.comp continuous_snd.continuousAt
        (x := ((x,y),w))).tendsto.eventually he1
      have h2 := (continuous_snd.continuousAt.comp continuous_snd.continuousAt
        (x := ((x,y),w))).tendsto.eventually he2
      filter_upwards [hDF,hnF,h1,h2] with t ht hn h₁ h₂ htEq
      have hrEq := hCmp _ hn d.1 d.2 t.2 a b (re t.2) ⟨h₁,h₂⟩
      exact ⟨re t.2,ht,angular_same_trans ha (angular_same_symm ha hrEq) htEq⟩
    · obtain ⟨i,hi⟩ := hHol x hxN d.1 d.2 w
      have hSepHere := hSep (MPt × (ℂ × ℂ)) (Fin 5 → ℂ) ι 5 U O φ ha
        (fun t => Q t.1 d.1 d.2 t.2) (fun v => (j,v)) (x,w) y i j hi hId h
      have hPerm : Continuous (fun t : (MPt × (Fin 5 → ℂ)) × (ℂ × ℂ) => ((t.1.1,t.2),t.1.2)) :=
        (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
      exact (hPerm.continuousAt.tendsto.eventually hSepHere).mono fun _ ht hEq => (ht hEq).elim
  have haAll : ∀ᶠ p : MPt × (Fin 5 → ℂ) in 𝓝 (x,y), ∀ d, ∀ w ∈ K, P d p w :=
    eventually_all.mpr hAll
  have hn : ∀ᶠ p : MPt × (Fin 5 → ℂ) in 𝓝 (x,y), p.1 ∈ N :=
    continuous_fst.continuousAt.tendsto.eventually hN
  filter_upwards [haAll,hn] with p hp hpN hExist
  obtain ⟨a',b',w,hw⟩ := hExist
  have h1 := angular_normal a' w.1
  have h2 := angular_normal b' w.2
  have hwK : skyCoord a' b' w ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr h1.2,mem_closedBall_zero_iff.mpr h2.2⟩
  have he := hCmp _ hpN a' b' w (skyChart a' b' w).1 (skyChart a' b' w).2
    (skyCoord a' b' w) ⟨h1.1,h2.1⟩
  exact hp _ _ hwK (angular_same_trans ha (angular_same_symm ha he) hw)

/-- Choose a transverse incidence chart. Compactness localizes every nearby witness to
its source, where the inverse has the claimed angular component. -/
theorem S_4_3_incidence_angular_lift_v1
    (hTrans : T_4_3_incidence_transverse_chart) (hSep : T_4_3_atlas_separation) :
    T_4_3_incidence_angular_lift := by
  classical
  intro ι U O φ α c Q hInc
  have hHolN : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
      ∃ i, IsAtlasHolAt O φ (fun s : MPt × (ℂ × ℂ) => Q s.1 a b s.2) (x,z) i := by
    obtain ⟨W,hW,hAtlas⟩ := hInc.2.2.1
    exact (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W from hW).mono fun x hx a b z =>
      hAtlas a b (x,z) ⟨hx,mem_univ z⟩
  obtain ⟨N',hN',hN'open,hN'0⟩ := _root_.eventually_nhds_iff.mp (hHolN.and hInc.2.2.2)
  have hN'_event : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ N' := hN'open.mem_nhds hN'0
  filter_upwards [hN'_event,hTrans ι U O φ α c Q hInc] with x hx hTr a b z j hj
  let y := atlasCoord φ (Q x a b z) j
  have hCenter : AtlasSame O φ (Q x a b z) (j,y) := ⟨hj,rfl⟩
  obtain ⟨k,hk,⟨p,hp⟩,hInv⟩ := hTr a b z
  obtain ⟨e,hxe,he,_,hDiffInv⟩ := hInv p hp
  let q := fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) k
  have hcK : AtlasSame O φ (Q x a b z) (k,q (x,z)) := ⟨hk.self_of_nhds,rfl⟩
  have hjk := angular_same_trans hInc.1 (angular_same_symm hInc.1 hCenter) hcK
  have hφ : DifferentiableAt ℂ (φ j k) y :=
    (hInc.1.2.2.2.1 j k _ hjk.1).differentiableAt ((hInc.1.2.1 j k).1.mem_nhds hjk.1)
  let R := fun t : MPt × (Fin 5 → ℂ) => (φ j k t.2,t.1 p)
  have hR : R (x,y) = (q (x,z),x p) := Prod.ext hjk.2 rfl
  have hcCoord : DifferentiableAt ℂ (fun t : MPt × (Fin 5 → ℂ) => t.1 p) (x,y) :=
    ((ContinuousLinearMap.proj p : MPt →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ MPt (Fin 5 → ℂ))).differentiableAt
  have hDiffR : DifferentiableAt ℂ R (x,y) :=
    (hφ.comp (x,y) differentiableAt_snd).prodMk hcCoord
  let L := fun t => (e.symm (R t)).2
  have hL0 : L (x,y) = z := by
    change (e.symm (R (x,y))).2 = z
    rw [hR,← he (x,z), e.left_inv hxe]
  have hDInv : DifferentiableAt ℂ e.symm (R (x,y)) := by
    rw [hR]
    exact hDiffInv.differentiableAt (by norm_num)
  have hL : DifferentiableAt ℂ L (x,y) :=
    differentiableAt_snd.comp _ (hDInv.comp _ hDiffR)
  refine ⟨L,hL0,hL,?_⟩
  have hD : e.source ∈ 𝓝 (x,z) := e.open_source.mem_nhds hxe
  have hKeep := angular_keep_chart hSep hInc.1 Q N' (hN'open.mem_nhds hx)
    (fun v hv => (hN' v hv).1) (fun v hv => (hN' v hv).2.1) (hN' x hx).2.2.1 hCenter e.source hD
  have hJ : ∀ᶠ t : MPt × (Fin 5 → ℂ) in 𝓝 (x,y), t.2 ∈ O j k :=
    continuous_snd.continuousAt.tendsto.eventually ((hInc.1.2.1 j k).1.mem_nhds hjk.1)
  filter_upwards [hKeep,hJ] with t ht hj' hExist
  obtain ⟨w,hw,hwEq⟩ := ht hExist
  have hq := angular_same_trans hInc.1 hwEq
    (show AtlasSame O φ (j,t.2) (k,φ j k t.2) from ⟨hj',rfl⟩)
  have hr : e (t.1,w) = R t := by rw [he]; exact Prod.ext hq.2 rfl
  have hLw : L t = w := by change (e.symm (R t)).2 = w; rw [← hr,e.left_inv hw]
  rwa [hLw]

end ProjectiveTwistorEinsteinGerms.Cards
