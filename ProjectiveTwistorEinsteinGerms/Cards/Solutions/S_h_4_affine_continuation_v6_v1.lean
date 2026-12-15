module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_affine_continuation_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_atlas_hol_at_same_original_label_v1
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Metric
open scoped Topology

-- The atlas gives complex differentiability at each point. On each
-- complex line this suffices for the analytic identity theorem.
private theorem acLine {f g : P9Pt → P9Pt} {y : P9Pt} {G : Set P9Pt}
    (hy : y ∈ closure G)
    (near : ∀ᶠ x in 𝓝 y, DifferentiableAt ℂ f x ∧ DifferentiableAt ℂ g x ∧
      (x ∈ G → f =ᶠ[𝓝 x] g)) :
    f =ᶠ[𝓝 y] g := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp near
  have hr' : 0 < r / 8 := by linarith
  obtain ⟨t,ht,htG⟩ := mem_closure_iff_nhds.mp hy _ (ball_mem_nhds y hr')
  change dist t y < r / 8 at ht
  have ht' : t ∈ ball y r := mem_ball.mpr (by linarith)
  have he := (hball t ht').2.2 htG
  filter_upwards [ball_mem_nhds y hr'] with x hx
  change dist x y < r / 8 at hx
  let L : ℂ → P9Pt := fun z => t + z • (x - t)
  have hd : Differentiable ℂ L :=
    (differentiable_const t).add (differentiable_id.smul_const (x - t))
  have hL : MapsTo L (ball 0 2) (ball y r) := by
    intro z hz
    have hz' : ‖z‖ < 2 := by simpa only [mem_ball,dist_zero_right] using hz
    have hl : dist (L z) t = ‖z‖ * dist x t := by
      rw [dist_eq_norm,dist_eq_norm]
      simp only [L,add_sub_cancel_left,norm_smul]
    have h1 := mul_le_mul_of_nonneg_right hz'.le (dist_nonneg (x := x) (y := t))
    have h2 := dist_triangle x y t
    rw [dist_comm y t] at h2
    apply mem_ball.mpr
    linarith only [hl,h1,h2,dist_triangle (L z) t y,hx,ht,hr]
  have df : DifferentiableOn ℂ (f ∘ L) (ball 0 2) :=
    fun z hz => ((hball _ (hL hz)).1.comp z (hd z)).differentiableWithinAt
  have dg : DifferentiableOn ℂ (g ∘ L) (ball 0 2) :=
    fun z hz => ((hball _ (hL hz)).2.1.comp z (hd z)).differentiableWithinAt
  have h0 : Tendsto L (𝓝 0) (𝓝 t) := by
    have hZ : L 0 = t := by simp [L]
    exact hZ ▸ (show Tendsto L (𝓝 0) (𝓝 (L 0)) from (hd 0).continuousAt)
  have hcomp : f ∘ L =ᶠ[𝓝 0] g ∘ L := h0.eventually he
  have hone : (1 : ℂ) ∈ ball 0 2 := by
    rw [mem_ball,dist_zero_right,norm_one]
    exact one_lt_two
  have eq := (df.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (dg.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 2).isPreconnected
    (mem_ball_self zero_lt_two) hcomp hone
  have hOne : L 1 = x := by simp [L,add_comm t]
  simpa only [Function.comp_apply,hOne] using eq

variable {ι κ : Type}

-- Use a representative k inside the comparison domain. Respect for
-- equivalent representatives makes this a test for the whole graph.
private theorem acRepresentative (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    {C : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} {i k : ι} {j : κ} {x z : P9Pt}
    (hs : IsHoloAtlas 5 C.U C.O C.phi) (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (m : IsAtlasMapOn C.O C.phi T.O T.phi h.Vsrc h.f)
    (hx : x ∈ C.O i k) (hv : C.phi i k x ∈ h.Vsrc k)
    (hm : AtlasMapsTo C.O C.phi T.O T.phi h.Vsrc h.f (i,x) (j,z)) :
    AtlasSame T.O T.phi (h.f (k,C.phi i k x)) (j,z) := by
  obtain ⟨p,hp,hvp,hz⟩ := hm
  have hax : AtlasSame C.O C.phi (i,x) (k,C.phi i k x) := ⟨hx,rfl⟩
  exact tr ht (m.1 _ p hv hvp (tr hs (sym hs hax) hp)) hz

-- The image read at the center may have label l unrelated to j.
-- Closedness of the transition graph identifies it with (j, Φ y).
private theorem acCenter (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    {T : CalibratedAffineTuple κ} {j l : κ} {y : P9Pt}
    {F : P9Pt → κ × P9Pt} {Φ : P9Pt → P9Pt} {G : Set P9Pt}
    (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (hy : y ∈ closure G)
    (hc : ContinuousAt (fun x => atlasCoord T.phi (F x) l) y)
    (ha : ContinuousAt Φ y) (hj : Φ y ∈ T.U j)
    (near : ∀ᶠ x in 𝓝 y, AtlasInChart T.O (F x) l ∧
      (x ∈ G → AtlasSame T.O T.phi (F x) (j,Φ x))) :
    AtlasSame T.O T.phi (F y) (j,Φ y) := by
  let b := fun x => atlasCoord T.phi (F x) l
  have hyl : AtlasSame T.O T.phi (F y) (l,b y) := ⟨near.self_of_nhds.1,rfl⟩
  have hu : b y ∈ T.U l := (ht.2.1 l _).2 (ht.2.2.2.2.1 _ l hyl.1)
  obtain ⟨W,hW,wo,yW⟩ := _root_.eventually_nhds_iff.mp near
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_seq_limit.mp (wo.closure_inter ⟨hy,yW⟩)
  have he (n : ℕ) : AtlasSame T.O T.phi (l,b (s n)) (j,Φ (s n)) := by
    have hh := hW (s n) (hs n).2
    have hl : AtlasSame T.O T.phi (F (s n)) (l,b (s n)) := ⟨hh.1,rfl⟩
    exact tr ht (sym ht hl) (hh.2 (hs n).1)
  apply tr ht hyl
  refine ht.2.2.2.2.2.2.2 l j (b y) hu (Φ y) hj
    ⟨fun n => b (s n),fun n => (he n).1,hc.tendsto.comp hs',?_⟩
  exact (ha.tendsto.comp hs').congr' (Eventually.of_forall fun n => (he n).2.symm)

/-- Propagate the graph germ. At each limit point use the closed
transition graph first, then change the target label throughout a
neighborhood and apply uniqueness on complex lines. -/
theorem S_h_4_affine_continuation_v6_v1 (sym : T_holo_atlas_same_symm)
    (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1) :
    T_h_4_affine_continuation_v6 := by
  intro ι κ C T h i j Φ V K hh hs ht hV _ hΦ hj hKV hK hIn hInit
  obtain ⟨y₀,hy₀,h₀⟩ := hInit
  obtain ⟨_,_,_,vs,_,m,_⟩ := hh
  let P := fun x : P9Pt => AtlasMapsTo C.O C.phi T.O T.phi h.Vsrc h.f (i,x) (j,Φ x)
  let G := {y | ∀ᶠ x in 𝓝 y, P x}
  suffices closed : closure G ∩ K ⊆ G from
    fun _ hy => hK.subset_of_closure_inter_subset
      (show IsOpen G from isOpen_setOfPred_eventually_nhds) ⟨y₀,hy₀,h₀⟩ closed hy
  rintro y ⟨hy,hyK⟩
  have hyV := hKV hyK
  obtain ⟨⟨k,z⟩,⟨ho,he⟩,hz⟩ := hIn y hyK
  change C.phi i k y = z at he
  subst z
  let a := C.phi i k
  let F := fun x => h.f (k,a x)
  let read := fun (l : κ) (z : P9Pt) => atlasCoord T.phi (h.f (k,z)) l
  have da : ∀ x ∈ C.O i k, DifferentiableAt ℂ a x :=
    fun _ hx => (hs.2.2.2.1 i k).differentiableAt ((hs.2.1 i k).1.mem_nhds hx)
  have ca := (da y ho).continuousAt
  have src : ∀ᶠ x in 𝓝 y, x ∈ C.O i k ∧ a x ∈ h.Vsrc k :=
    (show ∀ᶠ x in 𝓝 y, x ∈ C.O i k from (hs.2.1 i k).1.mem_nhds ho).and
      (ca.preimage_mem_nhds ((vs.1 k).1.mem_nhds hz))
  have rep : ∀ᶠ x in 𝓝 y, P x → AtlasSame T.O T.phi (F x) (j,Φ x) :=
    src.mono fun _ hx => acRepresentative sym tr (h := h) hs ht m hx.1 hx.2
  obtain ⟨l,hl⟩ := m.2 (k,a y) hz
  have dl : DifferentiableAt ℂ (read l) (a y) := hl.2
  have yl : ∀ᶠ x in 𝓝 y, AtlasInChart T.O (F x) l := ca.eventually hl.1
  have same : AtlasSame T.O T.phi (F y) (j,Φ y) := by
    apply acCenter sym tr (l := l) ht hy (dl.continuousAt.comp ca)
      (hΦ y hyV).continuousAt (hj hyV)
    filter_upwards [yl,rep] with x hx hr
    refine ⟨hx,fun hG => hr ?_⟩
    exact (show ∀ᶠ u in 𝓝 x, P u from hG).self_of_nhds
  have yj : ∀ᶠ x in 𝓝 y, AtlasInChart T.O (F x) j :=
    ca.eventually (changeLabel T.U T.O T.phi (fun z => h.f (k,z)) (a y) l j
      ht hl same.1).1
  let f := read j ∘ a
  have localEq : ∀ᶠ x in 𝓝 y, P x → f x = Φ x :=
    rep.mono fun _ hr hx => (hr hx).2
  have eq : f =ᶠ[𝓝 y] Φ := by
    apply acLine hy
    filter_upwards [src,yj,hV.mem_nhds hyV,eventually_eventually_nhds.mpr localEq]
      with x hx hxj hxV hnear
    obtain ⟨l',hl'⟩ := m.2 (k,a x) hx.2
    have dr : DifferentiableAt ℂ (read j) (a x) :=
      (changeLabel T.U T.O T.phi (fun z => h.f (k,z)) (a x) l' j ht hl' hxj).2
    refine ⟨dr.comp x (da x hx.1),(hΦ x hxV).differentiableAt,?_⟩
    intro hxG
    have hPx : ∀ᶠ u in 𝓝 x, P u := hxG
    exact (hnear.and hPx).mono fun _ hu => hu.1 hu.2
  change ∀ᶠ x in 𝓝 y, P x
  filter_upwards [src,yj,eq] with x hx hxj heq
  exact ⟨(k,a x),⟨hx.1,rfl⟩,hx.2,hxj,heq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
