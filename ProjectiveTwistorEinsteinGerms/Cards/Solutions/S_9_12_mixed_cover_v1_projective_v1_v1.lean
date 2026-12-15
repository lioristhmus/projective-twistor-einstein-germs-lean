module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_affine_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_action_v1_projective_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 5500
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

private lemma mixedCoverMinimum {ι : Type} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 < w i) : ∃ b > 0, ∀ i ∈ t, b ≤ w i := by
  by_cases h : t.Nonempty
  · obtain ⟨i,hi,hmin⟩ := t.exists_min_image w h
    exact ⟨w i,hw i hi,hmin⟩
  · exact ⟨1,one_pos,fun i hi => (h ⟨i,hi⟩).elim⟩

-- Use a closed subcover in the original hit-chart labels. Only after
-- the chart has been fixed do we ask which angles represent a given ray.
private lemma mixedCoverShrink {A ι : Type} [MetricSpace A] {K : Set A}
    (hk : IsCompact K) (center : ι → A) (δ : ι → ℝ)
    (h : K ⊆ ⋃ i, ball (center i) (δ i)) :
    ∃ b > 0, K ⊆ ⋃ i, K ∩ closedBall (center i) (δ i - b) := by
  let W := fun r : {r : ℝ // 0 < r} => ⋃ i, ball (center i) (δ i - r.val)
  have big : K ⊆ ⋃ r, W r := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
    obtain ⟨r,hr,hr'⟩ := exists_between (sub_pos.mpr (mem_ball.mp hi))
    refine mem_iUnion.mpr ⟨⟨r,hr⟩,mem_iUnion.mpr ⟨i,mem_ball.mpr ?_⟩⟩
    exact lt_sub_comm.mp hr'
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover W (fun _ => isOpen_iUnion fun _ => isOpen_ball) big
  obtain ⟨b,hb,hle⟩ := mixedCoverMinimum t Subtype.val (fun i _ => i.property)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨r,hr,hx'⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  exact mem_iUnion.mpr ⟨i,hx,mem_closedBall.mpr
    ((mem_ball.mp hi).le.trans (sub_le_sub_left (hle r hr) _))⟩

private lemma mixedCoverModel (z : P9Pt) (hz : CompactModelSky z) :
    (![0,0,z 2,0,z 4] : P9Pt) = z := by
  have h : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := hz.1
  funext j
  fin_cases j
  · exact h.1.symm
  · exact h.2.1.symm
  · rfl
  · exact h.2.2.symm
  · rfl

private lemma mixedCoverCompact : IsCompact {z : P9Pt | CompactModelSky z} := by
  let Z := fun x : ℂ × ℂ => (![0,0,x.1,0,x.2] : P9Pt)
  have hc : Continuous Z := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
  let C := closedBall (0 : ℂ) 1
  have he : {z : P9Pt | CompactModelSky z} = Z '' (C ×ˢ C) := by
    ext z
    constructor
    · intro hz
      change CompactModelSky z at hz
      refine ⟨(z 2,z 4),⟨?_,?_⟩,mixedCoverModel z hz⟩
      · simpa only [C,mem_closedBall,dist_zero_right] using hz.2.1
      · simpa only [C,mem_closedBall,dist_zero_right] using hz.2.2
    · rintro ⟨x,hx,rfl⟩
      change CompactModelSky (Z x)
      refine ⟨⟨rfl,rfl,rfl⟩,?_,?_⟩
      · change ‖x.1‖ ≤ 1
        simpa only [C,mem_closedBall,dist_zero_right] using hx.1
      · change ‖x.2‖ ≤ 1
        simpa only [C,mem_closedBall,dist_zero_right] using hx.2
  rw [he]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hc

private lemma mixedCoverHit (P : GenerationPresentation) (c : Bool × Bool) (w : P9Pt)
    (h : hitBase c w = 0) (h₃ : ‖w 3‖ ≤ 1) (h₄ : ‖w 4‖ ≤ 1) :
    ∃ I z, CompactModelSky z ∧ P.physicalChart I = c ∧ generationFlatToPhysical z = w := by
  have ho (a : Bool) : p1Other a ≠ p1Hat a := by
    cases a <;> decide
  have h₀ : w 0 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Other c.1,p1Hat c.2)
  have h₁ : w 1 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Hat c.1,p1Other c.2)
  have h₂ : w 2 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Other c.1,p1Other c.2)
  refine ⟨P.physicalChart.symm c,![0,0,-w 3,0,-w 4],⟨⟨rfl,rfl,rfl⟩,?_,?_⟩,
    P.physicalChart.apply_symm_apply c,?_⟩
  · exact (norm_neg (w 3)).le.trans h₃
  · exact (norm_neg (w 4)).le.trans h₄
  · funext j
    fin_cases j <;> simp [generationFlatToPhysical,h₀,h₁,h₂]

-- Choose the small balls after *all* their data are available, including
-- the neighbourhoods of the moving module. Halves cover by compactness.
private lemma mixedCoverFinite {A ι : Type} [MetricSpace A] [Fintype ι]
    (K : ι → Set A) (hc : ∀ i, IsCompact (K i))
    (patch : ι → K5Chart → A → P9Pt → ℝ → Prop)
    (h : ∀ i I, ∀ s ∈ K i, ∀ z, CompactModelSky z → ∃ w > 0, patch i I s z w) :
    ∃ margin > 0, ∀ i I, ∃ (centers : Finset (A × P9Pt)) (radius : A × P9Pt → ℝ),
      (∀ x ∈ centers, x.1 ∈ K i ∧ CompactModelSky x.2 ∧ 0 < radius x ∧
        ∃ width, radius x + margin ≤ width ∧ patch i I x.1 x.2 width) ∧
      ∀ s ∈ K i, ∀ z, CompactModelSky z →
        ∃ x ∈ centers, s ∈ ball x.1 (radius x) ∧ z ∈ ball x.2 (radius x) := by
  classical
  let Y := fun i => K i ×ˢ {z | CompactModelSky z}
  have localWidth (j : ι × K5Chart) (x : A × P9Pt) :
      ∃ w > 0, (x ∈ Y j.1 → patch j.1 j.2 x.1 x.2 w) := by
    by_cases hx : x ∈ Y j.1
    · obtain ⟨w,hw,hw'⟩ := h j.1 j.2 x.1 hx.1 x.2 hx.2
      exact ⟨w,hw,fun _ => hw'⟩
    · exact ⟨1,one_pos,fun h' => (hx h').elim⟩
  choose w hw hp using localWidth
  let radius := fun j x => w j x / 2
  have hr (j x) : 0 < radius j x := half_pos (hw j x)
  let window := fun j (x : A × P9Pt) => ball x.1 (radius j x) ×ˢ ball x.2 (radius j x)
  have row (j : ι × K5Chart) :
      ∃ t : Finset (A × P9Pt), (∀ x ∈ t, x ∈ Y j.1) ∧ Y j.1 ⊆ ⋃ x ∈ t, window j x := by
    have hY := (hc j.1).prod mixedCoverCompact
    obtain ⟨t,ht,htf,hcov⟩ := hY.elim_finite_subcover_image (b := Y j.1) (c := window j)
      (fun _ _ => isOpen_ball.prod isOpen_ball) (fun x hx => mem_iUnion₂.mpr
        ⟨x,hx,mem_ball_self (hr j x),mem_ball_self (hr j x)⟩)
    refine ⟨htf.toFinset,fun x hx => ht (htf.mem_toFinset.mp hx),?_⟩
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨y,htf.mem_toFinset.mpr hy,hxy⟩
  choose t ht hcvr using row
  choose gap hg hg' using fun j => mixedCoverMinimum (t j) (radius j) (fun x _ => hr j x)
  obtain ⟨margin,hm,hsmall⟩ := mixedCoverMinimum Finset.univ gap (fun j _ => hg j)
  refine ⟨margin,hm,?_⟩
  intro i I
  let j := (i,I)
  refine ⟨t j,radius j,?_,?_⟩
  · intro x hx
    have hy := ht j x hx
    refine ⟨hy.1,hy.2,hr j x,w j x,?_,hp j x hy⟩
    exact (add_le_add_right ((hsmall j (Finset.mem_univ _)).trans (hg' j x hx)) _).trans
      (le_of_eq (add_halves (w j x)))
  · intro s hs z hz
    obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp (hcvr j (show (s,z) ∈ Y j.1 from ⟨hs,hz⟩))
    exact ⟨x,hx,hxz.1,hxz.2⟩

-- The angular projection depends on z. The new angular read depends on
-- both s and this projection. Take one width for all three open tests.
private lemma mixedCoverBox {A : Type} [MetricSpace A]
    {s₀ : A} {z₀ : P9Pt} {η : ℝ} {Δ Γ V : Set A} {U Y : Set H3ModQ}
    {u : P9Pt → H3ModQ} {q : A × H3ModQ → H3ModQ}
    (hη : 0 < η) (hd : Δ ∈ 𝓝 s₀) (hg : Γ ∈ 𝓝 s₀) (hv : V ∈ 𝓝 s₀)
    (hu : U ∈ 𝓝 (u z₀)) (hy : Y ∈ 𝓝 (q (s₀,u z₀)))
    (cu : Continuous u) (cq : ContinuousAt q (s₀,u z₀)) :
    ∃ width > 0, width ≤ η ∧ ball s₀ width ⊆ Δ ∧ MapsTo u (ball z₀ width) U ∧
      ball s₀ width ⊆ V ∧ ball s₀ width ⊆ Γ ∧
      ∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, q (s,u z) ∈ Y := by
  let R := fun x : A × P9Pt => (x.1,u x.2)
  have cR : Continuous R := continuous_fst.prodMk (cu.comp continuous_snd)
  have box : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀),
      x.1 ∈ Δ ∧ x.1 ∈ Γ ∧ x.1 ∈ V ∧ u x.2 ∈ U ∧ q (R x) ∈ Y := by
    have hs : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), x.1 ∈ Δ ∩ (Γ ∩ V) :=
      continuousAt_fst.preimage_mem_nhds (inter_mem hd (inter_mem hg hv))
    have hz : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), u x.2 ∈ U :=
      (cu.comp continuous_snd).continuousAt.preimage_mem_nhds hu
    have hpre : q ⁻¹' Y ∈ 𝓝 (R (s₀,z₀)) := cq.preimage_mem_nhds hy
    have hq : R ⁻¹' (q ⁻¹' Y) ∈ 𝓝 (s₀,z₀) :=
      (show ContinuousAt R (s₀,z₀) from cR.continuousAt).preimage_mem_nhds hpre
    filter_upwards [hs,hz,hq] with x a b c
    exact ⟨a.1,a.2.1,a.2.2,b,c⟩
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff.mp box
  let w := min η r
  have hw : 0 < w := lt_min hη hr
  have good (s) (hs : s ∈ ball s₀ w) (z) (hz : z ∈ ball z₀ w) :=
    hbox (y := (s,z)) (by
      rw [Prod.dist_eq]
      exact (max_lt (mem_ball.mp hs) (mem_ball.mp hz)).trans_le (min_le_right _ _))
  refine ⟨w,hw,min_le_left _ _,fun s hs => (good s hs _ (mem_ball_self hw)).1,
    fun z hz => (good _ (mem_ball_self hw) z hz).2.2.2.1,
    fun s hs => (good s hs _ (mem_ball_self hw)).2.2.1,
    fun s hs => (good s hs _ (mem_ball_self hw)).2.1,?_⟩
  exact fun s hs z hz => (good s hs z hz).2.2.2.2

/-- Use the same chart first for the original angular read and then for
the generated contact map. Localize its inverse at the calibrated height
and choose the moving module there. Only then take buffered subcovers. -/
theorem S_9_12_mixed_cover_v1_projective_v1_v1 (mark : T_9_12_mixed_mark_v1_projective_v1)
    (parent : T_9_12_mixed_affine_parent_v1) (action : T_9_12_mixed_action_v1_projective_v1) :
    T_9_12_mixed_cover_v1_projective_v1 := by
  classical
  intro k ι V₁ E₁ U₁ C₁ α β _ _ _ _ _ _ _ a Tin Rrad D₁ L₁ O sites F hsep
    Ω r d s w G N₀ E₀ φ ψ₀ hsky m P a_gen W B ℓ ℓMax K' Cc Tb Tin' e
    ha hP hw hW hB Param K Q J₀ p D S Y E ψ agrees ready₀ domain hdom hK hready
  obtain ⟨P₁,Ω',r',ρ₀,R,T,A,γ,hwindows⟩ := hsky.2
  have ha₀ := hwindows.2.2.2.2
  have hr₀ := ha₀.2.2.2.2.2.2.2.2.2
  have heq := hr₀.2.2.2.2.1
  obtain ⟨n,center,δ,r_e,H,τH,b,hcharts⟩ := hr₀.2.2.2.2.2.2.2
  refine ⟨Ω',R,T,A,γ,n,center,δ,r_e,H,τH,b,?_⟩
  intro u model patch
  have hits (i : Fin n) := (hcharts.2.2 i).2.2
  have hφ (i : Fin n) (s) (hs : s ∈ ball (center i) (δ i)) : φ (s,0) = 0 := by
    have hn := hsky.1.2.2.2.2.2.2.2.2.2.2 s (ha₀.2.2.1 ((hits i).2.1 hs))
    exact hn.2.2.1.2.2.2.1
  have frame (i : Fin n) (s) (hs : s ∈ ball (center i) (δ i)) :
      (fun x => A (s,x)) =ᶠ[𝓝 (0 : Point)] (fun x => E₀ (s,x)) :=
    eventually_of_mem (ball_mem_nhds _ hr₀.1) fun x hx => heq (s,x) ⟨(hits i).2.1 hs,hx⟩
  refine ⟨ha₀.1,ha₀.2.1,ha₀.2.2.1,hr₀.1,heq,hcharts.1,hcharts.2.1,hcharts.2.2,?_,?_⟩
  · intro i s hs d₁ d₂ v
    obtain ⟨c,w,hw⟩ := (hits i).2.2.2.2.2.2.2.2.2.2 s hs d₁ d₂ v
    obtain ⟨I,z,hz,hi,hz'⟩ := mixedCoverHit P c w hw.2.1 hw.2.2.1 hw.2.2.2.1
    refine ⟨I,z,hz,?_⟩
    rw [hi,hz']
    exact hw.2.2.2.2
  have cu : Continuous u := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_apply 2
    · exact continuous_apply 4
  have localPatch : ∀ i, ∀ s₀ ∈ K, s₀ ∈ ball (center i) (δ i) →
      ∀ I z₀, CompactModelSky z₀ → ∃ width > 0, patch i I s₀ z₀ width := by
    intro i s₀ hs₀ hc I z₀ hz₀
    have hmarks := (mark F hsep (hits i) (hφ i)).2 s₀ hs₀ hc P I z₀ hz₀
    obtain ⟨a₁,q₀,hroot⟩ := hmarks.2.1
    let j := J₀.index a₁
    have hr := hroot.2.2.2
    obtain ⟨Δ₀,V₀,angle,hangle⟩ := hmarks.2.2 a₁ q₀ hroot.2.1 hroot.2.2.1 hr
    have hdom₀ : p ⁻¹' domain ∈ 𝓝 s₀ := by
      have hp : p s₀ ∈ domain := hK (show e (p s₀) ∈ K by rwa [show e (p s₀) = s₀ from e.apply_symm_apply _])
      exact e.symm.continuous.continuousAt.preimage_mem_nhds (hdom.mem_nhds hp)
    have hparent := parent ha hP hw hW hB (hits i) e s₀ (by
      filter_upwards [hdom₀,isOpen_ball.mem_nhds hc] with s hs hb
      have h := hready (p s) hs
      rw [show e (p s) = s from e.apply_symm_apply _] at h
      have tail := h.2.2.2.2
      exact ⟨h.1,hb,h.2.1,h.2.2.1,h.2.2.2.1,tail.1,
        tail.2.1.trans (frame i s hb).symm,tail.2.2⟩) I z₀ hz₀ j hr.1
    obtain ⟨ρ,g,h⟩ := hparent
    have hf := h.2.2.2.2.2.2.1
    have hm := h.2.2.2.2.2.2.2.2.1
    obtain ⟨Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hedge⟩ := h.2.2.2.2.2.2.2.2.2
    have hg := hedge.1
    obtain ⟨η,ε,t,ht⟩ := hedge.2
    let M := fun s => storedMoser (Y s) I false
    let σ := P.physicalChart I
    let U := fun s z => H i s σ (M s z)
    let f := fun s z => atlasCoord (D s).phi (U s z) j
    let c := fun s z => p81ContactForm (f s z) (fderiv ℂ (f s) z (Pi.single 0 1))
    let F₁ := fun s => f1ContactSymplect (f s) (c s)
    let J := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
    let x := fun s z => f1ContactToPhase z (c s z)
    let y := fun s z => f1ContactToPhase (f s z) 1
    let ray := fun s (q : H3ModQ) => h912LegCoordV1 (Q s) j (q 0,q 1)
    let x₀ := f1ContactToPhase (ray s₀ q₀) 1
    have hη := ht.1
    have hn := ht.2.2.2.1
    have hηa : η ≤ a₀ := ht.2.1.trans ht.2.2.1
    have hηρ := hηa.trans hg.2.2.2.2.1
    have graph (s) (hs : s ∈ ball s₀ η) (z) (hz : z ∈ ball z₀ η) :
        x s z ∈ W' ∧ F₁ s (x s z) = y s z ∧ y s z ∈ V ∧ J s (y s z) = x s z := by
      have hc : c s z ≠ 0 :=
        (hf s (hg.2.2.1 (hn hs)) z (ball_subset_ball hηρ hz)).2.2.1
      have hray := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s (hn hs) z
        (ball_subset_ball hηa hz)
      have hx := hray.2 (c s z) hc
      have hy : f1ContactToPhase (f s z) ((c s z)⁻¹ * c s z) = y s z :=
        congrArg (f1ContactToPhase (f s z)) (inv_mul_cancel₀ hc)
      exact ⟨hx.1,hx.2.1.trans hy,hy ▸ hx.2.2.1,
        (congrArg (J s) hy.symm).trans hx.2.2.2.1⟩
    have h₀ := graph s₀ (mem_ball_self hη) z₀ (mem_ball_self hη)
    have hcenter : ray s₀ q₀ = f s₀ z₀ := by
      have he := (hm s₀ (mem_ball_self h.1) z₀ (mem_ball_self h.1) hz₀).2.1
      change ray s₀ q₀ = atlasCoord (D s₀).phi (H i s₀ σ (M s₀ z₀)) j
      rw [show M s₀ z₀ = generationFlatToPhysical z₀ from he]
      exact hr.2
    have hx₀ : F₁ s₀ (x s₀ z₀) = x₀ :=
      h₀.2.1.trans (congrArg (fun z => f1ContactToPhase z 1) hcenter.symm)
    have hrev := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ (hn (mem_ball_self hη)) (x s₀ z₀) h₀.1
    obtain ⟨Δᵣ,Dᵣ,hD⟩ := hrev.2.2
    have hxD : x₀ ∈ Dᵣ := hx₀ ▸ hD.2.2.2.2.2.1
    have edge := hD.2.2.2.2.2.2.2.2
    have hxW := edge.innerMaps s₀ hD.2.1 hxD
    obtain ⟨B₀,U₀,chart,hchart⟩ := action F a₁ s₀ q₀ hs₀ hroot.2.1 hroot.2.2.1
    obtain ⟨Γ,rₘ,zₘ,hₘ,Mₘ,Nₘ,hact⟩ := hchart.2.2.2.2.2.2.2 edge hD.2.1 hxD
      Δ₀ (ball q₀ 1) V Tgt hangle.1 hangle.2.1 isOpen_ball (mem_ball_self one_pos)
      edge.fwd.tgtOpen edge.fwd.tgtConic (edge.innerSub hxD)
      edge.fwd.srcOpen edge.fwd.srcConic (edge.revSub hxW)
    have hq := hangle.2.2.2.2.2.2
    have hu := hangle.2.2.2
    have hy : ball q₀ rₘ ∈ 𝓝 (angle (s₀,u z₀)) := by
      rw [show angle (s₀,u z₀) = q₀ from hq.1]
      exact ball_mem_nhds _ hact.2.2.2.2.2.1
    have hqa : ContinuousAt angle (s₀,u z₀) :=
      (hq.2.1 _ ⟨hangle.2.1,hu.2.1⟩).continuousAt
    obtain ⟨width,hwidth,hη',hd,hu',hp,hΓ,hq'⟩ := mixedCoverBox hη
      (hangle.1.mem_nhds hangle.2.1) (hact.1.mem_nhds hact.2.1) hdom₀
      (hu.1.mem_nhds hu.2.1) hy cu hqa
    refine ⟨width,hwidth,a₁,q₀,hroot.1,hroot.2.1,hroot.2.2.1,hr.1,hr.2,
      Δ₀,V₀,angle,hangle,ρ,g,⟨h.1,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,hf,
        h.2.2.2.2.2.2.2.1,hm⟩,Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hg,η,ε,t,ht,
      Δᵣ,Dᵣ,hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.1,hD.2.2.2.2.1,hxD,
      hD.2.2.2.2.2.2.1,hD.2.2.2.2.2.2.2.1,edge,
      B₀,U₀,chart,hchart.1,hchart.2.1,hchart.2.2.1,hchart.2.2.2.1,hchart.2.2.2.2.1,
      hchart.2.2.2.2.2.1,hchart.2.2.2.2.2.2.1,Γ,rₘ,zₘ,hₘ,Mₘ,Nₘ,hact,hη',hd,hu',
      fun _ hs => hp hs,hΓ,hq',?_⟩
    · intro s hs
      have hs' := h.2.1 s hs
      have hb := hs'.2.1
      have tail := hs'.2.2.2.2.2
      exact ⟨⟨hs'.1,hs'.2.2.1,hs'.2.2.2.1,hs'.2.2.2.2.1,tail.1,
        tail.2.1.trans (frame i s hb),tail.2.2⟩,hb⟩
    intro s hs z hz hz' r x' y'
    have hsz := hangle.2.2.2.2.2.2.2.2.2.2.2.2.2 (s,u z) ⟨hd hs,hu' hz⟩
    have hs' := ball_subset_ball hη' hs
    have hz₁ := ball_subset_ball hη' hz
    have hz₂ := (hm s (hg.2.2.1 (hn hs')) z (ball_subset_ball hηρ hz₁) hz').2.1
    have hcoord : h912LegCoordV1 (Q s) j (r 0,r 1) = f s z := by
      refine hsz.2.2.2.2.2.2.1.trans ?_
      have he : model (u z) = z := mixedCoverModel z hz'
      change atlasCoord (Q s).phiY (H i s σ (generationFlatToPhysical (model (u z)))) j =
        atlasCoord (Q s).phiY (H i s σ (M s z)) j
      rw [he,show M s z = generationFlatToPhysical z from hz₂]
    have hp' := graph s hs' z hz₁
    have hfull := hact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      s (hΓ hs) r (hq' s hs z hz) 1 one_ne_zero
    have he : f1ContactToPhase (ray s r) 1 = y s z :=
      congrArg (fun z => f1ContactToPhase z 1) hcoord
    have hyM : y s z ∈ Mₘ := he ▸ hfull.1
    have hxN : x s z ∈ Nₘ := ((congrArg (J s) he).trans hp'.2.2.2) ▸ hfull.2.1
    refine ⟨hn hs',hsz.1,hsz.2.1,hcoord,hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2,hyM,hxN,?_⟩
    intro old hold
    have ho := hsz.2.2.2.2.2.2.2.2.2.2.2.2.2 old hold
    refine ⟨ho.2.1,ho.2.2.1,?_⟩
    intro f₀
    have hleg : f₀ = f s z := by
      change h912LegCoordV1 (Q s) (old.atlas.index a₁) (r 0,r 1) = _
      rw [ho.1]
      exact hcoord
    exact ⟨hleg,hp'.2.1.trans (congrArg (fun z => f1ContactToPhase z 1) hleg.symm)⟩
  refine ⟨localPatch,?_⟩
  have hkc : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall _ _)
  obtain ⟨gap,hgap,hcover⟩ := mixedCoverShrink hkc center δ hcharts.2.1
  let Ki := fun i => K ∩ closedBall (center i) (δ i - gap)
  have ki (i : Fin n) : IsCompact (Ki i) := hkc.inter_right isClosed_closedBall
  have sub (i : Fin n) : Ki i ⊆ ball (center i) (δ i) :=
    fun _ hx => mem_ball.mpr ((mem_closedBall.mp hx.2).trans_lt (sub_lt_self _ hgap))
  obtain ⟨margin,hm,hall⟩ := mixedCoverFinite Ki ki patch
    (fun i I s hs z hz => localPatch i s hs.1 (sub i hs) I z hz)
  exact ⟨gap,margin,hgap,hm,hcover,sub,hall⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
