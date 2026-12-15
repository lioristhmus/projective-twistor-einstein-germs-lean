module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_readout_reserve_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

-- Off the closed locus exclude it. On the locus one fixed tile already
-- works for the whole neighbourhood, hence for all later restrictions.
private lemma pullTiles {S X J : Type} [TopologicalSpace S] [TopologicalSpace X]
    (π : S → X) (Z B : Set S) (K : Set X) (W : J → Set X)
    (hc : Continuous π) (hz : IsClosed Z) (hm : MapsTo π (B ∩ Z) K)
    (hk : K ⊆ ⋃ b, W b) (ho : ∀ b, IsOpen (W b))
    (Pv : ↥B → Set S) (hp : ∀ y, Pv y ∈ 𝓝 y.val) :
    ∃ V : ↥B → Set S, ∀ y, IsOpen (V y) ∧ y.val ∈ V y ∧ V y ⊆ Pv y ∧
      ∀ A ⊆ V y, (A ∩ Z).Nonempty → y.val ∈ Z ∧ ∃ b, MapsTo π A (W b) := by
  suffices hh : ∀ y : ↥B, ∃ V : Set S, IsOpen V ∧ y.val ∈ V ∧ V ⊆ Pv y ∧
      ∀ A ⊆ V, (A ∩ Z).Nonempty → y.val ∈ Z ∧ ∃ b, MapsTo π A (W b) by
    choose V hV using hh
    exact ⟨V,hV⟩
  intro y
  have hy := mem_interior_iff_mem_nhds.mpr (hp y)
  by_cases h : y.val ∈ Z
  · obtain ⟨b,hb⟩ := mem_iUnion.mp (hk (hm ⟨y.property,h⟩))
    exact ⟨interior (Pv y) ∩ π ⁻¹' W b, isOpen_interior.inter ((ho b).preimage hc),
      ⟨hy,hb⟩,fun _ ha => interior_subset ha.1,
      fun _ hA _ => ⟨h,b,fun _ ha => (hA ha).2⟩⟩
  · refine ⟨interior (Pv y) ∩ Zᶜ,isOpen_interior.inter hz.isOpen_compl,⟨hy,h⟩,
      fun _ ha => interior_subset ha.1,?_⟩
    rintro A hA ⟨a,ha,hz'⟩
    exact ((hA ha).2 hz').elim

-- Each angle image is open in the sky. Intersect these images and
-- the frozen parameter neighbourhoods separately, before choosing stars.
theorem S_9_12_readout_reserve_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_readout_reserve_v1_projective_v1 := by
  refine ⟨?_,?_,?_⟩
  · intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F P _ z p c patch hz hp
    exact hz.eventually (F.modPatch_locally_constant c (z p) hp)
  · intro P _ X K I _ patch χ Δ' Z' Y w₀ old box hpatch hread hbox valid N hN
    have localBoxes (x : ↥K) :
        ∃ (A : Set P) (B : Set SkySpinPoint),
          A ×ˢ B ∈ 𝓝 x.val ∧ IsOpen A ∧ IsOpen B ∧ A ×ˢ B ⊆ N x ∧
          (∀ i, ∃ Δ V, box x i Δ V ∧ A ⊆ Δ ∧ B ⊆ old x i x.val.1 '' V) ∧
          ∀ y ∈ A ×ˢ B, valid x y := by
      obtain ⟨D,H,hD,hp,hH,hθ,hsub⟩ := mem_nhds_prod_iff'.mp (hN x)
      choose Δ V hV using hbox x
      let L := fun i => {p | patch x i p = patch x i x.val.1}
      let R := fun i => Δ i ∩ interior (L i)
      let T := fun i => old x i x.val.1 '' V i
      let A := D ∩ ⋂ i, R i
      let B := H ∩ ⋂ i, T i
      have ha : IsOpen A := hD.inter (isOpen_iInter_of_finite fun i =>
        (hV i).1.inter isOpen_interior)
      have hb : IsOpen B := hH.inter (isOpen_iInter_of_finite fun i =>
        openRead charts conv _ _ _ (hV i).2.2.2.1)
      have hm : x.val ∈ A ×ˢ B :=
        ⟨⟨hp,mem_iInter.mpr fun i => ⟨(hV i).2.1,
          mem_interior_iff_mem_nhds.mpr (hpatch x i)⟩⟩,
          hθ,mem_iInter.mpr fun i => ⟨_,(hV i).2.2.2.2.1,hread x i⟩⟩
      refine ⟨A,B,(ha.prod hb).mem_nhds hm,ha,hb,fun _ hy => hsub ⟨hy.1.1,hy.2.1⟩,
        fun i => ⟨Δ i,V i,hV i,fun _ hp' => (mem_iInter.mp hp'.2 i).1,
          fun _ hθ' => mem_iInter.mp hθ'.2 i⟩,?_⟩
      intro y hy i
      obtain ⟨hp',hf⟩ := mem_iInter.mp hy.1.2 i
      have he : patch x i y.1 = patch x i x.val.1 := show y.1 ∈ L i from interior_subset hf
      obtain ⟨q,hq,eq⟩ := mem_iInter.mp hy.2.2 i
      obtain ⟨w,hw,rfl⟩ := (hV i).2.2.2.2.2.2 y.1 hp' hq
      refine ⟨he,(hV i).2.2.1 hp',w,hw,(hV i).2.2.2.2.2.1 hq,?_⟩
      unfold old
      rw [he]
      exact eq
    choose A B hU hrest using localBoxes
    refine ⟨A,B,hU,hrest,?_⟩
    intro Tag core parent read law tiles hs
    obtain ⟨U,l,W,tag,pt,center,h,hw,hb⟩ := hs _ hU
    refine ⟨U,l,W,tag,pt,center,⟨h,hw,hb⟩,?_⟩
    intro b y hy
    have hy' := (hb b).2.2.2.2.2.2 hy
    exact (hrest (center b)).2.2.2.2 y ((h (center b)).2.2.1 hy')
  · intro S X J _ _ π Z B K W
    exact pullTiles π Z B K W

end ProjectiveTwistorEinsteinGerms.Cards
end
