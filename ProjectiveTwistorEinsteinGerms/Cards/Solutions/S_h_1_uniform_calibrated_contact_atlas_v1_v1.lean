module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_calibrated_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_contact_chain_buffers_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 900000 in
theorem S_h_1_uniform_calibrated_contact_atlas_v1_v1
    (hbuf : T_h_1_uniform_contact_chain_buffers_v1) :
    T_h_1_uniform_calibrated_contact_atlas_v1 := by
  intro A _ ι _ M Ω K V₀ D U O φ α c a G hM hΩ hMΩ hK hV₀ hKV₀ hD hDdiag
    hfull hdom hφ ha hcore
  let Good := fun i j l m => {t : A × P9Pt |
    let v := φ t.1 i j t.2
    t.2 ∈ D i j ∧ v ∈ D j i ∧ t.2 ∈ D i l ∧ t ∈ G i j l m ∧
      a t.1 i l t.2 = a t.1 j l v + (c t.1 j l v)⁻¹ * a t.1 i j t.2}
  obtain ⟨B₁,V₁,hBo,hMB,hVo,hKV,hg⟩ :=
    hbuf M K D (fun i j p => φ p i j)
      (fun i j l m => interior (Good i j l m)) hM hK
      (fun i j p hp => hφ i j p (hMΩ hp)) (fun _ _ _ _ => isOpen_interior)
      (fun i j l m p hp z hz x hx y hy w hw hz1 e1 hz2 e2 hz3 e3 =>
        mem_interior_iff_mem_nhds.mpr
          (hcore i j l m p hp z hz x hx y hy w hw hz1 e1 hz2 e2 hz3 e3))
  let B := B₁ ∩ Ω
  let V := V₁ ∩ V₀
  let R := fun p i j => {z ∈ V | z ∈ D i j ∧ φ p i j z ∈ V}
  have hB : IsOpen B := hBo.inter hΩ
  have hV : IsOpen V := hVo.inter hV₀
  have hDod (p : A) (hp : p ∈ B) (i j : ι) : D i j ⊆ O p i j :=
    subset_closure.trans (hdom i j p hp.2)
  have hR (p : A) (hp : p ∈ B) (i j : ι) : R p i j ⊆ O p i j :=
    fun _ h => hDod p hp i j h.2.1
  refine ⟨B,V,hB,subset_inter hMB hMΩ,inter_subset_right,hV,subset_inter hKV hKV₀,
    inter_subset_right,?_,?_⟩
  · intro i j
    rw [isOpen_iff_mem_nhds]
    rintro ⟨p,z⟩ ⟨hp,hz,hd,he⟩
    exact inter_mem (continuousAt_fst.preimage_mem_nhds (hB.mem_nhds hp))
      (inter_mem (continuousAt_snd.preimage_mem_nhds (hV.mem_nhds hz))
        (inter_mem (continuousAt_snd.preimage_mem_nhds ((hD i j).mem_nhds hd))
          ((hφ i j p hp.2 z (subset_closure hd)).preimage_mem_nhds (hV.mem_nhds he))))
  intro p hp
  obtain ⟨hAt,hCo⟩ := hfull p hp.2
  obtain ⟨_,_,hdiag,hdiff,hmap,hinv,hcomp,hclosed⟩ := hAt
  obtain ⟨⟨hcd,hci,hcc⟩,had,han,hnd,hac⟩ := hCo
  have hu (i : ι) : V ⊆ U p i := by
    rw [← (hdiag i).1]
    exact inter_subset_right.trans ((hDdiag i).trans (hDod p hp i i))
  have hrefl (i : ι) (z : P9Pt) (hz : z ∈ V) : φ p i i z = z := (hdiag i).2 z (hu i hz)
  have hSelf (i : ι) (z : P9Pt) (hz : z ∈ V) : z ∈ R p i i :=
    ⟨hz,hDdiag i hz.2,by rw [hrefl i z hz];exact hz⟩
  have hgraph (i j l m : ι) {z x y w : P9Pt}
      (hz : z ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hw : w ∈ V)
      (h1 : z ∈ closure (D i j)) (e1 : φ p i j z = x)
      (h2 : x ∈ closure (D j l)) (e2 : φ p j l x = y)
      (h3 : z ∈ closure (D i m)) (e3 : φ p i m z = w) :
      (p,z) ∈ Good i j l m :=
    interior_subset (hg i j l m p hp.1 z hz.1 x hx.1 y hy.1 w hw.1 h1 e1 h2 e2 h3 e3)
  have hedge (i j : ι) (z : P9Pt) (hz : z ∈ V) (hd : z ∈ closure (D i j))
      (hx : φ p i j z ∈ V) : (p,z) ∈ Good i j j i :=
    hgraph i j j i hz hx hx hz hd rfl (subset_closure (hDdiag j hx.2))
      (hrefl j _ hx) (subset_closure (hDdiag i hz.2)) (hrefl i _ hz)
  have hPair (i j : ι) (z : P9Pt) (hz : z ∈ R p i j) :
      φ p i j z ∈ R p j i := by
    refine ⟨hz.2.2,(hedge i j z hz.1 (subset_closure hz.2.1) hz.2.2).2.1,?_⟩
    exact (hinv i j z (hR p hp i j hz)).symm ▸ hz.1
  have htr (i j l : ι) (z : P9Pt) (hz : z ∈ R p i j) (hx : φ p i j z ∈ R p j l) :
      (p,z) ∈ Good i j l i :=
    hgraph i j l i hz.1 hz.2.2 hx.2.2 hz.1 (subset_closure hz.2.1) rfl
      (subset_closure hx.2.1) rfl (subset_closure (hDdiag i hz.1.2)) (hrefl i _ hz.1)
  have hchain (i j l : ι) (z : P9Pt) (hz : z ∈ R p i j) (hx : φ p i j z ∈ R p j l) :
      z ∈ R p i l ∧ φ p j l (φ p i j z) = φ p i l z := by
    have eq := (hcomp i j l _ (hR p hp i j hz) (hR p hp j l hx)).2
    exact ⟨⟨hz.1,(htr i j l z hz hx).2.2.1,eq ▸ hx.2.2⟩,eq⟩

  refine ⟨hu,hR p hp,?_,?_,?_,?_⟩
  · refine ⟨fun _ => hV,?_,?_,fun i j => (hdiff i j).mono (hR p hp i j),
      fun i j _ h => hPair i j _ h,fun i j z h => hinv i j z (hR p hp i j h),hchain,?_⟩
    · intro i j
      refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun _ h => h.1⟩
      rintro z ⟨hz,hd,he⟩
      have hc : ContinuousAt (φ p i j) z :=
        (hφ i j p hp.2 z (subset_closure hd)).comp (f := fun w => (p,w))
          (continuousAt_const.prodMk continuousAt_id)
      exact inter_mem (hV.mem_nhds hz)
        (inter_mem ((hD i j).mem_nhds hd) (hc.preimage_mem_nhds (hV.mem_nhds he)))
    · exact fun i => ⟨Subset.antisymm (fun _ h => h.1) (fun z hz => hSelf i z hz),hrefl i⟩
    · intro i j z hz y hy
      rintro ⟨s,hs,ht,ht'⟩
      have eq := (hclosed i j z (hu i hz) y (hu j hy)
        ⟨s,fun n => hR p hp i j (hs n),ht,ht'⟩).2
      have hd : z ∈ closure (D i j) :=
        isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => subset_closure (hs n).2.1)
      have hzy : φ p i j z ∈ V := by rw [eq]; exact hy
      exact ⟨⟨hz,(hedge i j z hz hd hzy).1,hzy⟩,eq⟩
  · exact ⟨⟨fun i j => (hcd i j).mono (hR p hp i j),
      fun i z hz => hci i z (hu i hz),
      fun i j l z hz hx => hcc i j l z (hR p hp i j hz) (hR p hp j l hx)⟩,
      fun i => (had i).mono (hu i),fun i z hz => han i z (hu i hz),
      fun i z hz => hnd i z (hu i hz),fun i j z hz => hac i j z (hR p hp i j hz)⟩
  · refine ⟨fun i j => (ha i j p hp.2).mono (fun _ h => h.2.1),?_,
      fun i j l z hz hx => (htr i j l z hz hx).2.2.2.2⟩
    intro i z hz
    have hs := hSelf i z hz
    have hf : φ p i i z ∈ R p i i := by rw [hrefl i z hz];exact hs
    have h : a p i i z = a p i i (φ p i i z) + (c p i i (φ p i i z))⁻¹ * a p i i z :=
      (htr i i i z hs hf).2.2.2.2
    rw [hrefl i z hz,hci i z (hu i hz),inv_one,one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · intro i j l m z hj hl hm
    have ht := hinv i j z (hR p hp i j hj)
    have hb := hPair i j z hj
    have hk := hchain j i l _ hb (by rw [ht]; exact hl)
    exact (hgraph i j l m hj.1 hj.2.2 hk.1.2.2 hm.2.2
      (subset_closure hj.2.1) rfl (subset_closure hk.1.2.1) rfl
      (subset_closure hm.2.1) rfl).2.2.2.1

end ProjectiveTwistorEinsteinGerms.Cards

end
