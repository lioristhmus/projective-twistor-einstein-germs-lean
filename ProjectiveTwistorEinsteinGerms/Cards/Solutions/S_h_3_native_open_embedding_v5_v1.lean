module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_open_embedding_v5
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

/-- Pull the joint neighbourhood back to a rectangle and saturate
its second factor. The inverse identities identify the open image of
the whole source with the part of the second chart returning to it. -/
theorem S_h_3_native_open_embedding_v5_v1 : T_h_3_native_open_embedding_v5 := by
  intro E _ _ _ W X Y f r k j h hm p₀ hp₀ q₀ hq₀ A ha hA
  have hc : ContinuousAt (fun t : E × F1PhasePt => (t.1, f t.1 t.2)) (p₀,q₀) :=
    continuous_fst.continuousAt.prodMk (h.analytic (p₀,q₀) ⟨hp₀,hq₀⟩).continuousAt
  have near : ∀ᶠ t : E × F1PhasePt in 𝓝 (p₀,q₀), f t.1 t.2 ∈ A t.1 :=
    hc.preimage_mem_nhds (t := {t : E × F1PhasePt | t.2 ∈ A t.1}) hA
  have good : (W ×ˢ X) ∩ {t : E × F1PhasePt | f t.1 t.2 ∈ A t.1} ∈ 𝓝 (p₀,q₀) :=
    inter_mem ((h.base.prod h.first).mem_nhds ⟨hp₀,hq₀⟩) near
  obtain ⟨N,B,oN,pN,oB,qB,sub⟩ := mem_nhds_prod_iff'.mp good
  have nW : N ⊆ W := fun p hp => (sub (show (p,q₀) ∈ N ×ˢ B from ⟨hp,qB⟩)).1.1
  have bX : B ⊆ X := fun z hz => (sub (show (p₀,z) ∈ N ×ˢ B from ⟨pN,hz⟩)).1.2
  let U : Set F1PhasePt := {z | ∃ c : ℂ, c ≠ 0 ∧ (z.1,c • z.2) ∈ B}
  have oU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨c,hc,hz⟩
    have cont : Continuous (fun t : F1PhasePt => (t.1,c • t.2)) :=
      continuous_fst.prodMk ((show Continuous (fun _ : F1PhasePt => c) from continuous_const).smul continuous_snd)
    exact mem_of_superset (cont.continuousAt.preimage_mem_nhds (oB.mem_nhds hz))
      (fun _ ht => ⟨c,hc,ht⟩)
  have cU : f1IsConic U := by
    rintro z ⟨c,hc,hz⟩ b hb
    refine ⟨c * b⁻¹,mul_ne_zero hc (inv_ne_zero hb),?_⟩
    simpa only [smul_smul,mul_assoc,inv_mul_cancel₀ hb,mul_one] using hz
  have qU : q₀ ∈ U := ⟨1,one_ne_zero,by simpa only [one_smul,Prod.eta] using qB⟩
  have uX : U ⊆ X := by
    rintro z ⟨c,hc,hz⟩
    have mem := h.cone _ (bX hz) c⁻¹ (inv_ne_zero hc)
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul,Prod.eta] using mem
  refine ⟨N,U,oN,pN,nW,oU,cU,qU,uX,?_⟩
  intro p hp
  have pw := nW hp
  have cf : ContinuousOn (f p) X :=
    h.analytic.continuousOn.comp
      (show Continuous (fun t : F1PhasePt => (p,t)) from
        continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨pw,hz⟩)
  have cr : ContinuousOn (r p) Y :=
    h.analytic'.continuousOn.comp
      (show Continuous (fun t : F1PhasePt => (p,t)) from
        continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨pw,hz⟩)
  have left (z) (hz : z ∈ X) : r p (f p z) = z := (h.regular p pw z hz (hm p pw hz)).1
  let a : OpenPartialHomeomorph F1PhasePt F1PhasePt := {
    toFun := f p
    invFun := r p
    source := X
    target := Y ∩ r p ⁻¹' X
    map_source' := fun z hz => ⟨hm p pw hz,show r p (f p z) ∈ X by rw [left z hz]; exact hz⟩
    map_target' := fun _ hz => hz.2
    left_inv' := left
    right_inv' := fun z hz => (h.regular' p pw z hz.1 hz.2).1
    continuousOn_toFun := cf
    continuousOn_invFun := cr.mono inter_subset_left
    open_source := h.first
    open_target := cr.isOpen_inter_preimage h.second h.first }
  refine ⟨a,rfl,rfl,rfl,inter_subset_left,?_⟩
  intro z hz
  obtain ⟨c,hc,hcz⟩ := hz
  have im : f p (z.1,c • z.2) ∈ A p :=
    (sub (show (p,(z.1,c • z.2)) ∈ N ×ˢ B from ⟨hp,hcz⟩)).2
  rw [h.scales p pw z (uX ⟨c,hc,hcz⟩) c hc] at im
  change f p z ∈ A p
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul,Prod.eta] using
    ha p pw _ im c⁻¹ (inv_ne_zero hc)

end ProjectiveTwistorEinsteinGerms.Cards
end
