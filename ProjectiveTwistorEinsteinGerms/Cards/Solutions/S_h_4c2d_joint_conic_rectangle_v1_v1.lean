module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

theorem S_h_4c2d_joint_conic_rectangle_v1_v1 : T_h_4c2d_joint_conic_rectangle_v1 := by
  intro E _ Ω Vt Vs Φ hΩ ht htc hs hsc hCont hScale p hp q hq hpq
  let O := (Ω ×ˢ Vt) ∩ (fun x : E × F1PhasePt => Φ x.1 x.2) ⁻¹' Vs
  have ho : IsOpen O := hCont.isOpen_inter_preimage (hΩ.prod ht) hs
  have hpqO : (p,q) ∈ O := ⟨⟨hp,hq⟩,hpq⟩
  obtain ⟨Ω',W₀,hΩ',hW₀,hp',hq₀,hsub⟩ := isOpen_prod_iff.mp ho p q hpqO
  have hpS : Ω' ⊆ Ω := fun s hs' => (hsub (show (s,q) ∈ Ω' ×ˢ W₀ from ⟨hs',hq₀⟩)).1.1
  have hW₀t : W₀ ⊆ Vt := fun z hz => (hsub (show (p,z) ∈ Ω' ×ˢ W₀ from ⟨hp',hz⟩)).1.2
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c z => (z.1,c • z.2)
  let W : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c ⁻¹' W₀
  have hMem : ∀ z : F1PhasePt, z ∈ W ↔ ∃ c : ℂ, c ≠ 0 ∧ scale c z ∈ W₀ := by
    intro z
    constructor
    · intro hz
      obtain ⟨c,hc⟩ := mem_iUnion.mp hz
      exact ⟨c,c.property,hc⟩
    · rintro ⟨c,hc,hz⟩
      exact mem_iUnion.mpr ⟨⟨c,hc⟩,hz⟩
  have ht' : W ⊆ Vt := by
    intro z hz
    obtain ⟨c,hc,hcz⟩ := (hMem z).mp hz
    have h := htc (scale c z) (hW₀t hcz) c⁻¹ (inv_ne_zero hc)
    simpa only [scale,smul_smul,inv_mul_cancel₀ hc,one_smul,Prod.eta] using h
  refine ⟨Ω',W,hΩ',hp',hpS,?_,?_,?_,ht',?_⟩
  · refine isOpen_iUnion (fun c => hW₀.preimage ?_)
    change Continuous (fun z : F1PhasePt => (z.1,(c : ℂ) • z.2))
    have hscal : Continuous (fun _ : F1PhasePt => (c : ℂ)) := continuous_const
    exact continuous_fst.prodMk (hscal.smul continuous_snd)
  · intro z hz b hb
    obtain ⟨c,hc,hcz⟩ := (hMem z).mp hz
    refine (hMem (z.1,b • z.2)).mpr ⟨c * b⁻¹,mul_ne_zero hc (inv_ne_zero hb),?_⟩
    simpa only [scale,smul_smul,mul_assoc,inv_mul_cancel₀ hb,mul_one] using hcz
  · exact (hMem q).mpr ⟨1,one_ne_zero,by simpa only [scale,one_smul,Prod.eta] using hq₀⟩
  · intro s hs' z hz
    obtain ⟨c,hc,hcz⟩ := (hMem z).mp hz
    have him := (hsub (show (s,scale c z) ∈ Ω' ×ˢ W₀ from ⟨hs',hcz⟩)).2
    change Φ s (z.1,c • z.2) ∈ Vs at him
    rw [hScale s (hpS hs') z (ht' hz) c hc] at him
    have h := hsc _ him c⁻¹ (inv_ne_zero hc)
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul,Prod.eta] using h

end ProjectiveTwistorEinsteinGerms.Cards
end
