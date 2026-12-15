module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_quantized_atlas_to_relative_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_buffered_contact_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_parents_from_quantized_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_relative_entry_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix


theorem S_h_1_quantized_atlas_to_relative_family_v1_v1
    (descent : T_h_1_buffered_contact_descent_v1)
    (tables : T_h_1_native_parents_from_quantized_chart_v1)
    (entry : T_h_1_generated_relative_entry_v1) :
    T_h_1_quantized_atlas_to_relative_family_v1 := by
  intro k ι V E U C _ _ _ _ _ a Tin R D L O ha hd hr ht Ω K₀ sites A
    hL hf he P K σ ho hk hp hpΩ hsites hσ hc hm hcov hloc hjoint B L₀ F X
    hB hL₀ hh hn Z _ _ M u V₀ E₂ E₃ t c hM hu hmu hv htrans htrig hop
  have had := descent Ω O B L₀ ho hB hL₀ (by
    intro s hs
    obtain ⟨hat,_,he,hv,htor,hh'⟩ := hh s hs
    exact ⟨hat,he,hv,hh'.1,htor⟩) hn
  obtain ⟨hopen,_,hφ,htor,hsub,htcon,htt,htan,hsep⟩ := had
  have ink (i : ι) (z) (hz : z ∈ K i) : z.1 ∈ P := hsites (hm i z hz).1
  have htab := tables (D := D) Ω O K σ (by
    intro s hs
    obtain ⟨hat,hcon,_,_,_,hrest⟩ := hh s hs
    exact ⟨hat,hcon,hrest⟩) hopen hφ (by
    intro i j
    refine (hn i j).2.1.mono ?_
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    change z ∈ (X s).OY i j at hz
    rw [(hh _ hs).2.2.2.1] at hz
    exact ⟨hs,subset_closure hz.2.1⟩) hc (by
    intro i z hz
    have hz' := ink i z hz
    exact ⟨(hpΩ hz').1,hσ z.1 hz' i,(hloc z.1 hz').1.1,(hm i z hz).2.1⟩) (by
    intro i
    let π := fun z : H1PassivePointV1 k × H3ModQ => (z.1,(z.2 0,z.2 1))
    have hπ : Continuous π :=
      continuous_fst.prodMk (((continuous_apply _).comp continuous_snd).prodMk
        ((continuous_apply _).comp continuous_snd))
    exact (hjoint i).2.1.continuousOn.comp hπ.continuousOn
      (fun z hz => ⟨ink i z hz,(hm i z hz).2.1⟩)) M u V₀ E₂ E₃ t c hM hu hmu hv htrans htrig hop
  obtain ⟨h4,n,Q,hQ⟩ := htab
  let tors := fun i j => {z : F × F1PhasePt | z.2 ∈ f1ConicSector ∧ z.1 ∈ Ω ∧
    f1PhaseToContact z.2 ∈ (X z.1).OY i j}
  obtain ⟨α,hα,GG,h1,h2,h3,_,h5,h6,_⟩ :=
    entry a Tin R D L O ha hd hr ht hL hf he Ω P K σ ho (Subset.refl _) hk hp hpΩ hsites hσ hc
      (fun i z hz => ⟨(hm i z hz).1,(hm i z hz).2.2⟩)
      hcov hloc hjoint hφ tors htor hsub htcon htt htan n Q hQ
  exact ⟨h4,n,α,hα,GG,h1,h2,h3,h5,h6,hsep GG h5⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
