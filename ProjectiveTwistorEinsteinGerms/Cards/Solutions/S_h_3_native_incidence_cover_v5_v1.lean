module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_incidence_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_contact_quantization_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_source_sectors_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_h_3_native_incidence_cover_v5_v1
    (native : T_h_3_native_contact_quantization_v5)
    (sectors : T_h_3_joint_source_sectors_v5) :
    T_h_3_native_incidence_cover_v5 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift oΩ zΩ sub eq val J O₀ O P op zp pin loc pt Native
  have same : ∀ b ∈ Ω, O b = O₀ b := by
    intro b hb
    exact congrArg O₀ (Set.indicator_of_mem hb id)
  have zero : ∀ᶠ b in 𝓝 (0 : D), (b,(0 : MPt)) ∈ P :=
    (show ContinuousAt (fun b : D => (b,(0 : MPt))) 0 by fun_prop).eventually (op.mem_nhds zp)
  have straightening := native s Q L O geom (by
    filter_upwards [zero] with b hb
    have h := pin _ hb
    refine ⟨pt b hb,?_,?_,?_,?_,?_,fun i => loc i b h⟩
    · rw [same b h]; exact (eq b h).2.1
    · rw [same b h]; exact (eq b h).2.2.1
    · rw [same b h]; exact (eq b h).2.2.2.1
    · rw [same b h]; exact (eq b h).2.2.2.2.1
    · rw [same b h]; rfl)
  obtain ⟨V,subV,oV,zV⟩ := mem_nhds_iff.mp (zero.and straightening)
  let γ := {a : D × ι × H3ModQ // a.1 ∈ V ∧
    ((a.2.2 0,a.2.2 1),(1 : ℂ)) ∈ (O a.1).modDom 0 a.2.1}
  let lab : γ → ι := fun a => a.val.2.1
  have obtainParent : ∀ a : γ,
      ∃ (dom : Set ((D × MPt) × H3ModQ)) (up down : (D × MPt) → F1ZSym → F1ZSym),
        Native (lab a) dom up down ∧ IsOpen dom ∧
        ((a.val.1,(0 : MPt)),a.val.2.2) ∈ dom := by
    intro a
    let b := a.val.1
    let i := lab a
    let u := a.val.2.2
    let σ := (O b).modPatch i
    let y := (O b).Q 0 σ.1 σ.2 (u 0,u 1)
    have h := subV a.property.1
    have hb : b ∈ Ω := pin _ h.1
    have mem : ((u 0,u 1),(1 : ℂ)) ∈ (O b).modDom 0 i := a.property.2
    have hy : AtlasInChart (O b).OY y i := mem.2
    have hy' : AtlasInChart (s.O b) y i := by
      have hh : (O b).OY = s.O b := by rw [same b hb]; exact (eq b hb).2.1
      rwa [← hh]
    obtain ⟨Δ,X,od,hd,sd,ox,cx,_,q,all⟩ := sectors s Ω S A oΩ sub
      (fun v hv => ⟨(eq v hv).2.1,(eq v hv).2.2.1,(val v hv).1⟩)
      b hb y i i i i hy' hy' hy' hy'
    let W := P ∩ Prod.fst ⁻¹' Δ
    have ow : IsOpen W := op.inter (od.preimage continuous_fst)
    have ok : ∀ p ∈ W, X ⊆ (O p.1).UOp i := by
      intro p hp
      rw [same _ (sd hp.2)]
      exact (all _ hp.2).1
    have hφ : (O b).phiY = s.phi b := by rw [same _ hb]; exact (eq b hb).2.2.1
    have hq : f1ContactToPhase (atlasCoord (O b).phiY y i) 1 ∈ X := by
      rw [hφ]
      exact q 1 one_ne_zero
    obtain ⟨Δ',r,z,t,U,Z,F,G,up,down,hdata⟩ :=
      h.2 i u W X hy ow ⟨h.1,hd⟩ ox cx ok hq
    refine ⟨Δ' ×ˢ Metric.ball u r,up,down,?_,hdata.1.prod Metric.isOpen_ball,
      hdata.2.1,Metric.mem_ball_self hdata.2.2.2.2.1⟩
    exact ⟨b,u,W,X,Δ',r,z,t,U,Z,F,G,ow,inter_subset_left,ox,cx,ok,rfl,hdata⟩
  choose dom up down data using obtainParent
  refine ⟨V,oV,zV,γ,lab,dom,up,down,fun a => (data a).1,fun a => (data a).2.1,?_⟩
  intro b hb i u hu
  let a : γ := ⟨(b,i,u),hb,hu⟩
  exact ⟨a,rfl,(data a).2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
