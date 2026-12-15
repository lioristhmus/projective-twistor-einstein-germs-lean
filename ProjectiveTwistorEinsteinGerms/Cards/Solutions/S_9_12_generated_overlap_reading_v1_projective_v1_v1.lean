module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_overlap_reading_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_standard_legs_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_paired_frames_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 6500 in
/-- Read the actual legs once, then supply both standard frames from
that same reading. The two principal coefficients follow by restricting
its action laws to arbitrary smaller angular domains. -/
theorem S_9_12_generated_overlap_reading_v1_projective_v1_v1
    (source : T_9_12_generated_standard_legs_v1_projective_v1)
    (frames : T_9_12_generated_paired_frames_v1_projective_v1) :
    T_9_12_generated_overlap_reading_v1_projective_v1 := by
  intro P src Can β hOld hShared k a ha u v pick B D Ω E M sector U A Φ Ψ H b φ G C f
  have all := source.2 src Can β hOld hShared a ha u v
  refine ⟨all.1,all.2.1,all.2.2.1,all.2.2.2.1,?_⟩
  intro p hp out O R S Y μ Λ E' μ₀ y Z₀ J L d lift laws
  obtain ⟨metric,C₀,n,C₁,ref,ref',patch,frame,data⟩ := all.2.2.2.2 p hp
  refine ⟨metric,C₀,n,C₁,ref,ref',patch,frame,?_⟩
  intro r op pair leg onTube
  have d₅ := data.2.2.2.2.2
  have d₁₀ := d₅.2.2.2.2.2
  have d₁₅ := d₁₀.2.2.2.2.2
  have d₂₀ := d₁₅.2.2.2.2.2
  have d₂₅ := d₂₀.2.2.2.2.2
  have hAll := d₂₀.1
  have paired := frames src a ha u v p hp r
    (fun a b w l hl => ((hAll.self_of_nhds a b w).2.1 l hl).1)
    d₁₀.2.2.1 d₁₅.2.1 d₁₅.2.2.1 d₂₀.2.2.2.2.1
  refine ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,
    d₅.1,d₅.2.1,d₅.2.2.1,d₅.2.2.2.1,d₅.2.2.2.2.1,
    d₁₀.1,d₁₀.2.1,d₁₀.2.2.1,d₁₀.2.2.2.1,d₁₀.2.2.2.2.1,
    d₁₅.1,d₁₅.2.1,d₁₅.2.2.1,d₁₅.2.2.2.1,d₁₅.2.2.2.2.1,
    d₂₀.1,d₂₀.2.1,d₂₀.2.2.1,d₂₀.2.2.2.1,d₂₀.2.2.2.2.1,d₂₅.1,?_⟩
  obtain ⟨hInd,root,pinned⟩ := d₂₅.2
  have relative := pinned.2.2.2.2.2
  obtain ⟨s,paths⟩ := relative.2.2
  have point := paths.2.2.2.2
  refine ⟨hInd,root,pinned.1,pinned.2.1,pinned.2.2.1,pinned.2.2.2.1,pinned.2.2.2.2.1,
    relative.1,relative.2.1,s,paths.1,paths.2.1,paths.2.2.1,paths.2.2.2.1,?_⟩
  intro Can0 E₁ Z H₁ keep F₁ C₁' f₁ op₁ i j w z σ τ q₀ χ η R₁ hw hz he valid
  -- Existence of the common compact label is independent of keep.
  -- In the second conjunct use that very label for every one of the legs.
  refine ⟨(paired (keep (r i)) i j w z hw hz he).1,?_⟩
  intro I x hx
  refine (paired (keep I) i j w z hw hz he).2 I x hx ?_
  intro l w₁ h₁ hI
  obtain ⟨V,a₁,b₁,φ₁,A₁,F₀,G₀,_,initial⟩ := point l w₁ h₁
  let h := fun q : H3ModQ => opModPrincipal 0 (G₀ opModGen0) (q 0,q 1) 1
  have init₄ := initial.2.2.2.2
  have init₈ := init₄.2.2.2.2
  have model := init₈.2.2.2.2.2 I x ⟨hI,hx.2.2⟩
  obtain ⟨B',ρ,a',b',N,L',W,kQ,kInv,packet⟩ := model.2.2.2
  have pa₄ := packet.2.2.2.2
  have pa₈ := pa₄.2.2.2.2
  have pa₁₂ := pa₈.2.2.2.2
  have pa₁₆ := pa₁₂.2.2.2.2
  have edge := pa₈.2.2.2.1
  have sub := pa₄.2.2.2.1
  have mb := packet.2.1
  obtain ⟨K',phase⟩ := (pa₁₆.2.2.1 μ₀ mb).2
  obtain ⟨J',inv⟩ := phase.2.2.2.2
  obtain ⟨F',G',action⟩ := pa₁₆.2.2.2
  let V' := ball (![w₁.1,w₁.2] : H3ModQ) ρ
  refine ⟨B',V',a',b',N,L',W,kQ,kInv,F',G',h,K',J',mb,pa₄.1,pa₄.2.2.1,
    pa₈.1,pa₈.2.1,edge,pa₁₂.1,pa₁₂.2.1,pa₁₂.2.2.1,
    (fun t ht => (pa₁₆.1 t ht).1),phase.1,inv,action.1,
    (fun q hq => init₄.2.2.2.1 q (sub hq)),?_,?_⟩
  · intro Z₁ oZ sZ g hg pt ht
    have onZ := action.2.2.1 Z₁ a' b' N oZ sZ pa₈.1 le_rfl pa₈.2.1 le_rfl
      edge.fwd.srcOpen edge.fwd.srcConic Subset.rfl
      (by
        intro t ht
        exact edge.fwd.maps μ₀ mb ⟨ht.1,sZ ht.2.1,ht.2.2⟩)
    exact (onZ.2.2.1 g hg pt ht).2.2
  · exact ⟨pa₈.2.2.1,sub.trans initial.2.2.2.1,init₄.2.2.1.mono sub,
      ⟨V,a₁,b₁,φ₁,A₁,F₀,G₀,initial.1,sub,fun _ => rfl,action.2.2.1⟩,action.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
