module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_marked_triple_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_edge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_joint_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_triangle_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Narrow the two analytic families and read the original jet at the same point.
private lemma mt6Family {B Δ : Set E} {X A : Set F1PhasePt} {U : E → F1ZSym}
    (op : IsOpen Δ) (sd : Δ ⊆ B) (oa : IsOpen A) (ca : f1IsConic A) (sa : A ⊆ X)
    (h : f4FamilyIsAnalytic 0 B X U) : f4FamilyIsAnalytic 0 Δ A U :=
  ⟨⟨op,oa,ca,fun q hq d hd x hx => h.1.2.2.2.1 q (sd hq) d hd x (sa hx),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono sd sa),
      fun q hq x hx => (h.1.2.2.2.2 r).2 q (sd hq) x (sa hx)⟩⟩,
    fun K L ck sk cl sl => h.2 K L ck (sk.trans sd) cl (sl.trans sa)⟩

private lemma mt6Equation {B Δ : Set E} {X A : Set F1PhasePt} {U V : E → F1ZSym}
    (op : IsOpen Δ) (sd : Δ ⊆ B) (oa : IsOpen A) (ca : f1IsConic A) (sa : A ⊆ X)
    (h : h912SymbolEquationV1 0 B X U V) : h912SymbolEquationV1 0 Δ A U V :=
  ⟨fun q hq d x hx => h.1 q (sd hq) d x (sa hx),
    mt6Family op sd oa ca sa h.2.1, mt6Family op sd oa ca sa h.2.2.1,
    fun d n x hx => h.2.2.2 d n x ⟨sd hx.1,sa hx.2⟩⟩

/-- Read the middle edge at the image of the mark. Use the original
associator on a common product and keep the three inverse pairs when
restricting to the triangle. -/
theorem S_h_4_origin_marked_triple_v6_v1
    (edge : T_h_4_origin_edge_v6)
    (joint : T_h_4_origin_joint_associator_v6)
    (triangle : T_h_4_origin_triangle_v6) : T_h_4_origin_marked_triple_v6 := by
  intro D ι _ _ _ s Ω op sub Λ O back geo alg edges p hp i j k o3 z hz f h jets choice retained
  have select := (edge s Ω op sub).2 Λ O back geo alg edges p hp
  have old := (alg p hp).1.2.2.1 i j k
  obtain ⟨B₁,W₁,S₁,a,U,p₁,_,z₁,d₁,g₁,r₁,t₁⟩ := select i j z (old.2.2.1 hz)
  obtain ⟨B₂,W₂,S₂,b,V,p₂,_,z₂,d₂,g₂,r₂,t₂⟩ :=
    select j k (f p z) ((alg p hp).2.2.2.2.2.2.1 i j k hz)
  obtain ⟨B₃,W₃,S₃,c,R,p₃,_,z₃,d₃,g₃,r₃,t₃⟩ := select i k z (old.2.2.2 hz)
  obtain ⟨B,P,pB,zP,sB,sP,C,_⟩ := joint O Λ Ω back op alg edges i j k o3 p hp z hz
  obtain ⟨Δ,W,I,L,Ct,pΔ,zW,fI,hL,sΔ,sW,sI,sL,tri⟩ :=
    triangle O Λ Ω i j k B₁ B₂ B₃ W₁ S₁ W₂ S₂ W₃ S₃ a b c U V R alg g₁ g₂ g₃
      (fun q hq => (d₃ q hq).2) B P sB sP C p pB p₁ p₂ p₃ z zP z₁ z₃ z₂
  have keep {u v : ι} {x : F1PhasePt} {M : Set D} {X Y A N : Set F1PhasePt}
      {e : D → F1ZSym → F1ZSym} {Z : D → F1ZSym}
      (domain : ∀ q ∈ M, X ⊆ (O q).OOp u v ∧ Y ⊆ (O q).OOp v u)
      (picked : ∃ T S H J K l, choice p u v x T S H J K e l ∧ M ⊆ T ∧ X ⊆ K ∧ Y ⊆ J)
      (test : jets M X Z) (sm : Δ ⊆ M) (sa : A ⊆ X) (sn : N ⊆ Y)
      (oa : IsOpen A) (ca : f1IsConic A) : retained u v x Δ A N e Z := by
    obtain ⟨T,S,H,J,K,l,pair,sT,sK,sJ⟩ := picked
    have od := tri.ij.new.paramOpen
    refine ⟨⟨T,S,H,J,K,l,pair,sm.trans sT,sa.trans sK,sn.trans sJ⟩,
      fun q hq => ⟨sa.trans (domain q (sm hq)).1,sn.trans (domain q (sm hq)).2⟩,
      mt6Equation od sm oa ca sa test.1,mt6Equation od sm oa ca sa test.2.1,?_⟩
    intro F G oF sF oG cG sG
    exact test.2.2 F G oF (sF.trans sm) oG cG (sG.trans sa)
  refine ⟨a,b,c,U,V,R,Δ,W,I,L,Ct,pΔ,zW,fI,hL,fun _ m => (sΔ m).1.1.1,tri,?_,?_,?_⟩
  · exact keep d₁ r₁ t₁ (fun _ m => (sΔ m).1.1.2) (sW.trans inter_subset_left)
      (sI.trans inter_subset_left) tri.ij.new.tgtOpen tri.ij.new.tgtConic
  · exact keep d₂ r₂ t₂ (fun _ m => (sΔ m).1.2) (sI.trans inter_subset_right)
      (sL.trans inter_subset_left) tri.jk.new.tgtOpen tri.jk.new.tgtConic
  · exact keep d₃ r₃ t₃ (fun _ m => (sΔ m).2) (sW.trans inter_subset_right)
      (sL.trans inter_subset_right) tri.ik.new.tgtOpen tri.ik.new.tgtConic

end ProjectiveTwistorEinsteinGerms.Cards
end
