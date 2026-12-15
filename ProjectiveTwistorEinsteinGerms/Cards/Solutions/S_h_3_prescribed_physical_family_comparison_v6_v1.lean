module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_physical_family_comparison_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_actual_framed_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_initial_at_every_parameter_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_calibrated_fibre_gluing_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_tile_germs_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix


theorem S_h_3_prescribed_physical_family_comparison_v6_v1
    (supply : T_h_3_prescribed_actual_framed_descent_v6)
    (initial : T_h_3_prescribed_initial_at_every_parameter_v6)
    (germs : T_h_3_selected_tile_germs_v5)
    (glue : T_h_3_calibrated_fibre_gluing_v5) :
    T_h_3_prescribed_physical_family_comparison_v6 := by
  classical
  intro pres src pick unit ret Extension Descent Original
  have old := @supply pres src (@unit) ret
  refine ⟨old.1, @old.2.1, ?_, @old.2.2.2⟩
  intro D ι _ _ _ seed init admissible Q geom
  obtain ⟨d,data,orig⟩ := old.2.2.1 seed init admissible Q geom
  refine ⟨d,?_,orig⟩
  intro Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  obtain ⟨old₀,central,follow⟩ :=
    data Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang
  refine ⟨old₀,central,?_⟩
  intro back hback
  obtain ⟨G,W,V₀,oG,zG,gp,sky,ow,zw,wp,oV₀,zV₀,γ,lab,N,real,H⟩ := follow back hback
  refine ⟨G,W,V₀,oG,zG,gp,sky,ow,zw,wp,oV₀,zV₀,γ,lab,N,?_⟩
  intro dom
  refine ⟨real,?_⟩
  intro B cb hb X₀
  obtain ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,hnext⟩ := H B cb hb
  refine ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,?_⟩
  intro U χ normVal frame
  obtain ⟨local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,fnext⟩ := hnext
  refine ⟨local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,?_⟩
  intro N' up down
  let β := Σ a, ↥(S₁ a)
  obtain ⟨I,i,k,E,Vs,Vt,zs,ts,zt,tt,hits',base,h,ch,tnext⟩ := fnext
  refine ⟨I,i,k,E,Vs,Vt,zs,ts,zt,tt,?_⟩
  intro ref' send rev move Φ ΦInv χInv scale value Tile Good
  obtain ⟨J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,joint,framed,last⟩ := tnext
  refine ⟨hits',base,h,ch,J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,joint,?_,@framed,@last⟩
  have nonzero : ∀ e, ∀ y ∈ E e ×ˢ Vt e, value (i e) (k e) y.1 y.2 ≠ 0 := by
    intro e y m
    have h' := (h e).2.2.2.2.2.2.2.2.2.2.2
    exact ((rule (i e) (k e) _ h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.1).2 y m).1
  intro d₀ hd p Y x lab₀ N₀ ang₀ val meet hit
  obtain ⟨fromHit,tri⟩ := germs O back N' ref' U g I i k E Vs Vt zs ts zt tt nonzero h ch J₁ l L'
    keep atlas good joint M index core p
  refine ⟨fromHit,tri,?_⟩
  have ep (a : Fin M) (u : H3ModQ) (m : (p,u) ∈ core a) : ang₀ a = angle a :=
    ((hC a).2 (p,u) m).2
  have arrows : ∀ a b u, ∃ Q', ∀ v, meet a b u v → hit a b u Q' := by
    intro a b u
    by_cases use : ∃ v, meet a b u v
    · obtain ⟨v,ma,mb,hv⟩ := use
      rw [ep a u ma,ep b v mb] at hv
      obtain ⟨e,hl,hr',_,q,kq,sq⟩ := cover' a b (p,u) ⟨ma,v,mb,hv⟩
      have mq := sq (mem_closedBall_self ht.le)
      exact ⟨_,fun _ _ => ⟨e,q,kq,hl,hr',mq.1,mq.2,rfl⟩⟩
    · exact ⟨id,fun v m => (use ⟨v,m⟩).elim⟩
  choose T hT using arrows
  have mg : p ∈ G := (hb d₀ hd).1.2
  have mp := gp mg
  have mo := (subP _ mp).1
  have oldp := (old₀ _ mp).1
  have same : O p.1 = O₀ p.1 := (old₀ _ mp).2.1
  have ha₀ : IsHoloAtlas 5 Y.UY Y.OY Y.phiY := by
    dsimp only [Y]
    rw [same]
    exact (hcal _ mo).1.1
  have v₀ := (ha _ mo).1
  have top₀ : ∀ i, Y.UOp i ⊆ f1ConicSector := by
    dsimp only [Y]
    rw [same]
    exact fun i => (v₀.2.2.2.2.1 i).1
  have pair₀ : ∀ i j (y : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY y i →
      AtlasInChart Y.OY y j → f1ContactToPhase (atlasCoord Y.phiY y i) t ∈ Y.OOp i j := by
    dsimp only [Y]
    rw [same]
    exact fun i j y t ht => (v₀.2.2.2.2.2.2.2.2.1 y t ht).2.1 i j
  have tri₀ : ∀ i j k (y : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY y i →
      AtlasInChart Y.OY y j → AtlasInChart Y.OY y k →
      f1ContactToPhase (atlasCoord Y.phiY y i) t ∈ Y.O3Op i j k := by
    dsimp only [Y]
    rw [same]
    exact fun i j k y t ht => (v₀.2.2.2.2.2.2.2.2.1 y t ht).2.2.1 i j k
  have hStd : OpIsLocallyStandardModuleAtV2 Y x := by
    dsimp only [Y]
    rw [same]
    exact ((initial seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).1 _ mo).2.1
  have sites : ∀ i, IsCompact (core i) ∧ ∀ u, (p,u) ∈ core i →
      p ∈ (N₀ i).W ∧ u ∈ (N₀ i).V := by
    intro a
    refine ⟨(hC a).1,?_⟩
    intro u m
    exact ((local₀ (index a)).2.2.2.2 (((hC a).2 (p,u) m).1)).2.1
  have hit₀ : ∀ (γ : P1P1Chart) w, ∃ i, ∃ q : H3ModQ,
      P1P1Same γ.1 γ.2 w (ang₀ i).1 (ang₀ i).2 (q 0,q 1) ∧ closedBall (p,q) η ⊆ core i := by
    intro γ w
    obtain ⟨a,q,eq,Dq⟩ := hh p ⟨hd,mem_closedBall_self hr.le⟩ γ w
    refine ⟨a,q,?_,Dq⟩
    rw [ep a q (Dq (mem_closedBall_self hη.le))]
    exact eq
  obtain ⟨α,inst,j,A',Z',fit,cov,eq,pack⟩ :=
    glue O p lab₀ N₀ core η ha₀ (sky p mg) oldp.1 oldp.2.1 pair₀ tri₀ top₀ hStd
      (fun a => real (slot (index a).1)) sites hη hit₀
  exact ⟨α,inst,j,A',Z',fit,cov,eq,T,hT,pack T val
    (fun a b u v m => fromHit _ _ _ _ (hT a b u v m))
    (fun a b c' u v w m₁ m₂ m₃ => tri a b c' u v w m₁ m₂ m₃ _ _ _
      (hT a b u v m₁) (hT b c' v w m₂) (hT a c' u w m₃))⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
