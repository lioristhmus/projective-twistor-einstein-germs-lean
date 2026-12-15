module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_tile_coincidence_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_moving_family_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_analytic_physical_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_physical_family_comparison_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_initial_at_every_parameter_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parametric_atlas_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_tile_germs_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix


theorem S_h_3_prescribed_analytic_physical_family_v6_v1
    (supply : T_h_3_prescribed_physical_family_comparison_v6)
    (initial : T_h_3_prescribed_initial_at_every_parameter_v6)
    (germs : T_h_3_selected_tile_germs_v5)
    (rel : T_h_3_parametric_atlas_intertwiners_v5)
    (mov : T_h_3_moving_family_intertwiners_v5)
    (coincide : T_h_3_tile_coincidence_v5) :
    T_h_3_prescribed_analytic_physical_family_v6 := by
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
  obtain ⟨J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,joint,physical,framed,last⟩ := tnext
  have nonzero : ∀ e, ∀ y ∈ E e ×ˢ Vt e, value (i e) (k e) y.1 y.2 ≠ 0 := by
    intro e y m
    have h' := (h e).2.2.2.2.2.2.2.2.2.2.2
    exact ((rule (i e) (k e) _ h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.1).2 y m).1
  have han : ∀ e, AnalyticOnNhd ℂ
      (fun y : (D × MPt) × H3ModQ => value (i e) (k e) y.1 y.2) (E e ×ˢ Vt e) := by
    intro e
    have h' := (h e).2.2.2.2.2.2.2.2.2.2.2
    exact (rule (i e) (k e) _ h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.1).1
  refine ⟨hits',base,h,ch,J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,joint,
    physical,?_,coincide O back N' ref' U g I i k E Vs Vt zs ts zt tt h J₁ l L' keep atlas good,
    ?_,?_,@framed,@last⟩
  · intro p mark N₀ val hit G₀
    have ep (s : D) (a : Fin M) (u : H3ModQ) (m : (p s,u) ∈ core a) :
        (O s).modPatch (mark a) = angle a :=
      ((hC a).2 (p s,u) m).2
    have cv (s : D) (a b : Fin M) (u v : H3ModQ)
        (m : (p s,u) ∈ core a ∧ (p s,v) ∈ core b ∧ P1P1Same (angle a).1 (angle a).2
          (u 0,u 1) (angle b).1 (angle b).2 (v 0,v 1)) :
        (p s,u) ∈ core a ∧ (p s,v) ∈ core b ∧ P1P1Same ((O s).modPatch (mark a)).1
          ((O s).modPatch (mark a)).2 (u 0,u 1) ((O s).modPatch (mark b)).1
          ((O s).modPatch (mark b)).2 (v 0,v 1) := by
      rw [ep s a u m.1,ep s b v m.2.1]
      exact m
    refine @rel D ι (Fin M) _ _ _ O B G₀ mark N₀ angle core η val hit
      (oG.preimage (continuous_id.prodMk continuous_const))
      (fun d m => (hb d m).1.2) cb (fun a => (hC a).1) hη
      (fun s ms => hh (p s) ⟨ms,mem_closedBall_self hr.le⟩) ep ?_ ?_ ?_ ?_
    · intro s mg Y
      let p : D × MPt := (s,0)
      change p ∈ G at mg
      have mp := gp mg
      have mo := (subP _ mp).1
      have oldp := (old₀ _ mp).1
      have same : O p.1 = O₀ p.1 := (old₀ _ mp).2.1
      have ha₀ : IsHoloAtlas 5 Y.UY Y.OY Y.phiY := by
        dsimp only [Y]
        rw [same]
        exact (hcal _ mo).1.1
      have v₀ := (ha _ mo).1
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
      have hStd : OpIsLocallyStandardModuleAtV2 Y 0 := by
        dsimp only [Y]
        rw [same]
        exact ((initial seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).1 _ mo).2.1
      exact ⟨ha₀,sky p mg,oldp.1,oldp.2.1,pair₀,tri₀,hStd⟩
    · intro s _ a b u v m
      obtain ⟨e,hl,hr',me,q,kq,sq⟩ := cover' a b (p s,u) ⟨m.1,v,m.2⟩
      have mq := sq (mem_closedBall_self ht.le)
      refine ⟨?_,_,e,q,kq,hl,hr',mq.1,mq.2,rfl⟩
      change i (l e) = index a at hl
      change k (l e) = index b at hr'
      dsimp only [val]
      rw [← hl,← hr']
      exact (han (l e) (p s,u) ((compactL e).2 me)).comp
        (f := fun y : D => ((y,(0 : MPt)),u))
        ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
    · intro s _
      exact (germs O back N' ref' U g I i k E Vs Vt zs ts zt tt nonzero h ch J₁ l L'
        keep atlas good joint M index core (p s)).1
    · intro s _ a b c' u v w mab mbc mac
      exact (germs O back N' ref' U g I i k E Vs Vt zs ts zt tt nonzero h ch J₁ l L'
        keep atlas good joint M index core (p s)).2 a b c' u v w
          (cv s a b u v mab) (cv s b c' v w mbc) (cv s a c' u w mac)
  · rintro ⟨s,x⟩ ⟨ms,mx⟩
    obtain ⟨a,u,_,hu⟩ := cover (s,0) ⟨ms,rfl⟩ (false,false) (0,0)
    have hc : ((s,x),u) ∈ K a := by
      apply hu
      rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      exact max_le (max_le hr.le (mem_closedBall.mp mx)) hr.le
    exact ((hK a).2 _ hc).1.2.1
  · intro p mark N₀ val hit act maps Ynew B' cB' bM G' oG' bg' sg' has Hm
    have ep (s : D × MPt) (a : Fin M) (u : H3ModQ) (m : (p s,u) ∈ core a) :
        (O s.1).modPatch (mark a) = angle a :=
      ((hC a).2 (p s,u) m).2
    have cv (s : D × MPt) (a b : Fin M) (u v : H3ModQ)
        (m : (p s,u) ∈ core a ∧ (p s,v) ∈ core b ∧ P1P1Same (angle a).1 (angle a).2
          (u 0,u 1) (angle b).1 (angle b).2 (v 0,v 1)) :
        (p s,u) ∈ core a ∧ (p s,v) ∈ core b ∧ P1P1Same ((O s.1).modPatch (mark a)).1
          ((O s.1).modPatch (mark a)).2 (u 0,u 1) ((O s.1).modPatch (mark b)).1
          ((O s.1).modPatch (mark b)).2 (v 0,v 1) := by
      rw [ep s a u m.1,ep s b v m.2.1]
      exact m
    refine @mov D ι (Fin M) _ _ _ Ynew B' Hm mark N₀ angle core η val hit
      oG' bg' cB' (fun a => (hC a).1) hη (fun s ms => hh (p s) (bM ms)) ep ?_ ?_ ?_ ?_
    · intro s mg _
      let p := s
      let Y := O p.1
      have mm : p ∈ G := sg' mg
      have mp := gp mm
      have mo := (subP _ mp).1
      have oldp := (old₀ _ mp).1
      have same : O p.1 = O₀ p.1 := (old₀ _ mp).2.1
      have ha₀ : IsHoloAtlas 5 Y.UY Y.OY Y.phiY := by
        dsimp only [Y]
        rw [same]
        exact (hcal _ mo).1.1
      have v₀ := (ha _ mo).1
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
      exact ⟨ha₀,sky p mm,oldp.1,oldp.2.1,pair₀,tri₀,has s mg⟩
    · intro s _ a b u v m
      obtain ⟨e,hl,hr',me,q,kq,sq⟩ := cover' a b (p s,u) ⟨m.1,v,m.2⟩
      have mq := sq (mem_closedBall_self ht.le)
      refine ⟨?_,_,e,q,kq,hl,hr',mq.1,mq.2,rfl⟩
      change i (l e) = index a at hl
      change k (l e) = index b at hr'
      dsimp only [val]
      rw [← hl,← hr']
      exact (han (l e) (p s,u) ((compactL e).2 me)).comp
        (f := fun y : D × MPt => (y,u))
        (analyticAt_id.prod analyticAt_const)
    · intro s _
      exact (germs O back N' ref' U g I i k E Vs Vt zs ts zt tt nonzero h ch J₁ l L'
        keep atlas good joint M index core (p s)).1
    · intro s _ a b c' u v w mab mbc mac
      exact (germs O back N' ref' U g I i k E Vs Vt zs ts zt tt nonzero h ch J₁ l L'
        keep atlas good joint M index core (p s)).2 a b c' u v w
          (cv s a b u v mab) (cv s b c' v w mbc) (cv s a c' u w mac)


end ProjectiveTwistorEinsteinGerms.Cards
end
