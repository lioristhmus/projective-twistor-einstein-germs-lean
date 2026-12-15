module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_tile_germs_v5
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix


private theorem fibreFactor (a b : Bool) (x y : ℂ) (h : P1Same a x b y) :
    p1FactorCoord a b x = y := by
  by_cases e : a = b
  · simpa [P1Same,p1FactorCoord,e] using h
  · simp [P1Same,e] at h
    simpa [p1FactorCoord,e,eq_comm] using h.2

private theorem fibreMove (a b : P1P1Chart) (x y : H3ModQ)
    (h : P1P1Same a.1 a.2 (x 0,x 1) b.1 b.2 (y 0,y 1)) :
    (![ (p1p1Coord a b (x 0,x 1)).1, (p1p1Coord a b (x 0,x 1)).2 ] : H3ModQ) = y := by
  funext i
  fin_cases i
  · exact fibreFactor _ _ _ _ h.1
  · exact fibreFactor _ _ _ _ h.2

private theorem fibreSlice {D X Y : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : D → X → Y} {p : D} {q : X} (h : AnalyticAt ℂ (fun z : D × X => F z.1 z.2) (p,q)) :
    AnalyticAt ℂ (F p) q :=
  h.comp (f := fun z => (p,z)) (analyticAt_const.prod analyticAt_id)

private theorem fibreTube {V W : Set H3ModQ} {r a b : ℝ} (s : V ⊆ W)
    (u : r ≤ a) (v : r ≤ b) : h3Tube V r r ⊆ h3Tube W a b :=
  fun _ h => ⟨h.1,s h.2.1,h.2.2.1.trans_le u,h.2.2.2.1.trans_le v,h.2.2.2.2.trans_le v⟩

theorem S_h_3_selected_tile_germs_v5_v1 : T_h_3_selected_tile_germs_v5 := by
  classical
  intro D ι β _ _ O back N' ref U g Germ lift lower I i k E Vs Vt zs ts zt tt
    send rev move Φ ΦInv χInv scale value Tile Good nonzero h ch J₁ l L' keep
    atlas left right good joint M index core p Y lab₀ N₀ ang₀ val meet hit
  have fromHit : ∀ a b u Q', hit a b u Q' →
      H3FibreEdgeV5 O p (lab₀ a) (lab₀ b) (N₀ a) (N₀ b) u Q' (val a b) := by
    rintro a b u _ ⟨e,v,kv,hl,hr',mp,mu,rfl⟩
    change i (l e) = index a at hl
    change k (l e) = index b at hr'
    dsimp only [lab₀,N₀,val]
    rw [← hl,← hr']
    obtain ⟨_,_,sub,_,_,_,st,_,_,_,_,_,le1,_,le2,_,_,_,_,o0,_,_,s0,prho,er,et,dat,_⟩ :=
      good e v kv
    obtain ⟨_,oS,_,_,_,ps,pt,_,_,ap,_,ac,_,_,su,mv,ov,sc,map,_⟩ := h (l e)
    have mp' := sub mp
    let D₀ := (atlas e v).2.2.2.1
    let r₀ := (atlas e v).2.2.2.2.2.2.2.2.1
    have subV : D₀ ⊆ Vt (l e) := s0.trans st
    have tsub : h3Tube D₀ r₀ r₀ ⊆ h3Tube (Vt (l e)) (zt (l e)) (tt (l e)) :=
      fibreTube subV (er.trans le1) (et.trans le2)
    obtain ⟨_,_,_,_,_,_,symbol,_,_,semi,_⟩ := dat p mp
    have mf := map p mp'
    refine ⟨D₀,Vs (l e),r₀,min (zs (l e)) (ts (l e)),Φ (l e) p,scale (l e) p,
      o0,mu,oS,prho,lt_min ps pt,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun q m => (sc p mp' q (subV m)).1
    · intro q m
      exact (fibreSlice (F := move (i (l e)) (k (l e))) (ac (p,q) ⟨mp',subV m⟩)).continuousAt.continuousWithinAt
    · exact fun w hw => fibreSlice (F := Φ (l e)) (ap (p,w) ⟨mp',tsub hw⟩)
    · exact fun w hw => mf.2.2.1 w (tsub hw)
    · exact fun w hw => (ch (l e)).2.2 p mp' |>.2.2 w (tsub hw)
    · intro q hq
      refine ⟨ov (p,q) ⟨mp',subV hq⟩,(sc p mp' q (subV hq)).2.2,?_⟩
      have ax := mf.2.2.2.2 q (subV hq) 1 one_ne_zero
      rw [mul_one] at ax
      exact ax
    · intro T S r' s' oT subT oS' subS rr le ss le' cm pm
      exact semi S T s' s' r' r' oS' subS oT (subT.trans s0) ss (le'.trans (min_le_left _ _))
        ss (le'.trans (min_le_right _ _)) rr (le.trans er) rr (le.trans et) cm pm
    · exact fun q hq => nonzero (l e) (p,q) ⟨mp',subV hq⟩
    · exact fun w hw => symbol w ⟨s0 hw.1,hw.2⟩
  have tri : ∀ a b c' u v w, meet a b u v → meet b c' v w → meet a c' u w →
      ∀ Q₁ Q₂ Q₃, hit a b u Q₁ → hit b c' v Q₂ → hit a c' u Q₃ →
      opModPrincipal 0 (Q₁ (Q₂ opModGen0)) (u 0,u 1) 1 = val a c' u := by
    rintro a b c' u v w h₁ _ _ _ _ _ ⟨e₁,v₁,k₁,l₁,r₁,m₁,u₁,rfl⟩
      ⟨e₂,v₂,k₂,l₂,r₂,m₂,u₂,rfl⟩ ⟨e₃,v₃,k₃,l₃,r₃,m₃,u₃,rfl⟩
    have eq : move (i (l e₃)) (k (l e₁)) p u = v := by
      change i (l e₃) = index a at l₃
      change k (l e₁) = index b at r₁
      rw [l₃,r₁]
      exact fibreMove (ang₀ a) (ang₀ b) u v h₁.2.2
    have mem : move (i (l e₃)) (k (l e₁)) p u ∈ (atlas e₂ v₂).2.2.2.1 := eq.symm ▸ u₂
    have ht0 := joint e₃ e₁ e₂ v₃ v₁ v₂ k₃ k₁ k₂ (l₁.trans l₃.symm)
      (l₂.trans r₁.symm) (r₂.trans r₃.symm) p m₃ m₁ m₂ u u₃ u₁ mem
    obtain ⟨U₀,r₀,ri,rj,rk₀,rk,H₀⟩ := ht0.2
    have out := H₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p H₀.2.1
    have here := out.2.2.2.2.2.2.2.2.2.2.2.1 u (mem_ball_self H₀.2.2.2.1)
    change i (l e₃) = index a at l₃
    change k (l e₃) = index c' at r₃
    dsimp only [val]
    rw [← l₃,← r₃]
    exact here
  exact ⟨fromHit,tri⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
