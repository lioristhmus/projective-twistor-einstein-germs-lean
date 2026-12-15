module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_glued_regenerated_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_global_gluing_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_finite_cells_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_named_native_link_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem contactProjection₆ (x : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem transfer₆ {κ : Type} {W : IndependentOperatorTuple κ}
    (ha : IsHoloAtlas 5 W.UY W.OY W.phiY) (d : κ × P9Pt)
    (i j : κ) (hi : AtlasInChart W.OY d i) (hj : AtlasInChart W.OY d j) :
    atlasCoord W.phiY d i ∈ W.OY i j ∧
    W.phiY i j (atlasCoord W.phiY d i) = atlasCoord W.phiY d j := by
  have rev := ha.2.2.2.2.1 _ _ hi
  have e := ha.2.2.2.2.2.1 _ _ _ hi
  have k := ha.2.2.2.2.2.2.1 i d.1 j _ rev (by rw [e]; exact hj)
  rw [e] at k
  exact ⟨k.1,k.2.symm⟩

theorem S_h_4_glued_regenerated_family_v6_v1
    (glue : T_h_4_native_global_gluing_v6)
    (cell : T_h_4_native_finite_cells_v6)
    (box : T_h_4_named_native_link_v6) :
    T_h_4_glued_regenerated_family_v6 := by
  intro k κ V E U C α β _ _ _ _ _ _ _ a Tin R Dg L Y sites H D ι _ _ _
    π O f h p β₀ E₀ A R₀ G B s η t Ω back Λ Z S T val active tri hp hedge hal hπ
    patch zero near near' moving allow sel
  have sk := H.sky_at (π p,f (p,0)) near'.self_of_nhds.1
  have cmp : ∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
      IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
      h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q) := by
    filter_upwards [near] with q hq
    exact ⟨hq.2.1,hq.2.2.1.1,hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,(hal q hq.1).2.2.2.1,hq.2.2.2.2.2.2.1⟩
  have core := val.2.2.2.2.2.1
  have lift (i x) (hx : ((p,(0 : MPt)),x) ∈ A.core i) : ∃ l c, sel i l c ∧ l.v = x := by
    obtain ⟨c,w,m,hw,tr,hv,hm,hit⟩ := moving i x hx
    obtain ⟨l,⟨li,lj,la,lb,lv,lu,ct,cs,hl⟩,_,_⟩ :=
      (box O Z f h (A.lab (A.slot i)) (H.base.rootAtlas.index c) (A.N (A.slot i)) m
        p x w (fun y => A.g (A.slot i) y x)
          (fun y => (H.base.rootAtlas.line c).frame.line ((π y.1,f y),w) 1)).1
        hit univ univ univ_mem univ_mem
    refine ⟨l,c,⟨li,la,?_,hl,lj,?_,?_⟩,lv⟩
    · rw [li]
      exact ((core i).2 _ hx).2
    · rw [zero,lu]
      exact hw
    · dsimp only [allow]
      rw [li,lj,lb,lv,lu]
      exact ⟨hx,ct,cs,hv,hm,tr⟩
  obtain ⟨n,r,l,c,X,all,ev⟩ := cell H π O f h p A allow Ω back Λ hp hedge hal hπ sk.2.1
    cmp (fun i => (core i).1) patch lift
  refine ⟨n,r,l,c,X,all,?_⟩
  filter_upwards [ev,near', (show ContinuousAt (Prod.fst : D × MPt → D) (p,0) from continuousAt_fst).eventually near] with μ live geo ind
  refine ⟨live.1,live.2.1,live.2.2,?_⟩
  intro shaft
  have valid : IsIndependentOperatorObjectV2 (Λ μ.1) (Z μ.1) := ind.2.2.2
  have atlas : IsHoloAtlas 5 (Z μ.1).UY (Z μ.1).OY (Z μ.1).phiY :=
    valid.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨parent,std,h₂,h₃⟩ := geo
  have sky := H.sky_at (π μ.1,f μ) parent
  refine glue O Z f h p A R₀ G n r l X μ B s η t val active tri shaft
    (fun b => ⟨(all b).1.1,(all b).1.2.1,(all b).1.2.2.2.1,(all b).2⟩)
    live.1 live.2.1 live.2.2 atlas sky.1 sky.2.1 std.2.1 ?_
    (fun i j => (valid.2.2.2.2.2.1 i j).1) std valid.2.1
    (fun i => (valid.2.2.2.2.1 i).1) valid.1 ?_
  · intro i j z w hw hi hj
    change f1ContactToPhase (atlasCoord (Z μ.1).phiY z i) w ∈ (Z μ.1).OOp i j
    rw [h₂]
    exact ⟨hw,by rw [contactProjection₆ _ _ hw]; exact (transfer₆ atlas z i j hi hj).1⟩
  · intro i j k z w hw hi hj hk
    change f1ContactToPhase (atlasCoord (Z μ.1).phiY z i) w ∈ (Z μ.1).O3Op i j k
    rw [h₃]
    obtain ⟨ij,e⟩ := transfer₆ atlas z i j hi hj
    refine ⟨hw,?_,?_,?_⟩
    · rw [contactProjection₆ _ _ hw]
      exact ij
    · rw [contactProjection₆ _ _ hw,e]
      exact (transfer₆ atlas z j k hj hk).1
    · rw [contactProjection₆ _ _ hw]
      exact (transfer₆ atlas z i k hi hk).1

end ProjectiveTwistorEinsteinGerms.Cards
end
