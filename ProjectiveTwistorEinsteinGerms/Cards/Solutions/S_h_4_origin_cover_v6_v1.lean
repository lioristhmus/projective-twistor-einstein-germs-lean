module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_cover_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_incidence_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_marked_triple_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_moving_triangle_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


theorem S_h_4_origin_cover_v6_v1
    (inc : T_h_4_origin_incidence_v6)
    (marked : T_h_4_origin_marked_triple_v6)
    (family : T_h_4_origin_moving_triangle_v6) :
    T_h_4_origin_cover_v6 := by
  intro D ι β E _ _ _ seed Ω op sub L O back geo alg ed o3 R G H B r η t val le live pg charts
  have ci := inc O R G H B r η t val charts
  obtain ⟨_,_,pt,_,vr,_,_,_,tiles,_⟩ := val
  have vv := fun i => And.intro (vr i).1 (vr i).2.1
  unfold H4OriginCoverV6
  intro meets pair K M F A jets choice retained fits δ pd
  apply ci.2 (fun l m n => fits l m n δ)
  intro l m n x hx
  obtain ⟨pG,my,mw,_,_,_,xz,e,f,g,el,en,fl,fm,gm,gn,ex,fx,gx⟩ :=
    (ci.1 l m n).2 x hx
  let i := H.left e
  let j := H.right f
  let k := H.right e
  let p := x.1
  let q := x.2
  let y := M i j p q
  let w := M i k p q
  let z := (H.N i).f p (![0,q 0,q 1], ![1,0,0])
  have ey : y = M (H.slot l) (H.slot m) p q := by dsimp only [y,i,j]; rw [el,fm]
  have ew : w = M (H.slot l) (H.slot n) p q := by dsimp only [w,i,k]; rw [el,en]
  have z3 : z ∈ (O p.1).O3Op (H.lab i) (H.lab j) (H.lab k) := by
    dsimp only [z,i,j,k]
    rw [el,fm,en]
    exact xz
  have mp := ex (mem_closedBall_self pt.le)
  have mf := fx (mem_closedBall_self pt.le)
  have mg : (p,y) ∈ (H.tile g).W ×ˢ (H.tile g).X := by
    rw [ey]
    exact gx (mem_closedBall_self pt.le)
  obtain ⟨a,b,c,U,V,R',Δ,W,I,J,Ct,po,zw,zi,zj,sΔ,tri,qa,qb,qc⟩ :=
    marked seed Ω op sub L O back geo alg ed p.1 (pg p pG) _ _ _ (o3 _ _ _) z z3
  have controls := family O R G H vv tiles le live e f g (fl.trans el.symm)
    (gm.trans fm.symm) (gn.trans en.symm) p mp.1 mf.1 mg.1 q mp.2 mf.2 mg.2
    Δ W I J a b c U V R' Ct po zw zi zj tri
  obtain ⟨N,d,bj,bk,win⟩ := controls.2 δ pd
  have px : (p,y) ∈ H.core m := by rw [ey]; exact my
  have py : (p,w) ∈ H.core n := by rw [ew]; exact mw
  exact ⟨N ×ˢ ball q d,win.1.prod isOpen_ball,
    ⟨win.2.1,mem_ball_self win.2.2.2.1⟩,x,hx,e,f,g,el,en,fl,fm,gm,gn,
    px,py,controls.1,a,b,c,U,V,R',Δ,W,I,J,Ct,po,zw,zi,zj,sΔ,tri,qa,qb,qc,
    N,d,bj,bk,rfl,win⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
