module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_optical_coupling_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_short_ray_comparison_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_identity_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

private theorem calibratedOpenV6 {ι : Type} {S : RayTuple ι} {V R}
    (h : IsContactDualTranslation S V R) (i : ι) : IsOpen (V i) := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  exact (h.1.1 i).1

private theorem sourceMemberV6 {ι : Type} {S : RayTuple ι} {V R} {i i' : ι}
    {X Y Z : P81SourceComparison} {y : R4Y}
    (h : IsCalibratedChartTransition S V R i i' X)
    (hy : y ∈ ((X.comp Y).comp Z.inverse).ray.source) : y ∈ V i := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y₀,T⟩
  exact (h.2.2 y hy.1.1).2.1

-- When there is no target to enforce membership in the source chart,
-- use the centrally saturated choice. Preserve the original choices on
-- every actual leg.
private theorem chooseCalibrationV6 (cal : T_8_1_contact_dual_calibration_v1)
    {ι A : Type} [Fintype ι] {S : RayTuple ι} {Λ : ℂ} {V R}
    (hs : IsRayObjectT Λ S) (hv : IsContactDualTranslation S V R)
    (a b : Bool) (z : R4Z) (i : ι) (hi : r4Sees S 0 a b z i)
    (h : ∀ _ : A, r4Coord S 0 a b z i ∈ V i) :
    ∃ V' R', IsContactDualTranslation S V' R' ∧ r4Coord S 0 a b z i ∈ V' i ∧
      ∀ _ : A, V' = V ∧ R' = R := by
  by_cases ha : Nonempty A
  · exact ⟨V,R,hv,h ha.some,fun _ => ⟨rfl,rfl⟩⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨V',R',hv',sat⟩ := (cal.2.1 Λ ι inferInstance _ hs).1
  exact ⟨V',R',hv',sat a b z i hi,fun e => (ha ⟨e⟩).elim⟩

/-- Shrink the open incidence set and the joint inverse patch around the
same centre. Read the actual parallel pencil in this calibrated chart.
Only the empty diagram can require a new calibration. -/
theorem S_8_1_marked_optical_coupling_v6_v1
    (family : T_8_1_marked_short_ray_comparison_v6)
    (opt : T_j_4_optical_identity_v6)
    (cal : T_8_1_contact_dual_calibration_v1) :
    T_8_1_marked_optical_coupling_v6 := by
  classical
  unfold T_8_1_marked_optical_coupling_v6
  intro evaluated finiteRead reads rt lift ι A ii ia κ ik k Ω L S T hS hT aS aT H patch P₀ Z₀ hP hPO hZ core
  obtain ⟨δ,hδ,points⟩ := family S T hS hT aS aT H P₀ Z₀ hP hPO hZ
  refine ⟨δ,hδ,?_⟩
  intro a b
  obtain ⟨s,r,cover,good⟩ := points a b
  refine ⟨s,r,cover,?_⟩
  intro center hc
  obtain ⟨hr,ρ,i,c,b',j,f,F,K,K',d,u,τ,hρ,hi,hτ,legs,coh,images,fibres⟩ := good center hc
  refine ⟨hr,ρ,i,c,b',j,f,F,K,K',d,u,τ,hρ,hi,hτ,legs,coh,images,?_⟩
  intro q hq
  obtain ⟨hqΩ,hqy,V₀,R₀,W,U,h,P,hV₀,hleg,re,C,g,D',g',N,hC,hlift,targets,op,mem,compares,
    inverse,graphs⟩ := fibres q hq
  let z := center.val.2
  let w := r4Coord (S q) 0 a b z i
  have hs := hS.2.2.1 q hqΩ
  have seen : r4Sees (S q) 0 a b z i := (graphs (0,z) mem).1
  have mem₀ (e : A) : w ∈ V₀ i := by
    obtain ⟨i',j',X,Y,Z,hX,_,_,he,_⟩ := compares e
    have hw := (re.self_of_nhds.2 e).1
    rw [he] at hw
    exact sourceMemberV6 hX hw
  obtain ⟨V,R,hV,hw,same⟩ := chooseCalibrationV6 cal hs hV₀ a b z i seen mem₀
  refine ⟨hqΩ,hqy,V,R,W,U,h,P,hV,?_,re,?_⟩
  · intro e
    rw [(same e).1,(same e).2]
    exact hleg e
  let slot := fun v : MPt × R4Z => ((q,v.1),v.2)
  let coord := fun v => r4Chart S a b i (slot v)
  have analytic : AnalyticAt ℂ (r4Chart S a b i) (slot (0,z)) := ((hS.2.2.2 q hqΩ).2 a b z i seen).2.1
  have slotAt : ContinuousAt slot (0,z) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have coordAt : ContinuousAt coord (0,z) := analytic.continuousAt.comp slotAt
  obtain ⟨N',sub,op',mem'⟩ := _root_.mem_nhds_iff.mp
    ((op.eventually_mem mem).and
      ((slotAt.eventually analytic.eventually_analyticAt).and
        (coordAt.eventually (((calibratedOpenV6 hV i).eventually_mem hw).and re))))
  have finiteAt (y : R4Y) (hy : y ∈ V i)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (τ₀ σ : E × ℂ → ℂ) (x : E × ℂ) (d₀ u₀ : A → E → ℂ)
      (fr : evaluated τ₀ σ x)
      (hd : ∀ m, AnalyticAt ℂ (d₀ m) x.1 ∧ AnalyticAt ℂ (u₀ m) x.1 ∧ d₀ m x.1 ≠ 0) :
      finiteRead (r4Y (S q) i y) (R i y) τ₀ σ x
        (fun m => d₀ m ∘ Prod.fst) (fun m => u₀ m ∘ Prod.fst) := by
    refine ⟨fr,?_⟩
    intro z₀ f₀ g₀ n a₀ ha hx
    obtain ⟨unit,wedge,basis,ev,tr,mv⟩ :=
      (opt (S q) V R i y hs hV hy).2.2 τ₀ σ x fr.1 n a₀ ha hx
    refine ⟨unit,wedge,basis,ev,tr,?_⟩
    intro m
    exact mv (d₀ m ∘ Prod.fst) (u₀ m ∘ Prod.fst)
      ((hd m).1.comp analyticAt_fst) ((hd m).2.1.comp analyticAt_fst) (hd m).2.2
  choose i' j' X B Q hX hB hQ he cmp using compares
  refine ⟨C,g,D',g',N',hC,hlift,targets,op',mem',i',j',X,B,Q,?_,?_,?_⟩
  · intro e
    rw [(same e).1,(same e).2]
    exact ⟨hX e,hB e,hQ e,he e,fun v hv => cmp e v (sub hv).1⟩
  · intro Q₀ τ₀ o A₀ w₀ t₀
    obtain ⟨B₀,σ,ρ₀,F₀,hpos,hF,left,right,roots,ε,hε,short⟩ := inverse
    refine ⟨B₀,σ,ρ₀,F₀,hpos,hF,left,right,roots,?_⟩
    have hB₀ : ContinuousAt B₀ (A₀ o) := right.self_of_nhds.1.continuousAt
    have hn : B₀ (A₀ o) ∈ N' := by
      rw [left.self_of_nhds]
      exact mem'
    obtain ⟨s₀,hs₀,small⟩ := Metric.mem_nhds_iff.mp
      ((hB₀.eventually (op'.eventually_mem hn)).and right)
    let δ₀ := min ε s₀
    have hδ₀ : 0 < δ₀ := lt_min hε hs₀
    refine ⟨δ₀,hδ₀,?_⟩
    intro y hy η ξ D pot
    have subY : y ∈ ball w₀ ε := ball_subset_ball (min_le_left _ _) hy
    have subT : D ⊆ ball t₀ ε := ball_subset_ball (min_le_left _ _)
    have close (t : ℂ) (ht : t ∈ D) : ((q,y),t) ∈ ball (A₀ o) s₀ := by
      change ((q,y),t) ∈ ball ((q,w₀),t₀) s₀
      simp only [Metric.mem_ball,Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hs₀,lt_of_lt_of_le hy (min_le_right ε s₀)⟩,lt_of_lt_of_le ht (min_le_right ε s₀)⟩
    obtain ⟨first,second,parallel,atTime⟩ := short y subY
    have ht₀ : t₀ ∈ D := mem_ball_self hδ₀
    have coordEq (t : ℂ) (ht : t ∈ D) : coord (B₀ ((q,y),t)) = y :=
      congrArg (fun m => m.1.2) (small (close t ht)).2.2.1
    have here := (sub (small (close t₀ ht₀)).1).2.2
    rw [coordEq t₀ ht₀] at here
    have hd (m : A) : AnalyticAt ℂ (d m) (q,y) ∧ AnalyticAt ℂ (u m) (q,y) ∧ d m (q,y) ≠ 0 := by
      obtain ⟨_,hd,hu,hn,_⟩ := (legs m).2.2.2.1 (q,y) here.2.1
      exact ⟨hd,hu,norm_pos_iff.mp ((hδ.trans hr).trans hn)⟩
    have par := fun c b t (ht : t ∈ D) => parallel c b t (subT ht)
    refine ⟨⟨isOpen_ball,fun t ht => first.2 t (subT ht)⟩,
      ⟨isOpen_ball,fun t ht => second.2 t (subT ht)⟩,par,?_⟩
    intro Y W₀ A₁ H₀ plane Z
    have reg : ∀ t ∈ D, deriv η t ≠ 0 := by
      intro t ht
      obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_⟩ := atTime t (subT ht)
      exact ne
    have ident := opt (S q) V R i y hs hV here.1
    obtain ⟨der,unique,point⟩ := ident.2.1 g η D isOpen_ball
      (convex_ball t₀ δ₀).isPreconnected reg par
    refine ⟨here.1,ident.1,der,unique,?_⟩
    intro t ht v l l' μ
    obtain ⟨hv,hBv,hA,hBA,hChart,hCoord,hClock,hη,hξ,hRad,hl,hNull,hl',hpot,hTr,hdim,
      hX₀,hTheta,hSlice,hσ,hfr,pencil⟩ := atTime t (subT ht)
    have hsmall := small (close t ht)
    have ey : r4Coord (S q) v.1 a b v.2 i = y := coordEq t ht
    have et : τ ((q,v.1),v.2) = t := congrArg Prod.snd hA
    refine ⟨hsmall.1,hBv,hA,hBA,hChart,hCoord,hClock,hη,hξ,hRad,hl,hNull,hl',hpot,hTr,hdim,
      hX₀,hTheta,hSlice,hσ,hfr,ey,et,finiteAt y here.1 Prod.snd σ ((q,y),t) d u
        hsmall.2.2.2.2 hd,?_,pencil⟩
    intro I
    obtain ⟨e,coeff,slice,cauchy,eval,move,transport,read⟩ := point t ht
    refine ⟨e,coeff,slice,cauchy,eval,move,read Prod.snd σ ((q,y),t) hfr rfl,read,?_⟩
    intro m w' J Y' W' B' t'
    have act := cmp m v hv
    dsimp only at act
    rw [(same m).2.symm,ey,et] at act
    obtain ⟨all,onEval,onMove⟩ := transport J Y' W' (d m (q,y)) (u m (q,y))
      (fun c b => (act.2.1 (c,b)).1)
    exact ⟨act.1,all,onEval,onMove,act.2.2.1⟩
  intro v hv w'
  obtain ⟨hv₀,ha,hw',eqs⟩ := sub hv
  obtain ⟨hc,hc',hcoord,hclock,tests⟩ := graphs v hv₀
  refine ⟨hc,hc',hcoord,hclock,hw',?_⟩
  intro γ ζ t E E' O G o γq ζq hγ hζ ev tO hG T₀ Y d₀ u₀ T₁
  obtain ⟨ht,hn,root,unit,roots,frames⟩ := tests γ ζ t E E' O G hγ hζ ev tO hG
  refine ⟨ht,hn,root,unit,roots,?_⟩
  intro b₀ hb₀
  obtain ⟨σ,hσ,fr,real,law,change⟩ := frames b₀ hb₀
  refine ⟨σ,hσ,fr,?_,real,?_,change⟩
  · have ev₀ : ((q,γ o),ζ o) = slot v := congrArg slot ev
    have y₀ : Y q = (q,w') := Prod.ext rfl (congrArg (r4Chart S a b i) ev₀)
    have aY : AnalyticAt ℂ Y q := by
      have at' : AnalyticAt ℂ (fun q => (q,t)) q := analyticAt_id.prod analyticAt_const
      exact analyticAt_id.prod (ha.comp_of_eq
        ((analyticAt_id.prod (hγ.comp_of_eq at' rfl)).prod (hζ.comp_of_eq at' rfl)) ev₀)
    refine finiteAt w' hw' T₀ σ o d₀ u₀ fr.self_of_nhds ?_
    intro m
    obtain ⟨_,hd,hu,hn,_⟩ := (legs m).2.2.2.1 (q,w') eqs.1
    refine ⟨hd.comp_of_eq aY y₀,hu.comp_of_eq aY y₀,?_⟩
    change d m (Y q) ≠ 0
    rw [y₀]
    exact norm_pos_iff.mp ((hδ.trans hr).trans hn)
  intro l hl hl₀ hs₀
  obtain ⟨agree,read⟩ := law l hl hl₀ hs₀
  refine ⟨agree,?_⟩
  filter_upwards [read] with t' ht'
  intro s' c'
  refine ⟨ht'.1,ht'.2.1,ht'.2.2.1,?_⟩
  intro m
  rw [(same m).1,(same m).2]
  exact ht'.2.2.2 m

end ProjectiveTwistorEinsteinGerms.Cards
end
