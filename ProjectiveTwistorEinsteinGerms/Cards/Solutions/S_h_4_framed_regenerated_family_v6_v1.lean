module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_framed_regenerated_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_glued_regenerated_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_fixed_cone_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_returned_ratio_on_open_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_root_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_vector_readout_v6
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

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

theorem S_h_4_framed_regenerated_family_v6_v1
    (layer : T_h_4_glued_regenerated_family_v6)
    (common : T_h_4_fixed_cone_parent_v6)
    (compare : T_h_4_returned_ratio_on_open_parent_v6)
    (relative : T_h_4_relative_root_descent_v6)
    (cal : T_h_4_native_vector_readout_v6) :
    T_h_4_framed_regenerated_family_v6 := by
  classical
  intro k κ V₀ E U₀ C α β _ _ _ _ _ _ _ a₀ Tin R Dg L₀ Y₀ sites H D ι _ _ _
    π O f h p β₀ E₀ A R₀ G B s η t Ω back Λ Z S T val active tri pB og frame hp hedge hal hπ
    patch zero hf near near' moving allow sel
  obtain ⟨n,r,L,c,V,all,ev⟩ := layer H π O f h p A R₀ G B s η t Ω back Λ val active tri hp
    hedge hal hπ patch zero near (near'.mono fun y hy => ⟨hy.1,hy.2.1,hy.2.2.2⟩) moving
  refine ⟨n,r,L,c,V,all,ev,?_⟩
  have marked : (p,(0 : MPt)) ∈ B ×ˢ closedBall (0 : MPt) s := ⟨pB,mem_closedBall_self val.1.le⟩
  have cp := val.2.2.2.2.2.1
  have vx := val.2.2.2.2.1
  obtain ⟨δ₀,fin,d,Z₀,chart,cover,match₀⟩ :=
    common A n r V (p,0) η (fun b => (all b).2.1) (fun i => (cp i).1)
      ev.self_of_nhds.2.1 val.2.1 (val.2.2.2.2.2.2.1 _ marked)
  have fixed : ∀ᶠ μ : D × MPt in 𝓝 (p,0),
      ∀ i, (Z μ.1).modPatch (L i).j = (Z p).modPatch (L i).j := by
    refine eventually_all.mpr fun i => ?_
    have li := (all i).1.2.2.2.2.1
    have anchor := (H.base.rootCore_actual (c i) ((all i).1.2.2.2.2.2.1)).2.1
    rw [li]
    have hc : ContinuousAt (fun μ : D × MPt => (π μ.1,f (p,0))) (p,0) :=
      (hπ.continuousAt.comp (f := (Prod.fst : D × MPt → D)) continuousAt_fst).prodMk continuousAt_const
    exact hc.eventually (H.modPatch_locally_constant (c i) (π p,f (p,0)) anchor)
  have pr : AnalyticAt ℂ (fun μ : D × MPt => (π μ.1,f μ)) (p,0) :=
    (hπ.comp (f := (Prod.fst : D × MPt → D)) analyticAt_fst).prod hf
  have nearC : ∀ᶠ μ in 𝓝 (p,(0 : MPt)), μ ∈ closedBall (p,0) η := closedBall_mem_nhds _ val.2.1
  have nearG : ∀ᶠ μ in 𝓝 (p,(0 : MPt)), μ ∈ G := og.mem_nhds (val.2.2.2.1 marked)
  obtain ⟨S₀,hs,op₀,mem₀⟩ := _root_.mem_nhds_iff.mp
    (((ev.and near').and ((show ContinuousAt (Prod.fst : D × MPt → D) (p,0) from
      continuousAt_fst).eventually near)).and
      ((fixed.and pr.eventually_analyticAt).and
        (nearC.and nearG)))
  refine ⟨S₀,δ₀,fin,d,Z₀,?_⟩
  intro l u σ U q a label Y w ρ tilt ratio window root native vector solves
  have within : S₀ ⊆ G := fun μ m => (hs m).2.2.2
  have cores (i) (z) (hz : z ∈ U i) := (chart i).2.2.2.2 z hz
  have qIn (i) (z) (hz : z ∈ U i) : q i z ∈ (l i).St := (all (d i)).2.2 (cores i z hz).2.1
  have ins (μ) (m : μ ∈ S₀) (i) (z) (hz : z ∈ U i) : (μ,q i z) ∈ A.core (u i) :=
    (cores i z hz).2.2 μ (hs m).2.2.1
  have gμ (μ) (m : μ ∈ S₀) (i) : μ ∈ (l i).Ω := (hs m).1.1.1.1 _
  have calμ (μ) (m : μ ∈ S₀) (i) (z) (hz : z ∈ U i) :=
    cal O Z f h p (l i) μ (q i z) (hs m).1.1.2.2.1 (all (d i)).1.2.2.2.1 (gμ μ m i) (qIn i z hz)
  have info (μ : D × MPt) (m : μ ∈ S₀) :
      let W := Y μ.1
      let mv := fun i j => h3FibreMoveV5 (O μ.1) (l i).i (l j).i
      let J := fun i j y =>
        let x := (l i).χInv μ y
        (l j).gain μ (mv i j x) * A.symbol O (a i) (a j) μ x * ((l i).gain μ x)⁻¹
      let old := fun i j z e => A.left e = a i ∧ A.right e = a j ∧
        μ ∈ (A.tile e).W ∧ q i z ∈ (A.tile e).X
      let mixed := fun i j z T => ∃ Δ P M N S,
        μ.1 ∈ Δ ∧ (l i).a.f μ (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P ∧
          (l i).square (l j) O Z Δ P M N S T
      let transported := fun i j e (T : D → F1ZSym) v =>
        (l i).G μ (h3OriginActionV6 (l i).a μ (T μ.1) ((A.tile e).send μ ((l j).F μ v)))
      (∀ i, ∀ z ∈ U i, AnalyticAt ℂ (fun ν => (l i).χ ν (q i z)) μ ∧
        ∃ F b, window μ i F b ∧ w μ i z ∈ F.V) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticAt ℂ (fun ν => tilt ν i j z) μ ∧
        h4P1RootTrans (ρ μ i) (ρ μ j) (w μ i z 0,w μ i z 1) ≠ 0 ∧ tilt μ i j z ≠ 0 ∧
        p1p1Coord (ρ μ i) (ρ μ j) (w μ i z 0,w μ i z 1) = (w μ j z 0,w μ j z 1) ∧
        (∀ᶠ y in 𝓝[U i ∩ U j] z, ratio μ i j y = ratio μ i j z)) ∧
      (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
        tilt μ i j z * tilt μ j k z = tilt μ i k z) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j,
        (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
        ∀ I B g h, window μ i I g → window μ j B h → w μ i z ∈ I.V → w μ j z ∈ B.V →
        ∀ e T, old i j z e → mixed i j z T →
          let Q := transported i j e T
          H3FibreGermRatioV5 W μ.2 (label i) (label j) I B (w μ i z) Q (J i j) ∧
          J i j (w μ i z) = tilt μ i j z ∧
          ratio μ i j z = h3FibreRatioV5 W μ.2 (label i) (label j) I B (J i j) (w μ i z) * h / g ∧
          ∀ m n : ℂ, m * ratio μ i j z = n →
          ∀ X V : Set H3ModQ, IsOpen X → w μ i z ∈ X → IsOpen V → w μ j z ∈ V →
            ∃ P N : Set H3ModQ, IsOpen P ∧ w μ i z ∈ P ∧ P ⊆ X ∩ I.V ∧
              IsOpen N ∧ w μ j z ∈ N ∧ N ⊆ V ∩ B.V ∧
              let Wi := h1SymbolCone P
              let Wj := h1SymbolCone N
              OpModOvPair W μ.2 (label i) (label j) Wj Wi ∧
              OpModOvPair W μ.2 (label j) (label i) Wi Wj ∧
              (∀ k v, opModIsAnalytic k Wj v → opModIsAnalytic k Wi (Q v)) ∧
              ∀ k v, opModIsAnalytic k Wj v →
                opModEqOn Wi (opModSmul (m / g) (I.read (W.tauMod μ.2 (label i) (label j) (B.back v))))
                  (Q (opModSmul (n / h) v)) := by
    obtain ⟨⟨live,geo⟩,ind⟩ := (hs m).1
    have valid : IsIndependentOperatorObjectV2 (Λ μ.1) (Z μ.1) := ind.2.2.2
    have atlas : IsHoloAtlas 5 (Z μ.1).UY (Z μ.1).OY (Z μ.1).phiY :=
      valid.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    obtain ⟨parent,std,⟨rt,_,id₀⟩,h₂,_⟩ := geo
    have sky := H.sky_at (π μ.1,f μ) parent
    refine compare O Z f h p A R₀ G n r L V μ B s η t val active tri
      (fun b => ⟨(all b).1.1,(all b).1.2.1,(all b).1.2.2.2.1,(all b).2⟩)
      live.1 live.2.2.1 atlas sky.1 sky.2.1 std.2.1 ?_
      (fun i j => (valid.2.2.2.2.2.1 i j).1) std valid.2.1
      (fun i => (valid.2.2.2.2.1 i).1) rt id₀ d Z₀
      (fun i => ⟨(chart i).2.2.2.1,fun z hz => ⟨ins μ m i z hz,(cores i z hz).2.1⟩⟩) match₀
    intro i j v y hy hi hj
    change f1ContactToPhase (atlasCoord (Z μ.1).phiY v i) y ∈ (Z μ.1).OOp i j
    rw [h₂]
    exact ⟨hy,by rw [contactProjection₆ _ _ hy]; exact (transfer₆ atlas v i j hi hj).1⟩
  have lc (i) (μ) (m : μ ∈ S₀) : ∀ᶠ ν in 𝓝 μ, ρ ν i = ρ μ i := by
    filter_upwards [op₀.mem_nhds m] with ν hν
    exact ((hs hν).2.1.1 (d i)).trans ((hs m).2.1.1 (d i)).symm
  have aw (i) (z) (hz : z ∈ U i) : AnalyticOnNhd ℂ (fun μ => w μ i z) S₀ :=
    fun μ m => ((info μ m).1 i z hz).1
  have aj (i j) (z) (hz : z ∈ U i ∩ U j) : AnalyticOnNhd ℂ (fun μ => tilt μ i j z) S₀ :=
    fun μ m => ((info μ m).2.1 i j z hz).1
  have ar (i) (z) (hz : z ∈ U i) : AnalyticOnNhd ℂ (fun μ => root μ i z) S₀ := by
    intro μ m
    have link := (all (d i)).1
    have al := link.2.2.2.2.2.2
    have pb : μ ∈ (l i).b.W := ((info μ m).1 i z hz).2.elim fun _ hh =>
      hh.elim fun _ fit => fit.1.1.2.1
    have inX := (al.2.2.2.2.1 μ pb).1
    have hr : w μ i z ∈ (l i).b.V := by
      obtain ⟨I,g,fit,mi⟩ := ((info μ m).1 i z hz).2
      exact fit.1.2.2.1 mi
    have rc := (H.base.rootAtlas.line (c (d i))).frame.line_analytic
      ((π μ.1,f μ),w μ i z) ⟨inX,al.2.2.2.1 hr⟩
    exact rc.comp (f := fun y : D × MPt => ((π y.1,f y),w y i z)) (((hs m).2.1.2).prod (aw i z hz μ m))
  have nr (μ) (i) (z) : root μ i z ≠ 0 := by
    let e := (H.base.rootAtlas.line (c (d i))).frame.line ((π μ.1,f μ),w μ i z)
    intro h
    exact one_ne_zero (e.injective (show e 1 = e 0 from h.trans (map_zero e).symm))
  have an (i) (z) (hz : z ∈ U i) : AnalyticOnNhd ℂ (fun μ => native μ i z) S₀ := by
    intro μ m
    have v := (cp (u i)).2 _ (ins μ m i z hz)
    have fn : AnalyticAt ℂ (fun x : D × MPt => (x,q i z)) μ := analyticAt_id.prod analyticAt_const
    exact ((vx (a i)).2.2.2.1 (μ,q i z) v.1).comp (f := fun y : D × MPt => (y,q i z)) fn
  have nn (μ) (m : μ ∈ S₀) (i) (z) (hz : z ∈ U i) : native μ i z ≠ 0 :=
    ((vx (a i)).2.2.2.2 _ ((cp (u i)).2 _ (ins μ m i z hz)).1).2.2.2.1
  have ag (i) (z) (hz : z ∈ U i) : AnalyticOnNhd ℂ (fun μ => (l i).gain μ (q i z)) S₀ :=
    fun μ m => (calμ μ m i z hz).1
  obtain ⟨aratio,coc,descent⟩ := relative S₀ Z₀ ρ w tilt op₀
    (fun i => ⟨(chart i).1,(chart i).2.1,(chart i).2.2.1⟩) cover lc aw aj
    (fun μ m i j z h => ((info μ m).2.1 i j z h).2) (fun μ m => (info μ m).2.2.1)
  refine ⟨op₀,mem₀,within,?_,cover,?_,coc,?_,?_⟩
  · intro i
    refine ⟨(chart i).1,(chart i).2.1,(chart i).2.2.1,(chart i).2.2.2.1,?_⟩
    intro z hz
    refine ⟨(cores i z hz).1,(cores i z hz).2.1,aw i z hz,ar i z hz,an i z hz,ag i z hz,?_⟩
    intro μ m
    exact ⟨gμ μ m i,ins μ m i z hz,(calμ μ m i z hz).2.2.1,nr μ i z,
      nn μ m i z hz,(calμ μ m i z hz).2.1,((info μ m).1 i z hz).2⟩
  · intro i j z hz
    refine ⟨aratio i j z hz,aj i j z hz,?_⟩
    intro μ m
    have e := ((info μ m).2.1 i j z hz).2
    refine ⟨div_ne_zero e.1 e.2.1,e.2.2.1,?_,e.2.2.2⟩
    have ang (b) (h : z ∈ U b) : (O μ.1).modPatch (l b).i = σ b := by
      have li : (l b).i = A.lab (a b) := (all (d b)).1.1
      rw [li]
      exact ((cp (u b)).2 _ (ins μ m b z h)).2
    unfold h3FibreMoveV5
    rw [ang i hz.1,ang j hz.2]
    exact (match₀ i j z hz).2
  · exact fun μ m => ⟨frame μ (within m),(hs m).1.1.2.2.2.1.2.1⟩
  · intro va o z hz
    let r₀ := fun μ => native μ o z * vector μ / ((l o).gain μ (q o z) * root μ o z)
    have denom (μ) (m : μ ∈ S₀) : (l o).gain μ (q o z) * root μ o z ≠ 0 :=
      mul_ne_zero (calμ μ m o z hz).2.1 (nr μ o z)
    have rne (μ) (m : μ ∈ S₀) : r₀ μ ≠ 0 :=
      div_ne_zero (mul_ne_zero (nn μ m o z hz) (frame μ (within m))) (denom μ m)
    have ra : AnalyticOnNhd ℂ r₀ S₀ := fun μ m =>
      ((an o z hz μ m).mul (va μ m)).div ((ag o z hz μ m).mul (ar o z hz μ m)) (denom μ m)
    obtain ⟨b,ab,pb⟩ := descent o r₀ ra rne
    refine ⟨b,ab,?_⟩
    intro μ m W old mixed transported
    obtain ⟨eq,ne,act,un⟩ := pb μ m
    have law : b μ o * (l o).gain μ (q o z) * root μ o z = native μ o z * vector μ := by
      rw [eq,mul_assoc]
      exact div_mul_cancel₀ _ (denom μ m)
    refine ⟨ne,act,law,?_,?_,?_⟩
    · intro b' sb eb i
      have e : b' o = r₀ μ := by
        rw [mul_assoc] at eb
        exact (eq_div_iff (denom μ m)).mpr eb
      rw [un b' sb i,e,div_self (rne _ m),one_mul]
    · intro I g hi X ox xm xs xr v hv vm
      have valI := (calμ μ m o z hz).2.2.2 I g (b μ o) hi.1 hi.2.1 hi.2.2 X ox xm xs xr v hv
      exact valI.trans ((congrArg ((b μ o * (l o).gain μ (q o z)) * ·) vm).trans law)
    · intro i j y hy
      obtain ⟨oe,me,pt⟩ := (info μ m).2.2.2 i j y hy
      refine ⟨oe,me,?_⟩
      intro I J g₁ g₂ ri rj wi wj e T pe pe' Q
      exact (pt I J g₁ g₂ ri rj wi wj e T pe pe').2.2.2 _ _ (act i j y hy)

end ProjectiveTwistorEinsteinGerms.Cards
end
