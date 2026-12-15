module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moving_affine_identification_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_affine_continuation_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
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

private lemma h4c2_continuousOn_f1PhaseToContact_triplePhase :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

variable {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

private def nlSky (O : IndependentOperatorTuple ι) (i : ι) (q : H3ModQ) (x : MPt) :=
  O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)

private def nlAxis (l : H4NativeLinkV6 D ι κ) (t : D) :=
  l.a.f (t,0) (h1ChosenStraighteningAxisV1 l.v 1)

private theorem nlProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
private lemma projAt {z : F1PhasePt} {x : P9Pt} {r : ℂ} (h : z = f1ContactToPhase x r)
    (n : r ≠ 0) : ContinuousAt f1PhaseToContact z := by
  have o : IsOpen f1ConicSector :=
    isOpen_ne_fun ((continuous_apply 0).comp continuous_snd) continuous_const
  have s : z ∈ f1ConicSector := h.symm ▸ (show f1ContactToPhase x r ∈ f1ConicSector from n)
  exact (h4c2_continuousOn_f1PhaseToContact_triplePhase _ s).continuousAt (o.mem_nhds s)

private lemma axisAt : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1

private theorem h4c2_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private theorem h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private theorem h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd 1 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd 2 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst 2 q

private theorem h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 3 p)

private lemma chartAnalytic {l : H4NativeLinkV6 D ι κ}
    (pair : H3ConicPairV5 l.Δ l.A l.B l.g l.s l.k l.back)
    (iv : h912InverseEdgeV1 l.Δ l.S₀ l.U₀ l.B l.A l.g l.s l.k l.back)
    (s : l.S₀ ⊆ f1ConicSector) {p : D} (hp : p ∈ l.Δ)
    {y : P9Pt} {u : ℂ} (hu : u ≠ 0) (hy : f1ContactToPhase y u ∈ l.A) :
    AnalyticAt ℂ (fun t : D × P9Pt => l.Φ t.1 t.2) (p,y) := by
  let k := fun t : D × P9Pt => (t.1,f1ContactToPhase t.2 u)
  have an : AnalyticAt ℂ k (p,y) :=
    by
      have ay : AnalyticAt ℂ (fun t : D × P9Pt => (t.2,u)) (p,y) :=
        analyticAt_snd.prod analyticAt_const
      have hs := (h4c2_analyticAt_c2p (y,u)).comp_of_eq ay rfl
      exact analyticAt_fst.prod hs
  have ap := (pair.analytic _ (show k (p,y) ∈ l.Δ ×ˢ l.A from ⟨hp,hy⟩)).comp an
  have ok : ∀ t ∈ l.Δ, ∀ q ∈ l.A, (l.g t q).2 0 ≠ 0 :=
    fun t ht q hq => s (iv.revSub (iv.innerMaps t ht hq))
  refine ((h4c2_analyticAt_f1PhaseToContact (ok p hp _ hy)).comp
    (f := fun t : D × P9Pt => l.g t.1 (f1ContactToPhase t.2 u)) ap).congr ?_
  filter_upwards [an.continuousAt.eventually ((pair.base.prod pair.first).eventually_mem
    (show k (p,y) ∈ l.Δ ×ˢ l.A from ⟨hp,hy⟩))] with t ht
  have nz := ok _ ht.1 _ ht.2
  change f1PhaseToContact (l.g t.1 (f1ContactToPhase t.2 u)) = _
  change (l.g t.1 (f1ContactToPhase t.2 u)).2 0 ≠ 0 at nz
  unfold H4NativeLinkV6.g f1ContactSymplect at nz ⊢
  rw [nlProject t.2 hu] at nz ⊢
  exact nlProject _ nz


theorem S_h_4_moving_affine_identification_v6_v1
    (propagate : T_h_4_affine_continuation_v6)
    (tr : T_holo_atlas_same_trans)
    (sym : T_holo_atlas_same_symm) :
    T_h_4_moving_affine_identification_v6 := by
  intro D ι κ _ _ _ O Z f h p l S T src dst y w hl
  obtain ⟨ha,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gov,_,_,_,_,cs,_,iv,pair,_,_,
    oo,mo,_,pc,vs,_,_,_,_,lz,lt,lr,lu,ls,_,_,_,_,_,_,_,_,_,_,lv⟩ := hl
  have incl (q : H3ModQ) (hq : q ∈ l.St) : q ∈ l.a.V := by
    have hh := (lu (chosen_axis_mem hq lz lt one_ne_zero).1).2.1
    change (![q 0,q 1] : H3ModQ) ∈ l.a.V at hh
    have e : (![q 0,q 1] : H3ModQ) = q := by funext j; fin_cases j <;> rfl
    rwa [e] at hh
  have first : ∀ μ ∈ l.Ω, ∀ q ∈ l.St,
      AtlasInChart (O μ.1).OY (src μ q) l.i ∧ AtlasInChart (Z μ.1).OY (dst μ q) l.j ∧
      AnalyticAt ℂ (fun t : D × P9Pt => l.Φ t.1 t.2) (μ.1,y μ q) ∧
      l.Φ μ.1 (y μ q) = w μ q ∧ l.c μ.1 (y μ q) ≠ 0 ∧
      l.Ψ μ.1 (w μ q) = y μ q := by
    intro μ mμ q hq
    obtain ⟨p₁,p₂,tΔ,_,_,_,_,_,_,rs,_,gi,_,_,_,_,_,_,_,_,_,_,ax,_⟩ := lv μ mμ
    let z := h1ChosenStraighteningAxisV1 q 1
    have hz : z ∈ h3Tube l.St l.z l.t := (chosen_axis_mem hq lz lt one_ne_zero).1
    let u := l.χ μ q
    have qr : u ∈ l.R := rs (mem_image_of_mem _ hq)
    have qb : u ∈ l.b.V := by
      have hh := (ls (chosen_axis_mem qr lr lr one_ne_zero).1).2.1
      change (![u 0,u 1] : H3ModQ) ∈ l.b.V at hh
      have e : (![u 0,u 1] : H3ModQ) = u := by funext j; fin_cases j <;> rfl
      rwa [e] at hh
    obtain ⟨i,r,nr,rf⟩ := ha.axis μ p₁ q (incl q hq) 1 one_ne_zero
    change l.a.f μ z = f1ContactToPhase (y μ q) r at rf
    let d := (l.b.r μ (l.g μ.1 (l.a.f μ z))).2 0
    have hd : d ≠ 0 := (ax q hq).1
    obtain ⟨j,b,nb,bf⟩ := hb.axis μ p₂ u qb (d*1) (mul_ne_zero hd one_ne_zero)
    have base : f1ContactToPhase (y μ q) r ∈ l.A := rf ▸ (gi z hz).1
    have send : l.g μ.1 (f1ContactToPhase (y μ q) r) = f1ContactToPhase (w μ q) b := by
      rw [← rf]
      exact ((gi z hz).2.trans (congrArg (l.b.f μ) (((ax q hq).2.2.2.2.2.2 1 one_ne_zero).1))).trans bf
    have nz := (show (l.g μ.1 (f1ContactToPhase (y μ q) r)).2 0 ≠ 0 from
      cs (iv.revSub (iv.innerMaps _ tΔ base)))
    have ana := chartAnalytic (l := l) pair iv cs tΔ nr base
    have backward : l.s μ.1 (f1ContactToPhase (w μ q) b) = f1ContactToPhase (y μ q) r := by
      rw [← send]
      exact iv.left _ tΔ _ (iv.innerSub base)
    have nz' : (l.s μ.1 (f1ContactToPhase (w μ q) b)).2 0 ≠ 0 := by
      rw [backward]; exact nr
    unfold H4NativeLinkV6.g f1ContactSymplect at nz send
    rw [nlProject _ nr] at nz send
    unfold H4NativeLinkV6.s f1ContactSymplect at nz' backward
    rw [nlProject _ nb] at nz' backward
    refine ⟨i,j,ana,(nlProject _ nz).symm.trans ((congrArg f1PhaseToContact send).trans
      (nlProject _ nb)),?_,(nlProject _ nz').symm.trans ((congrArg f1PhaseToContact backward).trans
      (nlProject _ nr))⟩
    change (l.c μ.1 (y μ q))⁻¹ * r ≠ 0 at nz
    intro he
    rw [he,inv_zero,zero_mul] at nz
    exact nz rfl
  refine ⟨first,?_⟩
  intro hyp
  have cm : ContinuousAt (fun t : D => (t,(0 : MPt))) p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hyp,gov,cm.eventually (oo.eventually_mem mo)] with t h' gv inW
  obtain ⟨cmp,so,zo⟩ := h'
  have graphCmp := cmp
  obtain ⟨_,_,_,_,_,_,_,inv,_,_,_,_,near⟩ := cmp
  have active : ∀ᶠ x in 𝓝 (0 : MPt), (t,x) ∈ l.Ω :=
    (continuousAt_const.prodMk continuousAt_id).eventually (oo.eventually_mem inW)
  obtain ⟨δ,hδ,ballIn⟩ := Metric.mem_nhds_iff.mp (active.and near)
  let E := ball (0 : MPt) δ ×ˢ l.St
  let a := fun z : MPt × H3ModQ => y (t,z.1) z.2
  let J := a '' E
  have gr (z : MPt × H3ModQ) (hz : z ∈ E) :=
    first (t,z.1) (ballIn hz.1).1 z.2 hz.2
  have ca : ContinuousOn a E := by
    let r := fun u : MPt × H3ModQ => ((t,u.1),h1ChosenStraighteningAxisV1 u.2 1)
    have cr : Continuous r :=
      (continuous_const.prodMk continuous_fst).prodMk (axisAt.comp continuous_snd)
    have ax (z : MPt × H3ModQ) (hz : z ∈ E) : ∃ s : ℂ, s ≠ 0 ∧
        l.a.f (r z).1 (r z).2 = f1ContactToPhase (a z) s :=
      (ha.axis _ (lv (t,z.1) (ballIn hz.1).1).1 _ (incl _ hz.2) 1 one_ne_zero).2
    intro z hz
    obtain ⟨c,nc,ec⟩ := ax z hz
    have az : r z ∈ l.a.W ×ˢ h3Tube l.a.V l.a.z l.a.θ :=
      ⟨(lv (t,z.1) (ballIn hz.1).1).1,lu (chosen_axis_mem hz.2 lz lt one_ne_zero).1⟩
    have fz := (ha.pair.analytic _ az).continuousAt.comp (f := r) cr.continuousAt
    refine ((projAt ec nc).comp (f := fun u => l.a.f (r u).1 (r u).2) fz).continuousWithinAt.congr ?_ ?_
    · intro u hu
      obtain ⟨c',h',e'⟩ := ax u hu
      exact ((congrArg f1PhaseToContact e').trans (nlProject _ h')).symm
    · exact ((congrArg f1PhaseToContact ec).trans (nlProject _ nc)).symm
  have pre : IsPreconnected J := ((convex_ball (0 : MPt) δ).isPreconnected.prod pc).image a ca
  have vis : ∀ x ∈ J, AtlasIn (O t).OY (O t).phiY (h t).Vsrc (l.i,x) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨r₁,r₂,hq⟩ := (ballIn hz.1).2
    obtain ⟨q,sq,mq,_⟩ := (hq ((O t).modPatch l.i).1 ((O t).modPatch l.i).2 (z.2 0,z.2 1)).1
    have sm : AtlasSame (O t).OY (O t).phiY (src (t,z.1) z.2) (l.i,a z) :=
      ⟨(gr z hz).1,rfl⟩
    exact ⟨q,tr so (sym so sm) sq,mq⟩
  let R := {z | AnalyticAt ℂ (l.Φ t) z}
  let I := R ∩ (O t).UY l.i
  have ro : IsOpen R := isOpen_iff_mem_nhds.mpr fun _ h =>
    AnalyticAt.eventually_analyticAt (show AnalyticAt ℂ (l.Φ t) _ from h)
  have an : AnalyticOnNhd ℂ (l.Φ t) I := fun _ h => h.1
  let V := I ∩ l.Φ t ⁻¹' (Z t).UY l.j
  have ov : IsOpen V := an.continuousOn.isOpen_inter_preimage
    (ro.inter (so.1 _)) (zo.1 _)
  have sub : J ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    have sf := gr z hz
    have an' : AnalyticAt ℂ (l.Φ t) (a z) := sf.2.2.1.comp_of_eq
      (f := fun x : P9Pt => (t,x)) (analyticAt_const.prod analyticAt_id) rfl
    refine ⟨⟨an',(so.2.1 _ _).2 (so.2.2.2.2.1 _ _ sf.1)⟩,?_⟩
    change l.Φ t (y (t,z.1) z.2) ∈ (Z t).UY l.j
    rw [sf.2.2.2.1]
    exact (zo.2.1 _ _).2 (zo.2.2.2.2.1 _ _ sf.2.1)
  have graph := propagate (S t) (T t) (h t) l.i l.j (l.Φ t) V J graphCmp so zo ov
    (fun _ h => h.1.2) (an.mono inter_subset_left) (fun _ h => h.2) sub pre vis
    ⟨_,⟨(0,l.v),⟨mem_ball_self hδ,vs⟩,rfl⟩,gv⟩
  filter_upwards [ball_mem_nhds (0 : MPt) hδ] with x hx
  refine ⟨(ballIn hx).1,?_⟩
  intro q hq
  obtain ⟨i,j,_,eq,_⟩ := gr (x,q) ⟨hx,hq⟩
  have localGraph := graph _ (show a (x,q) ∈ J from ⟨(x,q),⟨hx,hq⟩,rfl⟩)
  refine ⟨?_,?_,localGraph⟩
  all_goals
    try apply inv
    have sm : AtlasSame (O t).OY (O t).phiY (src (t,x) q) (l.i,y (t,x) q) := ⟨i,rfl⟩
    have tm : AtlasSame (Z t).OY (Z t).phiY (dst (t,x) q) (l.j,l.Φ t (y (t,x) q)) :=
      ⟨j,eq.symm⟩
    obtain ⟨u,su,mu,tu⟩ := localGraph.self_of_nhds
    exact ⟨u,tr so sm su,mu,tr zo tu (sym zo tm)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
