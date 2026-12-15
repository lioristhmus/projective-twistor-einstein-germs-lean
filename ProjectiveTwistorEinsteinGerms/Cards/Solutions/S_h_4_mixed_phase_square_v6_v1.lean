module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_phase_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_atlas_hol_at_same_original_label_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

variable {ι κ : Type}

-- Work through a representative in V. Every other lift of the same source
-- yields the same target coordinate, including lifts used by the inverse.
private theorem cgRead (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1)
    {S : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    {i : ι} {j : κ} {u w : P9Pt} {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hs : IsHoloAtlas 5 S.U S.O S.phi) (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (hv : ∀ a, IsOpen (V a) ∧ V a ⊆ S.U a)
    (hf : IsAtlasMapOn S.O S.phi T.O T.phi V f)
    (huw : AtlasMapsTo S.O S.phi T.O T.phi V f (i,u) (j,w)) :
    ∃ k : ι,
      let a := S.phi i k
      let b := fun z : P9Pt => atlasCoord T.phi (f (k,z)) j
      u ∈ S.O i k ∧ a u ∈ V k ∧ AtlasInChart T.O (f (k,a u)) j ∧
      DifferentiableAt ℂ a u ∧ DifferentiableAt ℂ b (a u) ∧
      ∀ᶠ z in 𝓝 u, ∀ t, AtlasMapsTo S.O S.phi T.O T.phi V f (i,z) (j,t) → b (a z) = t := by
  obtain ⟨⟨k,z⟩,⟨ho,he⟩,hz,hw⟩ := huw
  change S.phi i k u = z at he
  subst z
  let a := S.phi i k
  have ha : DifferentiableAt ℂ a u :=
    (hs.2.2.2.1 i k).differentiableAt ((hs.2.1 i k).1.mem_nhds ho)
  obtain ⟨l,hl⟩ := hf.2 (k,a u) hz
  have hb := changeLabel T.U T.O T.phi (fun z => f (k,z)) (a u) l j ht hl hw.1
  refine ⟨k,ho,hz,hw.1,ha,hb.2,?_⟩
  filter_upwards [(hs.2.1 i k).1.mem_nhds ho, ha.continuousAt.preimage_mem_nhds
    ((hv k).1.mem_nhds hz)] with x hx hvx
  intro y hy
  obtain ⟨v,hxv,hv',hvy⟩ := hy
  have hax : AtlasSame S.O S.phi (i,x) (k,a x) := ⟨hx,rfl⟩
  exact (tr ht (hf.1 (k,a x) v hvx hv' (tr hs (sym hs hax) hxv)) hvy).2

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


private theorem mxDiff (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1)
    {S : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    {i : ι} {j : κ} {u : P9Pt} {h : CalibratedAffineHom ι κ} {F : P9Pt → P9Pt}
    (hh : IsCalibratedAffineComparison S T h)
    (hs : IsHoloAtlas 5 S.U S.O S.phi) (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (graph : ∀ᶠ x in 𝓝 u, AtlasMapsTo S.O S.phi T.O T.phi h.Vsrc h.f (i,x) (j,F x)) :
    DifferentiableAt ℂ F u := by
  obtain ⟨k,_,_,_,ha,hb,read⟩ := cgRead sym tr changeLabel (S := S) (T := T)
    hs ht hh.2.2.2.1.1 hh.2.2.2.2.2.1 graph.self_of_nhds
  refine (hb.comp u ha).congr_of_eventuallyEq ?_
  filter_upwards [graph,read] with x hx eq
  exact (eq _ hx).symm

private theorem mxProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem mxFibre (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1)
    {S : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    (i j : ι) (c d : κ) {h : CalibratedAffineHom ι κ}
    (F G : P9Pt → P9Pt) (u v : P9Pt → ℂ) (z : F1PhasePt)
    (hz : z ∈ f1ConicSector) (hy : f1PhaseToContact z ∈ S.O i j)
    (hh : IsCalibratedAffineComparison S T h)
    (hs : IsSkyIncidence S.U S.O S.phi S.alpha S.c S.Q)
    (ht : IsSkyIncidence T.U T.O T.phi T.alpha T.c T.Q)
    (sd : h4IsDarbouxCalibratedAffine S) (td : h4IsDarbouxCalibratedAffine T)
    (a : ∀ᶠ x in 𝓝 (f1PhaseToContact z), AtlasMapsTo S.O S.phi T.O T.phi
        h.Vsrc h.f (i,x) (c,F x) ∧ u x ≠ 0 ∧
        ∀ r, p81ContactForm (F x) (fderiv ℂ F x r) = u x * p81ContactForm x r)
    (b : ∀ᶠ x in 𝓝 (S.phi i j (f1PhaseToContact z)), AtlasMapsTo S.O S.phi T.O T.phi
        h.Vsrc h.f (j,x) (d,G x) ∧
        ∀ r, p81ContactForm (G x) (fderiv ℂ G x r) = v x * p81ContactForm x r) :
    ∀ᶠ q in 𝓝 z, f1ContactSymplect (T.phi c d) (T.c c d) (f1ContactSymplect F u q) =
      f1ContactSymplect G v (f1ContactSymplect (S.phi i j) (S.c i j) q) := by
  have ne : IsOpen f1ConicSector :=
    isOpen_ne_fun ((continuous_apply 0).comp continuous_snd) continuous_const
  have pc := (h4c2_continuousOn_f1PhaseToContact_triplePhase z hz).continuousAt (ne.mem_nhds hz)
  have diff : ∀ x ∈ S.O i j, DifferentiableAt ℂ (S.phi i j) x :=
    fun _ hx => (hs.1.2.2.2.1 i j).differentiableAt ((hs.1.2.1 i j).1.mem_nhds hx)
  have e : ∀ᶠ x in 𝓝 (f1PhaseToContact z), x ∈ S.O i j ∧
      AtlasSame T.O T.phi (c,F x) (d,G (S.phi i j x)) := by
    filter_upwards [(hs.1.2.1 i j).1.mem_nhds hy,a,(diff _ hy).continuousAt.eventually b] with x hx ha hb
    obtain ⟨r,hr,rm,rF⟩ := ha.1
    obtain ⟨s,hs',sm,sG⟩ := hb.1
    have p : AtlasSame S.O S.phi (i,x) (j,S.phi i j x) := ⟨hx,rfl⟩
    have q := hh.2.2.2.2.2.1.1 r s rm sm
      (tr hs.1 (sym hs.1 hr) (tr hs.1 p hs'))
    exact ⟨hx,tr ht.1 (sym ht.1 rF) (tr ht.1 q sG)⟩
  filter_upwards [ne.mem_nhds hz,pc.eventually (eventually_eventually_nhds.mpr e),
    pc.eventually (eventually_eventually_nhds.mpr a),
    pc.eventually ((diff _ hy).continuousAt.eventually (eventually_eventually_nhds.mpr b))] with q hq eq aq bq
  let y := f1PhaseToContact q
  let w := S.phi i j y
  have io : y ∈ S.O i j := eq.self_of_nhds.1
  have it : F y ∈ T.O c d := eq.self_of_nhds.2.1
  have hj : T.phi c d (F y) = G w := eq.self_of_nhds.2.2
  have hf := mxDiff sym tr changeLabel hh hs.1 ht.1
    (i := i) (j := c) (F := F) (u := y) (aq.mono fun _ h => h.1)
  have hg := mxDiff sym tr changeLabel hh hs.1 ht.1
    (i := j) (j := d) (F := G) (u := w) (bq.mono fun _ h => h.1)
  have hd := (ht.1.2.2.2.1 c d).differentiableAt ((ht.1.2.1 c d).1.mem_nhds it)
  have hm : T.phi c d ∘ F =ᶠ[𝓝 y] G ∘ S.phi i j := eq.mono fun _ h => h.2.2
  let r : P9Pt := ![1,0,0,0,0]
  have he : fderiv ℂ (T.phi c d) (F y) (fderiv ℂ F y r) =
      fderiv ℂ G w (fderiv ℂ (S.phi i j) y r) :=
    DFunLike.congr_fun (((hd.hasFDerivAt.comp y hf.hasFDerivAt).congr_of_eventuallyEq
      hm.symm).unique (hg.hasFDerivAt.comp y (diff y io).hasFDerivAt)) r
  have formS := hs.2.1.2.2.2.2 i j y io r
  have formT := ht.2.1.2.2.2.2 c d (F y) it (fderiv ℂ F y r)
  rw [sd _ _ ((hs.1.2.1 i j).2 io),sd _ _ ((hs.1.2.1 j i).2 (hs.1.2.2.2.2.1 _ _ io))] at formS
  rw [td _ _ ((ht.1.2.1 c d).2 it),td _ _ ((ht.1.2.1 d c).2 (ht.1.2.2.2.2.1 _ _ it))] at formT
  have hfr : p81ContactForm y r = 1 := by simp [r,p81ContactForm]
  have a' : ∀ r, p81ContactForm (F y) (fderiv ℂ F y r) = u y * p81ContactForm y r :=
    aq.self_of_nhds.2.2
  have b' : ∀ r, p81ContactForm (G w) (fderiv ℂ G w r) = v w * p81ContactForm w r :=
    bq.self_of_nhds.2
  rw [he,hj,b',a',hfr,mul_one] at formT
  rw [hfr,mul_one] at formS
  have mult : T.c c d (F y) * u y = v w * S.c i j y :=
    formT.symm.trans (congrArg (fun z => v w * z) formS)
  have cn : S.c i j y ≠ 0 := by
    intro h0
    have H := hs.2.1.1.2.2 i j i y io (hs.1.2.2.2.2.1 i j io)
    rw [h0,mul_zero,hs.2.1.1.2.1 i y ((hs.1.2.1 i j).2 io)] at H
    exact zero_ne_one H
  change f1ContactSymplect _ _ (f1ContactToPhase (F y) ((u y)⁻¹ * q.2 0)) =
    f1ContactSymplect G v (f1ContactToPhase w ((S.c i j y)⁻¹ * q.2 0))
  unfold f1ContactSymplect
  rw [mxProject _ (mul_ne_zero (inv_ne_zero aq.self_of_nhds.2.1) hq),
    mxProject _ (mul_ne_zero (inv_ne_zero cn) hq),hj]
  congr 1
  change (T.c c d (F y))⁻¹ * ((u y)⁻¹ * q.2 0) = (v w)⁻¹ * ((S.c i j y)⁻¹ * q.2 0)
  rw [← mul_assoc,← mul_assoc,← mul_inv,← mul_inv,mult]

theorem S_h_4_mixed_phase_square_v6_v1
    (sym : T_holo_atlas_same_symm)
    (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1) :
    T_h_4_mixed_phase_square_v6 := by
  intro D ι κ _ _ S Z i j c d h F G u v p z y w A B P Q az ab aq ev
  let L := fun a : D × F1PhasePt => B a.1 (P a.1 a.2)
  let R := fun a : D × F1PhasePt => Q a.1 (A a.1 a.2)
  have both : ∀ᶠ a in 𝓝 (p,z p), AnalyticAt ℂ L a ∧ AnalyticAt ℂ R a :=
    ab.eventually_analyticAt.and aq.eventually_analyticAt
  obtain ⟨M,hm,U,hu,sub⟩ := mem_nhds_prod_iff.mp both
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  let V := ball (z p) r
  have hv : V ∈ 𝓝 (z p) := ball_mem_nhds _ hr
  have e : ∀ᶠ t in 𝓝 p, ∀ᶠ q in 𝓝 (z t), L (t,q) = R (t,q) := by
    filter_upwards [ev] with t ht
    obtain ⟨a,b,f,g,j',k,l,m,n⟩ := ht
    exact mxFibre sym tr changeLabel i j c d (F t) (G t) (u t) (v t) (z t) a b f g j' k l m n
  have good := (eventually_mem_set.mpr hm).and ((az.eventually (eventually_mem_set.mpr hv)).and e)
  filter_upwards [prod_mem_nhds good hv] with x hx
  have hL : AnalyticOnNhd ℂ (fun q => L (x.1,q)) V := by
    intro q hq
    have a : AnalyticAt ℂ L (x.1,q) := (sub (show (x.1,q) ∈ M ×ˢ U from ⟨hx.1.1,hs hq⟩)).1
    exact a.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hR : AnalyticOnNhd ℂ (fun q => R (x.1,q)) V := by
    intro q hq
    have a : AnalyticAt ℂ R (x.1,q) := (sub (show (x.1,q) ∈ M ×ˢ U from ⟨hx.1.1,hs hq⟩)).2
    exact a.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_ball _ _).isPreconnected
    hx.1.2.1 hx.1.2.2 hx.2

end ProjectiveTwistorEinsteinGerms.Cards
end
