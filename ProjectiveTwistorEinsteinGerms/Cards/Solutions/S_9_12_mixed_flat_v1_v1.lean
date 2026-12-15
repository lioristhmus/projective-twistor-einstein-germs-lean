module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix BigOperators

-- The fixed exchange of the generated sky, in the (1,4) base variables.
private def gsJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gsL (y : P9Pt) : P9Pt := ![y 0 + y 1 * y 2, y 2, -y 1, y 3, y 4]

private abbrev gsProj (i : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

private theorem gsJA (z : P9Pt) : AnalyticAt ℂ gsJ z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact ((gsProj 2).analyticAt z).neg
  · exact (gsProj 1).analyticAt z
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLA (z : P9Pt) : AnalyticAt ℂ gsL z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact (gsProj 2).analyticAt z
  · exact ((gsProj 1).analyticAt z).neg
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLJ (z : P9Pt) : gsL (gsJ z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsJL (z : P9Pt) : gsJ (gsL z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsStrictExchange (z w : P9Pt) :
    p81ContactForm (gsJ z) (fderiv ℂ gsJ z w) = p81ContactForm z w ∧
    p81ContactForm (gsL z) (fderiv ℂ gsL z w) = p81ContactForm z w := by
  have d (f : P9Pt → P9Pt) (hf : AnalyticAt ℂ f z) (j : Fin 5)
      {g : P9Pt → ℂ} (e : gsProj j ∘ f = g) {g' : P9Pt →L[ℂ] ℂ}
      (hg : HasFDerivAt g g' z) : fderiv ℂ f z w j = g' w := by
    have df := (gsProj j).hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
    rw [e] at df
    exact congrArg (fun l : P9Pt →L[ℂ] ℂ => l w) (df.unique hg)
  have p (i : Fin 5) : HasFDerivAt (fun z : P9Pt => z i) (gsProj i) z := (gsProj i).hasFDerivAt
  have dz := (p 0).add ((p 1).mul (p 2))
  constructor
  · change fderiv ℂ gsJ z w 0 + z 1 * fderiv ℂ gsJ z w 1 +
      z 3 * fderiv ℂ gsJ z w 4 = _
    rw [d gsJ (gsJA z) 0 rfl dz, d gsJ (gsJA z) 1 rfl (p 2).neg,
      d gsJ (gsJA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring
  · change fderiv ℂ gsL z w 0 + -z 1 * fderiv ℂ gsL z w 1 +
      z 3 * fderiv ℂ gsL z w 4 = _
    rw [d gsL (gsLA z) 0 rfl dz, d gsL (gsLA z) 1 rfl (p 2),
      d gsL (gsLA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring

private theorem gs_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem gs_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem gt_alphaCLM_apply (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]

-- The multiplier is inverted before the phase lift. Only its
-- nonvanishing and analyticity at the projected point are needed.
private lemma mf_liouville (liou : T_9_7_contact_lift_liouville_v1)
    (F : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hf : AnalyticAt ℂ F (f1PhaseToContact q)) (hc : AnalyticAt ℂ c (f1PhaseToContact q))
    (hne : c (f1PhaseToContact q) ≠ 0)
    (contact : ∀ w, p81ContactForm (F (f1PhaseToContact q))
      (fderiv ℂ F (f1PhaseToContact q) w) =
        c (f1PhaseToContact q) * p81ContactForm (f1PhaseToContact q) w) :
    ∀ v : F1PhasePt,
      ∑ a : Fin 3, (f1ContactSymplect F c q).2 a * (fderiv ℂ (f1ContactSymplect F c) q v).1 a =
        ∑ a : Fin 3, q.2 a * v.1 a := by
  have ht : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  have pr := gs_project_analytic q hq
  have ap : AnalyticAt ℂ (f1ContactSymplect F c) q :=
    (gs_lift_analytic _).comp ((hf.comp pr).prod (((hc.comp pr).inv hne).mul ht))
  refine liou F c q hq hf.differentiableAt ap.differentiableAt hne ?_
  intro w
  simpa only [gt_alphaCLM_apply] using contact w

private lemma dt_liouville (liou : T_9_7_contact_lift_liouville_v1)
    (F : P9Pt → P9Pt) (hf : ∀ y, AnalyticAt ℂ F y)
    (strict : ∀ y w, p81ContactForm (F y) (fderiv ℂ F y w) = p81ContactForm y w) :
    h1ChosenStraighteningLiouvilleV1 (f1ContactSymplect F (fun _ => 1)) f1ConicSector := by
  intro q hq
  exact mf_liouville liou F (fun _ => 1) q hq (hf _) analyticAt_const one_ne_zero
    (fun w => by rw [one_mul]; exact strict _ w)

-- Restriction of a single pair of joint operators to smaller open cones.
private lemma gt_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma gt_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma gt_axis {q : H3ModQ} {W : Set H3ModQ} {z h : ℝ} {t : ℂ}
    (hq : q ∈ W) (hz : 0 < z) (hh : 0 < h) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube W z h := by
  refine ⟨ht, ?_, by simpa [h1ChosenStraighteningAxisV1] using hz,
    by simpa [h1ChosenStraighteningAxisV1] using hh, by simpa [h1ChosenStraighteningAxisV1] using hh⟩
  have he : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q :=
    funext fun i => by fin_cases i <;> rfl
  rwa [he]

private lemma gt_axis_lift (q : H3ModQ) (t : ℂ) :
    h1ChosenStraighteningAxisV1 q t = f1ContactToPhase ![0,q 0,0,0,q 1] t := by
  simp [h1ChosenStraighteningAxisV1, f1ContactToPhase]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B Ω : Set E} {S U X Y N T L W : Set F1PhasePt}
  {F G : E → F1PhasePt → F1PhasePt} {A R : E → F1ZSym → F1ZSym}

private lemma gt_slice {p : E} (hp : p ∈ B)
    (h : AnalyticOnNhd ℂ (fun u : E × F1PhasePt => F u.1 u.2) (B ×ˢ U)) :
    AnalyticOnNhd ℂ (F p) U := by
  intro q hq
  exact (h (p,q) ⟨hp,hq⟩).comp (f := fun z : F1PhasePt => (p,z))
    (analyticAt_const.prod analyticAt_id)

private lemma gt_cut_edge (e : h912ForwardEdgeV1 B S U F A)
    (bo : IsOpen Ω) (bs : Ω ⊆ B) (no : IsOpen N) (nc : f1IsConic N) (ns : N ⊆ S)
    (to' : IsOpen T) (tc : f1IsConic T) (tu : T ⊆ U)
    (fm : ∀ p ∈ Ω, MapsTo (F p) T N) : h912ForwardEdgeV1 Ω N T F A := by
  refine ⟨bo,no,nc,to',tc,e.cont.mono (prod_mono bs tu),
    fun p hp q hq => e.homog p (bs hp) q (tu hq),fm,?_,?_⟩
  · exact fun p hp D I do' dc ds io ic is' =>
      e.sheaf p (bs hp) D I do' dc (ds.trans ns) io ic (is'.trans tu)
  · exact fun P D I po ps do' dc ds io ic is' =>
      e.transport P D I po (ps.trans bs) do' dc (ds.trans ns) io ic (is'.trans tu)

-- Both cancellations are inherited from H.2 on the SAME pair A, R.
private lemma gt_cut (e : h912InverseEdgeV1 B S U X Y F G A R)
    (bo : IsOpen Ω) (bs : Ω ⊆ B) (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X)
    (to' : IsOpen T) (tc : f1IsConic T) (ty : T ⊆ Y)
    (lo : IsOpen L) (lc : f1IsConic L) (ln : L ⊆ N)
    (wo : IsOpen W) (wc : f1IsConic W) (wt : W ⊆ T)
    (fm : ∀ p ∈ Ω, MapsTo (F p) T N) (gm : ∀ p ∈ Ω, MapsTo (G p) L T)
    (im : ∀ p ∈ Ω, MapsTo (F p) W L) :
    h912InverseEdgeV1 Ω N T L W F G A R := by
  have ns := nx.trans e.revSub
  have tu := ty.trans e.innerSub
  have lx := ln.trans nx
  refine ⟨gt_cut_edge e.fwd bo bs no nc ns to' tc tu fm,
    gt_cut_edge e.rev bo bs to' tc tu lo lc lx gm,ln,wo,wc,wt,im,
    fun p hp q hq => e.left p (bs hp) q (tu hq),?_,?_⟩
  · exact fun p hp D I Z do' dc ds io ic is' zo zc zs =>
      e.cancelSrc p (bs hp) D I Z do' dc (ds.trans ns) io ic (is'.trans tu)
        zo zc (zs.trans lx)
  · exact fun p hp D I Z do' dc ds io ic is' zo zc zs =>
      e.cancelTgt p (bs hp) D I Z do' dc (ds.trans tu) io ic (is'.trans lx)
        zo zc (zs.trans (wt.trans ty))

private lemma gt_conic_pull {D I : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (dc : f1IsConic D) (ic : f1IsConic I)
    (hf : ∀ p ∈ D, ∀ t : ℂ, t ≠ 0 → f (p.1,t • p.2) = ((f p).1,t • (f p).2)) :
    f1IsConic (D ∩ f ⁻¹' I) := by
  intro p hp t ht
  refine ⟨dc p hp.1 t ht,?_⟩
  rw [mem_preimage,hf p hp.1 t ht]
  exact ic _ hp.2 t ht

-- The phases are constant in the passive variables. Shrink the source
-- tube once and take its exact image as the reverse domain, preserving
-- the original H.2 operator pair and all its restriction identities.
private lemma dt_image (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    {f g : F1PhasePt → F1PhasePt} {p : E} {q : H3ModQ}
    (e : h912InverseEdgeV1 B S U X Y (fun _ => f) (fun _ => g) A R)
    (hp : p ∈ B) (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X)
    (hx : h1ChosenStraighteningAxisV1 q 1 ∈ Y)
    (hz : f (h1ChosenStraighteningAxisV1 q 1) ∈ N)
    (af : AnalyticOnNhd ℂ f U) (ag : AnalyticOnNhd ℂ g N)
    (right : ∀ z ∈ N, f (g z) = z) :
    ∃ (ρ a b : ℝ) (L : Set F1PhasePt),
      let T := h3Tube (ball q ρ) a b
      0 < ρ ∧ 0 < a ∧ 0 < b ∧ T ⊆ U ∧ L = f '' T ∧
      h912InverseEdgeV1 B N T L T (fun _ => f) (fun _ => g) A R := by
  let H := Y ∩ f ⁻¹' N
  have ho : IsOpen H := (af.mono e.innerSub).continuousOn.isOpen_inter_preimage e.innerOpen no
  have hc : f1IsConic H := gt_conic_pull e.innerConic nc
    (fun z h => e.fwd.homog p hp z (e.innerSub h))
  have xh : h1ChosenStraighteningAxisV1 q 1 ∈ H := ⟨hx,hz⟩
  obtain ⟨_,ρ,a,b,_,p',_,hρ,_,ha,_,hb,_,sub⟩ :=
    tube.1.2 (f := fun (_ : E) z => z) (q₀ := q) e.fwd.paramOpen
      isOpen_univ (show (0 : ℝ) < 1 from zero_lt_one) (show (0 : ℝ) < 1 from zero_lt_one)
      ho hc continuous_snd.continuousOn (fun _ _ _ _ _ _ => rfl) hp (mem_univ _) xh
  let T := h3Tube (ball q ρ) a b
  have th : T ⊆ H := sub p p'
  have ty : T ⊆ Y := th.trans inter_subset_left
  have tu := ty.trans e.innerSub
  have to' : IsOpen T := gt_tube_open isOpen_ball
  have tc : f1IsConic T := gt_tube_conic _ _ _
  have fm : MapsTo f T N := fun _ h => (th h).2
  let L := N ∩ g ⁻¹' T
  have lo : IsOpen L := ag.continuousOn.isOpen_inter_preimage no to'
  have lc : f1IsConic L := gt_conic_pull nc tc (fun z h => e.rev.homog p hp z (nx h))
  have into : MapsTo f T L := by
    intro z h
    exact ⟨fm h,show g (f z) ∈ T from (e.left p hp z (tu h)).symm ▸ h⟩
  have back : MapsTo g L T := fun _ h => h.2
  refine ⟨ρ,a,b,L,hρ,ha,hb,tu,?_,gt_cut e e.fwd.paramOpen Subset.rfl no nc nx
    to' tc ty lo lc inter_subset_left to' tc Subset.rfl
    (fun _ _ => fm) (fun _ _ => back) (fun _ _ => into)⟩
  exact Subset.antisymm (fun z h => ⟨g z,back h,right z h.1⟩) (image_subset_iff.mpr into)
end

-- The angular computation does not depend on any generated presentation.
private lemma mf_exchange (q : H3ModQ) (t : ℂ) (ht : t ≠ 0) :
    let y : P9Pt := ![0,0,q 0,0,q 1]
    f1ContactSymplect gsJ (fun _ => 1) (h1ChosenStraighteningAxisV1 q t) =
      f1ContactToPhase y t ∧
    f1ContactSymplect gsL (fun _ => 1) (f1ContactToPhase y t) =
      h1ChosenStraighteningAxisV1 q t := by
  intro y
  let z : P9Pt := ![0,q 0,0,0,q 1]
  have eq (x : P9Pt) : f1PhaseToContact (f1ContactToPhase x t) = x := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
  have e : gsJ z = y := by simp [gsJ,z,y]
  have d : gsL y = z := by simp [gsL,z,y]
  rw [gt_axis_lift]
  change f1ContactSymplect gsJ (fun _ => 1) (f1ContactToPhase z t) = _ ∧
    f1ContactSymplect gsL (fun _ => 1) (f1ContactToPhase y t) = f1ContactToPhase z t
  simp only [f1ContactSymplect,eq,e,d,inv_one,one_mul]
  exact ⟨rfl,rfl⟩

/-- Apply H.2 once to the fixed exchange over all passive parameters,
then cut its reverse window by the given cone and retain the exact
phase image. Apply the same Liouville computation to the moving edge. -/
theorem S_9_12_mixed_flat_v1_v1
    (quant : T_9_12_darboux_inverse_edge_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (liou : T_9_7_contact_lift_liouville_v1) :
    T_9_12_mixed_flat_v1 := by
  constructor
  · intro k s₀ q₀ _ _ E Z A pt J L ψ ξ U uo uc hu
    let M : Set E := univ
    have aj : AnalyticOnNhd ℂ (fun z : E × P9Pt => J z.2) (M ×ˢ ball (Z q₀) 1) :=
      fun z _ => (gsJA z.2).comp analyticAt_snd
    have al : AnalyticOnNhd ℂ (fun z : E × P9Pt => L z.2) (M ×ˢ ball (J (Z q₀)) 1) :=
      fun z _ => (gsLA z.2).comp analyticAt_snd
    obtain ⟨Δ,_,_,S,T₁,X,Y,kQ,kInv,h⟩ :=
      quant M s₀ (Z q₀) 1 (fun _ => J) (fun _ => L) (fun _ _ => 1)
        isOpen_univ (mem_univ _) zero_lt_one aj al (fun _ _ => analyticAt_const) one_ne_zero
        (fun _ _ y _ w => by rw [one_mul]; exact (gsStrictExchange y w).1)
        (Eventually.of_forall fun z => gsLJ z.2) (Eventually.of_forall fun z => gsJL z.2)
    have dμ := h.2.1
    have data := h.2.2.2.2.2.2.2.2.2.2.2
    have checked : h912InverseEdgeV1 Δ S T₁ X Y ψ ξ kQ kInv ∧
        (∀ p ∈ Δ, ∀ x ∈ X, ψ p (ξ p x) = x) ∧
        AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Δ ×ˢ T₁) ∧
        AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Δ ×ˢ X) := by
      have hξ : (fun _ : E => f1ContactSymplect L (fun _ => (1 : ℂ)⁻¹)) = ξ := by
        rw [inv_one]
      rw [← hξ]
      exact ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1⟩
    obtain ⟨e,right,af,ag⟩ := checked
    let N := X ∩ (f1ConicSector ∩ U)
    have so : IsOpen f1ConicSector :=
      isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
    have no : IsOpen N := e.rev.tgtOpen.inter (so.inter uo)
    have nc : f1IsConic N := fun z hz t ht =>
      ⟨e.rev.tgtConic z hz.1 t ht,⟨mul_ne_zero ht hz.2.1, uc z hz.2.2 t ht⟩⟩
    have nx : N ⊆ X := inter_subset_left
    have hx : h1ChosenStraighteningAxisV1 q₀ 1 ∈ Y := by
      rw [gt_axis_lift]
      exact (data.2.2.2.2.2 1 one_ne_zero).1
    have hz : ψ s₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ N := by
      refine ⟨e.innerMaps s₀ dμ hx,?_⟩
      have hit : ψ s₀ (h1ChosenStraighteningAxisV1 q₀ 1) = pt q₀ 1 :=
        (mf_exchange q₀ 1 one_ne_zero).1
      rw [hit]
      exact ⟨one_ne_zero, hu⟩
    have jg := ag.mono (prod_mono (Subset.rfl : Δ ⊆ Δ) nx)
    have rr : ∀ p ∈ Δ, ∀ x ∈ N, ψ p (ξ p x) = x :=
      fun p hp x h => right p hp x (nx h)
    obtain ⟨ρ,a',b,L₀,hρ,ha',hb,tu,image,edge⟩ :=
      dt_image (f := ψ s₀) (g := ξ s₀) tube e dμ no nc nx hx hz
        (gt_slice (F := ψ) dμ af) (gt_slice (F := ξ) dμ jg) (rr s₀ dμ)
    let T := h3Tube (ball q₀ ρ) a' b
    have lj := dt_liouville liou J gsJA (fun y w => (gsStrictExchange y w).1)
    have ll := dt_liouville liou L gsLA (fun y w => (gsStrictExchange y w).2)
    have center : q₀ ∈ ball q₀ ρ := mem_ball_self hρ
    refine ⟨Δ,ρ,a',b,N,L₀,T,kQ,kInv,h.1,dμ,hρ,isOpen_ball,
      (convex_ball q₀ ρ).isPreconnected,center,ha',hb,fun _ h => h.2.2,
      edge,af.mono (prod_mono Subset.rfl tu),jg,rr,gt_axis center ha' hb one_ne_zero,
      ⟨Δ,1,h.1,dμ,zero_lt_one,fun _ _ x hx => lj x hx.1⟩,
      rfl,fun _ _ => image,fun _ _ => ⟨fun x hx => lj x hx.1,fun x hx => ll x hx.2.1⟩,?_⟩
    intro q hq t ht
    have axis : h1ChosenStraighteningAxisV1 q t ∈ T := gt_axis hq ha' hb ht
    refine ⟨axis,?_,fun _ _ => mf_exchange q t ht⟩
    rw [image]
    exact ⟨_,axis,(mf_exchange q t ht).1⟩
  · intro E _ _ N Z Tgt f c af ac contact inside s hs u hu
    have hz := (inside u hu).2
    have hf : AnalyticAt ℂ (f s) (f1PhaseToContact u) :=
      (af (s,_) ⟨hs,hz⟩).comp (f := fun z : P9Pt => (s,z))
        (analyticAt_const.prod analyticAt_id)
    have hc : AnalyticAt ℂ (c s) (f1PhaseToContact u) :=
      (ac (s,_) ⟨hs,hz⟩).comp (f := fun z : P9Pt => (s,z))
        (analyticAt_const.prod analyticAt_id)
    exact mf_liouville liou (f s) (c s) u (inside u hu).1 hf hc
      (contact s hs _ hz).1 (contact s hs _ hz).2

end ProjectiveTwistorEinsteinGerms.Cards
end
