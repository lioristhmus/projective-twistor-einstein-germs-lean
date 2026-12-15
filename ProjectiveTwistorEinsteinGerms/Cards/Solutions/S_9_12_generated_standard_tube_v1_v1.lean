module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_standard_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix

-- Elementary restrictions of analytic symbols and standard tubes.
private lemma gt_f1Z_mono {m : ℤ} {U1 U2 : Set F1PhasePt} {P : F1ZSym}
    (h1o : IsOpen U1) (h1c : f1IsConic U1) (hSub : U1 ⊆ U2) (hP : f1ZIsAnalytic m U2 P) :
    f1ZIsAnalytic m U1 P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), h1o, h1c,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hSub)⟩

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

private theorem gt_alphaCLM_apply (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]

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

private lemma gt_project_axis (q : H3ModQ) (t : ℂ) :
    f1PhaseToContact (h1ChosenStraighteningAxisV1 q t) = ![0,q 0,0,0,q 1] := by
  simp [f1PhaseToContact, h1ChosenStraighteningAxisV1]

private lemma gt_all_scales {D : Set F1PhasePt} (hD : f1IsConic D) (u : P9Pt)
    {s : ℂ} (hs : s ≠ 0) (hu : f1ContactToPhase u s ∈ D) (t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase u t ∈ D := by
  have eq : ((f1ContactToPhase u s).1,(t / s) • (f1ContactToPhase u s).2) =
      f1ContactToPhase u t := by
    apply Prod.ext
    · rfl
    · funext j
      fin_cases j <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        div_mul_cancel₀ _ hs]
  exact eq ▸ hD _ hu (t / s) (div_ne_zero ht hs)

-- For an arbitrary old test cone, evaluate the sheaf law on its intersection
-- with the actual parent, keeping the target test cone unchanged.
private lemma gt_sheaf {S T D : Set F1PhasePt} {F : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} (ho : IsOpen S) (hc : f1IsConic S)
    (hf : MapsTo F T S) (hs : f1IsSheafLocalOpMap S T A F) :
    f1IsSheafLocalOpMap D T A F := by
  intro X Y xo xc _ yo yc ys h
  have zo : IsOpen (X ∩ S) := xo.inter ho
  have zc : f1IsConic (X ∩ S) := fun p hp t ht => ⟨xc p hp.1 t ht,hc p hp.2 t ht⟩
  have hz := hs (X ∩ S) Y zo zc inter_subset_right yo yc ys
    (fun _ hp => ⟨h hp,hf (ys hp)⟩)
  have cut : ∀ {m P}, f1ZIsAnalytic m X P → f1ZIsAnalytic m (X ∩ S) P :=
    fun {_ _} hP => gt_f1Z_mono zo zc inter_subset_left hP
  exact ⟨fun P Q he => hz.1 P Q (fun d p hp => he d p hp.1),hz.2.1,hz.2.2.1,hz.2.2.2.1,
    fun m P hP => hz.2.2.2.2.1 m P (cut hP),
    fun m n P Q hP hQ => hz.2.2.2.2.2.1 m n P Q (cut hP) (cut hQ),
    fun m P hP => hz.2.2.2.2.2.2 m P (cut hP)⟩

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

-- For the full image of the tube, recover the inverse on the larger H.2
-- domain. This is stronger than cancellation on the common inner cone.
private lemma gt_fibre {V : Set H3ModQ} {a b : ℝ} {D : Set F1PhasePt}
    (e : h912InverseEdgeV1 B S U X Y F G A R)
    (p : E) (hp : p ∈ B)
    (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X) (nd : N ⊆ D)
    (ln : L ⊆ N) (vo : IsOpen V) (ty : h3Tube V a b ⊆ Y)
    (fm : MapsTo (F p) (h3Tube V a b) N) (gm : MapsTo (G p) L (h3Tube V a b))
    (right : ∀ z ∈ N, F p (G p z) = z)
    (af : AnalyticOnNhd ℂ (F p) (h3Tube V a b)) (ag : AnalyticOnNhd ℂ (G p) N) :
    ∃ K : H1ChosenStraighteningPhaseInverseV1 V a b (F p),
      K.inv = G p ∧ K.U = F p '' (h3Tube V a b) ∧ L ⊆ K.U ∧ K.U ⊆ N ∧ K.U ⊆ D ∧
      ∃ I : H1ChosenStraighteningOperatorInverseV1 K (A p), I.inv = R p := by
  let T := h3Tube V a b
  let M := N ∩ G p ⁻¹' T
  have to' : IsOpen T := gt_tube_open vo
  have tc : f1IsConic T := gt_tube_conic V a b
  have tu : T ⊆ U := ty.trans e.innerSub
  have fh := fun q (hq : q ∈ T) => e.fwd.homog p hp q (tu hq)
  have gh := fun q (hq : q ∈ N) => e.rev.homog p hp q (nx hq)
  have left := fun q (hq : q ∈ T) => e.left p hp q (tu hq)
  have mo : IsOpen M := ag.continuousOn.isOpen_inter_preimage no to'
  have mc : f1IsConic M := gt_conic_pull nc tc gh
  have mn : M ⊆ N := inter_subset_left
  have mx : M ⊆ X := mn.trans nx
  have ms : M ⊆ S := mx.trans e.revSub
  have into : MapsTo (F p) T M := by
    intro q hq
    exact ⟨fm hq,show G p (F p q) ∈ T from (left q hq).symm ▸ hq⟩
  have back : MapsTo (G p) M T := fun _ h => h.2
  let K : H1ChosenStraighteningPhaseInverseV1 V a b (F p) :=
    ⟨M,G p,mo,mc,ag.mono mn,into,back,left,
      fun z hz => right z (mn hz),fun z hz => gh z (mn hz)⟩
  refine ⟨K,rfl,?_,fun z hz => ⟨ln hz,gm hz⟩,mn,mn.trans nd,⟨R p,?_,?_,?_,?_⟩,rfl⟩
  · exact Subset.antisymm (fun z hz => ⟨G p z,back hz,right z (mn hz)⟩)
      (image_subset_iff.mpr into)
  · exact fun Z I zo zc zs io ic is' =>
      e.fwd.sheaf p hp Z I zo zc (zs.trans ms) io ic (is'.trans tu)
  · exact fun I Z io ic is' zo zc zs =>
      e.rev.sheaf p hp I Z io ic (is'.trans tu) zo zc (zs.trans mx)
  · intro Z zo zc zs
    let I := T ∩ F p ⁻¹' Z
    have io : IsOpen I := af.continuousOn.isOpen_inter_preimage to' zo
    have ic : f1IsConic I := gt_conic_pull tc zc fh
    refine e.cancelSrc p hp Z I Z zo zc (zs.trans ms) io ic
      (inter_subset_left.trans tu) zo zc (zs.trans mx) Subset.rfl (fun _ h => h.2) ?_
    intro z hz
    exact ⟨back (zs hz),show F p (G p z) ∈ Z from (right z (mn (zs hz))).symm ▸ hz⟩
  · intro I io ic is'
    let Z := N ∩ G p ⁻¹' I
    have zo : IsOpen Z := ag.continuousOn.isOpen_inter_preimage no io
    have zc : f1IsConic Z := gt_conic_pull nc ic gh
    refine e.cancelTgt p hp I Z I io ic (is'.trans tu) zo zc
      (inter_subset_left.trans nx) io ic (is'.trans ty) Subset.rfl (fun _ h => h.2) ?_
    intro z hz
    exact ⟨fm (is' hz),show G p (F p z) ∈ I from (left z (is' hz)).symm ▸ hz⟩

-- Shrink in both directions. The forward cut first fits the entire tube
-- inside N. The backward cut then yields a fixed L in every image.
private lemma gt_windows (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    {p : E} {q : H3ModQ} {V : Set H3ModQ}
    (e : h912InverseEdgeV1 B S U X Y F G A R)
    (hp : p ∈ B) (vo : IsOpen V) (hq : q ∈ V)
    (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X)
    (ns : N ⊆ f1ConicSector) (ys : Y ⊆ f1ConicSector)
    (hx : h1ChosenStraighteningAxisV1 q 1 ∈ Y)
    (hz : F p (h1ChosenStraighteningAxisV1 q 1) ∈ N) :
    ∃ (Ω : Set E) (ρ a b : ℝ) (L W : Set F1PhasePt),
      let T' := h3Tube (ball q ρ) a b
      IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ B ∧
      0 < ρ ∧ ball q ρ ⊆ V ∧ 0 < a ∧ 0 < b ∧ T' ⊆ Y ∧
      h912InverseEdgeV1 Ω N T' L W F G A R ∧
      h1ChosenStraighteningAxisV1 q 1 ∈ W ∧ F p (h1ChosenStraighteningAxisV1 q 1) ∈ L := by
  obtain ⟨B₁,D,o₁,p₁,s₁,od,cd,xd,dy,fm⟩ :=
    tube.1.1 (f := F) e.fwd.paramOpen e.innerOpen e.innerConic ys no nc
      (e.fwd.cont.mono (prod_mono Subset.rfl e.innerSub))
      (fun μ hμ z h => e.fwd.homog μ hμ z (e.innerSub h)) hp hx hz
  obtain ⟨B₂,ρ,a,b,o₂,p₂,s₂,hρ,sv,ha,_,hb,_,fd⟩ :=
    tube.1.2 (f := fun (_ : E) z => z) o₁ vo (show (0 : ℝ) < 1 from zero_lt_one)
      (show (0 : ℝ) < 1 from zero_lt_one) od cd continuous_snd.continuousOn
      (fun _ _ _ _ _ _ => rfl) p₁ hq xd
  let T' := h3Tube (ball q ρ) a b
  have td : T' ⊆ D := fd p p₂
  have ty := td.trans dy
  have tu := ty.trans e.innerSub
  have to' : IsOpen T' := gt_tube_open isOpen_ball
  have tc : f1IsConic T' := gt_tube_conic _ _ _
  have xt : h1ChosenStraighteningAxisV1 q 1 ∈ T' :=
    gt_axis (mem_ball_self hρ) ha hb one_ne_zero
  have zt : G p (F p (h1ChosenStraighteningAxisV1 q 1)) ∈ T' := by
    rw [e.left p hp _ (e.innerSub hx)]
    exact xt
  obtain ⟨B₃,L,o₃,p₃,s₃,lo,lc,zl,ln,gm⟩ :=
    tube.1.1 (f := G) o₂ no nc ns to' tc
      (e.rev.cont.mono (prod_mono (s₂.trans s₁) nx))
      (fun μ hμ z h => e.rev.homog μ (s₁ (s₂ hμ)) z (nx h)) p₂ hz zt
  obtain ⟨Ω,W,bo,pΩ,bs,wo,wc,xw,wt,im⟩ :=
    tube.1.1 (f := F) o₃ to' tc (ty.trans ys) lo lc
      (e.fwd.cont.mono (prod_mono (s₃.trans (s₂.trans s₁)) tu))
      (fun μ hμ z h => e.fwd.homog μ (s₁ (s₂ (s₃ hμ))) z (tu h)) p₃ xt zl
  have sub := bs.trans (s₃.trans (s₂.trans s₁))
  refine ⟨Ω,ρ,a,b,L,W,bo,pΩ,sub,hρ,sv,ha,hb,ty,?_,xw,zl⟩
  exact gt_cut e bo sub no nc nx to' tc ty lo lc ln wo wc wt
    (fun μ hμ _ h => fm μ (s₂ (s₃ (bs hμ))) (td h)) (fun μ hμ => gm μ (bs hμ)) im
end

set_option maxHeartbeats 1800000 in
/-- Quantize the original contact family once. Restrict it over the
marked angular germ, then identify each full phase image and the
two sheaf inverses without changing the operator families. -/
theorem S_9_12_generated_standard_tube_v1_v1
    (quant : T_9_12_darboux_inverse_edge_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (liou : T_9_7_contact_lift_liouville_v1) :
    T_9_12_generated_standard_tube_v1 := by
  intro k ι O x i w V B μ₀ r Φ ΦInv c E q₀ Z σ y ψ χ
    bo hμ hr hΦ hΦInv hc hc₀ contact hleft hright oo oc vo hq near heights
  obtain ⟨B₀,_,_,S,U,X,Y,kQ,kInv,_,p₀,s₀,_,_,_,_,hs,hu,_,_,e,right,af,ag,proj,centres⟩ :=
    quant B μ₀ (Z q₀) r Φ ΦInv c bo hμ hr hΦ hΦInv hc hc₀ contact hleft hright
  obtain ⟨V₀,cut,o₀,qv⟩ := _root_.mem_nhds_iff.mp (inter_mem (vo.mem_nhds hq) near)
  have vv : V₀ ⊆ V := cut.trans inter_subset_left
  have read : ∀ q ∈ V₀, Φ μ₀ (Z q) = y q := fun _ h => (cut h).2
  let N := X ∩ O.UOp i
  have no : IsOpen N := e.rev.tgtOpen.inter oo
  have nc : f1IsConic N := fun z hz t ht => ⟨e.rev.tgtConic z hz.1 t ht,oc z hz.2 t ht⟩
  have nx : N ⊆ X := inter_subset_left
  have nd : N ⊆ O.UOp i := inter_subset_right
  have ns : N ⊆ f1ConicSector := fun _ h => (hs (e.revSub (nx h))).1
  have ys : Y ⊆ f1ConicSector := fun _ h => (hu (e.innerSub h)).1
  have hx : h1ChosenStraighteningAxisV1 q₀ 1 ∈ Y := by
    rw [gt_axis_lift]
    exact (centres 1 one_ne_zero).1
  have ez : ψ μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) =
      f1ContactToPhase (y q₀) ((c μ₀ (Z q₀))⁻¹ * 1) := by
    rw [gt_axis_lift]
    exact ((centres 1 one_ne_zero).2.2 μ₀ p₀).1.trans
      (congrArg (fun u => f1ContactToPhase u ((c μ₀ (Z q₀))⁻¹ * 1)) (read q₀ qv))
  have hnz := mul_ne_zero (inv_ne_zero hc₀) one_ne_zero
  have hz : ψ μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ N :=
    ⟨e.innerMaps μ₀ p₀ hx,ez.symm ▸ heights _ hnz⟩
  obtain ⟨Ω,ρ,a,b,L,W,oΩ,pΩ,sΩ,hρ,sv,ha,hb,ty,f,xw,zl⟩ :=
    gt_windows (F := ψ) (G := χ) tube e p₀ o₀ qv no nc nx ns ys hx hz
  let V' := ball q₀ ρ
  let T := h3Tube V' a b
  have tu : T ⊆ U := ty.trans e.innerSub
  have allq : ∀ q ∈ V', Φ μ₀ (Z q) = y q := fun q h => read q (sv h)
  have nz : ∀ μ ∈ Ω, ∀ z ∈ T, (c μ (f1PhaseToContact z))⁻¹ * z.2 0 ≠ 0 :=
    fun μ hμ z h => ns (f.fwd.maps μ hμ h)
  have cn : ∀ μ ∈ Ω, ∀ z ∈ T, c μ (f1PhaseToContact z) ≠ 0 := by
    intro μ hp z h he
    exact nz μ hp z h (by rw [he,inv_zero,zero_mul])
  have jf : AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Ω ×ˢ T) :=
    af.mono (prod_mono sΩ tu)
  have jg : AnalyticOnNhd ℂ (fun u : E × F1PhasePt => χ u.1 u.2) (Ω ×ˢ N) :=
    ag.mono (prod_mono sΩ nx)
  have rr : ∀ μ ∈ Ω, ∀ z ∈ N, ψ μ (χ μ z) = z :=
    fun μ hp z h => right μ (sΩ hp) z (nx h)
  refine ⟨Ω,ρ,a,b,N,L,W,kQ,kInv,oΩ,pΩ,sΩ.trans s₀,hρ,isOpen_ball,
    (convex_ball q₀ ρ).isPreconnected,mem_ball_self hρ,sv.trans vv,ha,hb,nd,f,jf,jg,rr,
    ?_,?_,allq,?_,?_⟩
  · exact fun D I J do' ds io ic it jo jc jn =>
      e.rev.transport D I J do' (ds.trans sΩ) io ic (it.trans tu) jo jc (jn.trans nx)
  · intro t ht
    constructor
    · rw [gt_axis_lift]
      rw [gt_axis_lift] at xw
      exact gt_all_scales f.innerConic (Z q₀) one_ne_zero xw t ht
    · rw [ez] at zl
      exact gt_all_scales f.rev.tgtConic (y q₀) hnz zl t ht
  · rintro p ⟨hp,hlam⟩
    have eu : f1PhaseToContact p = Z (h3BaseQ p) := by
      funext j
      fin_cases j <;> simp [Z,h3BaseQ,f1PhaseToContact,hlam.1,hlam.2.1,hlam.2.2.1]
    have ey : Φ μ₀ (f1PhaseToContact p) = y (h3BaseQ p) := by
      rw [eu]
      exact allq _ hp.2.1
    exact ⟨_,nz μ₀ pΩ p hp,congrArg
      (fun u => f1ContactToPhase u ((c μ₀ (f1PhaseToContact p))⁻¹ * p.2 0)) ey⟩
  · intro μ hp
    have ap := gt_slice (F := ψ) hp jf
    have aq := gt_slice (F := χ) hp jg
    refine ⟨ap,f.fwd.homog μ hp,?_,?_,
      gt_sheaf no nc (f.fwd.maps μ hp) (f.fwd.sheaf μ hp),
      gt_fibre e μ (sΩ hp) no nc nx nd f.revSub isOpen_ball ty
        (f.fwd.maps μ hp) (f.rev.maps μ hp) (rr μ hp) ap aq⟩
    · intro z h
      have hproj := proj z (tu h)
      have an : AnalyticAt ℂ (Φ μ) (f1PhaseToContact z) :=
        (hΦ (μ,f1PhaseToContact z) ⟨s₀ (sΩ hp),hproj.2.1⟩).comp
          (f := fun v : P9Pt => (μ,v)) (analyticAt_const.prod analyticAt_id)
      refine liou (Φ μ) (c μ) z hproj.1 an.differentiableAt
        (ap z h).differentiableAt (cn μ hp z h) ?_
      intro v
      simp only [gt_alphaCLM_apply]
      exact contact μ (s₀ (sΩ hp)) _ hproj.2.1 v
    · intro q h
      have hn := cn μ hp _ (gt_axis h ha hb one_ne_zero)
      rw [gt_project_axis] at hn
      refine ⟨hn,?_⟩
      intro t _
      exact congrArg (fun u => f1ContactToPhase (Φ μ u) ((c μ u)⁻¹ * t))
        (gt_project_axis q t)

end ProjectiveTwistorEinsteinGerms.Cards
end
