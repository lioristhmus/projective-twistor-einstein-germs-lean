module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix BigOperators

-- The fixed conic geometry and cancellation argument follow
-- S_9_12_variable_height_edge_tubes_v1_v1. A joint rectangle for the
-- moving angle is chosen after the inverse tube has been fixed.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma ot912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma ot912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 B S U Φ A)
    (hΩ : IsOpen Ω) (hb : Ω ⊆ B) (hx : IsOpen X) (hxc : f1IsConic X) (hxs : X ⊆ S)
    (hy : IsOpen Y) (hyc : f1IsConic Y) (hyu : Y ⊆ U) (hm : ∀ p ∈ Ω, MapsTo (Φ p) Y X) :
    h912ForwardEdgeV1 Ω X Y Φ A :=
  ⟨hΩ,hx,hxc,hy,hyc,h.cont.mono (Set.prod_mono hb hyu),
    fun p hp q hq => h.homog p (hb hp) q (hyu hq),hm,
    fun p hp V W hV hVc hvx hW hWc hwy =>
      h.sheaf p (hb hp) V W hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu),
    fun Δ V W hΔ hd hV hVc hvx hW hWc hwy =>
      h.transport Δ V W hΔ (hd.trans hb) hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu)⟩

-- Fibrewise locality uses a preimage. The joint transport theorem
-- chooses local rectangles and glues the Gevrey estimates on compacts.
private lemma ot912_comp
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {Ω : Set E} {S M U : Set F1PhasePt}
    {a b : E → F1PhasePt → F1PhasePt} {A B : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 Ω S M a A) (hb : h912ForwardEdgeV1 Ω M U b B) :
    h912ForwardEdgeV1 Ω S U (fun p q => a p (b p q)) (fun p P => B p (A p P)) := by
  refine ⟨ha.paramOpen,ha.srcOpen,ha.srcConic,hb.tgtOpen,hb.tgtConic,?_,?_,?_,?_,?_⟩
  · exact ha.cont.comp (continuousOn_fst.prodMk hb.cont)
      (fun x hx => ⟨hx.1,hb.maps x.1 hx.1 hx.2⟩)
  · intro p hp q hq c hc
    exact (congrArg (a p) (hb.homog p hp q hq c hc)).trans
      (ha.homog p hp _ (hb.maps p hp hq) c hc)
  · exact fun p hp _ hq => ha.maps p hp (hb.maps p hp hq)
  · exact fun p hp => word S M U (A p) (B p) (a p) (b p) _
      ha.tgtOpen ha.tgtConic (ot912_cont ha hp) (ha.homog p hp)
      (hb.maps p hp) (fun _ _ => rfl) (ha.sheaf p hp) (hb.sheaf p hp)
  · intro Δ X Y hΔ hΔΩ hx hxc hxs hy hyc hyu hm m P hP
    exact joint Ω S M U a b A B ha.paramOpen ha.tgtOpen ha.tgtConic ha.cont hb.cont
      ha.homog hb.homog hb.maps
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        ha.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        hb.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      Δ X Y m P hΔ hΔΩ hx hxc hxs hy hyc hyu hm hP

private lemma ot912_preimage {Ω : Set E} {S U X V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hx : IsOpen X) (hc : f1IsConic X) (hu : X ⊆ U) (hv : IsOpen V) (hd : f1IsConic V) :
    IsOpen (X ∩ Φ p ⁻¹' V) ∧ f1IsConic (X ∩ Φ p ⁻¹' V) := by
  refine ⟨((ot912_cont h hp).mono hu).isOpen_inter_preimage hx hv, ?_⟩
  intro q hq c ht
  refine ⟨hc q hq.1 c ht, ?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q (hu hq.1) c ht]
  exact hd _ hq.2 c ht

end

private lemma ot912_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOz : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    (isOpen_Iio (a := rZ)).preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hOv : IsOpen {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V} :=
    hVo.preimage (continuous_pi fun l => by
      fin_cases l
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have hC1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hC2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hO1 := hC1.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  have hO2 := hC2.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  convert (((hO0.inter hOv).inter hOz).inter hO1).inter hO2 using 1
  ext q; simp only [h3Tube, h3BaseQ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
  tauto

private lemma ot912_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private lemma ost_symp_inv {U V : Set F1PhasePt} {f fInv : F1PhasePt → F1PhasePt}
    (hVo : IsOpen V) (hMapInv : Set.MapsTo fInv V U)
    (hRight : ∀ z ∈ V, f (fInv z) = z)
    (hfDiff : ∀ q ∈ U, DifferentiableAt ℂ f q)
    (hfInvDiff : ∀ z ∈ V, DifferentiableAt ℂ fInv z)
    (hSymp : ∀ q ∈ U, ∀ v : F1PhasePt, ∑ a : Fin 3, (f q).2 a * (fderiv ℂ f q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    {z : F1PhasePt} (hz : z ∈ V) (v : F1PhasePt) :
    ∑ a : Fin 3, (fInv z).2 a * (fderiv ℂ fInv z v).1 a = ∑ a : Fin 3, z.2 a * v.1 a := by
  have hComp : (f ∘ fInv) =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hVo.mem_nhds hz) hRight
  have hDer := ((hfDiff (fInv z) (hMapInv hz)).hasFDerivAt.comp z (hfInvDiff z hz).hasFDerivAt).fderiv
  have hId : fderiv ℂ (f ∘ fInv) z = ContinuousLinearMap.id ℂ F1PhasePt := hComp.fderiv_eq.trans (hasFDerivAt_id z).fderiv
  have hApply : fderiv ℂ f (fInv z) (fderiv ℂ fInv z v) = v := by
    have h1 := congrArg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) (hDer.symm.trans hId)
    simpa using h1
  have hS := hSymp (fInv z) (hMapInv hz) (fderiv ℂ fInv z v)
  rw [hRight z hz, hApply] at hS
  exact hS.symm

private lemma ost_symp_comp {f g : F1PhasePt → F1PhasePt} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f (g q)) (hg : DifferentiableAt ℂ g q)
    (hSf : ∀ u : F1PhasePt, ∑ a : Fin 3, (f (g q)).2 a * (fderiv ℂ f (g q) u).1 a = ∑ a : Fin 3, (g q).2 a * u.1 a)
    (hSg : ∀ v : F1PhasePt, ∑ a : Fin 3, (g q).2 a * (fderiv ℂ g q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (v : F1PhasePt) :
    ∑ a : Fin 3, (f (g q)).2 a * (fderiv ℂ (fun z => f (g z)) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
  have hDer : fderiv ℂ (fun z => f (g z)) q v = fderiv ℂ f (g q) (fderiv ℂ g q v) := by
    have h1 := (hf.hasFDerivAt.comp q hg.hasFDerivAt).fderiv
    exact congrArg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) h1
  rw [hDer, hSf, hSg]

private lemma ost_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma ost_axis {q : H3ModQ} {W : Set H3ModQ} {z h : ℝ} {t : ℂ}
    (hq : q ∈ W) (hz : 0 < z) (hh : 0 < h) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube W z h := by
  refine ⟨ht, ?_, by simpa [h1ChosenStraighteningAxisV1] using hz,
    by simpa [h1ChosenStraighteningAxisV1] using hh, by simpa [h1ChosenStraighteningAxisV1] using hh⟩
  have he : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q :=
    funext fun i => by fin_cases i <;> rfl
  rwa [he]

private lemma ost_inter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

private lemma axisHeight {D : Set F1PhasePt} {q : H3ModQ} {s t : ℂ}
    (c : f1IsConic D) (h : h1ChosenStraighteningAxisV1 q s ∈ D)
    (hs : s ≠ 0) (ht : t ≠ 0) : h1ChosenStraighteningAxisV1 q t ∈ D := by
  have e : (t / s) • (![s,0,0] : Fin 3 → ℂ) = ![t,0,0] := by
    funext k
    fin_cases k
    · exact div_mul_cancel₀ t hs
    · exact mul_zero (t / s)
    · exact mul_zero (t / s)
  have d := c _ h (t / s) (div_ne_zero ht hs)
  change (![0,q 0,q 1], (t / s) • (![s,0,0] : Fin 3 → ℂ)) ∈ D at d
  rw [e] at d
  exact d

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The chart theorem supplies Liouville on a contact ball. Pull it back
-- to the sector before choosing a smaller standard tube.
private lemma sectorBall (q : H3ModQ) {r : ℝ} (hr : 0 < r) :
    let U := {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q 0,0,0,q 1] : P9Pt) r}
    IsOpen U ∧ f1IsConic U ∧ h1ChosenStraighteningAxisV1 q 1 ∈ U := by
  intro U
  have ho : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hc : ContinuousOn f1PhaseToContact f1ConicSector := by
    have div (i : Fin 3) : ContinuousOn (fun z : F1PhasePt => z.2 i / z.2 0) f1ConicSector :=
      ((continuous_apply i).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact div 1
    · exact div 2
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
  refine ⟨hc.isOpen_inter_preimage ho isOpen_ball, ?_, one_ne_zero, ?_⟩
  · intro x hx c hc
    refine ⟨mul_ne_zero hc hx.1, ?_⟩
    have e : f1PhaseToContact (x.1,c • x.2) = f1PhaseToContact x := by
      simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
    rw [e]
    exact hx.2
  · have eq : f1PhaseToContact (h1ChosenStraighteningAxisV1 q 1) = ![0,q 0,0,0,q 1] := by
      simp [f1PhaseToContact, h1ChosenStraighteningAxisV1]
    rw [eq]
    exact mem_ball_self hr

-- First retain a tube inside the inner cone and the domain of the
-- Liouville identity, then map a smaller tube to the required cone.
private lemma small (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    {B : Set E} {Q L W M : Set F1PhasePt} {V Z : Set H3ModQ} {a b : ℝ}
    {f g : E → F1PhasePt → F1PhasePt} {A A' : E → F1ZSym → F1ZSym}
    {p : E} {q : H3ModQ}
    (e : h912InverseEdgeV1 B Q (h3Tube V a b) L W f g A A')
    (oa : 0 < a) (ob : 0 < b) (oz : IsOpen Z) (sz : Z ⊆ V)
    (om : IsOpen M) (cm : f1IsConic M) (hp : p ∈ B) (hq : q ∈ Z)
    (hw : h1ChosenStraighteningAxisV1 q 1 ∈ W)
    (lm : ∃ (D : Set E) (r : ℝ), IsOpen D ∧ p ∈ D ∧ 0 < r ∧
      ∀ μ ∈ D, h1ChosenStraighteningLiouvilleV1 (f μ)
        {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q 0,0,0,q 1] : P9Pt) r})
    (hx : f p (h1ChosenStraighteningAxisV1 q 1) ∈ M) :
    ∃ (Δ : Set E) (ρ z h : ℝ),
      let T := h3Tube (ball q ρ) z h
      IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ B ∧ 0 < ρ ∧ ball q ρ ⊆ Z ∧
      0 < z ∧ z ≤ a ∧ 0 < h ∧ h ≤ b ∧ T ⊆ W ∧
      ∀ μ ∈ Δ, MapsTo (f μ) T M ∧ h1ChosenStraighteningLiouvilleV1 (f μ) T := by
  obtain ⟨D,r,od,pd,hr,ld⟩ := lm
  obtain ⟨ou,cu,hu⟩ := sectorBall q hr
  obtain ⟨_,s,u,v,_,pd',_,ps,ss,pu,lu,pv,lv,sub⟩ :=
    tube.1.2 (f := fun (_ : E) x => x) od oz oa ob (e.innerOpen.inter ou)
      (ost_inter e.innerConic cu) continuousOn_snd (fun _ _ _ _ _ _ => rfl) pd hq ⟨hw,hu⟩
  have hsub := ost_h3Tube_mono (ss.trans sz) lu lv
  obtain ⟨Δ,ρ,z,h,oΔ,pΔ,sΔ,pρ,sρ,pz,lz,ph,lh,toM⟩ :=
    tube.1.2 (f := f) e.fwd.paramOpen isOpen_ball pu pv om cm
      (e.fwd.cont.mono (prod_mono Subset.rfl hsub))
      (fun μ hμ x h => e.fwd.homog μ hμ x (hsub h)) hp (mem_ball_self ps) hx
  have st := ost_h3Tube_mono sρ lz lh
  exact ⟨Δ ∩ D,ρ,z,h,oΔ.inter od,⟨pΔ,pd⟩,inter_subset_left.trans sΔ,pρ,sρ.trans ss,
    pz,lz.trans lu,ph,lh.trans lv,fun _ hz => (sub _ pd' (st hz)).1,
    fun μ hμ => ⟨toM μ hμ.1,fun x hx => ld μ hμ.2 x (sub _ pd' (st hx)).2⟩⟩

-- The outer inverse words use the actual inverse edges on Lᵢ and Lⱼ.
-- Cancellation needs the smaller Wᵢ and Wⱼ only on the standard side.
private theorem words
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {Bi Bj B Ω : Set E}
    {Ni Li Wi Nj Lj Wj P U V W T₀ S₀ T S X Y M N : Set F1PhasePt}
    {i iInv j jInv Φ Ψ : E → F1PhasePt → F1PhasePt}
    {ki kiInv kj kjInv A A' : E → F1ZSym → F1ZSym}
    (I : h912InverseEdgeV1 Bi Ni T₀ Li Wi i iInv ki kiInv)
    (J : h912InverseEdgeV1 Bj Nj S₀ Lj Wj j jInv kj kjInv)
    (old : h912InverseEdgeV1 B P U V W Φ Ψ A A')
    (ri : ∀ p ∈ Bi, ∀ x ∈ Ni, i p (iInv p x) = x)
    (rj : ∀ p ∈ Bj, ∀ x ∈ Nj, j p (jInv p x) = x)
    (ho : IsOpen Ω) (hi : Ω ⊆ Bi) (hj : Ω ⊆ Bj) (hb : Ω ⊆ B)
    (ht : IsOpen T) (htc : f1IsConic T) (hs : IsOpen S) (hsc : f1IsConic S)
    (ti : T ⊆ Wi) (sj : S ⊆ Wj)
    (w : h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V i iInv j jInv Φ Ψ) :
    let G := h912RechartPhaseV1 i Φ jInv
    let H := h912RechartPhaseV1 j Ψ iInv
    let K := h912RechartOpV1 ki A kjInv
    let K' := h912RechartOpV1 kj A' kiInv
    h912ForwardEdgeV1 Ω S T G K ∧ h912ForwardEdgeV1 Ω T₀ S H K' ∧
      ∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        MapsTo (G p) V2 V1 → MapsTo (H p) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' p (K p P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K p (K' p Q)) Q) := by
  intro G H K K'
  have hX : X ⊆ Li := fun _ hz => (w.subX hz).1
  have hM := w.subM.trans hX
  have hW : M ⊆ W := fun _ hz => (w.subX (w.subM hz)).2
  have hY : Y ⊆ Lj := fun _ hz => (w.subY hz).1
  have hV : Y ⊆ V := fun _ hz => (w.subY hz).2
  have outI := ot912_restrict I.fwd ho hi w.openM w.conicM (hM.trans I.revSub)
    ht htc w.subT w.toM
  have outJ := ot912_restrict J.fwd ho hj w.openY w.conicY (hY.trans J.revSub)
    hs hsc w.subS w.toY
  have backI := ot912_restrict I.rev ho hi I.fwd.tgtOpen I.fwd.tgtConic Subset.rfl
    w.openX w.conicX hX w.toT
  have backJ := ot912_restrict J.rev ho hj hs hsc w.subS w.openN w.conicN
    (w.subN.trans hY) w.toS
  have fwd := ot912_restrict old.fwd ho hb w.openN w.conicN
    (w.subN.trans (hV.trans old.revSub)) w.openM w.conicM (hW.trans old.innerSub) w.toN
  have rev := ot912_restrict old.rev ho hb w.openX w.conicX
    (fun _ hz => old.innerSub (w.subX hz).2) w.openY w.conicY hV w.toX
  have kf := ot912_comp word joint backJ (ot912_comp word joint fwd outI)
  have kr := ot912_comp word joint backI (ot912_comp word joint rev outJ)
  refine ⟨kf, kr, ?_⟩
  intro p hp V1 V2 h1 h1c h1s h2 h2c h2t hG hH
  let D2 := M ∩ iInv p ⁻¹' V2
  let D1 := Y ∩ jInv p ⁻¹' V1
  obtain ⟨hD2,hC2⟩ := ot912_preimage I.rev (hi hp) w.openM w.conicM hM h2 h2c
  obtain ⟨hD1,hC1⟩ := ot912_preimage J.rev (hj hp) w.openY w.conicY hY h1 h1c
  have hI : MapsTo (i p) V2 D2 := by
    intro z hz
    refine ⟨w.toM p hp (h2t hz), ?_⟩
    change iInv p (i p z) ∈ V2
    rw [I.left p (hi hp) z (w.subT (h2t hz))]
    exact hz
  have hJ : MapsTo (j p) V1 D1 := by
    intro z hz
    refine ⟨w.toY p hp (h1s hz), ?_⟩
    change jInv p (j p z) ∈ V1
    rw [J.left p (hj hp) z (w.subS (h1s hz))]
    exact hz
  have hΦ : MapsTo (Φ p) D2 D1 := by
    intro z hz
    refine ⟨w.subN (w.toN p hp hz.1), ?_⟩
    have he : jInv p (Φ p (i p (iInv p z))) ∈ V1 := hG hz.2
    rw [ri p (hi hp) z (I.revSub (hM hz.1))] at he
    exact he
  have hΨ : MapsTo (Ψ p) D1 D2 := by
    intro z hz
    have he : iInv p (Ψ p (j p (jInv p z))) ∈ V2 := hH hz.2
    rw [rj p (hj hp) z (J.revSub (hY hz.1))] at he
    have ha := w.toM p hp (h2t he)
    rw [ri p (hi hp) _ (I.revSub (hX (w.toX p hp hz.1)))] at ha
    exact ⟨ha,he⟩
  have h2W : D2 ⊆ W := fun _ hz => hW hz.1
  have h2R := h2W.trans old.innerSub
  have h1V : D1 ⊆ V := fun _ hz => hV hz.1
  have h1P := h1V.trans old.revSub
  have h2I : D2 ⊆ Li := fun _ hz => hM hz.1
  have h1J : D1 ⊆ Lj := fun _ hz => hY hz.1
  have vi := h2t.trans w.subT
  have vj := h1s.trans w.subS
  have hi' : MapsTo (iInv p) D2 V2 := fun _ hz => hz.2
  have hj' : MapsTo (jInv p) D1 V1 := fun _ hz => hz.2
  have oi := outI.sheaf p hp D2 V2 hD2 hC2 inter_subset_left h2 h2c h2t hI
  have oj := outJ.sheaf p hp D1 V1 hD1 hC1 inter_subset_left h1 h1c h1s hJ
  have bi := I.rev.sheaf p (hi hp) V2 D2 h2 h2c vi hD2 hC2 h2I hi'
  have bj := J.rev.sheaf p (hj hp) V1 D1 h1 h1c vj hD1 hC1 h1J hj'
  have e := old.fwd.sheaf p (hb hp) D1 D2 hD1 hC1 h1P hD2 hC2 h2R hΦ
  have e' := old.rev.sheaf p (hb hp) D2 D1 hD2 hC2 h2R hD1 hC1 h1V hΨ
  constructor
  · intro m a ha
    have b := (bj.2.2.2.2.1 m a ha).1
    have c := (e.2.2.2.2.1 m _ b).1
    have hcancel := I.cancelSrc p (hi hp) D2 V2 D2 hD2 hC2 (h2I.trans I.revSub) h2 h2c vi
      hD2 hC2 h2I Subset.rfl hI hi' m _ c
    have hmid := old.cancelSrc p (hb hp) D1 D2 D1 hD1 hC1 h1P hD2 hC2 h2R
      hD1 hC1 h1V Subset.rfl hΦ hΨ m _ b
    have hlast := J.cancelTgt p (hj hp) V1 D1 V1 h1 h1c vj hD1 hC1 h1J
      h1 h1c (h1s.trans sj) Subset.rfl hj' hJ m a ha
    exact fun n z hz => (oj.1 _ _ (e'.1 _ _ hcancel) n z hz).trans
      ((oj.1 _ _ hmid n z hz).trans (hlast n z hz))
  · intro m a ha
    have b := (bi.2.2.2.2.1 m a ha).1
    have c := (e'.2.2.2.2.1 m _ b).1
    have hcancel := J.cancelSrc p (hj hp) D1 V1 D1 hD1 hC1 (h1J.trans J.revSub) h1 h1c vj
      hD1 hC1 h1J Subset.rfl hJ hj' m _ c
    have hmid := old.cancelTgt p (hb hp) D2 D1 D2 hD2 hC2 h2R hD1 hC1 h1V
      hD2 hC2 h2W Subset.rfl hΨ hΦ m _ b
    have hlast := I.cancelTgt p (hi hp) V2 D2 V2 h2 h2c vi hD2 hC2 h2I
      h2 h2c (h2t.trans ti) Subset.rfl hi' hI m a ha
    exact fun n z hz => (oi.1 _ _ (e.1 _ _ hcancel) n z hz).trans
      ((oi.1 _ _ hmid n z hz).trans (hlast n z hz))

/-- Choose the inverse chain first and then the forward chain. Both
use the given analytic quantizations. Only the forward chain must end
inside the smaller paired tube. -/
theorem S_9_12_mixed_tubes_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1) :
    T_9_12_mixed_tubes_v1 := by
  intro E _ _ μ₀ q₀ χ η R lam Ω₀ Xt Xs Vi Vj ai bi aj bj Bi Bj B Ni Li Wi Nj Lj Wj P U V W
    i iInv j jInv Φ Ψ ki kiInv kj kjInv A A' r₀ T₀ S₀ G H K K' localForm
    o₀ p₀ ot₀ qt₀ os₀ rs₀ aχ aη aR aLam left det
    oi qi pai pbi pi₀ I ia ib ri wi li oj rj' paj pbj pj₀ J ja jb rj wj lj
    pb₀ old aΦ aΨ lΦ xw hit
  let x := i μ₀ (h1ChosenStraighteningAxisV1 q₀ 1)
  let y := j μ₀ (h1ChosenStraighteningAxisV1 r₀ (lam μ₀ q₀))
  have hn := (hit q₀ qt₀ μ₀ p₀).1
  have wjL := axisHeight J.innerConic wj one_ne_zero hn
  have eq : Φ μ₀ x = y := by
    simpa only [mul_one] using (hit q₀ qt₀ μ₀ p₀).2 1 one_ne_zero
  have xi : x ∈ Li := I.innerMaps μ₀ pi₀ wi
  have yj : y ∈ Lj := J.innerMaps μ₀ pj₀ wjL
  have yv : y ∈ V := eq ▸ old.innerMaps μ₀ pb₀ xw
  have jy : jInv μ₀ y = h1ChosenStraighteningAxisV1 r₀ (lam μ₀ q₀) :=
    J.left μ₀ pj₀ _ (J.innerSub wjL)
  let X := Li ∩ W
  have ox : IsOpen X := I.rev.tgtOpen.inter old.innerOpen
  have cx : f1IsConic X := ost_inter I.rev.tgtConic old.innerConic
  have xx : x ∈ X := ⟨xi,xw⟩
  -- Inverse chain S → Y → X → T₀. No surjectivity onto T is needed.
  obtain ⟨B₂,Y,o₂,p₂,b₂,oy,cy,yy,sy,yto⟩ := rect B (Lj ∩ V) X Ψ
    old.rev.paramOpen (J.rev.tgtOpen.inter old.rev.tgtOpen)
    (ost_inter J.rev.tgtConic old.rev.tgtConic) ox cx
    (old.rev.cont.mono (prod_mono Subset.rfl inter_subset_right))
    (fun p hp z hz => old.rev.homog p hp z hz.2) μ₀ pb₀ y ⟨yj,yv⟩
    (by rw [← eq,old.left μ₀ pb₀ x (old.innerSub xw)]; exact xx)
  -- The tube construction uses unit height. The marked point of Y
  -- has height lam μ₀ q₀ in chart j, and its whole ray lies over Y.
  have cY := (ot912_preimage J.fwd pj₀ J.innerOpen J.innerConic J.innerSub oy cy).2
  have yy₁ : j μ₀ (h1ChosenStraighteningAxisV1 r₀ 1) ∈ Y :=
    (axisHeight (q := r₀) cY ⟨wjL,yy⟩ hn one_ne_zero).2
  obtain ⟨B₃,ρs,zs,hs,o₃,p₃,j₃,rs,sz,hzs,lzs,hhs,lhs,sw,sto⟩ :=
    small tube J paj pbj (os₀.inter oj) inter_subset_right oy cy pj₀
      (show r₀ ∈ Xs ∩ Vj from ⟨rs₀,rj'⟩) wj lj yy₁
  let Vs := ball r₀ ρs
  let S := h3Tube Vs zs hs
  have os : IsOpen S := ot912_h3Tube_open isOpen_ball _ _
  have cs : f1IsConic S := ot912_h3Tube_conic _ _ _
  have ssub : S ⊆ S₀ := sw.trans J.innerSub
  -- Forward chain T → M → N → S, with M ⊆ X and N ⊆ Y.
  obtain ⟨B₄,N,o₄,p₄,_,on',cn,yn,sn,nto⟩ := rect Bj Y S jInv J.rev.paramOpen oy cy os cs
    (J.rev.cont.mono (prod_mono Subset.rfl (sy.trans inter_subset_left)))
    (fun p hp z hz => J.rev.homog p hp z (sy hz).1) μ₀ pj₀ y yy
    (by rw [jy]; exact ost_axis (mem_ball_self rs) hzs hhs hn)
  obtain ⟨B₅,M,o₅,p₅,_,om,cm,xm,sm,mto⟩ := rect B X N Φ old.fwd.paramOpen ox cx on' cn
    (old.fwd.cont.mono (prod_mono Subset.rfl (fun _ hz => old.innerSub hz.2)))
    (fun p hp z hz => old.fwd.homog p hp z (old.innerSub hz.2)) μ₀ pb₀ x xx
    (by rw [eq]; exact yn)
  -- Pull the source angle ball back in the product, so all parameters
  -- in the resulting open set share a single target angle ball.
  have hχn : ∀ᶠ z : E × H3ModQ in 𝓝 (μ₀,q₀), χ z.1 z.2 ∈ Vs :=
    (aχ (μ₀,q₀) ⟨p₀,qt₀⟩).continuousAt (isOpen_ball.mem_nhds (mem_ball_self rs))
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hχn
  obtain ⟨L,hL,Z,hZ,hLZ⟩ := hχn
  obtain ⟨D,sD,oD,pD⟩ := _root_.mem_nhds_iff.mp (inter_mem hL (o₀.mem_nhds p₀))
  obtain ⟨Z',sZ,oz,qz⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hZ ((ot₀.inter oi).mem_nhds (show q₀ ∈ Xt ∩ Vi from ⟨qt₀,qi⟩)))
  obtain ⟨B₆,ρt,zt,ht,o₆,p₆,i₆,rt,tz,hzt,lzt,hht,lht,tw,tto⟩ :=
    small tube I pai pbi oz (fun _ hz => (sZ hz).2.2) om cm pi₀ qz wi li xm
  let Vt := ball q₀ ρt
  let T := h3Tube Vt zt ht
  have ot : IsOpen T := ot912_h3Tube_open isOpen_ball _ _
  have ct : f1IsConic T := ot912_h3Tube_conic _ _ _
  have tsub : T ⊆ T₀ := tw.trans I.innerSub
  have st : Vt ⊆ Xt := fun _ hz => (sZ (tz hz)).2.1
  have ss : Vs ⊆ Xs := fun _ hz => (sz hz).1
  let Ω := D ∩ (B₂ ∩ (B₃ ∩ (B₄ ∩ (B₅ ∩ B₆))))
  have ho : IsOpen Ω := oD.inter (o₂.inter (o₃.inter (o₄.inter (o₅.inter o₆))))
  have hp₀ : μ₀ ∈ Ω := ⟨pD,p₂,p₃,p₄,p₅,p₆⟩
  have hbase : Ω ⊆ Ω₀ := fun _ hp => (sD hp.1).2
  have meet (p) (hp : p ∈ Ω) : MapsTo (χ p) Vt Vs :=
    fun _ hz => hLZ (mk_mem_prod (sD hp.1).1 (sZ (tz hz)).1)
  have hi : Ω ⊆ Bi := fun _ hp => i₆ hp.2.2.2.2.2
  have hj : Ω ⊆ Bj := fun _ hp => j₃ hp.2.2.1
  have hb : Ω ⊆ B := fun _ hp => b₂ hp.2.1
  have w : h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V i iInv j jInv Φ Ψ :=
    ⟨tsub,ssub,ox,cx,Subset.rfl,oy,cy,sy,om,cm,sm,on',cn,sn,
     fun _ hp => (tto _ hp.2.2.2.2.2).1, fun _ hp => mto _ hp.2.2.2.2.1,
     fun _ hp => nto _ hp.2.2.2.1, fun _ hp => (sto _ hp.2.2.1).1,
     fun _ hp => yto _ hp.2.1, fun p hp _ hz => I.rev.maps p (hi hp) hz.1⟩
  obtain ⟨fw,bw,cancel⟩ := words word joint I J old ri rj ho hi hj hb ot ct os cs tw sw w
  have mapI (p) (hp : p ∈ Ω) : MapsTo (i p) T U :=
    fun _ hz => old.innerSub (sm (w.toM p hp hz)).2
  have mapF (p) (hp : p ∈ Ω) : MapsTo (fun u => Φ p (i p u)) T N :=
    fun _ hz => w.toN p hp (w.toM p hp hz)
  have jN : N ⊆ Nj := fun _ hz => J.revSub (sy (sn hz)).1
  have ga : AnalyticOnNhd ℂ (fun z : E × F1PhasePt => G z.1 z.2) (Ω ×ˢ T) := by
    intro z hz
    have ha := ia z ⟨hi hz.1,tsub hz.2⟩
    have hm := (aΦ (z.1,i z.1 z.2) ⟨hb hz.1,mapI _ hz.1 hz.2⟩).comp
      (f := fun u : E × F1PhasePt => (u.1,i u.1 u.2)) (analyticAt_fst.prod ha)
    exact (jb (z.1,Φ z.1 (i z.1 z.2)) ⟨hj hz.1,jN (mapF _ hz.1 hz.2)⟩).comp
      (f := fun u : E × F1PhasePt => (u.1,Φ u.1 (i u.1 u.2))) (analyticAt_fst.prod hm)
  have ha : AnalyticOnNhd ℂ (fun z : E × F1PhasePt => H z.1 z.2) (Ω ×ˢ S) := by
    intro z hz
    have hjz := w.toY _ hz.1 hz.2
    have aj' := ja z ⟨hj hz.1,ssub hz.2⟩
    have hm := (aΨ (z.1,j z.1 z.2) ⟨hb hz.1,(sy hjz).2⟩).comp
      (f := fun u : E × F1PhasePt => (u.1,j u.1 u.2)) (analyticAt_fst.prod aj')
    exact (ib (z.1,Ψ z.1 (j z.1 z.2)) ⟨hi hz.1,I.revSub (w.toX _ hz.1 hjz).1⟩).comp
      (f := fun u : E × F1PhasePt => (u.1,Ψ u.1 (j u.1 u.2))) (analyticAt_fst.prod hm)
  refine ⟨Ω,ρt,ρs,zt,ht,zs,hs,X,Y,M,N,hbase,hi,hj,hb,rt,st,
    (fun _ hz => (sZ (tz hz)).2.2),rs,ss,sz.trans inter_subset_right,lzt,lht,lzs,lhs,tw,sw,w,
    bw.maps,ho,hp₀,isOpen_ball,(convex_ball r₀ ρs).isPreconnected,isOpen_ball,
    (convex_ball q₀ ρt).isPreconnected,mem_ball_self rt,hzs,hhs,hzt,hht,ga,ha,
    aχ.mono (prod_mono hbase st),aη.mono (prod_mono hbase ss),
    aLam.mono (prod_mono hbase st),aR.mono (prod_mono hbase st),
    fun p hp q hq => ⟨meet p hp hq,left p (hbase hp) (st hq),
      (hit q (st hq) p (hbase hp)).1,det p (hbase hp) q (st hq)⟩,?_,fw.sheaf,
    fun p h u v ou cu su ov cv sv huv =>
      bw.sheaf p h u v ou cu (su.trans tsub) ov cv sv huv,
    cancel,
    fun Δ u v l a od sd ou cu su ov cv sv huv =>
      fw.transport Δ u v od sd ou cu su ov cv sv huv l a,
    fun Δ u v l a od sd ou cu su ov cv sv hvu =>
      bw.transport Δ v u od sd ov cv (sv.trans tsub) ou cu su hvu l a⟩
  intro p hp
  refine ⟨fw.maps p hp,?_,fw.homog p hp,?_,?_⟩
  · intro u hu
    change iInv p (Ψ p (j p (jInv p (Φ p (i p u))))) = u
    rw [rj p (hj hp) _ (jN (mapF p hp hu)),old.left p (hb hp) _ (mapI p hp hu)]
    exact I.left p (hi hp) u (tsub hu)
  · intro u hu
    have ad : DifferentiableAt ℂ (Φ p) (i p u) :=
      ((aΦ (p,i p u) ⟨hb hp,mapI p hp hu⟩).comp
        (f := fun v : F1PhasePt => (p,v)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have fd : DifferentiableAt ℂ (i p) u :=
      ((ia (p,u) ⟨hi hp,tsub hu⟩).comp
        (f := fun v : F1PhasePt => (p,v)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have jd : ∀ x ∈ N, DifferentiableAt ℂ (jInv p) x := fun x hx =>
      ((jb (p,x) ⟨hj hp,jN hx⟩).comp (f := fun v : F1PhasePt => (p,v))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have dj : ∀ x ∈ S, DifferentiableAt ℂ (j p) x := fun x hx =>
      ((ja (p,x) ⟨hj hp,ssub hx⟩).comp (f := fun v : F1PhasePt => (p,v))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have ld := lΦ p (hb hp) _ (mapI p hp hu)
    have lji := ost_symp_inv (f := j p) (fInv := jInv p) on'
      (w.toS p hp) (fun x hx => rj p (hj hp) x (jN hx)) dj jd (sto p hp.2.2.1).2 (mapF p hp hu)
    exact ost_symp_comp (f := jInv p) (g := fun x => Φ p (i p x))
      (jd _ (mapF p hp hu)) (ad.comp u fd) lji
      (ost_symp_comp (f := Φ p) (g := i p) ad fd ld ((tto p hp.2.2.2.2.2).2 u hu))
  · intro q hq t ht'
    change jInv p (Φ p (i p (h1ChosenStraighteningAxisV1 q t))) =
      h1ChosenStraighteningAxisV1 (χ p q) (lam p q * t)
    have hh := hit q (st hq) p (hbase hp)
    rw [hh.2 t ht']
    exact J.left p (hj hp) _ (ssub (ost_axis (meet p hp hq) hzs hhs (mul_ne_zero hh.1 ht')))

end ProjectiveTwistorEinsteinGerms.Cards
end
