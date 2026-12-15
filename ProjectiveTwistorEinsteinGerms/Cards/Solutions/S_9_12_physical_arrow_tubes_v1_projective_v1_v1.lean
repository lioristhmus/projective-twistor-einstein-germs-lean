module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_tubes_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix BigOperators

-- Pull the old source frame back via the analytic base inverse.
section Parameters
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- A family obtained by pulling back twice agrees only on the open base.
private lemma familyCongr {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : EqOn A B Ω) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp => by rw [← hEq hp]; exact hFil p hp,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
      (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => by
        dsimp only
        rw [hEq hz.1]),
      fun p hp => by rw [← hEq hp]; exact (hPieces r).2 p hp⟩⟩,
    fun S K hSc hS hKc hK => ?_⟩
  obtain ⟨M,D,hM,hD,bd⟩ := hGev S K hSc hS hKc hK
  exact ⟨M,D,hM,hD,fun p hp => by dsimp only; rw [← hEq (hS hp)]; exact bd p hp⟩

-- Transport an arbitrary input family on L along b, use the original
-- operator on the open image e(L), then return via e.
private lemma alongBase (pull : T_9_12_coordinate_to_family_transport_v1)
    {e b : E → E} {B C Ω : Set E} {S T : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (hB : IsOpen B) (hC : IsOpen C) (he : MapsTo e B C)
    (hl : LeftInvOn b e B) (hr : LeftInvOn e b C)
    (ae : AnalyticOnNhd ℂ e B) (ab : AnalyticOnNhd ℂ b C)
    (H : h912ForwardEdgeV1 Ω S T f A) :
    h912ForwardEdgeV1 (B ∩ e ⁻¹' Ω) S T (fun t => f (e t)) (fun t => A (e t)) := by
  have ho := ae.continuousOn.isOpen_inter_preimage hB H.paramOpen
  refine ⟨ho,H.srcOpen,H.srcConic,H.tgtOpen,H.tgtConic,?_,
    fun _ ht => H.homog _ ht.2,fun _ ht => H.maps _ ht.2,fun _ ht => H.sheaf _ ht.2,?_⟩
  · exact H.cont.comp (f := fun x : E × F1PhasePt => (e x.1,x.2))
      ((ae.continuousOn.comp continuousOn_fst (fun _ h => h.1.1)).prodMk continuousOn_snd)
      (fun _ h => ⟨h.1.2,h.2⟩)
  intro L U V hL hsub hU hc hu hV hd hv hMap m P hP
  let R := C ∩ b ⁻¹' L
  have hopen : IsOpen R := ab.continuousOn.isOpen_inter_preimage hC hL
  have ret : MapsTo e L R := by
    intro t ht
    refine ⟨he (hsub ht).1,?_⟩
    change b (e t) ∈ L
    rwa [hl (hsub ht).1]
  have hR : R ⊆ Ω := by
    intro y hy
    have hw : e (b y) ∈ Ω := (hsub hy.2).2
    rwa [hr hy.1] at hw
  have hmaps : ∀ y ∈ R, MapsTo (f y) V U := by
    intro y hy
    have hw := hMap (b y) hy.2
    rwa [hr hy.1] at hw
  have hin := pull.1 b R L U m P hopen (ab.mono inter_subset_left) (fun _ hy => hy.2) hP
  have hout := H.transport R U V hopen hR hU hc hu hV hd hv hmaps
    m (fun y => P (b y)) hin
  apply familyCongr (pull.1 e L R V m (fun y => A y (P (b y))) hL
    (ae.mono (hsub.trans inter_subset_left)) ret hout)
  intro t ht
  dsimp only
  rw [hl (hsub ht).1]
end Parameters

-- Restrict and compose the literal edges as in the transverse chart
-- construction. The reverse word has a larger symbol source.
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

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}

-- Take the actual inverse from the full tube. Its moving image domain
-- is exactly the part of the given reverse domain over the full tube.
private lemma ot912_inverse (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) :
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let D' := I.U_rev ∩ I.phiInv p ⁻¹' T₀
    (∀ z ∈ T₀, I.phiInv p (I.phi p z) = z) ∧
    f1IsSheafLocalOpMap T₀ D' (I.straightInv p) (I.phiInv p) ∧
    (∀ U, IsOpen U → f1IsConic U → U ⊆ D' →
      ∀ m a, f1ZIsAnalytic m U a → f1ZEqOn U (I.straightInv p (I.straight p a)) a) ∧
    (∀ V, IsOpen V → f1IsConic V → V ⊆ T₀ →
      ∀ m a, f1ZIsAnalytic m V a → f1ZEqOn V (I.straight p (I.straightInv p a)) a) := by
  obtain ⟨P,hU,hi,A,ha⟩ := I.inverse p hp _ _ _ Metric.isOpen_ball Subset.rfl
    I.pos_Z le_rfl I.pos_Th le_rfl
  intro T₀ D'
  have h : P.U = D' := hU
  rw [← h, ← hi, ← ha]
  exact ⟨P.left_inv,A.backward,A.left_inv,A.right_inv⟩

private lemma ot912_out (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {Ω : Set (H1PassivePointV1 k)} {M T : Set F1PhasePt}
    (ho : IsOpen Ω) (hb : Ω ⊆ I.Ω) (hm : IsOpen M) (hmc : f1IsConic M) (hu : M ⊆ I.U_rev)
    (ht : IsOpen T) (htc : f1IsConic T) (hsub : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (hmap : ∀ p ∈ Ω, MapsTo (I.phi p) T M) :
    h912ForwardEdgeV1 Ω M T I.phi I.straight := by
  refine ⟨ho,hm,hmc,ht,htc,I.phase_an.continuousOn.mono (prod_mono hb hsub),?_,hmap,?_,?_⟩
  · intro p hp z hz
    obtain ⟨_,_,_,_,_,_,_,_,hom,_⟩ := I.chosen p (hb hp)
    exact hom z (hsub hz)
  · intro p hp S U hS hSc hSm hU hUc hUt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sh,_⟩ := I.chosen p (hb hp)
    exact sh S U hS hSc (hSm.trans (hu.trans (I.rev_op p (hb hp)))) hU hUc (hUt.trans hsub)
  · intro Δ S U hd hdΩ hs hsc hsm hU hUc hut h m P
    exact I.forward Δ S U m P hd (hdΩ.trans hb) hs hsc (hsm.trans hu)
      hU hUc (hut.trans hsub) h

private lemma ot912_back (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {Ω : Set (H1PassivePointV1 k)} {M T : Set F1PhasePt}
    (ho : IsOpen Ω) (hb : Ω ⊆ I.Ω) (hm : IsOpen M) (hmc : f1IsConic M) (hu : M ⊆ I.U_rev)
    (ht : IsOpen T) (htc : f1IsConic T) (hsub : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (hmap : ∀ p ∈ Ω, MapsTo (I.phiInv p) M T) :
    h912ForwardEdgeV1 Ω T M I.phiInv I.straightInv := by
  refine ⟨ho,ht,htc,hm,hmc,I.inverse_an.continuousOn.mono (prod_mono hb hu),
    fun p hp z hz => I.hom_inv p (hb hp) z (hu hz),hmap,?_,?_⟩
  · intro p hp S U hS hSc hSt hU hUc hUm
    exact (ot912_inverse I (hb hp)).2.1 S U hS hSc (hSt.trans hsub) hU hUc
      (fun _ hz => ⟨hu (hUm hz),hsub (hmap p hp (hUm hz))⟩)
  · intro Δ S U hd hdΩ hs hsc hst hU hUc hum h m P
    exact I.backward Δ S U m P hd (hdΩ.trans hb) hs hsc (hst.trans hsub)
      hU hUc (hum.trans hu) h

private theorem ost_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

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

private lemma ost_ax_scale (q : H3ModQ) (a t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q t).1, a • (h1ChosenStraighteningAxisV1 q t).2) =
      h1ChosenStraighteningAxisV1 q (a * t) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [h1ChosenStraighteningAxisV1]

private lemma ost_inter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

private lemma ost_lam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {z h : ℝ} {G : E → F1PhasePt → F1PhasePt}
    (hz : 0 < z) (hh : 0 < h)
    (ha : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => G x.1 x.2) (Ω ×ˢ h3Tube V z h)) :
    AnalyticOnNhd ℂ (fun x : E × H3ModQ => (G x.1 (h1ChosenStraighteningAxisV1 x.2 1)).2 0)
      (Ω ×ˢ V) := by
  intro x hx
  have he : AnalyticAt ℂ (fun u : E × H3ModQ => h1ChosenStraighteningAxisV1 u.2 1) x := by
    refine (AnalyticAt.pi fun i => ?_).prod analyticAt_const
    fin_cases i
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ E H3ModQ)).analyticAt x
    · exact ((ContinuousLinearMap.proj (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ E H3ModQ)).analyticAt x
  have hg : AnalyticAt ℂ (fun u : E × H3ModQ => G u.1 (h1ChosenStraighteningAxisV1 u.2 1)) x :=
    (ha (x.1,_) ⟨hx.1,ost_axis hx.2 hz hh one_ne_zero⟩).comp
      (f := fun u : E × H3ModQ => (u.1,h1ChosenStraighteningAxisV1 u.2 1))
      (analyticAt_fst.prod he)
  exact (((ContinuousLinearMap.proj (0 : Fin 3) : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hg
private lemma ost_left (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) :
    ∀ z ∈ h3Tube (Metric.ball q I.rV) I.rZ I.rTh, I.phiInv p (I.phi p z) = z := by
  obtain ⟨P,_,hi,_⟩ := I.inverse p hp _ _ _ Metric.isOpen_ball Subset.rfl
    I.pos_Z le_rfl I.pos_Th le_rfl
  rw [← hi]
  exact P.left_inv

private lemma ost_hom (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) :
    ∀ u ∈ h3Tube (Metric.ball q I.rV) I.rZ I.rTh, ∀ t : ℂ, t ≠ 0 →
      I.phi p (u.1,t • u.2) = ((I.phi p u).1,t • (I.phi p u).2) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := I.chosen p hp
  exact h

private lemma ost_chart_axis (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) {z : H3ModQ} (hz : z ∈ Metric.ball q I.rV)
    {σ : P1P1Chart} (hσ : (O p.1.1 p.1.2).modPatch (F.base.rootAtlas.index c) = σ) :
    let Q := O p.1.1 p.1.2
    let y := atlasCoord Q.phiY (Q.Q p.2 σ.1 σ.2 (z 0,z 1)) (F.base.rootAtlas.index c)
    ∃ t, t ≠ 0 ∧ I.phi p (h1ChosenStraighteningAxisV1 z 1) = f1ContactToPhase y t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := I.chosen p hp
  have ht := h (h1ChosenStraighteningAxisV1 z 1)
    ⟨ost_axis hz I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  rw [hσ] at ht
  exact ht

private lemma ost_small (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {Ω : Set (H1PassivePointV1 k)} {M : Set F1PhasePt} {V' : Set H3ModQ}
    {p : H1PassivePointV1 k} {z : H3ModQ}
    (ho : IsOpen Ω) (hi : Ω ⊆ I.Ω) (hv : IsOpen V') (hvi : V' ⊆ Metric.ball q I.rV)
    (hm : IsOpen M) (hc : f1IsConic M) (hp : p ∈ Ω) (hz : z ∈ V')
    (hx : I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ M) :
    ∃ (Ω' : Set (H1PassivePointV1 k)) (ρ a b : ℝ),
      IsOpen Ω' ∧ p ∈ Ω' ∧ Ω' ⊆ Ω ∧
      0 < ρ ∧ Metric.ball z ρ ⊆ V' ∧
      0 < a ∧ a ≤ I.rZ ∧ 0 < b ∧ b ≤ I.rTh ∧
      ∀ μ ∈ Ω', MapsTo (I.phi μ) (h3Tube (Metric.ball z ρ) a b) M := by
  have sub := ost_h3Tube_mono hvi (le_refl I.rZ) (le_refl I.rTh)
  exact tube.1.2 (f := I.phi) ho hv I.pos_Z I.pos_Th hm hc
    (I.phase_an.continuousOn.mono (prod_mono hi sub))
    (fun μ hμ pt hpt => ost_hom I (hi hμ) pt (sub hpt)) hp hz hx

private abbrev s33b2a1b_p2 (j : Fin 2) : H3ModQ →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j


-- The square root here only normalizes a model map. Its sign
-- disappears upon comparison with the supplied generator mark.
private lemma local_root {k : ℕ} (Ω_B : Set (H1PassivePointV1 k))
    (p₀ : H1PassivePointV1 k) (V_t2 : Set H3ModQ) (q₀_tgt : H3ModQ)
    (χ χInv : H1PassivePointV1 k → H3ModQ → H3ModQ)
    (hΩBo : IsOpen Ω_B) (hp0B : p₀ ∈ Ω_B) (ho : IsOpen V_t2) (hq : q₀_tgt ∈ V_t2)
    (hχAn : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × H3ModQ => χ x.1 x.2) (Ω_B ×ˢ V_t2))
    (hχInvAn : AnalyticAt ℂ (fun x : H1PassivePointV1 k × H3ModQ => χInv x.1 x.2)
      (p₀,χ p₀ q₀_tgt))
    (hχ_props : ∀ p ∈ Ω_B, LeftInvOn (χInv p) (χ p) V_t2) :
    ∃ (Ω_C : Set (H1PassivePointV1 k)) (Z : Set H3ModQ)
        (J : H1PassivePointV1 k → H3ModQ → ℂ),
      IsOpen Ω_C ∧ p₀ ∈ Ω_C ∧ Ω_C ⊆ Ω_B ∧ IsOpen Z ∧ q₀_tgt ∈ Z ∧ Z ⊆ V_t2 ∧
      AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × H3ModQ => J x.1 x.2) (Ω_C ×ˢ Z) ∧
      ∀ p ∈ Ω_C, ∀ q ∈ Z, J p q ≠ 0 ∧ (J p q) ^ 2 =
        (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) := by
  -- Analytic determinant `det(D_q χ p q)` and holomorphic square root `J p q`.
  let detFn : H1PassivePointV1 k × H3ModQ → ℂ := fun x =>
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![1, 0] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![0, 1] -
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![0, 1] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![1, 0]
  have hDetAn : AnalyticOnNhd ℂ detFn (Ω_B ×ˢ V_t2) := by
    have hPart : ∀ (j : Fin 2) (v : H3ModQ),
        AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × H3ModQ => fderiv ℂ (fun w => χ x.1 w j) x.2 v) (Ω_B ×ˢ V_t2) := by
      intro j v x hx
      have hFj : AnalyticOnNhd ℂ (fun y : H1PassivePointV1 k × H3ModQ => χ y.1 y.2 j) (Ω_B ×ˢ V_t2) :=
        fun y hy => ((s33b2a1b_p2 j).analyticAt _).comp (f := fun z : H1PassivePointV1 k × H3ModQ => χ z.1 z.2) (hχAn y hy)
      have hAn := ((ContinuousLinearMap.apply ℂ ℂ ((0 : H1PassivePointV1 k), v)).analyticAt _).comp
        ((hFj x hx).fderiv (𝕜 := ℂ))
      refine hAn.congr ?_
      filter_upwards [(hΩBo.prod ho).mem_nhds hx] with y hy
      have hC := (hFj y hy).differentiableAt.hasFDerivAt.comp y.2
        ((hasFDerivAt_const (𝕜 := ℂ) y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) y.2))
      exact (congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v) hC.fderiv).symm
    intro x hx
    exact ((hPart 0 ![1, 0] x hx).mul (hPart 1 ![0, 1] x hx)).sub
      ((hPart 0 ![0, 1] x hx).mul (hPart 1 ![1, 0] x hx))
  have hDet0Ne : detFn (p₀, q₀_tgt) ≠ 0 := by
    have hD1 : DifferentiableAt ℂ (χ p₀) q₀_tgt :=
      ((hχAn (p₀, q₀_tgt) ⟨hp0B, hq⟩).comp (f := fun w : H3ModQ => (p₀, w))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hD2 : DifferentiableAt ℂ (χInv p₀) (χ p₀ q₀_tgt) :=
      ((hχInvAn).comp
        (f := fun u : H3ModQ => (p₀, u)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hComp : (χInv p₀ ∘ χ p₀) =ᶠ[𝓝 q₀_tgt] id :=
      Filter.eventually_of_mem (ho.mem_nhds hq)
        (fun q hq => hχ_props p₀ hp0B hq)
    have hCLM : (fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt)).comp (fderiv ℂ (χ p₀) q₀_tgt) = ContinuousLinearMap.id ℂ H3ModQ :=
      (hD2.hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv.symm.trans (hComp.fderiv_eq.trans (hasFDerivAt_id q₀_tgt).fderiv)
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) i
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt) (Pi.single j 1) i
    have hMul : M2 * M1 = 1 := by
      ext i j
      have hBasis : fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) =
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 0) • Pi.single 0 1 +
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 1) • Pi.single 1 1 := by
        ext l; fin_cases l <;> simp
      have hEv := congrFun (congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L (Pi.single j 1)) hCLM) i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hEv
      rw [hBasis, map_add, map_smul, map_smul] at hEv
      simpa [M1, M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm] using hEv
    have hM1det : M1.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hMul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hCoord : ∀ (i : Fin 2) (v : H3ModQ), fderiv ℂ (fun w => χ p₀ w i) q₀_tgt v = fderiv ℂ (χ p₀) q₀_tgt v i :=
      fun i v => congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v)
        (((s33b2a1b_p2 i).hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv)
    have he0 : (![1, 0] : H3ModQ) = Pi.single 0 1 := funext fun j => by fin_cases j <;> simp
    have he1 : (![0, 1] : H3ModQ) = Pi.single 1 1 := funext fun j => by fin_cases j <;> simp
    have hDetEq : detFn (p₀, q₀_tgt) = M1.det := by
      simp only [detFn, hCoord, he0, he1, M1, Matrix.det_fin_two, Matrix.of_apply]
    rwa [hDetEq]
  let d0 : ℂ := detFn (p₀, q₀_tgt)
  let c0 : ℂ := Complex.exp (Complex.log d0 / 2)
  have hc0Ne : c0 ≠ 0 := Complex.exp_ne_zero _
  have hc0Sq : c0 ^ 2 = d0 := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hDet0Ne]
  let g : ℂ → ℂ := fun z => z * z
  have hg : AnalyticAt ℂ g c0 := analyticAt_id.fun_mul analyticAt_id
  have hg' : deriv g c0 ≠ 0 := by
    have h : HasDerivAt g (1 * c0 + c0 * 1 : ℂ) c0 :=
      (hasDerivAt_id c0).fun_mul (hasDerivAt_id c0)
    rw [h.deriv, one_mul, mul_one, ← two_mul]
    exact mul_ne_zero (by norm_num) hc0Ne
  let β : ℂ → ℂ := hg.hasStrictDerivAt.localInverse g (deriv g c0) c0 hg'
  have hgc : g c0 = d0 := by rw [← hc0Sq,sq]
  have hloc : AnalyticAt ℂ β d0 := hgc ▸
    (show AnalyticAt ℂ β (g c0) from hg.analyticAt_localInverse hg')
  have hright : ∀ᶠ z : ℂ in 𝓝 d0, g (β z) = z := by
    rw [← hgc]
    exact hg.hasStrictDerivAt.eventually_right_inverse hg'
  have hs : {z | AnalyticAt ℂ β z ∧ g (β z) = z ∧ z ≠ 0} ∈ 𝓝 d0 :=
    hloc.eventually_analyticAt.and (hright.and (eventually_ne_nhds hDet0Ne))
  have hBallNhds : (Ω_B ×ˢ V_t2) ∩ detFn ⁻¹' {z | AnalyticAt ℂ β z ∧ g (β z) = z ∧ z ≠ 0}
      ∈ 𝓝 (p₀, q₀_tgt) :=
    inter_mem ((hΩBo.prod ho).mem_nhds ⟨hp0B,hq⟩)
      ((hDetAn _ ⟨hp0B,hq⟩).continuousAt hs)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hBallNhds
  obtain ⟨S_c, hSc, T_c, hTc, hSTc⟩ := hBallNhds
  obtain ⟨Ω_C, hΩcS, hΩCo, hp0C⟩ := _root_.mem_nhds_iff.mp hSc
  obtain ⟨ρ_t3, hρt3, hBt3T⟩ := Metric.mem_nhds_iff.mp hTc
  let V_t3 : Set H3ModQ := Metric.ball q₀_tgt ρ_t3
  have hΩC_B : Ω_C ⊆ Ω_B := fun p hp => (hSTc (Set.mk_mem_prod (hΩcS hp) (mem_of_mem_nhds hTc))).1.1
  have hVt3_sub : V_t3 ⊆ V_t2 := fun q hq => (hSTc (Set.mk_mem_prod (hΩcS hp0C) (hBt3T hq))).1.2

  let J : H1PassivePointV1 k → H3ModQ → ℂ := fun p q => β (detFn (p,q))
  have hInDom : ∀ x ∈ Ω_C ×ˢ V_t3, AnalyticAt ℂ β (detFn x) ∧
      g (β (detFn x)) = detFn x ∧ detFn x ≠ 0 :=
    fun _ hx => (hSTc (Set.mk_mem_prod (hΩcS hx.1) (hBt3T hx.2))).2
  refine ⟨Ω_C,V_t3,J,hΩCo,hp0C,hΩC_B,Metric.isOpen_ball,Metric.mem_ball_self hρt3,hVt3_sub,?_,?_⟩
  · intro x hx
    exact (hInDom x hx).1.comp (f := detFn) (hDetAn x ⟨hΩC_B hx.1,hVt3_sub hx.2⟩)
  · intro p hp q hq
    obtain ⟨_,hb,hn⟩ := hInDom (p,q) ⟨hp,hq⟩
    refine ⟨?_,by rw [sq]; exact hb⟩
    intro he
    apply hn
    exact hb.symm.trans (show J p q * J p q = 0 by rw [he,zero_mul])

-- Restrict the source chart on the actual open image of the
-- parameter map. The symbol inputs can depend on all variables.
private theorem old_words
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {c : α} {d : α'} {si sj : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c si q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F' d sj r Bj Uj)
    {B Ω B' : Set (H1PassivePointV1 k)}
    {P Rv V'₀ W T S X Y M N : Set F1PhasePt}
    {Φ Ψ : H1PassivePointV1 k → F1PhasePt → F1PhasePt}
    {A A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    {e b : H1PassivePointV1 k → H1PassivePointV1 k}
    (old : h912InverseEdgeV1 B P Rv V'₀ W Φ Ψ A A')
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hi : Ω ⊆ I.Ω) (hj : MapsTo e Ω J.Ω)
    (ho' : IsOpen B') (he : MapsTo e Ω B') (hl : LeftInvOn b e Ω) (hr : LeftInvOn e b B')
    (ae : AnalyticOnNhd ℂ e Ω) (ab : AnalyticOnNhd ℂ b B')
    (ht : IsOpen T) (htc : f1IsConic T) (hs : IsOpen S) (hsc : f1IsConic S) :
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let S₀ := h3Tube (Metric.ball r J.rV) J.rZ J.rTh
    let G := h912RechartPhaseV1 I.phi Φ (J.phiInv ∘ e)
    let H := h912RechartPhaseV1 (J.phi ∘ e) Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A (J.straightInv ∘ e)
    let K' := h912RechartOpV1 (J.straight ∘ e) A' I.straightInv
    h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'₀
        I.phi I.phiInv (J.phi ∘ e) (J.phiInv ∘ e) Φ Ψ →
      h912ForwardEdgeV1 Ω S T G K ∧ h912ForwardEdgeV1 Ω T₀ S H K' ∧
      ∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        MapsTo (G p) V2 V1 → MapsTo (H p) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' p (K p P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K p (K' p Q)) Q) := by
  intro T₀ S₀ G H K K' w
  let Ls := B' ∩ b ⁻¹' Ω
  have hlso : IsOpen Ls := ab.continuousOn.isOpen_inter_preimage ho' ho
  have hls : Ls ⊆ J.Ω := by
    intro p hp
    have h : e (b p) ∈ J.Ω := hj hp.2
    rwa [hr hp.1] at h
  have htls : Ω ⊆ Ω ∩ e ⁻¹' Ls := by
    intro p hp
    refine ⟨hp,he hp,?_⟩
    change b (e p) ∈ Ω
    rwa [hl hp]
  have hM : M ⊆ I.U_rev := fun _ hz => (w.subX (w.subM hz)).1
  have hW : M ⊆ W := fun _ hz => (w.subX (w.subM hz)).2
  have hX : X ⊆ I.U_rev := fun _ hz => (w.subX hz).1
  have hY : Y ⊆ J.U_rev := fun _ hz => (w.subY hz).1
  have hV : Y ⊆ V'₀ := fun _ hz => (w.subY hz).2
  have outI := ot912_out I ho hi w.openM w.conicM hM ht htc w.subT w.toM
  have outJs := ot912_out J hlso hls w.openY w.conicY hY hs hsc w.subS (by
    intro p hp
    have h : MapsTo (J.phi (e (b p))) S Y := w.toY _ hp.2
    rwa [hr hp.1] at h)
  have outJ := ot912_restrict (alongBase pull ho ho' he hl hr ae ab outJs) ho htls
    w.openY w.conicY Subset.rfl hs hsc Subset.rfl w.toY
  have backI := ot912_back I ho hi w.openX w.conicX hX
    (ot912_h3Tube_open Metric.isOpen_ball _ _) (ot912_h3Tube_conic _ _ _) Subset.rfl w.toT
  have backJs := ot912_back J hlso hls w.openN w.conicN (w.subN.trans hY) hs hsc w.subS (by
    intro p hp
    have h : MapsTo (J.phiInv (e (b p))) N S := w.toS _ hp.2
    rwa [hr hp.1] at h)
  have backJ := ot912_restrict (alongBase pull ho ho' he hl hr ae ab backJs) ho htls
    hs hsc Subset.rfl w.openN w.conicN Subset.rfl w.toS
  have fwd := ot912_restrict old.fwd ho hb w.openN w.conicN
    (w.subN.trans (hV.trans old.revSub)) w.openM w.conicM (hW.trans old.innerSub) w.toN
  have rev := ot912_restrict old.rev ho hb w.openX w.conicX
    (fun _ hz => old.innerSub (w.subX hz).2) w.openY w.conicY hV w.toX
  have kf := ot912_comp word joint backJ (ot912_comp word joint fwd outI)
  have kr := ot912_comp word joint backI (ot912_comp word joint rev outJ)
  refine ⟨kf, kr, ?_⟩
  intro p hp V1 V2 h1 h1c h1s h2 h2c h2t hG hH
  let D2 := M ∩ I.phiInv p ⁻¹' V2
  let D1 := Y ∩ J.phiInv (e p) ⁻¹' V1
  have invI := ot912_inverse I (hi hp)
  have invJ := ot912_inverse J (hj hp)
  obtain ⟨hD2,hC2⟩ := ot912_preimage backI hp w.openM w.conicM w.subM h2 h2c
  have hcont : ContinuousOn (J.phiInv (e p)) Y :=
    J.inverse_an.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hz => ⟨hj hp,hY hz⟩)
  have hD1 : IsOpen D1 := hcont.isOpen_inter_preimage w.openY h1
  have hC1 : f1IsConic D1 := by
    intro z hz t hu
    refine ⟨w.conicY z hz.1 t hu,?_⟩
    change J.phiInv (e p) (z.1,t • z.2) ∈ V1
    rw [J.hom_inv (e p) (hj hp) z (hY hz.1) t hu]
    exact h1c _ hz.2 t hu
  have hI : MapsTo (I.phi p) V2 D2 := by
    intro z hz
    refine ⟨w.toM p hp (h2t hz), ?_⟩
    change I.phiInv p (I.phi p z) ∈ V2
    rw [invI.1 z (w.subT (h2t hz))]
    exact hz
  have hJ : MapsTo (J.phi (e p)) V1 D1 := by
    intro z hz
    refine ⟨w.toY p hp (h1s hz), ?_⟩
    change J.phiInv (e p) (J.phi (e p) z) ∈ V1
    rw [invJ.1 z (w.subS (h1s hz))]
    exact hz
  have hΦ : MapsTo (Φ p) D2 D1 := by
    intro z hz
    refine ⟨w.subN (w.toN p hp hz.1), ?_⟩
    have he : J.phiInv (e p) (Φ p (I.phi p (I.phiInv p z))) ∈ V1 := hG hz.2
    rw [I.right p (hi hp) z (hM hz.1)] at he
    exact he
  have hΨ : MapsTo (Ψ p) D1 D2 := by
    intro z hz
    have he : I.phiInv p (Ψ p (J.phi (e p) (J.phiInv (e p) z))) ∈ V2 := hH hz.2
    rw [J.right (e p) (hj hp) z (hY hz.1)] at he
    have ha := w.toM p hp (h2t he)
    rw [I.right p (hi hp) _ (hX (w.toX p hp hz.1))] at ha
    exact ⟨ha,he⟩
  have h2W : D2 ⊆ W := fun _ hz => hW hz.1
  have h2R := h2W.trans old.innerSub
  have h1V : D1 ⊆ V'₀ := fun _ hz => hV hz.1
  have h1P := h1V.trans old.revSub
  have h2I : D2 ⊆ I.U_rev ∩ I.phiInv p ⁻¹' T₀ :=
    fun _ hz => ⟨hM hz.1, w.subT (h2t hz.2)⟩
  have h1J : D1 ⊆ J.U_rev ∩ J.phiInv (e p) ⁻¹' S₀ :=
    fun _ hz => ⟨hY hz.1, w.subS (h1s hz.2)⟩
  have oi := outI.sheaf p hp D2 V2 hD2 hC2 inter_subset_left h2 h2c h2t hI
  have oj := outJ.sheaf p hp D1 V1 hD1 hC1 inter_subset_left h1 h1c h1s hJ
  have bi := invI.2.1 V2 D2 h2 h2c (h2t.trans w.subT) hD2 hC2 h2I (fun _ hz => hz.2)
  have bj := invJ.2.1 V1 D1 h1 h1c (h1s.trans w.subS) hD1 hC1 h1J (fun _ hz => hz.2)
  have e := old.fwd.sheaf p (hb hp) D1 D2 hD1 hC1 h1P hD2 hC2 h2R hΦ
  have e' := old.rev.sheaf p (hb hp) D2 D1 hD2 hC2 h2R hD1 hC1 h1V hΨ
  constructor
  · intro m a ha
    have b := (bj.2.2.2.2.1 m a ha).1
    have c := (e.2.2.2.2.1 m _ b).1
    have hcancel := invI.2.2.1 D2 hD2 hC2 h2I m _ c
    have hmid := old.cancelSrc p (hb hp) D1 D2 D1 hD1 hC1 h1P hD2 hC2 h2R
      hD1 hC1 h1V Subset.rfl hΦ hΨ m _ b
    have hlast := invJ.2.2.2 V1 h1 h1c (h1s.trans w.subS) m a ha
    exact fun n z hz => (oj.1 _ _ (e'.1 _ _ hcancel) n z hz).trans
      ((oj.1 _ _ hmid n z hz).trans (hlast n z hz))
  · intro m a ha
    have b := (bi.2.2.2.2.1 m a ha).1
    have c := (e'.2.2.2.2.1 m _ b).1
    have hcancel := invJ.2.2.1 D1 hD1 hC1 h1J m _ c
    have hmid := old.cancelTgt p (hb hp) D2 D1 D2 hD2 hC2 h2R hD1 hC1 h1V
      hD2 hC2 h2W Subset.rfl hΨ hΦ m _ b
    have hlast := invI.2.2.2 V2 h2 h2c (h2t.trans w.subT) m a ha
    exact fun n z hz => (oi.1 _ _ (e.1 _ _ hcancel) n z hz).trans
      ((oi.1 _ _ hmid n z hz).trans (hlast n z hz))

/-- Shrink in reverse order along the two chains and transport the
same original quantizers, including their cancellation equations. -/
theorem S_9_12_physical_arrow_tubes_v1_projective_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1) :
    T_9_12_physical_arrow_tubes_v1_projective_v1 := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' F F' c d si sj q r Bi Bj Ui Uj I J
    B Ω₀ B' W₀ P Rv V'₀ W Φ Ψ A A' e b χ η p₀ q₀ Q Q' i j y y' r₀ T₀ S₀ G H K K' lam
    hΩ₀ hp₀ hW₀ hq₀ hoB he hl hr ae ab hχ hη hleft hit hi₀ hj₀ hiq hjr hb₀ hw old aΦ aΨ lΦ
  obtain ⟨Ωa,Za,Rj,oa,pa,sa,oZa,qZa,sZa,aR,hR⟩ :=
    local_root Ω₀ p₀ W₀ q₀ χ η hΩ₀ hp₀ hW₀ hq₀ hχ hη hleft
  have scaled (p) (hp : p ∈ Ω₀) (z) (hz : z ∈ W₀) (hi : p ∈ I.Ω) (hj : e p ∈ J.Ω)
      (hzi : z ∈ Metric.ball q I.rV) (hzj : χ p z ∈ Metric.ball r J.rV) :
      ∃ u : ℂ, u ≠ 0 ∧ Φ p (I.phi p (h1ChosenStraighteningAxisV1 z 1)) =
        J.phi (e p) (h1ChosenStraighteningAxisV1 (χ p z) u) := by
    obtain ⟨l,hl,el⟩ := ost_chart_axis I hi hzi rfl
    obtain ⟨m,hm,em⟩ := ost_chart_axis J hj hzj rfl
    obtain ⟨n,hn,en⟩ := hit p hp z hz l hl
    have h := ost_hom J hj _ (ost_axis hzj J.pos_Z J.pos_Th one_ne_zero) (n / m) (div_ne_zero hn hm)
    rw [ost_ax_scale,mul_one,em,ost_lift_scale,div_mul_cancel₀ _ hm] at h
    exact ⟨_,div_ne_zero hn hm,((congrArg (Φ p) el).trans en).trans h.symm⟩
  let x := I.phi p₀ (h1ChosenStraighteningAxisV1 q₀ 1)
  let x' := Φ p₀ x
  obtain ⟨t,ht,htx⟩ := scaled p₀ hp₀ q₀ hq₀ hi₀ hj₀ hiq hjr
  have hxe' : x' = J.phi (e p₀) (h1ChosenStraighteningAxisV1 r₀ t) := htx
  have hxw : x ∈ W := by
    obtain ⟨l,hl,el⟩ := ost_chart_axis I hi₀ hiq rfl
    have ha := old.innerConic _ hw l hl
    rw [ost_lift_scale, mul_one] at ha
    unfold x
    rw [el]
    exact ha
  have hxv : x' ∈ V'₀ := old.innerMaps p₀ hb₀ hxw
  have hxi : x ∈ I.U_rev := I.maps p₀ hi₀ (ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  have hxj : x' ∈ J.U_rev := by
    rw [hxe']
    exact J.maps (e p₀) hj₀ (ost_axis hjr J.pos_Z J.pos_Th ht)
  have hi' : I.phiInv p₀ x = h1ChosenStraighteningAxisV1 q₀ 1 :=
    ost_left I hi₀ _ (ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  have hj' : J.phiInv (e p₀) x' = h1ChosenStraighteningAxisV1 r₀ t := by
    rw [hxe']
    exact ost_left J hj₀ _ (ost_axis hjr J.pos_Z J.pos_Th ht)
  -- The reverse chain lands in the full target tube.
  obtain ⟨B₁,X,o₁,p₁,i₁,ox,cx,xx,sx,xto⟩ := rect I.Ω (I.U_rev ∩ W) T₀ I.phiInv
    I.open_base (I.open_rev.inter old.innerOpen) (ost_inter I.conic_rev old.innerConic)
    (ot912_h3Tube_open Metric.isOpen_ball _ _) (ot912_h3Tube_conic _ _ _)
    (I.inverse_an.continuousOn.mono (prod_mono Subset.rfl inter_subset_left))
    (fun p hp z hz => I.hom_inv p hp z hz.1) p₀ hi₀ x ⟨hxi,hxw⟩
    (by rw [hi']; exact ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  obtain ⟨B₂,Y,o₂,p₂,b₂,oy,cy,xy,sy,yto⟩ := rect B (J.U_rev ∩ V'₀) X Ψ
    old.fwd.paramOpen (J.open_rev.inter old.rev.tgtOpen) (ost_inter J.conic_rev old.rev.tgtConic)
    ox cx (old.rev.cont.mono (prod_mono Subset.rfl inter_subset_right))
    (fun p hp z hz => old.rev.homog p hp z hz.2) p₀ hb₀ x' ⟨hxj,hxv⟩
    (by change Ψ p₀ (Φ p₀ x) ∈ X; rw [old.left p₀ hb₀ x (old.innerSub hxw)]; exact xx)
  have jy : J.phi (e p₀) (h1ChosenStraighteningAxisV1 r₀ 1) ∈ Y := by
    have e := ost_hom J hj₀ _ (ost_axis hjr J.pos_Z J.pos_Th ht) t⁻¹ (inv_ne_zero ht)
    rw [ost_ax_scale,inv_mul_cancel₀ ht,← hxe'] at e
    rw [e]
    exact cy x' xy t⁻¹ (inv_ne_zero ht)

  -- Keep the inverse angular graph on a fixed product.
  have hηn := hη.eventually_analyticAt
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hηn
  obtain ⟨La,hLa,Ra,hRa,hLaRa⟩ := hηn
  obtain ⟨Lb,sLb,oLb,pLb⟩ := _root_.mem_nhds_iff.mp hLa
  obtain ⟨Z,sZ,oz,rZ⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hRa (Metric.isOpen_ball.mem_nhds hjr))
  obtain ⟨B₃,ρs,zs,hs,o₃,p₃,j₃,rs,sz,hzs,lzs,hhs,lhs,sto⟩ :=
    ost_small tube J J.open_base Subset.rfl oz (sZ.trans inter_subset_right) oy cy hj₀ rZ jy
  have sJ := sz.trans (sZ.trans inter_subset_right)
  let Vs := Metric.ball r₀ ρs
  let S := h3Tube Vs zs hs
  have os : IsOpen S := ot912_h3Tube_open Metric.isOpen_ball _ _
  have cs : f1IsConic S := ot912_h3Tube_conic _ _ _
  have ssub : S ⊆ S₀ := ost_h3Tube_mono sJ lzs lhs
  -- Now ensure the forward chain enters the smaller source tube.
  obtain ⟨B₄,N,o₄,p₄,_,on',cn,xn,sn,nto⟩ := rect J.Ω Y S J.phiInv J.open_base oy cy os cs
    (J.inverse_an.continuousOn.mono (prod_mono Subset.rfl (sy.trans inter_subset_left)))
    (fun p hp z hz => J.hom_inv p hp z (sy hz).1) (e p₀) hj₀ x' xy
    (by rw [hj']; exact ost_axis (Metric.mem_ball_self rs) hzs hhs ht)
  obtain ⟨B₅,M,o₅,p₅,_,om,cm,xm,sm,mto⟩ := rect B X N Φ old.fwd.paramOpen ox cx on' cn
    (old.fwd.cont.mono (prod_mono Subset.rfl (fun _ hz => old.innerSub (sx hz).2)))
    (fun p hp z hz => old.fwd.homog p hp z (old.innerSub (sx hz).2)) p₀ hb₀ x xx xn

  have hχn : ∀ᶠ x : H1PassivePointV1 k × H3ModQ in 𝓝 (p₀,q₀), χ x.1 x.2 ∈ Vs :=
    (hχ (p₀,q₀) ⟨hp₀,hq₀⟩).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self rs))
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hχn
  obtain ⟨Lc,hLc,Rc,hRc,hLcRc⟩ := hχn
  obtain ⟨Ld,sLd,oLd,pLd⟩ := _root_.mem_nhds_iff.mp hLc
  obtain ⟨Z',sZ',oz',qZ'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hRc ((oZa.inter Metric.isOpen_ball).mem_nhds (show q₀ ∈ Za ∩ Metric.ball q I.rV from
      ⟨qZa,hiq⟩)))
  obtain ⟨B₆,ρt,zt,ht',o₆,p₆,_,rt,tw,hzt,lzt,hht,lht,tto⟩ :=
    ost_small tube I I.open_base Subset.rfl oz' (fun _ hz => (sZ' hz).2.2) om cm hi₀ qZ' xm
  let Vt := Metric.ball q₀ ρt
  let T := h3Tube Vt zt ht'
  have ot : IsOpen T := ot912_h3Tube_open Metric.isOpen_ball _ _
  have ct : f1IsConic T := ot912_h3Tube_conic _ _ _
  have ti : Vt ⊆ Metric.ball q I.rV := fun _ hz => (sZ' (tw hz)).2.2
  have tw₀ : Vt ⊆ W₀ := fun _ hz => sZa (sZ' (tw hz)).2.1
  have tsub : T ⊆ T₀ := ost_h3Tube_mono ti lzt lht
  let L₀ := Ωa ∩ (Lb ∩ Ld)
  let Ω := L₀ ∩ (B₁ ∩ (B₂ ∩ ((e ⁻¹' (B₃ ∩ B₄)) ∩ (B₅ ∩ B₆))))
  have oL₀ : IsOpen L₀ := oa.inter (oLb.inter oLd)
  have hL₀ : L₀ ⊆ Ω₀ := inter_subset_left.trans sa
  have ho : IsOpen Ω := by
    have eq : Ω = (L₀ ∩ e ⁻¹' (B₃ ∩ B₄)) ∩ (B₁ ∩ (B₂ ∩ (B₅ ∩ B₆))) := by
      ext u
      simp only [Ω,mem_inter_iff]
      tauto
    rw [eq]
    exact ((ae.continuousOn.mono hL₀).isOpen_inter_preimage oL₀ (o₃.inter o₄)).inter
      (o₁.inter (o₂.inter (o₅.inter o₆)))
  have hbase : Ω ⊆ Ω₀ := inter_subset_left.trans hL₀
  have hi : Ω ⊆ I.Ω := fun _ hp => i₁ hp.2.1
  have hb : Ω ⊆ B := fun _ hp => b₂ hp.2.2.1
  have hj : MapsTo e Ω J.Ω := fun _ hp => j₃ hp.2.2.2.1.1
  have w : h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'₀
      I.phi I.phiInv (J.phi ∘ e) (J.phiInv ∘ e) Φ Ψ :=
    ⟨tsub,ssub,ox,cx,sx,oy,cy,sy,om,cm,sm,on',cn,sn,
     fun _ hp => tto _ hp.2.2.2.2.2, fun _ hp => mto _ hp.2.2.2.2.1,
     fun _ hp => nto _ hp.2.2.2.1.2, fun _ hp => sto _ hp.2.2.2.1.1,
     fun _ hp => yto _ hp.2.2.1, fun _ hp => xto _ hp.2.1⟩
  have words := old_words pull word joint I J old ho hb hi hj hoB
    (fun _ hp => he (hbase hp)) (fun _ hp => hl (hbase hp)) hr (ae.mono hbase) ab ot ct os cs w
  have meet (p) (hp : p ∈ Ω) : MapsTo (χ p) Vt Vs :=
    fun _ hz => hLcRc (mk_mem_prod (sLd hp.1.2.2) (sZ' (tw hz)).1)
  have mapI (p) (hp : p ∈ Ω) : MapsTo (I.phi p) T Rv :=
    fun _ hz => old.innerSub (sx (sm (w.toM p hp hz))).2
  have mapF (p) (hp : p ∈ Ω) : MapsTo (fun u => Φ p (I.phi p u)) T N :=
    fun _ hz => w.toN p hp (w.toM p hp hz)
  have ga : AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => G z.1 z.2) (Ω ×ˢ T) := by
    intro z hz
    have ha := I.phase_an z ⟨hi hz.1,tsub hz.2⟩
    have hm := (aΦ (z.1,I.phi z.1 z.2) ⟨hb hz.1,mapI _ hz.1 hz.2⟩).comp
      (f := fun u : H1PassivePointV1 k × F1PhasePt => (u.1,I.phi u.1 u.2)) (analyticAt_fst.prod ha)
    exact (J.inverse_an (e z.1,Φ z.1 (I.phi z.1 z.2))
      ⟨hj hz.1,(sy (sn (mapF _ hz.1 hz.2))).1⟩).comp
      (f := fun u : H1PassivePointV1 k × F1PhasePt => (e u.1,Φ u.1 (I.phi u.1 u.2)))
      (((ae _ (hbase hz.1)).comp analyticAt_fst).prod hm)
  have ha : AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => H z.1 z.2) (Ω ×ˢ S) := by
    intro z hz
    have hjz := w.toY _ hz.1 hz.2
    have hj' := (J.phase_an (e z.1,z.2) ⟨hj hz.1,ssub hz.2⟩).comp
      (f := fun u : H1PassivePointV1 k × F1PhasePt => (e u.1,u.2))
      (((ae _ (hbase hz.1)).comp analyticAt_fst).prod analyticAt_snd)
    have hm := (aΨ (z.1,J.phi (e z.1) z.2) ⟨hb hz.1,(sy hjz).2⟩).comp
      (f := fun u : H1PassivePointV1 k × F1PhasePt => (u.1,J.phi (e u.1) u.2)) (analyticAt_fst.prod hj')
    exact (I.inverse_an (z.1,Ψ z.1 (J.phi (e z.1) z.2))
      ⟨hi hz.1,(sx (w.toX _ hz.1 hjz)).1⟩).comp
      (f := fun u : H1PassivePointV1 k × F1PhasePt => (u.1,Ψ u.1 (J.phi (e u.1) u.2)))
      (analyticAt_fst.prod hm)
  refine ⟨Ω,ρt,ρs,zt,zs,ht',hs,X,Y,M,N,Rj,ho,
    ⟨⟨pa,pLb,pLd⟩,p₁,p₂,⟨p₃,p₄⟩,p₅,p₆⟩,hbase,hb,hi,hj,rt,tw₀,ti,rs,sJ,
    hzt,lzt,hht,lht,hzs,lzs,hhs,lhs,ot,ct,os,cs,w,ga,ha,ost_lam (G := G) hzt hht ga,
    fun _ hu => hLaRa (mk_mem_prod (sLb hu.1.1.2.1) (sZ (sz hu.2)).1),
    fun u hu => aR u ⟨hu.1.1.1,(sZ' (tw hu.2)).2.1⟩,?_,words⟩
  intro p hp
  refine ⟨?_,?_,?_⟩
  · intro u hu
    change I.phiInv p (Ψ p (J.phi (e p) (J.phiInv (e p) (Φ p (I.phi p u))))) = u
    rw [J.right (e p) (hj hp) _ (sy (sn (mapF p hp hu))).1,
      old.left p (hb hp) _ (mapI p hp hu)]
    exact ost_left I (hi hp) u (tsub hu)
  · intro u hu
    obtain ⟨_,_,_,_,_,_,ai,_,_,li,_⟩ := I.chosen p (hi hp)
    obtain ⟨_,_,_,_,_,_,aj,_,_,lj,_⟩ := J.chosen (e p) (hj hp)
    have ad : DifferentiableAt ℂ (Φ p) (I.phi p u) :=
      ((aΦ (p,I.phi p u) ⟨hb hp,mapI p hp hu⟩).comp
        (f := fun v : F1PhasePt => (p,v)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have jd : ∀ x ∈ N, DifferentiableAt ℂ (J.phiInv (e p)) x := fun x hx =>
      ((J.inverse_an (e p,x) ⟨hj hp,(sy (sn hx)).1⟩).comp (f := fun v : F1PhasePt => (e p,v))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have fd := (ai u (tsub hu)).differentiableAt
    have ld := lΦ p (hb hp) _ (mapI p hp hu)
    have lji := ost_symp_inv (f := J.phi (e p)) (fInv := J.phiInv (e p)) on'
      (fun _ hz => ssub (w.toS p hp hz)) (fun x hx => J.right _ (hj hp) x (sy (sn hx)).1)
      (fun x hx => (aj x hx).differentiableAt) jd lj (mapF p hp hu)
    exact ost_symp_comp (f := J.phiInv (e p)) (g := fun x => Φ p (I.phi p x))
      (jd _ (mapF p hp hu)) (ad.comp u fd) lji
      (ost_symp_comp (f := Φ p) (g := I.phi p) ad fd ld (li u (tsub hu)))
  · intro z hz
    obtain ⟨l,hl,eq⟩ := scaled p (hbase hp) z (tw₀ hz) (hi hp) (hj hp) (ti hz) (sJ (meet p hp hz))
    have eg : G p (h1ChosenStraighteningAxisV1 z 1) =
        h1ChosenStraighteningAxisV1 (χ p z) l := by
      change J.phiInv (e p) (Φ p (I.phi p (h1ChosenStraighteningAxisV1 z 1))) = _
      rw [eq]
      exact ost_left J (hj hp) _ (ost_axis (sJ (meet p hp hz)) J.pos_Z J.pos_Th hl)
    have el : lam p z = l := congrArg (fun u : F1PhasePt => u.2 0) eg
    have he := hR p hp.1.1 z (sZ' (tw hz)).2.1
    refine ⟨meet p hp hz,hleft p (hbase hp) (tw₀ hz),el.symm ▸ hl,he.1,he.2,?_⟩
    intro u hu
    have eh : G p ((h1ChosenStraighteningAxisV1 z 1).1,u • (h1ChosenStraighteningAxisV1 z 1).2) =
        ((G p (h1ChosenStraighteningAxisV1 z 1)).1,u • (G p (h1ChosenStraighteningAxisV1 z 1)).2) :=
      words.1.homog p hp _ (ost_axis hz hzt hht one_ne_zero) u hu
    rw [ost_ax_scale,mul_one,eg,ost_ax_scale,mul_comm u l,← el] at eh
    exact eh

end ProjectiveTwistorEinsteinGerms.Cards
end
