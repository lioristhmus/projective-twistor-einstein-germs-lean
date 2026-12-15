module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_pairs_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_standard_module_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_marked_standard_module_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_module_symbol_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_local_module_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_old_tube_transport_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set

/-- The actual operator word on a pair of standard charts, including its
inverse word. Both transport arbitrary symbol families on all open product
restrictions. On subwindows mapped into one another the words cancel
coefficient by coefficient. The larger target tube is used as the symbol
source of the reverse word, without a reverse inclusion of small tubes. -/
private def T_9_12_old_tube_transport_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c d : α} {s : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {B Ω : Set (H1PassivePointV1 k)}
    {P Rv V' W T S X Y M N : Set F1PhasePt}
    {Φ Ψ : H1PassivePointV1 k → F1PhasePt → F1PhasePt}
    {A A' : H1PassivePointV1 k → F1ZSym → F1ZSym},
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let S₀ := h3Tube (Metric.ball r J.rV) J.rZ J.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    h912InverseEdgeV1 B P Rv V' W Φ Ψ A A' →
    IsOpen Ω → Ω ⊆ B → Ω ⊆ I.Ω → Ω ⊆ J.Ω →
    IsOpen T → f1IsConic T → IsOpen S → f1IsConic S →
    h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'
      I.phi I.phiInv J.phi J.phiInv Φ Ψ →
    h912ForwardEdgeV1 Ω S T G K ∧ h912ForwardEdgeV1 Ω T₀ S H K' ∧
    ∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
      MapsTo (G p) V2 V1 → MapsTo (H p) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' p (K p P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K p (K' p Q)) Q)
end

-- Proof adapted from S_9_12_old_tube_transport_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

-- The two inverse images of V2,V1 restrict the intermediate domains
-- simultaneously. This makes both cancellations available even when the
-- full standard tubes do not map to one another in both directions.
private theorem S_9_12_old_tube_transport_v1_projective_v1_v1
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1) :
    T_9_12_old_tube_transport_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d s q r Bi Bj Ui Uj I J
    B Ω P Rv V' W T S X Y M N Φ Ψ A A' T₀ S₀ G H K K' old ho hb hi hj ht htc hs hsc w
  have hM : M ⊆ I.U_rev := fun _ hz => (w.subX (w.subM hz)).1
  have hW : M ⊆ W := fun _ hz => (w.subX (w.subM hz)).2
  have hX : X ⊆ I.U_rev := fun _ hz => (w.subX hz).1
  have hY : Y ⊆ J.U_rev := fun _ hz => (w.subY hz).1
  have hV : Y ⊆ V' := fun _ hz => (w.subY hz).2
  have outI := ot912_out I ho hi w.openM w.conicM hM ht htc w.subT w.toM
  have outJ := ot912_out J ho hj w.openY w.conicY hY hs hsc w.subS w.toY
  have backI := ot912_back I ho hi w.openX w.conicX hX
    (ot912_h3Tube_open Metric.isOpen_ball _ _) (ot912_h3Tube_conic _ _ _) Subset.rfl w.toT
  have backJ := ot912_back J ho hj w.openN w.conicN (w.subN.trans hY)
    hs hsc w.subS w.toS
  have fwd := ot912_restrict old.fwd ho hb w.openN w.conicN
    (w.subN.trans (hV.trans old.revSub)) w.openM w.conicM (hW.trans old.innerSub) w.toN
  have rev := ot912_restrict old.rev ho hb w.openX w.conicX
    (fun _ hz => old.innerSub (w.subX hz).2) w.openY w.conicY hV w.toX
  have kf := ot912_comp word joint backJ (ot912_comp word joint fwd outI)
  have kr := ot912_comp word joint backI (ot912_comp word joint rev outJ)
  refine ⟨kf, kr, ?_⟩
  intro p hp V1 V2 h1 h1c h1s h2 h2c h2t hG hH
  let D2 := M ∩ I.phiInv p ⁻¹' V2
  let D1 := Y ∩ J.phiInv p ⁻¹' V1
  have invI := ot912_inverse I (hi hp)
  have invJ := ot912_inverse J (hj hp)
  obtain ⟨hD2,hC2⟩ := ot912_preimage backI hp w.openM w.conicM w.subM h2 h2c
  have hJinv := J.inverse_an.continuousOn.mono (prod_mono hj hY)
  have hcont : ContinuousOn (J.phiInv p) Y :=
    hJinv.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hp,hz⟩)
  have hD1 : IsOpen D1 := hcont.isOpen_inter_preimage w.openY h1
  have hC1 : f1IsConic D1 := by
    intro z hz t hu
    refine ⟨w.conicY z hz.1 t hu,?_⟩
    change J.phiInv p (z.1,t • z.2) ∈ V1
    rw [J.hom_inv p (hj hp) z (hY hz.1) t hu]
    exact h1c _ hz.2 t hu
  have hI : MapsTo (I.phi p) V2 D2 := by
    intro z hz
    refine ⟨w.toM p hp (h2t hz), ?_⟩
    change I.phiInv p (I.phi p z) ∈ V2
    rw [invI.1 z (w.subT (h2t hz))]
    exact hz
  have hJ : MapsTo (J.phi p) V1 D1 := by
    intro z hz
    refine ⟨w.toY p hp (h1s hz), ?_⟩
    change J.phiInv p (J.phi p z) ∈ V1
    rw [invJ.1 z (w.subS (h1s hz))]
    exact hz
  have hΦ : MapsTo (Φ p) D2 D1 := by
    intro z hz
    refine ⟨w.subN (w.toN p hp hz.1), ?_⟩
    have he : J.phiInv p (Φ p (I.phi p (I.phiInv p z))) ∈ V1 := hG hz.2
    rw [I.right p (hi hp) z (hM hz.1)] at he
    exact he
  have hΨ : MapsTo (Ψ p) D1 D2 := by
    intro z hz
    have he : I.phiInv p (Ψ p (J.phi p (J.phiInv p z))) ∈ V2 := hH hz.2
    rw [J.right p (hj hp) z (hY hz.1)] at he
    have ha := w.toM p hp (h2t he)
    rw [I.right p (hi hp) _ (hX (w.toX p hp hz.1))] at ha
    exact ⟨ha,he⟩
  have h2W : D2 ⊆ W := fun _ hz => hW hz.1
  have h2R := h2W.trans old.innerSub
  have h1V : D1 ⊆ V' := fun _ hz => hV hz.1
  have h1P := h1V.trans old.revSub
  have h2I : D2 ⊆ I.U_rev ∩ I.phiInv p ⁻¹' T₀ :=
    fun _ hz => ⟨hM hz.1, w.subT (h2t hz.2)⟩
  have h1J : D1 ⊆ J.U_rev ∩ J.phiInv p ⁻¹' S₀ :=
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


end ProjectiveStep0
end

-- Local proposition from T_9_12_old_standard_tubes_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix BigOperators

/-- A pointed pair of actual moving standard charts on the old overlap.
Choose tubes inside any two prescribed angular neighbourhoods. The
forward and reverse operator words transport all jointly analytic input
families on open restrictions. The actual lifted phase acts on the full
punctured axis by the old angular change and a nonzero holomorphic
multiplier. The two intermediate chains use the same original inverse. -/
private def T_9_12_old_standard_tubes_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c d : α} {s : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {b : β} {σ τ : P1P1Chart}
    {B Ω₀ : Set (H1PassivePointV1 k)} {W₀ Z₀ : Set H3ModQ}
    {P Rv V' W : Set F1PhasePt} {A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ),
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let χ := h912OldAngleV1 σ τ
    let r₀ := χ q₀
    let y := atlasCoord (Q p₀).phiY ((Q p₀).Q p₀.2 σ.1 σ.2 (q₀ 0,q₀ 1)) i
    let Φ := h912OldPhaseV1 Q i j
    let Ψ := h912OldPhaseV1 Q j i
    let A := h912OldOpV1 Q i j
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let S₀ := h3Tube (Metric.ball r J.rV) J.rZ J.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
    H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀ →
    p₀ ∈ Ω₀ → q₀ ∈ W₀ → r₀ ∈ Z₀ → AnalyticOnNhd ℂ χ W₀ → MapsTo χ W₀ Z₀ →
    p₀ ∈ I.Ω → p₀ ∈ J.Ω → q₀ ∈ Metric.ball q I.rV → r₀ ∈ Metric.ball r J.rV →
    p₀ ∈ B → f1ContactToPhase y 1 ∈ W →
    (∀ p ∈ B, Rv ⊆ (Q p).OOp i j ∧ V' ⊆ (Q p).OOp j i) →
    h912InverseEdgeV1 B P Rv V' W Φ Ψ A A' →
    ∀ W₁ Z₁ : Set H3ModQ, IsOpen W₁ → q₀ ∈ W₁ → IsOpen Z₁ → r₀ ∈ Z₁ →
    ∃ (Ω : Set (H1PassivePointV1 k)) (ρt ρs zt zs ht hs : ℝ) (X Y M N : Set F1PhasePt),
      let Vt := Metric.ball q₀ ρt
      let Vs := Metric.ball r₀ ρs
      let T := h3Tube Vt zt ht
      let S := h3Tube Vs zs hs
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ I.Ω ∧ Ω ⊆ J.Ω ∧
      0 < ρt ∧ Vt ⊆ W₀ ∩ W₁ ∧ Vt ⊆ Metric.ball q I.rV ∧
      0 < ρs ∧ Vs ⊆ Z₀ ∩ Z₁ ∧ Vs ⊆ Metric.ball r J.rV ∧
      0 < zt ∧ zt ≤ I.rZ ∧ 0 < ht ∧ ht ≤ I.rTh ∧
      0 < zs ∧ zs ≤ J.rZ ∧ 0 < hs ∧ hs ≤ J.rTh ∧
      IsOpen T ∧ f1IsConic T ∧ IsOpen S ∧ f1IsConic S ∧
      h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'
        I.phi I.phiInv J.phi J.phiInv Φ Ψ ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => G z.1 z.2) (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => H z.1 z.2) (Ω ×ˢ S) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => lam z.1 z.2) (Ω ×ˢ Vt) ∧
      MapsTo χ Vt Vs ∧
      (∀ p ∈ Ω,
        (∀ u ∈ T, H p (G p u) = u) ∧
        (∀ u ∈ S, G p (H p u) = u) ∧
        h1ChosenStraighteningLiouvilleV1 (G p) T ∧
        ∀ z ∈ Vt,
          let y' := atlasCoord (Q p).phiY ((Q p).Q p.2 σ.1 σ.2 (z 0,z 1)) i
          let a' := (I.phi p (h1ChosenStraighteningAxisV1 z 1)).2 0
          let b' := (J.phi p (h1ChosenStraighteningAxisV1 (χ z) 1)).2 0
          a' ≠ 0 ∧ b' ≠ 0 ∧ lam p z = ((Q p).cY i j y')⁻¹ * a' / b' ∧
          lam p z ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
          G p (h1ChosenStraighteningAxisV1 z t) =
            h1ChosenStraighteningAxisV1 (χ z) (lam p z * t)) ∧
      h912ForwardEdgeV1 Ω S T G K ∧ h912ForwardEdgeV1 Ω T₀ S H K' ∧
      ∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        MapsTo (G p) V2 V1 → MapsTo (H p) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' p (K p P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K p (K' p Q)) Q)
end

-- Proof adapted from S_9_12_old_standard_tubes_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix BigOperators

-- The old angular transition reads the very same projective point in
-- both charts. Only the unscaled axis has to be tracked at first.
private theorem ostCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W := by
  have he : (![q 0,q 1] : H3ModQ) = q := by
    funext l
    fin_cases l <;> rfl
  exact ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [he],ht⟩

private theorem ostProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l
  fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

-- Work on the actual module overlap. The angular change preserves the
-- projective point, while the contact lift changes the momentum scale.
private theorem ostPhase {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    {x : MPt} {i j : ι} {σ τ : P1P1Chart} {q : H3ModQ} {t : ℂ}
    (obj : IsIndependentOperatorObjectV2 Λ Q)
    (sky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (mi : Q.modPatch i = σ) (mj : Q.modPatch j = τ)
    (ht : t ≠ 0) (hov : ((q 0,q 1),t) ∈ opModDomOv Q x i j)
    (hj : AtlasInChart Q.OY (Q.Q x τ.1 τ.2
      (h912OldAngleV1 σ τ q 0,h912OldAngleV1 σ τ q 1)) j) :
    let χ := h912OldAngleV1 σ τ
    let u := Q.Q x σ.1 σ.2 (q 0,q 1)
    let v := Q.Q x τ.1 τ.2 (χ q 0,χ q 1)
    let y := atlasCoord Q.phiY u i
    let z := atlasCoord Q.phiY v j
    let r := (Q.cY i j y)⁻¹ * t
    AtlasInChart Q.OY u i ∧ AtlasInChart Q.OY u j ∧ AtlasSame Q.OY Q.phiY u v ∧
    Q.phiY i j y = z ∧ r ≠ 0 ∧
    f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
  subst σ τ
  intro χ u v y z r
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  have h0 : σ.1 ≠ τ.1 → q 0 ≠ 0 := hov.2.1
  have h1 : σ.2 ≠ τ.2 → q 1 ≠ 0 := hov.2.2.1
  have hSame : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1)) := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h0 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h1 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
  have he : AtlasSame Q.OY Q.phiY u v := sky.1 _ _ _ _ _ _ hSame
  have hi : AtlasInChart Q.OY u i := hov.2.2.2.1
  have hu : AtlasInChart Q.OY u j := hov.2.2.2.2.1
  have hat : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hy : y ∈ Q.OY i j := by
    have hin : y ∈ Q.OY i u.1 := hat.2.2.2.2.1 u.1 i hi
    exact (hat.2.2.2.2.2.2.1 i u.1 j y hin
      (by change Q.phiY i u.1 (Q.phiY u.1 i u.2) ∈ Q.OY u.1 j; rw [hat.2.2.2.2.2.1 u.1 i _ hi]; exact hu)).1
  have hcoord : Q.phiY i j y = z := by
    have h₁ := (hat.2.2.2.2.2.2.1 u.1 i j _ hi hy).2
    have h₂ := (hat.2.2.2.2.2.2.1 u.1 v.1 j _ he.1 (by rw [he.2]; exact hj)).2
    rw [he.2] at h₂
    exact h₁.trans h₂.symm
  have hphase : f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
    rw [f1ContactSymplect, ostProject _ ht]
    exact congrArg (fun w => f1ContactToPhase w r) hcoord
  have hop : f1ContactToPhase y t ∈ Q.OOp i j := hov.2.2.2.2.2.1
  have hjop := (obj.2.2.2.2.2.1 i j).2 hop
  rw [hphase] at hjop
  exact ⟨hi,hu,he,hcoord,(obj.2.2.2.2.1 j).1 ((obj.1.2.1 j i).2.2 hjop),hphase⟩

private theorem ost_reconstruct {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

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

private lemma ost_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma ost_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private theorem ost_alphaCLM_apply (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]

private theorem ost_transition_liouville_at
    (hLiouville : T_9_7_contact_lift_liouville_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (q : F1PhasePt) (hq : q ∈ O.OOp i j)
    (hχ : DifferentiableAt ℂ (f1ContactSymplect (O.phiY i j) (O.cY i j)) q) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    DifferentiableAt ℂ χ q ∧ ∀ v : F1PhasePt,
      ∑ a : Fin 3, (χ q).2 a * (fderiv ℂ χ q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
  intro χ
  obtain ⟨hSQ, _, _, hDarb, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hq0 : q ∈ f1ConicSector := (hSector i).1 ((hSQ.2.1 i j).2.2 hq)
  let z := f1PhaseToContact q
  have hz : z ∈ O.OY i j := (hOverlap i j).1 hq
  have hzi : z ∈ O.UY i := (hAt.2.1 i j).2 hz
  have hOpp := hAt.2.2.2.2.1 i j hz
  have hzj : O.phiY i j z ∈ O.UY j := (hAt.2.1 j i).2 hOpp
  have hcn : O.cY i j z ≠ 0 := by
    have h := hCon.1.2.2 i j i z hz hOpp
    rw [hCon.1.2.1 i z hzi] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hn := (hAt.2.1 i j).1.mem_nhds hz
  have hA : DifferentiableAt ℂ (O.phiY i j) z := (hAt.2.2.2.1 i j).differentiableAt hn
  refine ⟨hχ, hLiouville (O.phiY i j) (O.cY i j) q hq0 hA hχ hcn ?_⟩
  intro v
  rw [ost_alphaCLM_apply, ost_alphaCLM_apply, ← hDarb j _ hzj, ← hDarb i z hzi]
  exact hCon.2.2.2.2 i j z hz v

private lemma ost_return {ι : Type} {Q : IndependentOperatorTuple ι} {L : ℂ}
    (h : IsIndependentOperatorObjectV2 L Q) (i j : ι) {z : F1PhasePt} (hz : z ∈ Q.OOp i j) :
    f1ContactSymplect (Q.phiY j i) (Q.cY j i)
      (f1ContactSymplect (Q.phiY i j) (Q.cY i j) z) = z := by
  have hat : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hct : IsHoloContact Q.UY Q.OY Q.phiY Q.alphaY Q.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hz0 : z.2 0 ≠ 0 := (h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hz)
  let y := f1PhaseToContact z
  have hy : y ∈ Q.OY i j := (h.2.2.2.2.2.1 i j).1 hz
  have hy' := hat.2.2.2.2.1 i j hy
  have hm := hct.1.2.2 i j i y hy hy'
  rw [hct.1.2.1 i y ((hat.2.1 i j).2 hy)] at hm
  have hc := right_ne_zero_of_mul_eq_one hm
  have hc' := eq_inv_of_mul_eq_one_left hm
  let t := (Q.cY i j y)⁻¹ * z.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hc) hz0
  change f1ContactSymplect _ _ (f1ContactToPhase (Q.phiY i j y) t) = z
  rw [f1ContactSymplect,ostProject _ ht,hat.2.2.2.2.2.1 i j y hy,hc',inv_inv]
  change f1ContactToPhase y (Q.cY i j y * ((Q.cY i j y)⁻¹ * z.2 0)) = z
  rw [mul_inv_cancel_left₀ hc]
  exact ost_reconstruct hz0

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

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c d : α} {s : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}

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

-- The multiplier in the standard charts includes the ratio of the two
-- straightening scales, not just the old contact multiplier.
private lemma ost_scales (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {b : β} {σ τ : P1P1Chart} {Ω₀ : Set (H1PassivePointV1 k)} {W₀ Z₀ : Set H3ModQ}
    (ov : H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀)
    {p : H1PassivePointV1 k} (hp : p ∈ Ω₀) (hi : p ∈ I.Ω) (hj : p ∈ J.Ω)
    {z : H3ModQ} (hz : z ∈ W₀) (hz' : h912OldAngleV1 σ τ z ∈ Z₀)
    (hu : z ∈ Metric.ball q I.rV) (hv : h912OldAngleV1 σ τ z ∈ Metric.ball r J.rV) :
    let Q := O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let χ := h912OldAngleV1 σ τ
    let y := atlasCoord Q.phiY (Q.Q p.2 σ.1 σ.2 (z 0,z 1)) i
    let u := I.phi p (h1ChosenStraighteningAxisV1 z 1)
    let v := J.phi p (h1ChosenStraighteningAxisV1 (χ z) 1)
    let t := (Q.cY i j y)⁻¹ * u.2 0 / v.2 0
    u.2 0 ≠ 0 ∧ v.2 0 ≠ 0 ∧ t ≠ 0 ∧
      u = f1ContactToPhase y (u.2 0) ∧
      f1ContactSymplect (Q.phiY i j) (Q.cY i j) u =
        J.phi p (h1ChosenStraighteningAxisV1 (χ z) t) := by
  intro Q i j χ y u v t
  obtain ⟨a,ha,ea⟩ := ost_chart_axis I hi hu (ov.patch_i p hp)
  obtain ⟨b',hb,eb⟩ := ost_chart_axis J hj hv (ov.patch_j p hp)
  have ua : u.2 0 = a := congrArg (fun w : F1PhasePt => w.2 0) ea
  have vb : v.2 0 = b' := congrArg (fun w : F1PhasePt => w.2 0) eb
  have obj := F.base.fibre p.1 (F.param_subset (F.skyParent_subset (ov.sky hp)).2.1)
  have hx := ((ov.lift_j p hp).2.2.2.2.2.2 _ (ostCone hz' ha)).1
  rw [ov.patch_j p hp] at hx
  obtain ⟨_,_,_,_,hn,eq⟩ := ostPhase (q := z) obj (F.sky_at p (ov.sky hp))
    (ov.patch_i p hp) (ov.patch_j p hp) ha
    ((ov.forward p hp).2.2.2.2.2.1 (ostCone hz ha)) hx
  have he : t = (Q.cY i j y)⁻¹ * a / b' := by dsimp only [t]; rw [ua,vb]
  have ht : t ≠ 0 := he.symm ▸ div_ne_zero hn hb
  refine ⟨ua.symm ▸ ha, vb.symm ▸ hb, ht, ?_, ?_⟩
  · rw [ua]
    exact ea
  · have h := ost_hom J hj _ (ost_axis hv J.pos_Z J.pos_Th one_ne_zero) t ht
    rw [ost_ax_scale, mul_one,eb,ost_lift_scale] at h
    have et : t * b' = (Q.cY i j y)⁻¹ * a := by rw [he,div_mul_cancel₀ _ hb]
    rw [et] at h
    exact ((congrArg (f1ContactSymplect (Q.phiY i j) (Q.cY i j)) ea).trans eq).trans h.symm

-- Read the actual phase over the full parameter (including the point).
private lemma ost_word_an (oldAn : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {Ω : Set (H1PassivePointV1 k)} {T : Set F1PhasePt}
    (hi : Ω ⊆ I.Ω) (hj : Ω ⊆ J.Ω)
    (ht : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (i j : ι) :
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let Φ := h912OldPhaseV1 Q i j
    (∀ p ∈ Ω, MapsTo (I.phi p) T ((Q p).OOp i j)) →
    (∀ p ∈ Ω, MapsTo (fun z => Φ p (I.phi p z)) T J.U_rev) →
    AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt =>
      h912RechartPhaseV1 I.phi Φ J.phiInv x.1 x.2) (Ω ×ˢ T) := by
  intro Q Φ h1 h2 x hx
  have ha := I.phase_an x ⟨hi hx.1,ht hx.2⟩
  have hp := (F.skyParent_subset (I.sky (hi hx.1))).2.1
  have hb : AnalyticAt ℂ (fun z : H1PassivePointV1 k × F1PhasePt =>
      Φ z.1 (I.phi z.1 z.2)) x :=
    (analyticAt_snd.comp ((oldAn F).2.2 i j (x.1.1,I.phi x.1 x.2) ⟨hp,h1 x.1 hx.1 hx.2⟩)).comp
      (f := fun z : H1PassivePointV1 k × F1PhasePt => (z.1.1,I.phi z.1 z.2))
      ((analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod ha)
  exact (J.inverse_an (x.1,Φ x.1 (I.phi x.1 x.2)) ⟨hj hx.1,h2 x.1 hx.1 hx.2⟩).comp
    (f := fun z : H1PassivePointV1 k × F1PhasePt => (z.1,Φ z.1 (I.phi z.1 z.2)))
    (analyticAt_fst.prod hb)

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

private lemma ost_liouville (oldAn : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (liou : T_9_7_contact_lift_liouville_v1)
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {T N : Set F1PhasePt} {p : H1PassivePointV1 k}
    (hi : p ∈ I.Ω) (hj : p ∈ J.Ω)
    (ht : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (hn : IsOpen N) (hnj : N ⊆ J.U_rev)
    (hm : MapsTo (J.phiInv p) N (h3Tube (Metric.ball r J.rV) J.rZ J.rTh))
    (i j : ι) :
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let Φ := h912OldPhaseV1 Q i j
    MapsTo (I.phi p) T ((Q p).OOp i j) →
    MapsTo (fun z => Φ p (I.phi p z)) T N →
    h1ChosenStraighteningLiouvilleV1 (h912RechartPhaseV1 I.phi Φ J.phiInv p) T := by
  intro Q Φ h1 h2 z hz
  have hp := (F.skyParent_subset (I.sky hi)).2.1
  have obj := F.base.fibre p.1 (F.param_subset hp)
  obtain ⟨_,_,_,_,_,_,ai,_,_,si,_⟩ := I.chosen p hi
  obtain ⟨_,_,_,_,_,_,aj,_,_,sj,_⟩ := J.chosen p hj
  have ad : DifferentiableAt ℂ (Φ p) (I.phi p z) :=
    ((analyticAt_snd.comp ((oldAn F).2.2 i j (p.1,I.phi p z) ⟨hp,h1 hz⟩)).comp
      (f := fun u : F1PhasePt => (p.1,u)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have jd : ∀ u ∈ N, DifferentiableAt ℂ (J.phiInv p) u := fun u hu =>
    ((J.inverse_an (p,u) ⟨hj,hnj hu⟩).comp (f := fun v : F1PhasePt => (p,v))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have fd := (ai z (ht hz)).differentiableAt
  have ld := (ost_transition_liouville_at liou obj i j _ (h1 hz) ad).2
  have lj := ost_symp_inv (f := J.phi p) (fInv := J.phiInv p) hn hm
    (fun u hu => J.right p hj u (hnj hu)) (fun u hu => (aj u hu).differentiableAt)
    jd sj (h2 hz)
  exact ost_symp_comp (f := J.phiInv p) (g := fun u => Φ p (I.phi p u))
    (jd _ (h2 hz)) (ad.comp z fd) lj
    (ost_symp_comp (f := Φ p) (g := I.phi p) ad fd ld (si z (ht hz)))

set_option maxHeartbeats 1600000 in
/-- Cut backwards to the full target tube first. Only then cut the
forward chain to the resulting source tube. The same six maps now give
both the Liouville and symbol identities, including all restrictions. -/
private theorem S_9_12_old_standard_tubes_v1_projective_v1_v1
    (transport : T_9_12_old_tube_transport_v1_projective_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (oldAn : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (liou : T_9_7_contact_lift_liouville_v1) :
    T_9_12_old_standard_tubes_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d s q r Bi Bj Ui Uj I J
    b σ τ B Ω₀ W₀ Z₀ P Rv V' W A' p₀ q₀ Q i j χ r₀ y Φ Ψ A T₀ S₀ G H K K' lam
    ov hp₀ hq₀ hr₀ hχ hχm hi₀ hj₀ hiq hjr hb₀ hw act old W₁ Z₁ hW₁ hq₁ hZ₁ hr₁
  let x := I.phi p₀ (h1ChosenStraighteningAxisV1 q₀ 1)
  let x' := Φ p₀ x
  let t := ((Q p₀).cY i j y)⁻¹ * x.2 0 /
    (J.phi p₀ (h1ChosenStraighteningAxisV1 r₀ 1)).2 0
  obtain ⟨hx0,_,ht,hex,hex'⟩ := ost_scales I J ov hp₀ hi₀ hj₀ hq₀ hr₀ hiq hjr
  have hxe : x = f1ContactToPhase y (x.2 0) := hex
  have hxe' : x' = J.phi p₀ (h1ChosenStraighteningAxisV1 r₀ t) := hex'
  have hxw : x ∈ W := by
    have ha := old.innerConic _ hw (x.2 0) hx0
    rw [ost_lift_scale, mul_one] at ha
    exact hxe.symm ▸ ha
  have hxv : x' ∈ V' := old.innerMaps p₀ hb₀ hxw
  have hxi : x ∈ I.U_rev := I.maps p₀ hi₀ (ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  have hxj : x' ∈ J.U_rev := by
    rw [hxe']
    exact J.maps p₀ hj₀ (ost_axis hjr J.pos_Z J.pos_Th ht)
  have hi' : I.phiInv p₀ x = h1ChosenStraighteningAxisV1 q₀ 1 :=
    ost_left I hi₀ _ (ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  have hj' : J.phiInv p₀ x' = h1ChosenStraighteningAxisV1 r₀ t := by
    rw [hxe']
    exact ost_left J hj₀ _ (ost_axis hjr J.pos_Z J.pos_Th ht)
  -- The reverse chain lands in the full target tube.
  obtain ⟨B₁,X,o₁,p₁,i₁,ox,cx,xx,sx,xto⟩ := rect I.Ω (I.U_rev ∩ W) T₀ I.phiInv
    I.open_base (I.open_rev.inter old.innerOpen) (ost_inter I.conic_rev old.innerConic)
    (ost_h3Tube_open Metric.isOpen_ball _ _) (ost_h3Tube_conic _ _ _)
    (I.inverse_an.continuousOn.mono (prod_mono Subset.rfl inter_subset_left))
    (fun p hp z hz => I.hom_inv p hp z hz.1) p₀ hi₀ x ⟨hxi,hxw⟩
    (by rw [hi']; exact ost_axis hiq I.pos_Z I.pos_Th one_ne_zero)
  obtain ⟨B₂,Y,o₂,p₂,b₂,oy,cy,xy,sy,yto⟩ := rect B (J.U_rev ∩ V') X Ψ
    old.fwd.paramOpen (J.open_rev.inter old.rev.tgtOpen) (ost_inter J.conic_rev old.rev.tgtConic)
    ox cx (old.rev.cont.mono (prod_mono Subset.rfl inter_subset_right))
    (fun p hp z hz => old.rev.homog p hp z hz.2) p₀ hb₀ x' ⟨hxj,hxv⟩
    (by change Ψ p₀ (Φ p₀ x) ∈ X; rw [old.left p₀ hb₀ x (old.innerSub hxw)]; exact xx)
  have jy : J.phi p₀ (h1ChosenStraighteningAxisV1 r₀ 1) ∈ Y := by
    have e := ost_hom J hj₀ _ (ost_axis hjr J.pos_Z J.pos_Th ht) t⁻¹ (inv_ne_zero ht)
    rw [ost_ax_scale,inv_mul_cancel₀ ht,← hxe'] at e
    rw [e]
    exact cy x' xy t⁻¹ (inv_ne_zero ht)
  let Z := (Z₀ ∩ Z₁) ∩ Metric.ball r J.rV
  have oz : IsOpen Z := (ov.open_source.inter hZ₁).inter Metric.isOpen_ball
  obtain ⟨B₃,ρs,zs,hs,o₃,p₃,j₃,rs,sz,hzs,lzs,hhs,lhs,sto⟩ :=
    ost_small tube J J.open_base Subset.rfl oz inter_subset_right oy cy hj₀
      (z := r₀) ⟨⟨hr₀,hr₁⟩,hjr⟩ jy
  let Vs := Metric.ball r₀ ρs
  let S := h3Tube Vs zs hs
  have os : IsOpen S := ost_h3Tube_open Metric.isOpen_ball _ _
  have cs : f1IsConic S := ost_h3Tube_conic _ _ _
  have ssub : S ⊆ S₀ := ost_h3Tube_mono (sz.trans inter_subset_right) lzs lhs
  -- Now ensure the forward chain enters the smaller source tube.
  obtain ⟨B₄,N,o₄,p₄,_,on',cn,xn,sn,nto⟩ := rect J.Ω Y S J.phiInv J.open_base oy cy os cs
    (J.inverse_an.continuousOn.mono (prod_mono Subset.rfl (sy.trans inter_subset_left)))
    (fun p hp z hz => J.hom_inv p hp z (sy hz).1) p₀ hj₀ x' xy
    (by rw [hj']; exact ost_axis (Metric.mem_ball_self rs) hzs hhs ht)
  obtain ⟨B₅,M,o₅,p₅,_,om,cm,xm,sm,mto⟩ := rect B X N Φ old.fwd.paramOpen ox cx on' cn
    (old.fwd.cont.mono (prod_mono Subset.rfl (fun _ hz => old.innerSub (sx hz).2)))
    (fun p hp z hz => old.fwd.homog p hp z (old.innerSub (sx hz).2)) p₀ hb₀ x xx xn
  let Z' := (W₀ ∩ W₁) ∩ Metric.ball q I.rV
  have oz' : IsOpen Z' := (ov.open_target.inter hW₁).inter Metric.isOpen_ball
  let W' := Z' ∩ χ ⁻¹' Vs
  have ow' : IsOpen W' := (hχ.continuousOn.mono (show Z' ⊆ W₀ from fun _ hz => hz.1.1)
    ).isOpen_inter_preimage oz' Metric.isOpen_ball
  obtain ⟨B₆,ρt,zt,ht',o₆,p₆,_,rt,tw,hzt,lzt,hht,lht,tto⟩ :=
    ost_small tube I I.open_base Subset.rfl ow' (fun _ hz => hz.1.2) om cm hi₀
      (z := q₀) ⟨⟨⟨hq₀,hq₁⟩,hiq⟩,Metric.mem_ball_self rs⟩ xm
  let Vt := Metric.ball q₀ ρt
  let T := h3Tube Vt zt ht'
  have ot : IsOpen T := ost_h3Tube_open Metric.isOpen_ball _ _
  have ct : f1IsConic T := ost_h3Tube_conic _ _ _
  have ti : Vt ⊆ Metric.ball q I.rV := fun _ hz => (tw hz).1.2
  have sj : Vs ⊆ Metric.ball r J.rV := sz.trans inter_subset_right
  have tsub : T ⊆ T₀ := ost_h3Tube_mono ti lzt lht
  let Ω := Ω₀ ∩ (B₁ ∩ (B₂ ∩ (B₃ ∩ (B₄ ∩ (B₅ ∩ B₆)))))
  have ho : IsOpen Ω := ov.open_base.inter (o₁.inter (o₂.inter (o₃.inter (o₄.inter (o₅.inter o₆)))))
  have hi : Ω ⊆ I.Ω := fun _ hp => i₁ hp.2.1
  have hb : Ω ⊆ B := fun _ hp => b₂ hp.2.2.1
  have hj : Ω ⊆ J.Ω := fun _ hp => j₃ hp.2.2.2.1
  have w : h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'
      I.phi I.phiInv J.phi J.phiInv Φ Ψ :=
    ⟨tsub,ssub,ox,cx,sx,oy,cy,sy,om,cm,sm,on',cn,sn,
     fun p hp => tto p hp.2.2.2.2.2.2, fun p hp => mto p hp.2.2.2.2.2.1,
     fun p hp => nto p hp.2.2.2.2.1, fun p hp => sto p hp.2.2.2.1,
     fun p hp => yto p hp.2.2.1, fun p hp => xto p hp.2.1⟩
  have h1 (p) (hp : p ∈ Ω) : MapsTo (I.phi p) T ((Q p).OOp i j) :=
    fun _ hz => (act p (hb hp)).1 (old.innerSub (sx (sm (w.toM p hp hz))).2)
  have h2 (p) (hp : p ∈ Ω) : MapsTo (fun z => Φ p (I.phi p z)) T N :=
    fun _ hz => w.toN p hp (w.toM p hp hz)
  have h3 (p) (hp : p ∈ Ω) : MapsTo (J.phi p) S ((Q p).OOp j i) :=
    fun _ hz => (act p (hb hp)).2 (sy (w.toY p hp hz)).2
  have h4 (p) (hp : p ∈ Ω) : MapsTo (fun z => Ψ p (J.phi p z)) S X :=
    fun _ hz => w.toX p hp (w.toY p hp hz)
  have ga := ost_word_an oldAn I J hi hj tsub i j h1
    (fun p hp _ hz => (sy (sn (h2 p hp hz))).1)
  have ha := ost_word_an oldAn J I hj hi ssub j i h3
    (fun p hp _ hz => (sx (h4 p hp hz)).1)
  have words := transport I J old ho hb hi hj ot ct os cs w
  refine ⟨Ω,ρt,ρs,zt,zs,ht',hs,X,Y,M,N,ho,⟨hp₀,p₁,p₂,p₃,p₄,p₅,p₆⟩,
    inter_subset_left,hb,hi,hj,rt,(fun _ hz => (tw hz).1.1),ti,rs,sz.trans inter_subset_left,sj,
    hzt,lzt,hht,lht,hzs,lzs,hhs,lhs,ot,ct,os,cs,w,ga,ha,ost_lam (G := G) hzt hht ga,
    fun _ hz => (tw hz).2,?_,words⟩
  intro p hp
  refine ⟨?_,?_,ost_liouville oldAn liou I J (hi hp) (hj hp) tsub on'
    (fun _ hz => (sy (sn hz)).1) (fun _ hz => ssub (w.toS p hp hz)) i j (h1 p hp) (h2 p hp),?_⟩
  · intro u hu
    change I.phiInv p (Ψ p (J.phi p (J.phiInv p (Φ p (I.phi p u))))) = u
    rw [J.right p (hj hp) _ (sy (sn (h2 p hp hu))).1,
      old.left p (hb hp) _ (old.innerSub (sx (sm (w.toM p hp hu))).2)]
    exact ost_left I (hi hp) u (tsub hu)
  · intro u hu
    change J.phiInv p (Φ p (I.phi p (I.phiInv p (Ψ p (J.phi p u))))) = u
    rw [I.right p (hi hp) _ (sx (h4 p hp hu)).1]
    have e : Φ p (Ψ p (J.phi p u)) = J.phi p u :=
      ost_return (F.base.fibre p.1 (F.param_subset (F.skyParent_subset (I.sky (hi hp))).2.1))
        j i (h3 p hp hu)
    rw [e]
    exact ost_left J (hj hp) u (ssub hu)
  · intro z hz y' a' b'
    have hz₀ : z ∈ W₀ := (tw hz).1.1.1
    have he := ost_scales I J ov hp.1 (hi hp) (hj hp) hz₀ (hχm hz₀) (ti hz) (sj (tw hz).2)
    let l := ((Q p).cY i j y')⁻¹ * a' / b'
    have hn : l ≠ 0 := he.2.2.1
    have e : G p (h1ChosenStraighteningAxisV1 z 1) = h1ChosenStraighteningAxisV1 (χ z) l := by
      have e₁ : Φ p (I.phi p (h1ChosenStraighteningAxisV1 z 1)) =
          J.phi p (h1ChosenStraighteningAxisV1 (χ z) l) := he.2.2.2.2
      change J.phiInv p (Φ p (I.phi p (h1ChosenStraighteningAxisV1 z 1))) = _
      rw [e₁]
      exact ost_left J (hj hp) _ (ost_axis (sj (tw hz).2) J.pos_Z J.pos_Th hn)
    have el : lam p z = l := congrArg (fun w : F1PhasePt => w.2 0) e
    refine ⟨he.1,he.2.1,el,el.symm ▸ hn,?_⟩
    intro u hu
    have eh : G p ((h1ChosenStraighteningAxisV1 z 1).1,u • (h1ChosenStraighteningAxisV1 z 1).2) =
        ((G p (h1ChosenStraighteningAxisV1 z 1)).1,u • (G p (h1ChosenStraighteningAxisV1 z 1)).2) :=
      words.1.homog p hp _ (ost_axis hz hzt hht one_ne_zero) u hu
    rw [ost_ax_scale,mul_one,e,ost_ax_scale,mul_comm u l,← el] at eh
    exact eh


end ProjectiveStep1
end

-- Local proposition from T_9_12_old_standard_module_family_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix BigOperators

/-- H.4 and J.6 on the paired old root windows. The two original charts
may have different centres. Over their common point, the actual module
transition and any genuine sheaf inverse, in these very frames, transport
joint analytic families in both directions. The generator symbols read the
original mark and its reciprocal. Both inverse laws and the comparison
with the old sections hold in every mixed jet on paired restrictions,
with joint regularity measured in the given standard frames. -/
private def T_9_12_old_standard_module_family_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c d : α} {si sj : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c si q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d sj r Bj Uj)
    {b : β} {σ τ : P1P1Chart}
    {B Ω₀ : Set (H1PassivePointV1 k)} {W₀ Z₀ : Set H3ModQ}
    {P Uo V' W : Set F1PhasePt} {A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ),
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let r₀ := χ q₀
    let y := atlasCoord (Q p₀).phiY ((Q p₀).Q p₀.2 σ.1 σ.2 (q₀ 0,q₀ 1)) i
    let Φ := h912OldPhaseV1 Q i j
    let Ψ := h912OldPhaseV1 Q j i
    let A := h912OldOpV1 Q i j
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
    let tr := fun p => (Q p).tauMod p.2 i j
    let Lf := fun p v => I.iso p (tr p (J.isoInv p v))
    let mark := h912OldMarkV1Projective F c d σ τ
    let Inverse := fun Rv : H1PassivePointV1 k → OpModSec → OpModSec =>
      ∀ p ∈ Ω₀, ∀ U V, OpModOvPair (Q p) p.2 i j U V → OpModOvPair (Q p) p.2 j i V U →
        (∀ l v, opModIsAnalytic l U v →
          opModIsAnalytic l V (tr p v) ∧ opModEqOn U (Rv p (tr p v)) v) ∧
        (∀ l w, opModIsAnalytic l V w →
          opModIsAnalytic l U (Rv p w) ∧ opModEqOn V (tr p (Rv p w)) w)
    let Equation := fun (Δ : Set (H1PassivePointV1 k)) (Z : Set H3ModQ) (l : ℤ)
        (v w : H1PassivePointV1 k → OpModSec) =>
      (∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) ∧
      h4JointModuleFamilyV1 Δ Z l v ∧ h4JointModuleFamilyV1 Δ Z l w ∧
      ∀ (a : ℤ) (n : ℕ) (z : H1PassivePointV1 k × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
        h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
    H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀ →
    p₀ ∈ Ω₀ → q₀ ∈ W₀ →
    p₀ ∈ I.Ω → p₀ ∈ J.Ω → q₀ ∈ Metric.ball q I.rV → r₀ ∈ Metric.ball r J.rV →
    p₀ ∈ B → f1ContactToPhase y 1 ∈ W →
    (∀ p ∈ B, Uo ⊆ (Q p).OOp i j ∧ V' ⊆ (Q p).OOp j i) →
    h912InverseEdgeV1 B P Uo V' W Φ Ψ A A' →
    ∀ W₁ Z₁ : Set H3ModQ, IsOpen W₁ → q₀ ∈ W₁ → IsOpen Z₁ → r₀ ∈ Z₁ →
    (∃ Rv, Inverse Rv) ∧ ∀ Rv, Inverse Rv →
    let Lb := fun p w => J.iso p (Rv p (I.isoInv p w))
    ∃ (Ω Ω' : Set (H1PassivePointV1 k)) (Vt Vs St Ss : Set H3ModQ) (zt ht zs hs : ℝ),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ I.Ω ∧ Ω ⊆ J.Ω ∧
      IsOpen Vt ∧ Vt ⊆ W₀ ∩ W₁ ∧ Vt ⊆ Metric.ball q I.rV ∧
      IsOpen Vs ∧ Vs ⊆ Z₀ ∩ Z₁ ∧ Vs ⊆ Metric.ball r J.rV ∧
      0 < zt ∧ zt ≤ I.rZ ∧ 0 < ht ∧ ht ≤ I.rTh ∧
      0 < zs ∧ zs ≤ J.rZ ∧ 0 < hs ∧ hs ≤ J.rTh ∧
      h912ForwardEdgeV1 Ω (h3Tube Vs zs hs) (h3Tube Vt zt ht) G K ∧
      h912ForwardEdgeV1 Ω T₀ (h3Tube Vs zs hs) H K' ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => lam z.1 z.2) (Ω ×ˢ Vt) ∧
      (∀ p ∈ Ω, ∀ z ∈ Vt, lam p z ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        G p (h1ChosenStraighteningAxisV1 z t) =
          h1ChosenStraighteningAxisV1 (χ z) (lam p z * t)) ∧
      (∀ μ ∈ Ω,
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ V2 V1 →
        MapsTo (G μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (K μ) (Lf μ)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ' V1 V2 →
        MapsTo (H μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
          h4GermStdModAct h4GermStdModAct (K' μ) (Lb μ))) ∧
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
      IsOpen Ss ∧ IsPreconnected Ss ∧ r₀ ∈ Ss ∧ Ss ⊆ Vs ∧
      χ '' St = Ss ∧ MapsTo χ' Ss St ∧
      H912OldModuleOverlapV1Projective F c d b σ τ Ω' St Ss ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun p => Lf p opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun p => Lb p opModGen0) ∧
      (∀ p ∈ Ω', ∀ z ∈ St, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = mark (p,z) ∧ mark (p,z) ≠ 0) ∧
      (∀ p ∈ Ω', ∀ z ∈ Ss, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lb p opModGen0) (z 0,z 1) t = (mark (p,χ' z))⁻¹) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom St, h5JetEq n z
        (fun x => opModPrincipal 0 (Lf x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => mark (x.1,x.2.1))) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom Ss, h5JetEq n z
        (fun x => opModPrincipal 0 (Lb x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => (mark (x.1,χ' x.2.1))⁻¹)) ∧
      ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
        (∀ p ∈ Ω', MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, opModIsAnalytic l (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone Y) (Lf p (J.iso p v)) (I.iso p (tr p v)) ∧
            opModEqOn (h1SymbolCone X) (Lb p (Lf p v)) v) ∧
          ∀ l w, opModIsAnalytic l (h1SymbolCone Y) w →
            opModEqOn (h1SymbolCone X) (Lb p (I.iso p w)) (J.iso p (Rv p w)) ∧
            opModEqOn (h1SymbolCone Y) (Lf p (Lb p w)) w) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω' →
        (MapsTo χ Y X → ∀ l v, h4JointModuleFamilyV1 Δ X l v →
          h4JointModuleFamilyV1 Δ Y l (fun p => Lf p (v p))) ∧
        (MapsTo χ' X Y → ∀ l w, h4JointModuleFamilyV1 Δ Y l w →
          h4JointModuleFamilyV1 Δ X l (fun p => Lb p (w p))) ∧
        (MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, h4JointModuleFamilyV1 Δ X l v →
            Equation Δ X l (fun p => Lb p (Lf p (v p))) v) ∧
          (∀ l w, h4JointModuleFamilyV1 Δ Y l w →
            Equation Δ Y l (fun p => Lf p (Lb p (w p))) w) ∧
          (∀ l (v : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone X) (v p)) →
            h4JointModuleFamilyV1 Δ X l (fun p => J.iso p (v p)) →
            Equation Δ Y l (fun p => Lf p (J.iso p (v p))) (fun p => I.iso p (tr p (v p)))) ∧
          ∀ l (w : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone Y) (w p)) →
            h4JointModuleFamilyV1 Δ Y l (fun p => I.iso p (w p)) →
            Equation Δ X l (fun p => Lb p (I.iso p (w p))) (fun p => J.iso p (Rv p (w p))))
end

-- Proof adapted from S_9_12_old_standard_module_family_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma vec_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i
  fin_cases i <;> rfl

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Equality on the full punctured cone preserves the compact estimates.
private lemma joint_congr {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (hw : ∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (w μ))
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (w μ) (v μ)) :
    h4JointModuleFamilyV1 Ω V d w := by
  have eq (μ : E) (hμ : μ ∈ Ω) (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      opModToH3Form d (w μ) r p.1 p.2 = opModToH3Form d (v μ) r p.1 p.2 :=
    he μ hμ _ ((p.1 0,p.1 1),p.2) ⟨by simpa only [vec_eta] using hp.1,hp.2⟩
  refine ⟨hw,?_,?_⟩
  · intro r x hx
    refine (hv.2.1 r x hx).congr ?_
    filter_upwards [(hΩ.prod (show IsOpen (h3ConeDom V) from hV.prod isOpen_ne)).mem_nhds hx] with y hy
    exact (eq _ hy.1 r _ hy.2).symm
  · intro K W hK hk hW hsub
    obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 K W hK hk hW hsub
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,?_⟩⟩
    intro r p hp
    change ‖opModToH3Form d (w μ) r p.1 p.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [eq μ (hk hμ) r p (hsub hp)]
    exact (hf μ hμ).2.2 r p hp


private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (hw : ∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone Z) (w p))
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    (∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) ∧
    h4JointModuleFamilyV1 Δ Z l v ∧ h4JointModuleFamilyV1 Δ Z l w ∧
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  refine ⟨he,hv,joint_congr hΔ hZ hv hw (fun p hp a x hx => (he p hp a x hx).symm),?_⟩
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

private lemma genJets (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {V : Set H3ModQ} {v : E → OpModSec} {m : E × H3ModQ → ℂ}
    (ho : IsOpen Ω) (hv : IsOpen V) (h : h4JointModuleFamilyV1 Ω V 0 v)
    (he : ∀ p ∈ Ω, ∀ z ∈ V, ∀ t : ℂ, t ≠ 0 →
      opModPrincipal 0 (v p) (z 0,z 1) t = m (p,z)) :
    ∀ n, ∀ z ∈ Ω ×ˢ h3ConeDom V, h5JetEq n z
      (fun x => opModPrincipal 0 (v x.1) (x.2.1 0,x.2.1 1) x.2.2)
      (fun x => m (x.1,x.2.1)) := by
  have hO : IsOpen (Ω ×ˢ h3ConeDom V) := ho.prod (hv.prod isOpen_ne)
  intro n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (hO.mem_nhds hz) fun x hx => he _ hx.1 _ hx.2.1 _ hx.2.2)
  simpa only [opModPrincipal,opModToH3Form,Nat.cast_zero,sub_zero] using h.2.1 0 z hz

end

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}


private theorem chartAn (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    ∀ l v, opModIsAnalytic l (h1SymbolCone V1) v →
      opModIsAnalytic l (h1SymbolCone V1) (I.iso p v) ∧
      opModIsAnalytic l (h1SymbolCone V1) (I.isoInv p v) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  exact hl.2.2.2.1

end
private theorem generator_analytic {V : Set H3ModQ} (hV : IsOpen V) :
    opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  have hs : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext p
    have hvec : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by ext i; fin_cases i <;> rfl
    simp only [opModToH3Set, h1SymbolCone, h3ConeDom, Set.mem_ofPred_eq, hvec]
  have hForm (r : ℕ) (p : H3ModPt) :
      h3ModPiece (opModToH3Form 0 opModGen0) r p = if r = 0 then 1 else 0 := by
    simp [h3ModPiece, opModToH3Form, opModGen0]
  refine ⟨?_,?_⟩
  · intro d hd p _
    simp [opModGen0,ne_of_gt hd]
  rw [hs]
  refine ⟨hV.prod isOpen_ne,?_,fun _ hp => hp.2,?_,?_⟩
  · intro p hp c hc
    exact ⟨hp.1,mul_ne_zero hc hp.2⟩
  · intro r
    refine ⟨?_,?_⟩
    · have he : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => if r = 0 then 1 else 0 :=
        funext (hForm r)
      rw [he]
      exact analyticOnNhd_const
    · intro p hp c hc
      rw [hForm,hForm]
      by_cases hr : r = 0 <;> simp [hr]
  · intro K _ _
    refine ⟨1,1,zero_le_one,zero_lt_one,?_⟩
    intro r p _
    change ‖h3ModPiece (opModToH3Form 0 opModGen0) r p‖ ≤ _
    rw [hForm]
    by_cases hr : r = 0
    · simp [hr]
    · simp [hr]

set_option maxHeartbeats 1600000 in
/-- Repoint the two charts without changing a map. Use the standard
intertwiner on the actual two words, then compare the inverse generator
through the forward principal symbol and the right cancellation law.
Take jets only after proving the identities on open products. -/
private theorem S_9_12_old_standard_module_family_v1_projective_v1_v1
    (angles : T_9_12_old_module_angles_v1_projective_v1)
    (tubes : T_9_12_old_standard_tubes_v1_projective_v1)
    (semi : T_9_12_old_standard_module_v1_projective_v1)
    (reg : T_9_12_marked_standard_module_family_v1)
    (symbol : T_9_12_original_module_symbol_v1_projective_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_old_standard_module_family_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d si sj q r Bi Bj Ui Uj I J
    b σ τ B Ω₀ W₀ Z₀ P Uo V' W A' p₀ q₀ Q i j χ χ' r₀ y Φ Ψ A T₀ G H K K' lam tr Lf
    mark Inverse Equation old hp₀ hq₀ hi hj hqi hrj hpb hw hu edge W₁ Z₁ hw₁ hq₁ hz₁ hr₁
  constructor
  · have get (p) (hp : p ∈ Ω₀) :
        ∃ g : OpModSec → OpModSec, ∀ X Y,
          OpModOvPair (Q p) p.2 i j X Y → OpModOvPair (Q p) p.2 j i Y X →
          (∀ l v, opModIsAnalytic l X v →
            opModIsAnalytic l Y (tr p v) ∧ opModEqOn X (g (tr p v)) v) ∧
          (∀ l w, opModIsAnalytic l Y w →
            opModIsAnalytic l X (g w) ∧ opModEqOn Y (tr p (g w)) w) := by
      have h := F.base.locally_standard p (F.base.rootParent_inside c (old.root_i hp))
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hf,hg,_⟩ := h
      obtain ⟨g,hh⟩ := hg i j
      refine ⟨g,?_⟩
      intro X Y hxy hyx
      obtain ⟨_,_,_,han,hl,hr⟩ := hh X Y hxy hyx
      exact ⟨fun l v hv => ⟨(hf i j X Y hxy).2.2.2 l v hv,hl l v hv⟩,
             fun l w hw' => ⟨han l w hw',hr l w hw'⟩⟩
    refine ⟨fun p => if hp : p ∈ Ω₀ then (get p hp).choose else id,?_⟩
    intro p hp
    simpa only [dite_eq_left hp] using (get p hp).choose_spec
  intro Rv hRv Lb
  let I₀ : Thm912MovingModuleChartV1Projective F c p₀ q Bi Ui := { I with mem_base := hi }
  let J₀ : Thm912MovingModuleChartV1Projective F d p₀ r Bj Uj := { J with mem_base := hj }
  obtain ⟨ha,hb,hf,_,_,hr,hχ,hχ',hy,_,_,_,_,_,jac,_,hjac,hdet,hread,hrest,_⟩ :=
    angles F c d b σ τ Ω₀ W₀ Z₀ old p₀ hp₀ q₀ hq₀
  obtain ⟨Ω,ρt,ρs,zt,zs,ht,hs,X₀,Y₀,M,N,ho,hp,hΩ,hB,hI,hJ,
    hρt,htW,htI,hρs,hsZ,hsJ,hzt,hzt',hht,hht',hzs,hzs',hhs,hhs',
    _,_,_,_,w,hG,hH,hlam,hmap,info,fw,bw,can⟩ :=
    tubes I₀ J₀ p₀ q₀ old hp₀ hq₀ (hf hq₀) ha hf hi hj hqi hrj hpb hw hu edge W₁ Z₁ hw₁ hq₁ hz₁ hr₁
  let Vt := Metric.ball q₀ ρt
  let Vs := Metric.ball r₀ ρs
  have ht₀ : Vt ⊆ W₀ := fun _ hz => (htW hz).1
  have hs₀ : Vs ⊆ Z₀ := fun _ hz => (hsZ hz).1
  have hq : q₀ ∈ Vt := Metric.mem_ball_self hρt
  have axis (p) (h : p ∈ Ω) (z) (hz : z ∈ Vt) :
      lam p z ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → G p (h1ChosenStraighteningAxisV1 z t) =
        h1ChosenStraighteningAxisV1 (χ z) (lam p z * t) :=
    ((info p h).2.2.2 z hz).2.2.2
  obtain ⟨hm,hn,_,useInv⟩ :=
    semi I₀ J₀ Ω p₀ Vt Vs q₀ zt ht zs hs old (fun p h => (hu p h).1) edge
      ho hp hΩ hB hI hJ Metric.isOpen_ball hq ht₀ htI Metric.isOpen_ball hs₀ hsJ hmap
      hzt hzt' hht hht' hzs hzs' hhs hhs' w
      (fun p h z hz => ⟨_,mul_ne_zero (axis p h z hz).1 one_ne_zero,
        (axis p h z hz).2 1 one_ne_zero⟩)
  obtain ⟨_,hmark,read,all⟩ :=
    useInv Rv (fun p h u v huv hvu => (hRv p (hΩ h) u v huv hvu).2)
  have family := reg (H1PassivePointV1 k) Ω p₀ Vs Vt q₀ zs hs zt ht G H χ χ' lam
    (fun _ => jac) K K' Lf Lb (fun p => mark (p,q₀)) ho hp
    Metric.isOpen_ball (convex_ball r₀ ρs).isPreconnected
    Metric.isOpen_ball (convex_ball q₀ ρt).isPreconnected hq hzs hhs hzt hht hG hH
    (hχ.mono (prod_mono hΩ ht₀)) (hχ'.mono (prod_mono hΩ hs₀))
    hlam (hjac.mono (prod_mono hΩ ht₀))
    (fun p h z hz => by
      obtain ⟨_,hl,_,hnj,he⟩ := hdet p (hΩ h) z (ht₀ hz)
      exact ⟨hmap hz,hl,(axis p h z hz).1,hnj,he⟩)
    (fun p h => ⟨fw.maps p h,(info p h).1,fw.homog p h,(info p h).2.2.1,
      fun z hz => (axis p h z hz).2⟩)
    fw.sheaf
    (fun p h x y ox cx sx oy cy sy hxy =>
      bw.sheaf p h x y ox cx (sx.trans w.subT) oy cy sy hxy)
    can
    (fun Δ x y l v od sd ox cx sx oy cy sy hxy =>
      fw.transport Δ x y od sd ox cx sx oy cy sy hxy l v)
    (fun Δ x y l v od sd ox cx sx oy cy sy hyx =>
      bw.transport Δ y x od sd oy cy (sy.trans w.subT) ox cx sx hyx l v)
    hm hn all
  obtain ⟨Ω',St,Ss,ho',hp',hsub,ot,ct,qt,st,os,cs,rs,ss,he,hback,genF,genB,_,right,send⟩ := family
  have stW := st.trans ht₀
  have ssZ := ss.trans hs₀
  have hbase := hsub.trans hΩ
  have hpair := (hrest St stW).2.2.2.2.2.2 Ω' hbase ho' ot
  change H912OldModuleOverlapV1Projective F c d b σ τ Ω' St (χ '' St) at hpair
  rw [he] at hpair
  have hzmap : MapsTo χ St Ss := image_subset_iff.mp he.subset
  have main (p) (h : p ∈ Ω') (z) (hz : z ∈ St) (t : ℂ) (ht' : t ≠ 0) :
      opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = mark (p,z) ∧ mark (p,z) ≠ 0 :=
    ⟨hmark p (hsub h) z (st hz) t ht',((hread z (stW hz)).2.2.2 p (hbase h)).2.1⟩
  have invMark (p) (h : p ∈ Ω') (z) (hz : z ∈ Ss) (t : ℂ) (ht' : t ≠ 0) :
      opModPrincipal 0 (Lb p opModGen0) (z 0,z 1) t = (mark (p,χ' z))⁻¹ := by
    obtain ⟨_,_,_,_,_,_,_,hfwd,hsym,_⟩ :=
      symbol F c d b σ τ Ω' St Ss hpair (ha.mono stW) (hb.mono ssZ) hzmap hback
        (fun _ hx => hr (ssZ hx)) (hy.mono (prod_mono hbase stW))
    let v := fun p => J.isoInv p (Lb p opModGen0)
    have hv (p) (h : p ∈ Ω') : opModIsAnalytic 0 (h1SymbolCone Ss) (v p) :=
      (chartAn J (hJ (hsub h)) os (ss.trans hsJ) 0 _ (genB.1 p h)).2
    have hz' := hback hz
    have hu' := conePt hz' (one_ne_zero : (1 : ℂ) ≠ 0)
    have hz'' := hzmap hz'
    have hv' := ((hfwd p h).2.2.1 0 _ (hv p h)).1
    have hL := I.gr_forward p (hI (hsub h)) St ot (st.trans htI) _ hv' _ hu'
    have hR := J.gr_backward p (hJ (hsub h)) Ss os (ss.trans hsJ) _ (genB.1 p h) _
      (conePt hz'' ht')
    have hsym' := (hsym v hv 1 t one_ne_zero ht').1 (show (p,χ' z) ∈ Ω' ×ˢ St from ⟨h,hz'⟩)
    have hc := right p h 0 opModGen0 (generator_analytic ot) 0 _ hu'
    have hzEq : χ (χ' z) = z := hr (ssZ hz)
    have hm' : mark (p,χ' z) * opModPrincipal 0 (Lb p opModGen0) (χ (χ' z) 0,χ (χ' z) 1) t = 1 :=
      ((hL.trans hsym').trans (congrArg (mark (p,χ' z) * ·) hR)).symm.trans hc
    rw [hzEq] at hm'
    exact (eq_inv_of_mul_eq_one_right hm')
  refine ⟨Ω,Ω',Vt,Vs,St,Ss,zt,ht,zs,hs,ho,hp,hΩ,hB,hI,hJ,Metric.isOpen_ball,htW,htI,
    Metric.isOpen_ball,hsZ,hsJ,hzt,hzt',hht,hht',hzs,hzs',hhs,hhs',fw,bw,hlam,axis,
    fun p h => ⟨(all p h).2.1,(all p h).2.2.1⟩,ho',hp',hsub,ot,ct,qt,st,os,cs,rs,ss,
    he,hback,hpair,genF,genB,main,invMark,
    genJets jets ho' ot genF (m := mark) (fun p h z hz t hn' => (main p h z hz t hn').1),
    genJets jets ho' os genB (m := fun x => (mark (x.1,χ' x.2))⁻¹) invMark,?_⟩
  intro X Y ox sx oy sy
  have paired (p) (h : p ∈ Ω') (f : MapsTo χ Y X) (g : MapsTo χ' X Y) :=
    read p (hsub h) X Y ox (sx.trans ss) oy (sy.trans st) f g
  have cancel (p) (h : p ∈ Ω') (f : MapsTo χ Y X) (g : MapsTo χ' X Y) :=
    (all p (hsub h)).2.2.2 X Y ox (sx.trans ss) oy (sy.trans st) f g
  constructor
  · intro p h f g
    exact ⟨fun l v hv => ⟨(paired p h f g).1 l v hv,(cancel p h f g).1 l v hv⟩,
           fun l w hw' => ⟨(paired p h f g).2 l w hw',(cancel p h f g).2 l w hw'⟩⟩
  intro Δ od sd
  obtain ⟨sf,sb⟩ := send Δ X Y od sd ox sx oy sy
  refine ⟨sf,sb,?_⟩
  intro f g
  have hXY : χ '' Y = X := Subset.antisymm (image_subset_iff.mpr f)
    (fun z hz => ⟨χ' z,g hz,hr (ssZ (sx hz))⟩)
  have sub := (hrest Y (sy.trans stW)).2.2.2.2.2.2 Δ (sd.trans hbase) od oy
  change H912OldModuleOverlapV1Projective F c d b σ τ Δ Y (χ '' Y) at sub
  rw [hXY] at sub
  have rev (p) (h : p ∈ Δ) := hRv p (hbase (sd h)) _ _ (sub.forward p h) (sub.backward p h)
  refine ⟨?_,?_,?_,?_⟩
  · intro l v hv
    exact eqJets jets od ox (sb g l _ (sf f l _ hv)) hv.1
      (fun p h => (cancel p (sd h) f g).1 l _ (hv.1 p h))
  · intro l w hw'
    exact eqJets jets od oy (sf f l _ (sb g l _ hw')) hw'.1
      (fun p h => (cancel p (sd h) f g).2 l _ (hw'.1 p h))
  · intro l v hv hv'
    refine eqJets jets od oy (sf f l _ hv') ?_
      (fun p h => (paired p (sd h) f g).1 l _ (hv p h))
    intro p h
    exact (chartAn I (hI (hsub (sd h))) oy (sy.trans (st.trans htI))
      l _ ((rev p h).1 l _ (hv p h)).1).1
  · intro l w hw' hw''
    refine eqJets jets od ox (sb g l _ hw'') ?_
      (fun p h => (paired p (sd h) f g).2 l _ (hw' p h))
    intro p h
    exact (chartAn J (hJ (hsub (sd h))) ox (sx.trans (ss.trans hsJ))
      l _ ((rev p h).2 l _ (hw' p h)).1).1


end ProjectiveStep2
end

-- Proof adapted from S_9_12_quantized_module_pairs_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep3
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Restrict the angular radius alone. Keep the two isomorphisms and
-- both straightening operators on every fibre.
private lemma insideAngle {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Uo : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Uo)
    {Y : Set H3ModQ} (hY : Y ∈ 𝓝 q) :
    ∃ J : Thm912MovingModuleChartV1Projective F c s q Bi Uo, Metric.ball q J.rV ⊆ Y := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hY
  let r := min d I.rV
  have hr : 0 < r := lt_min hd I.pos_V
  have hv : Metric.ball q r ⊆ Metric.ball q I.rV := Metric.ball_subset_ball (min_le_right _ _)
  have ht : h3Tube (Metric.ball q r) I.rZ I.rTh ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh :=
    fun _ ⟨h0,hz,h1,h2,h3⟩ => ⟨h0,hv hz,h1,h2,h3⟩
  let J : Thm912MovingModuleChartV1Projective F c s q Bi Uo :=
    { I with
      rV := r
      pos_V := hr
      angles := hv.trans I.angles
      phase_an := I.phase_an.mono (fun _ h => ⟨h.1,ht h.2⟩)
      maps := fun p hp _ hz => I.maps p hp (ht hz)
      chosen := fun p hp => I.subchart p hp (Metric.ball q r) q I.rZ I.rTh
        Metric.isOpen_ball (convex_ball q r).isPreconnected (Metric.mem_ball_self hr)
        hv I.pos_Z le_rfl I.pos_Th le_rfl
      subchart := fun p hp W z a b ho hc hz hw => I.subchart p hp W z a b ho hc hz (hw.trans hv)
      inverse := fun p hp W z h ho hw => I.inverse p hp W z h ho (hw.trans hv)
      gr_forward := fun p hp W ho hw => I.gr_forward p hp W ho (hw.trans hv)
      gr_backward := fun p hp W ho hw => I.gr_backward p hp W ho (hw.trans hv)
      forward := fun B S T m P ho hb so sc hs to' tc ht' =>
        I.forward B S T m P ho hb so sc hs to' tc (ht'.trans ht)
      backward := fun B T S m P ho hb to' tc ht' =>
        I.backward B T S m P ho hb to' tc (ht'.trans ht) }
  exact ⟨J,(Metric.ball_subset_ball (min_le_left d I.rV)).trans hsub⟩

set_option maxHeartbeats 1600000 in
/-- Intersect the original parent with a product about the incidence,
then restrict the angular chart. On a pair pull the very same edge back
along the inverse parameter equivalence. Use its inverse on the common
inner base and apply the framed comparison to each chosen pair of charts. -/
private theorem S_9_12_quantized_module_pairs_v1_projective_v1_v1
    (intersections : T_9_12_quantized_intersections_v1_projective_v1)
    (chart : T_9_12_local_module_chart_v1_projective_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    (family : T_9_12_old_standard_module_family_v1_projective_v1) :
    T_9_12_quantized_module_pairs_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    s c u q Q idx i w σ y hc hu
  obtain ⟨_,_,hi,hσ,hy,atq,_,hX,hV,parent,pair⟩ := intersections cover s c u q hc hu
  refine ⟨hi,hσ,hy,atq,?_,?_⟩
  · intro hInd
    obtain ⟨Ω,ho,hs,hsky,hto,htc,hU,hscale⟩ := parent
    have valid := cover.valid c u
    obtain ⟨X,hx,Y,hy',hxy⟩ := mem_nhds_prod_iff.mp (valid.isOpen.mem_nhds hu)
    let Bi := Ω ∩ interior X
    have hbo : IsOpen Bi := ho.inter isOpen_interior
    have hbs : s ∈ Bi := ⟨hs,mem_interior_iff_mem_nhds.mpr hx⟩
    have hbsky : Bi ⊆ F.skyParent := inter_subset_left.trans hsky
    obtain ⟨I⟩ := chart F c s q Bi w.tgt hInd hX hV hbo hbs hbsky hto htc
      (fun p hp => hU p hp.1) (hscale 1 one_ne_zero).2
    obtain ⟨J,hj⟩ := insideAngle I hy'
    have sub : Bi ×ˢ Metric.ball q J.rV ⊆ thm912WindowDomainV1 w :=
      fun _ hz => hxy ⟨interior_subset hz.1.2,hj hz.2⟩
    exact ⟨Bi,J,hbo,hbs,hbsky,sub,fun p hp z hz => valid.atPoint p z (sub ⟨J.inside hp,hz⟩)⟩
  intro d v r j wj τ χ χ' Φ Ψ A x hd
  obtain ⟨hr,_,_,⟨b,Ω₀,W₀,Z₀,old,hs,hq,hr₀,hw,hz,_⟩,scale⟩ := pair d v r hd
  obtain ⟨_,_,hj,hτ,_,atr,_⟩ := intersections cover s d v r hd.1 hd.2.1
  refine ⟨hr,hj,hτ,atr,?_⟩
  subst r
  obtain ⟨_,_,⟨Bp,_,⟨_,P,Uo,V',R₀,ψ,hx,_,sides,edge⟩,
    Γ,_,_,_,_,_,_,oΓ,sΓ,sub,si,sj,_⟩,_⟩ := scale 1 one_ne_zero
  let e := (thm912UnpackPointV1 k).symm
  let B := e ⁻¹' Γ
  let A' := fun p : H1PassivePointV1 k => ψ p.1
  have ho : IsOpen B := oΓ.preimage e.continuous
  have hsb : s ∈ B := sΓ
  have both : B ⊆ thm912PackPointV1 ⁻¹' (w.inner ∩ wj.inner) :=
    fun _ hp => ⟨si hp,sj hp⟩
  have hu' : ∀ p ∈ B, Uo ⊆ (Q p).OOp i j ∧ V' ⊆ (Q p).OOp j i := by
    intro p hp
    have h := (sides (e p) (sub hp)).2
    simpa only [e,ContinuousLinearEquiv.apply_symm_apply] using h
  have pulled : h912InverseEdgeV1 B P Uo V' R₀ Φ Ψ A A' := by
    have h := pack.2.1 e B Γ P Uo V' R₀ _ _ _ _ ho (Subset.refl _) (edge Γ oΓ sub)
    simp only [h912OldPhaseV1,h912OldOpV1,Function.comp_def,e,
      ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  refine ⟨b,Ω₀,W₀,Z₀,B,P,Uo,V',R₀,ψ,old,hs,hq,hr₀,hw,hz,ho,hsb,both,hx,
    pulled.innerMaps s hsb hx,hu',pulled,?_⟩
  intro si' sj' qi rj Bi Bj Ui Uj I J his hjs hqi hrj T₀ G H K K' lam tr Lf mark Inverse Equation
  have compare := family I J s q old hs hq his hjs hqi hrj hsb hx hu' pulled
  refine ⟨(compare univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)).1,?_⟩
  intro Rv hRv W₁ Z₁ hw₁ hq₁ hz₁ hr₁
  exact (compare W₁ Z₁ hw₁ hq₁ hz₁ hr₁).2 Rv hRv


end ProjectiveStep3
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_quantized_module_pairs_v1_projective_v1_v1
    (arg0 : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (arg1 : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    (arg2 : T_h_4c2d_joint_conic_rectangle_v1)
    (arg3 : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (arg4 : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (arg5 : T_9_7_contact_lift_liouville_v1)
    (arg6 : T_9_12_old_module_angles_v1_projective_v1)
    (arg7 : T_9_12_old_standard_module_v1_projective_v1)
    (arg8 : T_9_12_marked_standard_module_family_v1)
    (arg9 : T_9_12_original_module_symbol_v1_projective_v1)
    (arg10 : T_h_5_finite_analytic_jets_v1)
    (arg11 : T_9_12_quantized_intersections_v1_projective_v1)
    (arg12 : T_9_12_local_module_chart_v1_projective_v1)
    (arg13 : T_9_12_reparameterized_edges_v1) :
    T_9_12_quantized_module_pairs_v1_projective_v1 := by
  have aux0 : T_9_12_old_tube_transport_v1_projective_v1 := @ProjectiveStep0.S_9_12_old_tube_transport_v1_projective_v1_v1 (@arg0) (@arg1)
  have aux1 : T_9_12_old_standard_tubes_v1_projective_v1 := @ProjectiveStep1.S_9_12_old_standard_tubes_v1_projective_v1_v1 (@aux0) (@arg2) (@arg3) (@arg4) (@arg5)
  have aux2 : T_9_12_old_standard_module_family_v1_projective_v1 := @ProjectiveStep2.S_9_12_old_standard_module_family_v1_projective_v1_v1 (@arg6) (@aux1) (@arg7) (@arg8) (@arg9) (@arg10)
  exact @ProjectiveStep3.S_9_12_quantized_module_pairs_v1_projective_v1_v1 (@arg11) (@arg12) (@arg13) (@aux2)

end ProjectiveTwistorEinsteinGerms.Cards
end
