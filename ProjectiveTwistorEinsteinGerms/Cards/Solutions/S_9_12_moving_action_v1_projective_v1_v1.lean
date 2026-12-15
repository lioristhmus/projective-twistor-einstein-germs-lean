module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Restrictions of the two inputs need not start on the same parent.
private lemma pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

private lemma symRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {U N : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (hΔ : IsOpen Δ) (hb : Δ ⊆ Ω) (ho : IsOpen N) (hc : f1IsConic N) (hn : N ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Δ N P :=
  ⟨⟨hΔ,ho,hc,fun p hp a ha x hx => hP.1.2.2.2.1 p (hb hp) a ha x (hn hx),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (prod_mono hb hn),
      fun p hp x hx => (hP.1.2.2.2.2 r).2 p (hb hp) x (hn hx)⟩⟩,
    fun K W hK hk hW hw => hP.2 K W hK (hk.trans hb) hW (hw.trans hn)⟩

private lemma fibreRestrict {V Z : Set H3ModQ} {d : ℤ} {v : OpModSec}
    (ho : IsOpen Z) (hz : Z ⊆ V) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone Z) v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  obtain ⟨hf,ha⟩ := hv
  refine ⟨fun k hk p hp => hf k hk p ⟨hz hp.1,hp.2⟩,?_⟩
  rw [cone_eq] at ha ⊢
  exact ⟨ho.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hs,fun p hp => (ha.2.2.2.1 r).2 p (hs hp)⟩,
    fun K hK hk => ha.2.2.2.2 K hK (hk.trans hs)⟩

private lemma jointRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {V Z : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hΔ : Δ ⊆ Ω) (hZ : IsOpen Z) (hz : Z ⊆ V) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Δ Z d v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  exact ⟨fun p hp => fibreRestrict hZ hz (hv.1 p (hΔ hp)),
    fun r x hx => hv.2.1 r x ⟨hΔ hx.1,hs hx.2⟩,
    fun K W hK hk hW hw => hv.2.2 K W hK (hk.trans hΔ) hW (hw.trans hs)⟩

-- The old phase above the standard axis may have a different nonzero scale.
private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private lemma conicInter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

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

private theorem chartAction (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    let W := h1SymbolCone V1
    ∀ (A : Set F1PhasePt) (z h : ℝ), 0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen A → f1IsConic A → A ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c) →
      MapsTo (I.phi p) (h3Tube V1 z h) A →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m A P → opModIsAnalytic d W v →
        opModEqOn W (I.iso p ((O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c) P v))
          (opStdModAct m d (I.straight p P) (I.iso p v)) := by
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
  exact hl.2.2.2.2.2

-- At an axis point, one nonzero scale suffices by conicity.
private theorem chartLift (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {A : Set F1PhasePt} (ha : IsOpen A) (hc : f1IsConic A) (hu : A ⊆ I.U_rev)
    (hm : ∀ z ∈ V1, I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ A) :
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A (h1SymbolCone V1) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have h := I.chosen p hp
  have hd : h1SymbolCone V1 ⊆ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) :=
    fun pt hpt => by simpa using h.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hpt.1) pt.2 hpt.2
  refine ⟨ha,hc,hu.trans (I.rev_op p hp),h1SymbolCone_open ho,h1SymbolCone_conic,hd,?_⟩
  intro pt hpt
  have hmem : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈
      h3Tube (Metric.ball q I.rV) I.rZ I.rTh ∩ h3Lambda0Set :=
    ⟨h3Tube_lam0_mem (hs hpt.1) I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨t,ht,he⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hmem' := hm _ hpt.1
  rw [he] at hmem'
  have hs' := hc _ hmem' (pt.2 / t) (div_ne_zero hpt.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hs'
  exact ⟨((hstd.2.1 _ _ _).mp (hd hpt)).2,hs'⟩

private lemma axisRay {Can : J6eCanonicalModelAssignment} {β' : J6eObjectBetaAssignment Can}
    {w : Thm912QuantizedWindowV1 k ι} (valid : Thm912ValidQuantizedWindowV1Projective Can β' F c w)
    (hp : p ∈ I.Ω) {u : H3ModQ} (hu : u ∈ Metric.ball q I.rV)
    (hw : (p,u) ∈ thm912WindowDomainV1 w) :
    ∃ b, b ≠ 0 ∧ I.phi p (h1ChosenStraighteningAxisV1 u 1) =
      f1ContactToPhase (thm912WindowRayV1 w p u) b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := I.chosen p hp
  have ht := h (h1ChosenStraighteningAxisV1 u 1)
    ⟨h3Tube_lam0_mem hu I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  rw [thm912WindowRayV1,valid.rayEq,← (valid.atPoint p u hw).patch,valid.label]
  exact ht

private lemma scaleMem {M : Set F1PhasePt} (hc : f1IsConic M) {y : P9Pt}
    {b t : ℂ} (hb : b ≠ 0) (ht : t ≠ 0) (hm : f1ContactToPhase y b ∈ M) :
    f1ContactToPhase y t ∈ M := by
  have h := hc _ hm (t/b) (div_ne_zero ht hb)
  rwa [contactToPhase_scale _ _ _ hb] at h

end

set_option maxHeartbeats 1800000 in
/-- Use the very same quantizer after changing passive coordinates.
First prove the formula on every compatible restriction. Then take a
conic rectangle for the old phase, and a standard tube entering that
rectangle, without moving the given angle. -/
theorem S_9_12_moving_action_v1_projective_v1_v1
    (standard : T_9_12_joint_standard_action_v1)
    (modules : T_9_12_recharted_module_v1)
    (pull : T_9_12_reparameterized_edges_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1) :
    T_9_12_moving_action_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F c w s₀ q₀ B₀ U₀ valid I
    Q i pack G Ψ A K act read
  let base := pack ⁻¹' w.inner
  have ob : IsOpen base := valid.edge.fwd.paramOpen.preimage (thm912UnpackPointV1 k).symm.continuous
  have edge : h912InverseEdgeV1 base w.src w.tgt w.rev w.inv G Ψ A K :=
    pull.2.1 (thm912UnpackPointV1 k).symm base w.inner _ _ _ _ _ _ _ _ ob Subset.rfl valid.edge
  have laws : ∀ (Δ : Set (H1PassivePointV1 k)) (Y : Set H3ModQ) (z h : ℝ) (M N : Set F1PhasePt),
      IsOpen Δ → Δ ⊆ I.Ω → Δ ⊆ base →
      IsOpen Y → Y ⊆ Metric.ball q₀ I.rV →
      0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen M → f1IsConic M → M ⊆ I.U_rev → M ⊆ w.tgt →
      IsOpen N → f1IsConic N → N ⊆ w.src →
      (∀ p ∈ Δ, MapsTo (I.phi p) (h3Tube Y z h) M) →
      (∀ p ∈ Δ, MapsTo (G p) M N) → read Δ Y z h M N := by
    intro Δ Y z h M N oΔ dI db oY yI hz lz hh lh oM cM mI mw oN cN nw into send
    constructor
    · intro p hp
      have law := F.base.locally_standard p (F.base.rootParent_inside c (I.root (dI hp)))
      have lift := chartLift I (dI hp) oY yI oM cM mI
        (fun u hu => into p hp (h3Tube_lam0_mem hu hz hh one_ne_zero))
      exact (((modules Q p p.2 i law).2 edge (db hp)).1 M N (h1SymbolCone Y)
        lift mw oN cN nw (send p hp)).1
    · intro m d P v B₁ B₂ S Z old st input actual model d₁ nS d₂ yZ hP hv hin
      have hOld : f4FamilyIsAnalytic m Δ M old :=
        edge.fwd.transport Δ N M oΔ db oN cN nw oM cM mw send m P
          (symRestrict oΔ d₁ oN cN nS hP)
      have hSt : f4FamilyIsAnalytic m Δ (h3Tube Y z h) st :=
        I.forward Δ M _ m old oΔ dI oM cM mI (h3Tube_open oY z h) (h3Tube_conic Y z h)
          (tubeMono yI lz lh) into hOld
      have same : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Y) (actual p) (model p) :=
        fun p hp => chartAction I (dI hp) oY yI M z h hz lz hh lh oM cM
          (mI.trans (I.rev_op p (dI hp))) (into p hp) m d (old p) (v p)
          (pointwise hOld hp) (fibreRestrict oY yZ (hv p (d₂ hp)))
      obtain ⟨hm,_,_,transfer⟩ := standard Δ Y z h m d st input oY hz hh hSt
        (jointRestrict d₂ oY yZ hin)
      obtain ⟨ha,jets⟩ := transfer actual same
      exact ⟨hOld,hSt,same,ha,hm,jets⟩
  refine ⟨edge,laws,?_⟩
  intro s q t x hw hs hq ht B Z X S oB sB oZ qZ oX cX xX oS cS xS
  have atQ := valid.atPoint s q hw
  have sb : s ∈ base := atQ.inner
  have xw : x ∈ w.inv := (atQ.scales t ht).2.1
  obtain ⟨b,hb,ax⟩ := axisRay I valid hs hq hw
  have xI : x ∈ I.U_rev := by
    have ha := I.maps s hs (h3Tube_lam0_mem hq I.pos_Z I.pos_Th one_ne_zero)
    change I.phi s (h1ChosenStraighteningAxisV1 q 1) ∈ I.U_rev at ha
    rw [ax] at ha
    exact scaleMem I.conic_rev hb ht ha
  let N := S ∩ w.rev
  have oN : IsOpen N := oS.inter edge.rev.tgtOpen
  have cN : f1IsConic N := conicInter cS edge.rev.tgtConic
  have xN : G s x ∈ N := ⟨xS,edge.innerMaps s sb xw⟩
  let T := (X ∩ I.U_rev) ∩ w.inv
  have oT : IsOpen T := (oX.inter I.open_rev).inter edge.innerOpen
  have cT : f1IsConic T := conicInter (conicInter cX I.conic_rev) edge.innerConic
  have tw : T ⊆ w.tgt := fun _ hx => edge.innerSub hx.2
  obtain ⟨Ω,M,oΩ,sΩ,ωb,oM,cM,xM,mT,send⟩ := rect base T N G ob oT cT oN cN
    (edge.fwd.cont.mono (prod_mono Subset.rfl tw))
    (fun p hp u hu => edge.fwd.homog p hp u (tw hu)) s sb x ⟨⟨xX,xI⟩,xw⟩ xN
  have aM : I.phi s (h1ChosenStraighteningAxisV1 q 1) ∈ M := by
    rw [ax]
    exact scaleMem cM ht hb xM
  let B' := (B ∩ I.Ω) ∩ (Ω ∩ (Metric.ball w.s.1 w.delta ×ˢ Metric.ball w.s.2 w.delta))
  let Z' := (Z ∩ Metric.ball q₀ I.rV) ∩ Metric.ball w.q w.delta
  have oB' : IsOpen B' := (oB.inter I.open_base).inter
    (oΩ.inter (Metric.isOpen_ball.prod Metric.isOpen_ball))
  have oZ' : IsOpen Z' := (oZ.inter Metric.isOpen_ball).inter Metric.isOpen_ball
  have sB' : s ∈ B' := ⟨⟨sB,hs⟩,sΩ,hw.1⟩
  have qZ' : q ∈ Z' := ⟨⟨qZ,hq⟩,hw.2⟩
  have bI : B' ⊆ I.Ω := fun _ hp => hp.1.2
  have zI : Z' ⊆ Metric.ball q₀ I.rV := fun _ hu => hu.1.2
  have sub := tubeMono zI (le_refl I.rZ) (le_refl I.rTh)
  obtain ⟨Δ,r,z,h,oΔ,sΔ,dB',hr,yZ',hz,lz,hh,lh,into⟩ :=
    tube.1.2 (f := I.phi) oB' oZ' I.pos_Z I.pos_Th oM cM
      (I.phase_an.continuousOn.mono (prod_mono bI sub))
      (fun p hp u hu => (I.chosen p (bI hp)).2.2.2.2.2.2.2.2.1 u (sub hu)) sB' qZ' aM
  let Y := Metric.ball q r
  have dI := dB'.trans bI
  have dΩ : Δ ⊆ Ω := fun _ hp => (dB' hp).2.1
  have db := dΩ.trans ωb
  have yI := yZ'.trans zI
  have inside : Δ ×ˢ Y ⊆ thm912WindowDomainV1 w :=
    fun _ hp => ⟨(dB' hp.1).2.2,(yZ' hp.2).2⟩
  have mI : M ⊆ I.U_rev := fun _ hx => (mT hx).1.2
  have send' : ∀ p ∈ Δ, MapsTo (G p) M N := fun p hp => send p (dΩ hp)
  refine ⟨Δ,r,z,h,M,N,oΔ,sΔ,fun _ hp => (dB' hp).1.1,dI,db,hr,fun _ hu => (yZ' hu).1.1,
    yI,inside,hz,lz,hh,lh,oM,cM,xM,fun _ hx => (mT hx).1.1,mI,fun _ hx => (mT hx).2,
    oN,cN,xN,inter_subset_left,inter_subset_right,into,send',?_,
    laws Δ Y z h M N oΔ dI db Metric.isOpen_ball yI hz lz hh lh oM cM mI (mT.trans tw)
      oN cN (inter_subset_right.trans edge.revSub) into send'⟩
  intro p hp u hu l hl y
  obtain ⟨b',hb',eq⟩ := axisRay I valid (dI hp) (yI hu) (inside ⟨hp,hu⟩)
  have mem : I.phi p (h1ChosenStraighteningAxisV1 u 1) ∈ M :=
    into p hp (h3Tube_lam0_mem hu hz hh one_ne_zero)
  rw [eq] at mem
  have ym : y ∈ M := scaleMem cM hb' hl mem
  exact ⟨ym,send' p hp ym,edge.left p (db hp) y (tw (mT ym))⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
