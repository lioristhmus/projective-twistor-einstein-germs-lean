module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_alpha_reading_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_axis_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_standard_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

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

private theorem h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

-- The section domains of the old object and the chosen frame agree.
private lemma gaCone {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {w : ℂ × ℂ}
    {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt} {A : F1ZSym → F1ZSym}
    {F G : OpModSec → OpModSec} (ho : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    {Z : Set H3ModQ} (hz : Z ⊆ V) :
    {pt ∈ O.modDom 0 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ Z} = h1SymbolCone Z := by
  ext pt
  constructor
  · rintro ⟨hm,hv⟩
    exact ⟨hv,((ho.1 _).2 pt hm).1⟩
  · rintro ⟨hv,hn⟩
    exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hz hv) pt.2 hn,hv⟩

-- First work with sections on the true symbol cone, and only then
-- introduce a joint family in the new standard coordinates.
set_option maxHeartbeats 900000 in
private theorem gaLaws (joint : T_9_12_joint_standard_action_v1)
    (alg : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E' ι : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {O : IndependentOperatorTuple ι} {i : ι} {w : ℂ × ℂ}
    {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt} {A : F1ZSym → F1ZSym}
    {F G F' G' : OpModSec → OpModSec} {h : H3ModQ → ℂ}
    {μ₀ : E'} {B' : Set E'} {V' : Set H3ModQ} {a' b' : ℝ} {N : Set F1PhasePt}
    {ψ : E' → F1PhasePt → F1PhasePt} {kQ : E' → F1ZSym → F1ZSym}
    (ho : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    (coeff : ∀ pt ∈ h1SymbolCone V, ∀ b : H1RootGermRepV1 O 0 i pt,
      opModPrincipal 0 b.rep.val pt.1 pt.2 =
        h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F b.rep.val) pt.1 pt.2)
    (vs : V' ⊆ V) (ns : N ⊆ O.UOp i)
    (edge : h912ForwardEdgeV1 B' N (h3Tube V' a' b') ψ kQ)
    (ch : H1ChosenStraighteningV1 O 0 i w V' a' b' (ψ μ₀) (kQ μ₀) F' G')
    (same : ∀ Z, IsOpen Z → Z ⊆ V' → ∀ f, opModIsAnalytic 0 (h1SymbolCone Z) f →
      ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (F' f) pt.1 pt.2 =
        opModPrincipal 0 (F f) pt.1 pt.2) :
    ∀ (Z : Set H3ModQ) (s t : ℝ) (X : Set F1PhasePt),
      let WZ := h1SymbolCone Z
      let TZ := h3Tube Z s t
      IsOpen Z → Z ⊆ V' → 0 < s → s ≤ a' → 0 < t → t ≤ b' →
      IsOpen X → f1IsConic X → X ⊆ N → MapsTo (ψ μ₀) TZ X →
      OpModDomLiftsInto O 0 i X WZ ∧
      (∀ d f, opModIsAnalytic d WZ f →
        opModIsAnalytic d WZ (F' f) ∧ opModIsAnalytic d WZ (G' f) ∧
        opModEqOn WZ (G' (F' f)) f ∧ opModEqOn WZ (F' (G' f)) f) ∧
      (∀ f, opModIsAnalytic 0 WZ f → ∀ pt ∈ WZ,
        opModPrincipal 0 (F' f) pt.1 pt.2 = opModPrincipal 0 (F f) pt.1 pt.2 ∧
        opModPrincipal 0 (G' f) pt.1 pt.2 = opModPrincipal 0 (G f) pt.1 pt.2 ∧
        opModPrincipal 0 (G' f) pt.1 pt.2 =
          h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 f pt.1 pt.2) ∧
      (∀ m d P f, f1ZIsAnalytic m X P → opModIsAnalytic d WZ f →
        let A := kQ μ₀ P
        let x := O.modAct 0 i P f
        let u := O.modAct 0 i P (G' f)
        f1ZIsAnalytic m TZ A ∧ opModIsAnalytic (m+d) WZ x ∧
        opModEqOn WZ (F' x) (opStdModAct m d A (F' f)) ∧
        opModEqOn WZ (G' (opStdModAct m d A (F' f))) x ∧
        opModEqOn WZ (F' u) (opStdModAct m d A f) ∧
        opModEqOn WZ (G' (opStdModAct m d A f)) u) ∧
      ∀ (Δ : Set E') (m d : ℤ) (P : E' → F1ZSym) (v : E' → OpModSec),
        let A := fun ν => kQ ν (P ν)
        let model := fun ν => opStdModAct m d (A ν) (v ν)
        let germ := fun ν => h4GermStdModAct (A ν) (v ν)
        let agrees := fun u : E' → OpModSec => ∀ ν ∈ Δ, opModEqOn WZ (u ν) (model ν)
        let regular := fun u : E' → OpModSec =>
          h4JointModuleFamilyV1 Δ Z (m+d) u ∧
          ∀ (l : ℤ) (n : ℕ) (x : E' × H3ModPt), x ∈ Δ ×ˢ h3ConeDom Z →
            h5JetEq n x (fun y => u y.1 l (y.2.1 0,y.2.1 1) y.2.2)
              (fun y => model y.1 l (y.2.1 0,y.2.1 1) y.2.2)
        IsOpen Δ → μ₀ ∈ Δ → Δ ⊆ B' → (∀ ν ∈ Δ, MapsTo (ψ ν) TZ X) →
        f4FamilyIsAnalytic m Δ X P → h4JointModuleFamilyV1 Δ Z d v →
        f4FamilyIsAnalytic m Δ TZ A ∧ h4JointModuleFamilyV1 Δ Z (m+d) model ∧
        agrees germ ∧ regular germ ∧ (∀ u, agrees u → regular u) ∧
        let x := O.modAct 0 i (P μ₀) (G' (v μ₀))
        opModEqOn WZ (F' x) (model μ₀) ∧ opModEqOn WZ (G' (model μ₀)) x := by
  intro Z s t X WZ TZ oz zs hs ls ht lt ox cx xs maps
  have old := hc.2.2.2.2.2.2.2.2.2.2.2.2 Z oz (zs.trans vs)
  have now := ch.2.2.2.2.2.2.2.2.2.2.2.2 Z oz zs
  have cone := gaCone ho ch zs
  rw [cone] at old now
  have ot : IsOpen TZ := h3Tube_open oz s t
  have ct : f1IsConic TZ := h3Tube_conic Z s t
  have ts := tubeMono zs ls lt
  have ow : IsOpen WZ := h1SymbolCone_open oz
  have lift : OpModDomLiftsInto O 0 i X WZ := by
    have mem : WZ ⊆ O.modDom 0 i := by
      intro pt hp
      change pt ∈ h1SymbolCone Z at hp
      rw [← cone] at hp
      exact hp.1
    refine ⟨ox,cx,xs.trans ns,ow,h1SymbolCone_conic,mem,?_⟩
    intro pt hpt
    have axis : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈ TZ :=
      h3Tube_lam0_mem hpt.1 hs ht one_ne_zero
    obtain ⟨r,hr,he⟩ := ch.2.2.2.2.2.2.2.2.2.2.1 _ ⟨ts axis,rfl,rfl,rfl,one_ne_zero⟩
    have hx := maps axis
    rw [he] at hx
    have hy := cx _ hx (pt.2 / r) (div_ne_zero hpt.2 hr)
    rw [contactToPhase_scale _ _ _ hr] at hy
    exact ⟨((ho.2.1 _ _ _).mp (mem hpt)).2,hy⟩
  have useAct := now.2.2.2.2.2 X s t hs ls ht lt ox cx (xs.trans ns) maps
  have sheaf := ch.2.2.2.2.2.2.2.2.2.2.2.1 X TZ ox cx (xs.trans ns) ot ct ts maps
  have act := ho.2.2.2.2.2.1 i X WZ
  have law := alg.2.2.1 TZ WZ ot ct ow h1SymbolCone_conic
    (fun _ hx => ⟨hx.2,hx.1,by simpa using hs,by simpa using ht,by simpa using ht⟩)
  have point :
      ∀ m d P f, f1ZIsAnalytic m X P → opModIsAnalytic d WZ f →
          let A := kQ μ₀ P
          let x := O.modAct 0 i P f
          let u := O.modAct 0 i P (G' f)
          f1ZIsAnalytic m TZ A ∧ opModIsAnalytic (m+d) WZ x ∧
          opModEqOn WZ (F' x) (opStdModAct m d A (F' f)) ∧
          opModEqOn WZ (G' (opStdModAct m d A (F' f))) x ∧
          opModEqOn WZ (F' u) (opStdModAct m d A f) ∧
          opModEqOn WZ (G' (opStdModAct m d A f)) u := by
    intro m d P f hp hf A₀ x u
    have ha : f1ZIsAnalytic m TZ A₀ := (sheaf.2.2.2.2.1 m P hp).1
    have hx := act m d P f lift hp hf
    have hg := (now.2.2.2.1 _ _ hf).2
    have hu := act m d P _ lift hp hg
    have back (z y : OpModSec) (hz : opModIsAnalytic (m+d) WZ z)
        (he : opModEqOn WZ (F' z) y) : opModEqOn WZ (G' y) z := by
      have hfz := (now.2.2.2.1 _ _ hz).1
      have eq := (now.1 _ _ _ hfz (h4c2_opModIsAnalytic_congr hfz he) he).2
      exact fun n pt hpt => (eq n pt hpt).symm.trans ((now.2.2.2.2.1 _ _ hz).1 n pt hpt)
    have ex := useAct m d P f hp hf
    have hfg := (now.2.2.2.1 _ _ hg).1
    have ge := law.1 m d A₀ A₀ _ f ha ha hfg hf (fun _ _ _ => rfl) (now.2.2.2.2.1 _ _ hf).2
    have eg := alg.1.2.2 Z s t WZ m d A₀ _ oz hs ht ow (fun _ ht => ⟨ht.2,ht.1⟩) ha hfg
    have ef := alg.1.2.2 Z s t WZ m d A₀ f oz hs ht ow (fun _ ht => ⟨ht.2,ht.1⟩) ha hf
    have eu : opModEqOn WZ (F' u) (opStdModAct m d A₀ f) := fun n q hq =>
      (useAct m d P _ hp hg n q hq).trans ((eg n q hq).symm.trans
        ((ge n q hq).trans (ef n q hq)))
    exact ⟨ha,hx,ex,back x _ hx ex,eu,back u _ hu eu⟩
  refine ⟨lift,?_,?_,point,?_⟩
  · intro d f hf
    exact ⟨(now.2.2.2.1 _ _ hf).1,(now.2.2.2.1 _ _ hf).2,now.2.2.2.2.1 _ _ hf⟩
  · intro f hf pt hp
    have hpt : pt ∈ h1SymbolCone V := ⟨vs (zs hp.1),hp.2⟩
    have cg (u) (hu : opModIsAnalytic 0 WZ u) :
        opModPrincipal 0 u pt.1 pt.2 =
          h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F u) pt.1 pt.2 :=
      coeff pt hpt ⟨X,WZ,lift,hp,⟨u,hu⟩⟩
    have hg := (now.2.2.2.1 _ _ hf).2
    have en := (cg _ hg).trans (congrArg (h (h1ProjectiveAngleV1 pt) * ·)
      ((same Z oz zs _ hg pt hp).symm.trans ((now.2.2.2.2.1 _ _ hf).2 0 pt hp)))
    have eo := (cg _ (old.2.2.2.1 _ _ hf).2).trans
      (congrArg (h (h1ProjectiveAngleV1 pt) * ·) ((old.2.2.2.2.1 _ _ hf).2 0 pt hp))
    exact ⟨same Z oz zs f hf pt hp,en.trans eo.symm,en⟩
  · intro Δ m d P v A₀ model germ agrees regular oΔ hμ ds into hp hv
    have family : f4FamilyIsAnalytic m Δ TZ A₀ :=
      edge.transport Δ X TZ oΔ ds ox cx xs ot ct ts into m P hp
    obtain ⟨hm,eg,hg,all⟩ := joint Δ Z s t m d A₀ v oz hs ht family hv
    have result := point m d _ _ (pointwise hp hμ) (hv.1 _ hμ)
    exact ⟨family,hm,eg,hg,all,result.2.2.2.2⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
/-- Use the atlas identity at zero supplied by the same two
refinements as the selected legs. Quantize the chart for this
ancestor and change the old frame on its actual image. -/
theorem S_9_12_generated_module_action_v1_projective_v1_v2
    (readings : T_9_12_generated_alpha_reading_v1_projective_v1)
    (charts : T_9_12_generated_axis_chart_v1_projective_v1)
    (tube : T_9_12_generated_standard_tube_v1)
    (joint : T_9_12_joint_standard_action_v1)
    (alg : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_9_12_generated_module_action_v1_projective_v1 := by
  intro P src Can β hOld hShared k a ha u v pick B D Ω E M sector U A Φ Ψ H b φ G C f
  obtain ⟨hΩ,hKept,hμ,hTriple,hAt⟩ := readings src Can β hOld hShared a ha u v
  refine ⟨hΩ,hKept,hμ,hTriple,?_⟩
  intro p hp out O R S Y μ Λ E' μ₀ y Z₀ J L d lift laws
  obtain ⟨metric,C₀,n,C₁,ref,ref',patch,frame,data⟩ := hAt p hp
  refine ⟨metric,C₀,n,C₁,ref,ref',patch,frame,?_⟩
  intro r op pair leg
  obtain ⟨hC₀,hC₁,hSky,hRef,hRef',hIXV,hStd,hLine,hRoot,hPatch,hFrame,hUS,hOS,h3,h4,
    hTrans,hPhase,hOp,hC,hClock,hAll,hModel,hRead,hCover,hPoint,tail⟩ := data
  refine ⟨hC₀,hC₁,hSky,hRef,hRef',hIXV,hStd,hLine,hRoot,hPatch,hFrame,hUS,hOS,h3,h4,
    hTrans,hPhase,hOp,hC,hClock,hAll,hModel,hRead,hCover,?_,tail⟩
  have hInd : IsIndependentOperatorObjectV2 Λ O := tail.2.2.choose
  have hU := hInd.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,hN,_,hM,_⟩,_⟩ := hInd
  have hO : OpIsLocallyStandardModuleAtV2 O 0 := hM _ (mem_of_mem_nhds hN)
  have fits : ∀ i w, (w,(1 : ℂ)) ∈ O.modDom 0 i →
      AtlasSame S.2.1 S.2.2.1 (r i,y i w)
        (S.2.2.2.2.2.1 0 (O.modPatch i).1 (O.modPatch i).2 w) :=
    fun i w hw => ((hAll.self_of_nhds _ _ w).2.1 i ((hO.2.1 i w 1).mp hw).2).1
  intro i w hw σ
  obtain ⟨V,a₁,b₁,φ₁,A₁,F₁,G₁,K,ch,inv,into,sv,hg,hfg,an,nz,coeff,scalar,act,matchFrame⟩ :=
    hPoint i w hw
  refine ⟨V,a₁,b₁,φ₁,A₁,F₁,G₁,K,?_⟩
  intro g h
  refine ⟨ch,inv,into,sv,hg,hfg,an,nz,coeff,scalar,act,matchFrame,?_⟩
  intro q₀ valid
  obtain ⟨existsValid,chart⟩ := (charts src a ha u v p hp).2 r fits i w hw
  refine ⟨existsValid,?_⟩
  intro I z hz τ K₀ Φ₀ Φ₁ c ψ ξ
  obtain ⟨angle,axis,atW,B₀,r₀,oB,mB,hr,af,ag,ac,ne,contact,left,right,sub,_,_,near⟩ :=
    chart I z hz
  have axisRead : ∀ᶠ q in 𝓝 q₀, Φ₀ μ₀ (Z₀ q) = y i (q 0,q 1) := by
    filter_upwards [near] with q hq
    exact hq.2.2.2.2.2.2.1
  have height : ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (y i w) t ∈ O.UOp i := by
    obtain ⟨_,_,_,_,_,_,_,_,scales⟩ := near.self_of_nhds
    exact fun t ht => (scales t ht).2.1
  obtain ⟨B',ρ,a',b',N,L',W,kQ,kInv,oB',mB',sb,hρ,vo,vc,vq,vs,ha',hb',ns,
    edge,aps,axi,rr,tr,centres,read,oldAxis,fibre⟩ :=
    tube O 0 i w V B₀ μ₀ r₀ Φ₀ Φ₁ c oB mB hr af ag ac ne contact left right
      (hU i).1 (hU i).2 ch.1 ch.2.2.1 axisRead height
  refine ⟨angle,axis,atW,B',ρ,a',b',N,L',W,kQ,kInv,?_⟩
  intro V' T
  refine ⟨oB',mB',sb.trans sub,hρ,vo,vc,vq,vs,ha',hb',ns,edge,aps,axi,rr,tr,
    centres,read,?_,?_⟩
  · intro ν hν
    obtain ⟨_,_,_,he,_,K',eqi,equ,lk,kn,_,op',eqo⟩ := fibre ν hν
    exact ⟨he,K',eqi,equ,lk,kn,op',eqo⟩
  · obtain ⟨an',hom,symp,_,sheaf,K',_,_,_,_,kd,op',_⟩ := fibre μ₀ mB'
    obtain ⟨F',G',ch',same⟩ :=
      matchFrame V' a' b' (ψ μ₀) (kQ μ₀) K' vo vc vq vs ha' hb' kd an' hom symp oldAxis sheaf op'
    exact ⟨F',G',ch',same,gaLaws joint alg hO ch coeff vs ns edge.fwd ch' same⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
