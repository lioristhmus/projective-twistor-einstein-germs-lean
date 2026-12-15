module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_recovery_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_inverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

private lemma tubeOpen {V : Set H3ModQ} (hV : IsOpen V) (z t : ℝ) :
    IsOpen (h3Tube V z t) := by
  have h1 : IsOpen {p : F1PhasePt | p.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {p : F1PhasePt | h3BaseQ p ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {p : F1PhasePt | ‖p.1 0‖ < z} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hr (a : Fin 3) : IsOpen {p : F1PhasePt | p.2 0 ≠ 0 ∧ ‖p.2 a / p.2 0‖ < t} :=
    ((((continuous_apply a).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V z t = ({p | p.2 0 ≠ 0} ∩ {p | h3BaseQ p ∈ V}) ∩
      ({p | ‖p.1 0‖ < z} ∩ ({p | p.2 0 ≠ 0 ∧ ‖p.2 1 / p.2 0‖ < t} ∩
        {p | p.2 0 ≠ 0 ∧ ‖p.2 2 / p.2 0‖ < t})) := by
    ext p; simp [h3Tube]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter ((hr 1).inter (hr 2)))

private lemma tubeConic (V : Set H3ModQ) (z t : ℝ) : f1IsConic (h3Tube V z t) :=
  fun _ hp c hc =>
    ⟨mul_ne_zero hc hp.1, hp.2.1, hp.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.2⟩

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]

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

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private theorem opMod_smul_analytic_on_initial_cone {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩


private theorem move_scale (U : Set F1PhasePt) (hc : f1IsConic U)
    {y : P9Pt} {s : ℂ} (hs : s ≠ 0) (h : f1ContactToPhase y s ∈ U)
    {t : ℂ} (ht : t ≠ 0) : f1ContactToPhase y t ∈ U := by
  have hh := hc _ h (t / s) (div_ne_zero ht hs)
  rw [h4c2_f1ContactToPhase_smul,div_mul_cancel₀ _ hs] at hh
  exact hh


private theorem liftDom {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {p : D × MPt} {i : ι}
    {a : H3JointVertexV5 (D × MPt)} (ha : H3VertexRealizesV5 O i a) (hp : p ∈ a.W)
    (hStd : OpIsLocallyStandardModuleAtV2 (O p.1) p.2)
    {V : Set H3ModQ} {X : Set F1PhasePt} {z t : ℝ}
    (o : IsOpen V) (s : V ⊆ a.V) (ox : IsOpen X) (cx : f1IsConic X)
    (sx : X ⊆ (O p.1).UOp i) (hz : 0 < z) (ht : 0 < t)
    (maps : MapsTo (a.f p) (h3Tube V z t) X) :
    OpModDomLiftsInto (O p.1) p.2 i X (h1SymbolCone V) := by
  refine ⟨ox,cx,sx,coneOpen o,coneStable V,?_,?_⟩
  · intro y hy
    exact (hStd.2.1 i y.1 y.2).mpr ⟨hy.2,(ha.axis p hp _ (s hy.1) y.2 hy.2).1⟩
  intro y hy
  obtain ⟨h,u,hu,e⟩ := ha.axis p hp _ (s hy.1) 1 one_ne_zero
  have m := maps (chosen_axis_mem hy.1 hz ht one_ne_zero).1
  erw [e] at m
  exact ⟨h,move_scale X cx hu m hy.2⟩

private theorem wholeCone {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {p : D × MPt} {i : ι}
    {a : H3JointVertexV5 (D × MPt)} (ha : H3VertexRealizesV5 O i a) (hp : p ∈ a.W)
    (hStd : OpIsLocallyStandardModuleAtV2 (O p.1) p.2)
    {V : Set H3ModQ} (s : V ⊆ a.V) :
    {pt ∈ (O p.1).modDom p.2 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ V} = h1SymbolCone V := by
  ext y
  exact ⟨fun hy => ⟨hy.2,((hStd.2.1 i y.1 y.2).mp hy.1).1⟩,fun hy =>
    ⟨(hStd.2.1 i y.1 y.2).mpr ⟨hy.2,(ha.axis p hp _ (s hy.1) y.2 hy.2).1⟩,hy.1⟩⟩

private theorem recovery (inv : T_h_3_realized_inverse_v5)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (germ : T_h_1_chosen_straightening_germ_model_v1)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {p : D × MPt} {i : ι}
    {a : H3JointVertexV5 (D × MPt)} {A : H3FibreWindowV5} {c : ℂ}
    (hStd : OpIsLocallyStandardModuleAtV2 (O p.1) p.2)
    (H : H3FibreWindowFitsV5 O p i a A) (hc : c ≠ 0) :
    H3OriginRecoveryV6 O p i a A c := by
  obtain ⟨ha,hp,hV,hz,ht,hA⟩ := H
  obtain ⟨o,_,_,hr,_,_,_,_,_,_,_,sh,act⟩ := id hA
  let F := fun v => opModSmul c (A.read v)
  let G := fun v => opModSmul c⁻¹ (A.back v)
  constructor
  · obtain ⟨S,s,_,_,_,su,_⟩ := inv O i a ha p hp A.V A.r A.r o hV hr hz hr ht
    have lift := liftDom ha hp hStd o hV S.open_U S.conic_U su hr hr S.into_U
    intro pt hpt
    obtain ⟨e,he⟩ := germ _ _ _ _ _ _ _ _ hStd hA S s lift pt hpt
    let mul : ℂ ≃ ℂ :=
      ⟨fun x => c * x,fun x => c⁻¹ * x,fun x => inv_mul_cancel_left₀ hc x,
        fun x => mul_inv_cancel_left₀ hc x⟩
    exact ⟨e.trans mul,fun v => congrArg (c * ·) (he v)⟩
  intro V ov sv W
  have law := act V ov sv
  rw [wholeCone ha hp hStd (sv.trans hV)] at law
  obtain ⟨cong,add,smul,an,cancel,sem⟩ := law
  have fa (d : ℤ) v (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (F v) :=
    opMod_smul_analytic_on_initial_cone _ (an d v hv).1
  have ga (d : ℤ) v (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (G v) :=
    opMod_smul_analytic_on_initial_cone _ (an d v hv).2
  have gf (d : ℤ) v (hv : opModIsAnalytic d W v) : opModEqOn W (G (F v)) v := by
    intro k y hy
    have e := (smul d c _ (an d v hv).1).2 k y hy
    exact (congrArg (c⁻¹ * ·) e).trans ((inv_mul_cancel_left₀ hc _).trans ((cancel d v hv).1 k y hy))
  have fg (d : ℤ) v (hv : opModIsAnalytic d W v) : opModEqOn W (F (G v)) v := by
    intro k y hy
    have e := (smul d c⁻¹ _ (an d v hv).2).1 k y hy
    exact (congrArg (c * ·) e).trans ((mul_inv_cancel_left₀ hc _).trans ((cancel d v hv).2 k y hy))
  refine ⟨fun d v hv => ⟨fa d v hv,ga d v hv,gf d v hv,fg d v hv⟩,?_⟩
  intro X z t ox cx sx pz lz pt lt maps
  have lift := liftDom ha hp hStd ov (sv.trans hV) ox cx sx pz pt maps
  have ot := tubeOpen ov z t
  have ct := tubeConic V z t
  have sh' := sh X (h3Tube V z t) ox cx sx ot ct (monoTube sv lz lt) maps
  obtain ⟨agree,analytic,_,_,_,_,_,scal,_⟩ :=
    base.2.2.1 _ _ ot ct (coneOpen ov) (coneStable V) (coneLift pz pt)
  have step (m d : ℤ) P v (hP : f1ZIsAnalytic m X P) (hv : opModIsAnalytic d W v) :
      opModEqOn W (F ((O p.1).modAct p.2 i P v)) (h3OriginActionV6 a p P (F v)) := by
    have hp' := (sh'.2.2.2.2.1 _ _ hP).1
    have hv' := (an d v hv).1
    have e := sem X z t pz lz pt lt ox cx sx maps m d P v hP hv
    have g := base.1.2.2 V z t W m d _ _ ov pz pt (coneOpen ov) (fun _ h => ⟨h.2,h.1⟩) hp' hv'
    exact fun k y hy => (congrArg (c * ·) ((e k y hy).trans (g k y hy).symm)).trans
      (scal _ _ c _ _ hp' hv' k y hy).symm
  have sameG (d : ℤ) v w (hv : opModIsAnalytic d W v) (hw : opModIsAnalytic d W w)
      (e : opModEqOn W v w) : opModEqOn W (G v) (G w) :=
    fun k y hy => congrArg (c⁻¹ * ·) ((cong d v w hv hw e).2 k y hy)
  refine ⟨lift,⟨?_,?_,?_,fa,step⟩,⟨sameG,?_,?_,ga,?_⟩⟩
  · exact fun d v w hv hw e k y hy => congrArg (c * ·) ((cong d v w hv hw e).1 k y hy)
  · intro d v w hv hw k y hy
    exact (congrArg (c * ·) ((add d v w hv hw).1 k y hy)).trans (mul_add _ _ _)
  · intro d b v hv k y hy
    exact (congrArg (c * ·) ((smul d b v hv).1 k y hy)).trans (mul_left_comm _ _ _)
  · intro d v w hv hw k y hy
    exact (congrArg (c⁻¹ * ·) ((add d v w hv hw).2 k y hy)).trans (mul_add _ _ _)
  · intro d b v hv k y hy
    exact (congrArg (c⁻¹ * ·) ((smul d b v hv).2 k y hy)).trans (mul_left_comm _ _ _)
  intro m d P v hP hv
  have hp' := (sh'.2.2.2.2.1 _ _ hP).1
  have hw := hStd.2.2.2.2.2.1 i X W m d _ _ lift hP (ga d v hv)
  have e := agree m d _ _ _ _ hp' hp' (fa d _ (ga d v hv)) hv
    (fun _ _ _ => rfl) (fg d v hv)
  have eq := sameG _ _ _ (fa _ _ hw) (analytic _ _ _ _ hp' hv)
    (fun k y hy => (step m d P _ hP (ga d v hv) k y hy).trans (e k y hy))
  exact fun k y hy => (eq k y hy).symm.trans (gf _ _ hw k y hy)

/-- Read the same representatives as in the marked comparison. For the
first square test it on B.read v, and for the inverse on the rescaled
section b⁻¹ v. No descent map is reselected. -/
theorem S_h_3_origin_recovery_v6_v1
    (inv : T_h_3_realized_inverse_v5)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (germ : T_h_1_chosen_straightening_germ_model_v1) :
    T_h_3_origin_recovery_v6 := by
  intro D ι _ _ O p Y std i a A c ha hc
  have h := recovery inv base germ std ha hc
  refine ⟨h,?_⟩
  intro j a' B b hb hn Q X V Wi Wj ox sx ov sv pair anQ eq d v hv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,tau,_⟩ := id std
  obtain ⟨same,_,_,an⟩ := tau i j Wj Wi pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,readA⟩ := ha.2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,readB⟩ := hb.2.2.2.2.2
  have la := readA X ox sx
  have lb := readB V ov sv
  rw [wholeCone ha.1 ha.2.1 std (sx.trans ha.2.2.1)] at la
  rw [wholeCone hb.1 hb.2.1 std (sv.trans hb.2.2.1)] at lb
  obtain ⟨ea,_,_,_,_,_⟩ := la
  obtain ⟨_,_,sc,ab,cb,_⟩ := lb
  constructor
  · have mv := (ab d v hv).1
    have mv' := (ab d _ mv).2
    have m := same d _ _ mv' hv (cb d v hv).1
    have e := (ea d _ _ (an d _ mv') (an d _ hv) m).1
    exact fun k y hy => (congrArg (c * ·) (e k y hy).symm).trans (eq d _ mv k y hy)
  let w := opModSmul b⁻¹ v
  have hw : opModIsAnalytic d Wj w := opMod_smul_analytic_on_initial_cone _ hv
  have ew : opModSmul b w = v := by
    funext k y t
    exact mul_inv_cancel_left₀ hn _
  have e := eq d w hw
  rw [ew] at e
  have w1 := (ab d w hw).2
  have w2 := opMod_smul_analytic_on_initial_cone b⁻¹ (ab d v hv).2
  have e' := same d _ _ w1 w2 (sc d b⁻¹ v hv).2
  obtain ⟨fa,_,cancel,_⟩ := (h.2 X ox sx).1 d _ (an d _ w1)
  have t := (ea d _ _ fa (anQ d v hv) e).2
  exact fun k y hy => (congrArg (c⁻¹ * ·) (t k y hy).symm).trans
    ((cancel k y hy).trans (e' k y hy))

end ProjectiveTwistorEinsteinGerms.Cards
end
