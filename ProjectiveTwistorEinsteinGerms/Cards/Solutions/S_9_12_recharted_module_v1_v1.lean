module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
  {Y I N : Set F1PhasePt} {Z : Set ((ℂ × ℂ) × ℂ)}

private lemma rm912_chain {v w u : OpModSec} (h : opModEqOn Z v w) (g : opModEqOn Z w u) :
    opModEqOn Z v u :=
  fun d q hq => (h d q hq).trans (g d q hq)

private lemma rm912_restrict {m : ℤ} {P : F1ZSym}
    (h : f1ZIsAnalytic m Y P) (o : IsOpen I) (c : f1IsConic I) (s : I ⊆ Y) :
    f1ZIsAnalytic m I P :=
  ⟨fun d hd q hq => h.1 d hd q (s hq), o, c,
    fun r => ⟨fun q hq => (h.2.2.2.1 r).1 q (s hq),
      fun q hq => (h.2.2.2.1 r).2 q (s hq)⟩,
    fun K hk hki => h.2.2.2.2 K hk (hki.trans s)⟩

private lemma rm912_unit {A : F1ZSym → F1ZSym} {G : F1PhasePt → F1PhasePt}
    (hA : f1IsLocalOpMap N I A (fun f q => f (G q))) (maps : MapsTo G I N)
    {P : F1ZSym} (hp : f1ZIsAnalytic 0 N P) (hu : f1FirstUnitClass N P) :
    f1FirstUnitClass I (A P) :=
  let h := hA.2.2.2.2.1 0 P hp
  ⟨h.1.1, fun q hq => (h.2 q hq).trans (hu.2 _ (maps hq))⟩

-- The zero summand is used in the balancing relation in the original
-- presentation of the degree-zero fibre.
private lemma rm912_zero (v : H1SymbolSection Z) :
    opModIsAnalytic 0 Z (fun _ _ _ => 0) := by
  have h := v.property.2
  refine ⟨fun _ _ _ _ => rfl, h.1, h.2.1, h.2.2.1, fun r => ⟨?_,?_⟩,?_⟩
  · exact fun _ _ => analyticAt_const
  · intro q hq c hc
    exact (mul_zero (c ^ ((0 : ℤ) - r))).symm
  · intro K _ _
    refine ⟨0,1, le_rfl, zero_lt_one, fun r _ _ => ?_⟩
    change ‖(0 : ℂ)‖ ≤ (0 : ℝ) * 1 ^ r * (r.factorial : ℝ)
    simp

private lemma rm912_germ (L : OpModDomLiftsInto O x i I Z)
    {P : F1ZSym} (hp : f1ZIsAnalytic 0 I P) (hu : f1FirstUnitClass I P)
    (v : H1SymbolSection Z) (hv : opModIsAnalytic 0 Z (O.modAct x i P v.val))
    (z : (ℂ × ℂ) × ℂ) (hz : z ∈ Z) :
    (Quot.mk _ ⟨I,Z,L,hz,⟨O.modAct x i P v.val,hv⟩⟩ : H1RootGermV1 O x i z) =
      Quot.mk _ ⟨I,Z,L,hz,v⟩ := by
  let w : H1SymbolSection Z := ⟨fun _ _ _ => 0, rm912_zero v⟩
  have e : f1Principal 0 P (h1SymbolSkyLift O x i z) = 1 :=
    hu.2 _ (L.2.2.2.2.2.2 z hz).2
  apply Quot.sound
  refine ⟨I,Z,L,hz,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,
    ⟨O.modAct x i P v.val,hv⟩,v,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  apply Quot.sound
  refine .balance P hp v w ?_ ?_
  · exact fun d t _ => (zero_add (O.modAct x i P v.val d t.1 t.2)).symm
  · intro d t _
    change v.val d t.1 t.2 = 0 + f1Principal 0 P (h1SymbolSkyLift O x i z) * v.val d t.1 t.2
    rw [e, one_mul, zero_add]

-- For every operation on symbols, both representatives in the
-- congruence test have the very same verified analytic order.
private lemma rm912_action (alg : T_f_1_local_model_v1)
    (law : OpIsLocallyStandardModuleAtV2 O x) (L : OpModDomLiftsInto O x i I Z)
    {A : F1ZSym → F1ZSym} {G : F1PhasePt → F1PhasePt}
    (on' : IsOpen N) (cn : f1IsConic N) (maps : MapsTo G I N)
    (hA : f1IsLocalOpMap N I A (fun f q => f (G q))) :
    h912RechartedModuleV1 O x i A I N Z := by
  have closure := alg.2.2.2.2.2.2.2.2.2.2.1
  have one := closure.2.1
  have add := closure.2.2.2.1
  have smul := closure.2.2.2.2.1
  have mul := closure.2.2.2.2.2.2.2.1
  obtain ⟨eq, filt, unit, prod, plusOp, scaleOp, plusSec, scaleSec, principal, _⟩ :=
    law.2.2.2.2
  have an {m : ℤ} {P : F1ZSym} (h : f1ZIsAnalytic m N P) : f1ZIsAnalytic m I (A P) :=
    (hA.2.2.2.2.1 m P h).1
  have changeOp {m d : ℤ} {P Q : F1ZSym} {v : OpModSec}
      (hp : f1ZIsAnalytic m I P) (hq : f1ZIsAnalytic m I Q)
      (hv : opModIsAnalytic d Z v) (e : f1ZEqOn I P Q) :
      opModEqOn Z (O.modAct x i P v) (O.modAct x i Q v) :=
    eq i I Z m d P Q v v L hp hq hv hv e (fun _ _ _ => rfl)
  refine ⟨L, on', cn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m d P Q v w hp hq hv hw e f
    exact eq i I Z m d _ _ v w L (an hp) (an hq) hv hw (hA.1 P Q e) f
  · intro m d P v hp hv
    exact filt i I Z m d _ v L (an hp) hv
  · intro d v hv
    exact rm912_chain (changeOp (an (one N on' cn)) (one I L.1 L.2.1) hv hA.2.1)
      (unit i I Z d v L hv)
  · intro m n d P Q v hp hq hv
    exact rm912_chain (changeOp (an (mul N m n P Q hp hq))
      (mul I m n _ _ (an hp) (an hq)) hv (hA.2.2.2.2.2.1 m n P Q hp hq))
      (prod i I Z m n d _ _ v L (an hp) (an hq) hv)
  · intro m d P Q v hp hq hv
    exact rm912_chain (changeOp (an (add N m P Q hp hq))
      (add I m _ _ (an hp) (an hq)) hv (hA.2.2.1 P Q))
      (plusOp i I Z m d _ _ v L (an hp) (an hq) hv)
  · intro m d c P v hp hv
    exact rm912_chain (changeOp (an (smul N m c P hp))
      (smul I m c _ (an hp)) hv (hA.2.2.2.1 c P))
      (scaleOp i I Z m d c _ v L (an hp) hv)
  · intro m d P v w hp hv hw
    exact plusSec i I Z m d _ v w L (an hp) hv hw
  · intro m d c P v hp hv
    exact scaleSec i I Z m d c _ v L (an hp) hv
  · intro P v hp hu hv
    exact principal i I Z _ v L (an hp) (rm912_unit hA maps hp hu) hv
  · intro P hp hu v
    have hv : opModIsAnalytic 0 Z (O.modAct x i (A P) v.val) := by
      simpa only [add_zero] using filt i I Z 0 0 _ v.val L (an hp) v.property
    exact ⟨hv,rm912_germ L (an hp) (rm912_unit hA maps hp hu) v hv⟩

-- The comparison from the old chart needs cancellation only on I.
-- The symbol is available on Y, and its image only needs to be read on N.
private lemma rm912_cancel (law : OpIsLocallyStandardModuleAtV2 O x)
    {B : Set E} {S U V W : Set F1PhasePt}
    {G Ψ : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    (edge : h912InverseEdgeV1 B S U V W G Ψ A k) {p : E} (hp : p ∈ B)
    (oy : IsOpen Y) (cy : f1IsConic Y) (yu : Y ⊆ U)
    (on' : IsOpen N) (cn : f1IsConic N) (nv : N ⊆ V)
    (L : OpModDomLiftsInto O x i I Z) (iw : I ⊆ W) (iy : I ⊆ Y)
    (ny : MapsTo (Ψ p) N Y) (inew : MapsTo (G p) I N)
    {m d : ℤ} {P : F1ZSym} {v : OpModSec}
    (hP : f1ZIsAnalytic m Y P) (hv : opModIsAnalytic d Z v) :
    f1ZIsAnalytic m N (k p P) ∧
      opModEqOn Z (O.modAct x i P v) (h912RechartActV1 O x i (A p) (k p P) v) := by
  have hK := edge.rev.sheaf p hp Y N oy cy yu on' cn nv ny
  have hA := edge.fwd.sheaf p hp N I on' cn (nv.trans edge.revSub)
    L.1 L.2.1 (iw.trans edge.innerSub) inew
  have hkp := (hK.2.2.2.2.1 m P hP).1
  have he := edge.cancelTgt p hp Y N I oy cy yu on' cn nv L.1 L.2.1 iw iy ny inew m P hP
  exact ⟨hkp,law.2.2.2.2.1 i I Z m d P _ v v L (rm912_restrict hP L.1 L.2.1 iy)
    (hA.2.2.2.2.1 m _ hkp).1 hv hv (fun r q hq => (he r q hq).symm) (fun _ _ _ => rfl)⟩

set_option maxHeartbeats 550000 in
/-- Apply the local symbol map to the original action. For the third
equation use the unit law on the image of the very same transition.
Cancel at the last chart to transport its semilinearity and the old
triple equation. -/
theorem S_9_12_recharted_module_v1_v1
    (alg : T_f_1_local_model_v1) : T_9_12_recharted_module_v1 := by
  intro E ι _ _ Q p x i O F law
  have action := law.2.2.2.2
  have desc := action.2.2.2.2.2.2.2.2.2.2
  have roots := desc.2.2.2.2.2
  constructor
  · refine ⟨fun _ => rfl, fun _ => rfl, rfl,
      ⟨fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => rfl⟩,fun _ _ _ => one_ne_zero,
        fun _ _ _ _ => (one_mul _).trans (mul_one _).symm⟩,
      one_mul _, roots.2.1 i, ?_⟩
    intro j z hz σ τ
    exact ⟨roots.1 i j z.1 z.2 hz,roots.2.2 i j z hz⟩
  intro Bi Si Ui Vi Wi Gi Ψi Ai ki act hi hpi
  refine ⟨?_,?_,?_⟩
  · intro I N Z L iu on' cn ns maps
    have hA := hi.fwd.sheaf p hpi N I on' cn ns L.1 L.2.1 iu maps
    have md := rm912_action alg law L on' cn maps hA
    refine ⟨md,fun _ _ _ _ _ _ _ _ _ => rfl,?_⟩
    intro v z hz L' read vec P hP hu
    obtain ⟨hv,he⟩ := md.germ P hP hu v
    refine ⟨hv,?_⟩
    exact congrArg₂ (· * ·) (congrArg read (he z hz)) (one_mul vec)
  · intro Y N I Z oy cy yu on' cn nv L iw iy ny inew
    constructor
    · intro m d P v hP hv
      exact rm912_cancel law hi hpi oy cy yu on' cn nv L iw iy ny inew hP hv
    intro Λ obj j l Zl sub pair lj triple C
    have orig := obj.1.2.2.2.2.2.2.2.1 i j l
    have hC := rm912_restrict orig.1 oy cy sub
    have hU : f1FirstUnitClass Y C := ⟨hC.1,fun q hq => orig.2.1.2 q (sub hq)⟩
    have hk := hi.rev.sheaf p hpi Y N oy cy yu on' cn nv ny
    refine ⟨(hk.2.2.2.2.1 0 C hC).1,rm912_unit hk ny hC hU,?_⟩
    intro d v hv w u
    have hw := (desc.1 i l Zl Z pair).2.2.2 d v hv
    have ht := desc.2.2.2.2.1 i j l Zl Z ⟨pair.1,pair.2.1⟩
      (fun _ hz => ⟨lj hz,pair.2.2.1 hz⟩) ⟨pair.2.2.2.1,pair.2.2.2.2.1⟩
      triple pair.2.2.2.2.2.2 d v hv
    have he := (rm912_cancel law hi hpi oy cy yu on' cn nv L iw iy ny inew hC hw).2
    exact ⟨ht,he,rm912_chain ht he⟩
  · intro j Ω X J M T N Gj Ψj Aj kj Φ φ tr a edge hp
      Y J' T' N' I Zi Zj oy cy ym yu ot ct tt tv on' cn nn
      pair Li iw iy io Lj jj it' ty yj jn
    have hA := hi.fwd.sheaf p hpi T' I ot ct (tv.trans hi.revSub)
      Li.1 Li.2.1 (iw.trans hi.innerSub) it'
    have hB := edge.backJ.sheaf p hp N' J' on' cn nn Lj.1 Lj.2.1 jj jn
    have mi := rm912_action alg law Li ot ct it' hA
    have mj := rm912_action alg law Lj on' cn jn hB
    refine ⟨mi,mj,?_⟩
    intro d v hv
    have hw := (desc.1 i j Zj Zi pair).2.2.2 d v hv
    refine ⟨hw,fun r z hz => (mi.one d (tr v) hw r z hz).symm,?_⟩
    intro m P hP
    have hBP := (hB.2.2.2.2.1 m P hP).1
    have old := edge.old.sheaf p hp J' Y Lj.1 Lj.2.1 jj oy cy ym yj
    have hx := (old.2.2.2.2.1 m _ hBP).1
    have semi := desc.2.2.1 i j J' I Zj Zi pair Lj Li io
      (fun _ hq => yj (iy hq)) m d _ v hBP hv
    have he := rm912_cancel law hi hpi oy cy yu ot ct tv Li iw iy ty it' hx hw
    exact ⟨he.1,semi,rm912_chain semi he.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end

