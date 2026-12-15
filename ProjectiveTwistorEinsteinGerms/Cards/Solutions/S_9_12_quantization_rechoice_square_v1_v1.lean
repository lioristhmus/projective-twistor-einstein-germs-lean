module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantization_rechoice_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Restriction and mixed-jet arguments from the proof of the gauged triangle.
private theorem rs912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma rs912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma rs912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rs912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma rs912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma rs912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma rs912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

private lemma rs912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma rs912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(rs912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

-- Only order zero is needed for the uniqueness test. The algebra in
-- H.4c2c is used here with the local F.1 laws on the actual open set.
private lemma rs912_same {W : Set F1PhasePt} (X : F1ZSym) : f1ZEqOn W X X :=
  fun _ _ _ => rfl

private lemma rs912_sym {W : Set F1PhasePt} {X Y : F1ZSym} (e : f1ZEqOn W X Y) :
    f1ZEqOn W Y X := fun d z hz => (e d z hz).symm

private lemma rs912_trans {W : Set F1PhasePt} {X Y Z : F1ZSym}
    (e : f1ZEqOn W X Y) (f : f1ZEqOn W Y Z) : f1ZEqOn W X Z :=
  fun d z hz => (e d z hz).trans (f d z hz)

private lemma rs912_mul (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y : F1ZSym} (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) :
    f1ZIsAnalytic 0 W (f1ZProd 0 0 X Y) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy

private lemma rs912_adj (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X : F1ZSym} (hx : f1ZIsAnalytic 0 W X) :
    f1ZIsAnalytic 0 W (f1ZAdjoint 0 X) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 W 0 X hx

private lemma rs912_cancel (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P)
    (e : f1ZEqOn W (f1ZProd 0 0 X Y) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 X (f1ZProd 0 0 Y P)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have a := laws.2.2.1 W 0 0 0 X Y P hx hy hp
  exact rs912_trans (rs912_sym a) (rs912_trans
    (laws.1 W hx.2.1 0 0 _ _ _ _ e (rs912_same P)) (laws.2.2.2.1 W 0 P hp))

private lemma rs912_ad_congr (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P Q : F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (e : f1ZEqOn W X Y) (f : f1ZEqOn W P Q) :
    f1ZEqOn W (g5Ad X 0 P) (g5Ad Y 0 Q) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have prod := laws.1 W ho 0 0
  exact prod _ _ _ _ (prod _ _ _ _ e f) (laws.2.1 W ho hc 0 _ _ e)

private lemma rs912_ad_pair (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P) :
    f1ZEqOn W (g5Ad X 0 (g5Ad Y 0 P)) (g5Ad (f1ZProd 0 0 X Y) 0 P) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have assoc := laws.2.2.1 W 0 0 0
  have prod := laws.1 W hx.2.1 0 0
  have a := rs912_sym (assoc _ _ _ hx (rs912_mul alg hy hp) (rs912_adj alg hy))
  have b := prod _ _ _ _ (rs912_sym (assoc _ _ _ hx hy hp)) (rs912_same (f1ZAdjoint 0 Y))
  have c := prod _ _ _ _ (rs912_trans a b) (rs912_same (f1ZAdjoint 0 X))
  have d := assoc _ _ _ (rs912_mul alg (rs912_mul alg hx hy) hp) (rs912_adj alg hy) (rs912_adj alg hx)
  have e := laws.2.2.2.2.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy
  exact rs912_trans c (rs912_trans d
    (prod _ _ _ _ (rs912_same (f1ZProd 0 0 (f1ZProd 0 0 X Y) P)) (rs912_sym e)))

private lemma rs912_ad_map (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U P : F1ZSym} (ha : f1IsLocalOpMap I W a F)
    (ho : IsOpen W) (hu : f1ZIsAnalytic 0 I U) (hp : f1ZIsAnalytic 0 I P) :
    f1ZEqOn W (a (g5Ad U 0 P)) (g5Ad (a U) 0 (a P)) := by
  have m := ha.2.2.2.2.2.1 0 0
  exact rs912_trans (m _ _ (rs912_mul alg hu hp) (rs912_adj alg hu))
    (alg.2.2.2.2.2.2.2.2.2.2.2.1 W ho 0 0 _ _ _ _ (m _ _ hu hp) (ha.2.2.2.2.2.2 0 _ hu))

-- H and H' are the two readings of the same old section on i.
-- B and B' are its readings on j. Cancel Pi on the left, so that
-- the old uniqueness test for T sees exactly the original quantizers.
private lemma rs912_test (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {T T' Pi Pj H H' B B' : F1ZSym}
    (ha : f1IsLocalOpMap I W a F)
    (ht : g5IsNormalizedUnitary W T) (ht' : g5IsNormalizedUnitary W T')
    (hi : g5IsNormalizedUnitary W Pi) (hj : g5IsNormalizedUnitary I Pj)
    (hb : f1ZIsAnalytic 0 I B)
    (old : f1ZEqOn W H (g5Ad T 0 (a B))) (new : f1ZEqOn W H' (g5Ad T' 0 (a B')))
    (li : f1ZEqOn W H' (g5Ad Pi 0 H)) (lj : f1ZEqOn I B' (g5Ad Pj 0 B)) :
    f1ZEqOn W H (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 Pi)
      (f1ZProd 0 0 T' (a Pj))) 0 (a B)) := by
  have ho := ht.1.2.1
  have hc := ht.1.2.2.1
  have hp := (ha.2.2.2.2.1 0 _ hb).1
  have hv := (ha.2.2.2.2.1 0 _ hj.1).1
  have e := rs912_trans (ha.1 _ _ lj) (rs912_ad_map alg ha ho hj.1 hb)
  have left := rs912_trans new (rs912_trans (rs912_ad_congr alg ho hc (rs912_same T') e)
    (rs912_ad_pair alg ht'.1 hv hp))
  have right := rs912_trans li (rs912_trans (rs912_ad_congr alg ho hc (rs912_same Pi) old)
    (rs912_ad_pair alg hi.1 ht.1 hp))
  have k := rs912_adj alg hi.1
  have middle := rs912_ad_congr alg ho hc (rs912_same (f1ZAdjoint 0 Pi))
    (rs912_trans (rs912_sym right) left)
  have start := rs912_ad_congr alg ho hc (rs912_sym (rs912_cancel alg k hi.1 ht.1 hi.2.2.1))
    (rs912_same (a B))
  exact rs912_trans old (rs912_trans start (rs912_trans
    (rs912_sym (rs912_ad_pair alg k (rs912_mul alg hi.1 ht.1) hp))
    (rs912_trans middle (rs912_ad_pair alg k (rs912_mul alg ht'.1 hv) hp))))

set_option maxHeartbeats 650000 in
theorem S_9_12_quantization_rechoice_square_v1_v1
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_quantization_rechoice_square_v1 := by
  intro E _ _ B B' A Bt Ω Ω' Bi Bj X J M Z N X' J' M' Z' N' S U V L St Ut S₁ S₂ D D' Si Sj Gi Hj
    Ψi Ψj Gj Ψi' Ψj' Gj' Φ t ki kj Aj ki' kj' Aj' φ φt T T' Pi Pj
    e e' j ju nv a g g' ob oa ot ob' dz du dz' phase ai ni aj nj li lj mi jj eqi
    p₀ hp₀ hp₀' pi₀ pj₀ z₀ hz₀ hz₀' zi₀ zj₀ window R Q
  constructor
  · let C := ((Ω ∩ Ω') ∩ Bi) ∩ Bj
    let Y := (D ∩ D') ∩ Gi
    let I := (N ∩ St) ∩ Hj
    have oC : IsOpen C := ((g.symbol.1.1.inter g'.symbol.1.1).inter ai.1.1).inter aj.1.1
    have oY : IsOpen Y := (g.symbol.1.2.1.inter g'.symbol.1.2.1).inter ai.1.2.1
    have cY : f1IsConic Y :=
      rs912_inter (rs912_inter g.symbol.1.2.2.1 g'.symbol.1.2.2.1) ai.1.2.2.1
    have oI : IsOpen I := (e.outJ.tgtOpen.inter a.srcOpen).inter aj.1.2.1
    have cI : f1IsConic I := rs912_inter (rs912_inter e.outJ.tgtConic a.srcConic) aj.1.2.2.1
    have ct : C ⊆ Bt := fun _ h => ot h.1.1.1
    have yu : Y ⊆ Ut := fun _ h => du h.1.1
    have yj : t p₀ z₀ ∈ N := by
      rw [← phase p₀ hp₀ hz₀]
      exact e.transition.maps p₀ (ob hp₀) (dz hz₀)
    have ij : t p₀ z₀ ∈ I := ⟨⟨yj,a.maps p₀ (ot hp₀) (du hz₀)⟩,zj₀⟩
    obtain ⟨Δ,W,oΔ,pΔ,sΔ,ow,cw,zw,wy,maps⟩ := rect C Y I t oC oY cY oI cI
      (a.cont.mono (Set.prod_mono ct yu)) (fun p hp z hz => a.homog p (ct hp) z (yu hz))
      p₀ ⟨⟨⟨hp₀,hp₀'⟩,pi₀⟩,pj₀⟩ z₀ ⟨⟨hz₀,hz₀'⟩,zi₀⟩ ij
    exact ⟨Δ,W,I,pΔ,zw,ij,oΔ,sΔ,ow,cw,wy,oI,cI,Subset.rfl,maps⟩
  intro Δ W I hw
  obtain ⟨oΔ,sΔ,ow,cw,sW,oi,ci,sI,maps⟩ := hw
  have d₁ : Δ ⊆ Ω := fun _ h => (sΔ h).1.1.1
  have d₂ : Δ ⊆ Ω' := fun _ h => (sΔ h).1.1.2
  have di : Δ ⊆ Bi := fun _ h => (sΔ h).1.2
  have dj : Δ ⊆ Bj := fun _ h => (sΔ h).2
  have wd : W ⊆ D := fun _ h => (sW h).1.1
  have wd' : W ⊆ D' := fun _ h => (sW h).1.2
  have wi : W ⊆ Gi := fun _ h => (sW h).2
  have in' : I ⊆ N := fun _ h => (sI h).1.1
  have ist : I ⊆ St := fun _ h => (sI h).1.2
  have ij : I ⊆ Hj := fun _ h => (sI h).2
  have wu := wd.trans du
  have restrict := tools.1.1
  have prod := tools.1.2.2.1
  have norm : ∀ p ∈ Δ, g5IsNormalizedUnitary W (R p) ∧
      g5IsNormalizedUnitary W (Q p) ∧ f1ZEqOn W (R p) (Q p) := by
    intro p hp
    have h := d₁ hp
    have h' := d₂ hp
    have ht := restrict _ W _ ow cw wd (g.normalized p h)
    have ht' := restrict _ W _ ow cw wd' (g'.normalized p h')
    have hi := restrict _ W _ ow cw wi (ni p (di hp))
    have hj := restrict _ I _ oi ci ij (nj p (dj hp))
    have hr : g5IsNormalizedUnitary W (R p) := prod W _ _ ht'
      (tools.1.2.2.2.1 _ _ I W _ _ _ (a.sheaf p (ot h)) oi ci ist ow cw wu (maps p hp) hj)
    have hq : g5IsNormalizedUnitary W (Q p) := prod W _ _ hi ht
    let K := f1ZProd 0 0 (f1ZAdjoint 0 (Pi p)) (R p)
    have hk : g5IsNormalizedUnitary W K := prod W _ _ (tools.1.2.1 W _ hi) hr
    have eu : f1ZEqOn W K (T p) := by
      refine g.oldUnique p h j (oa h) ju nv W ow cw wd K hk ?_
      intro O oo co oj wm P hP
      -- Both rechartings read the same old j section, possibly only
      -- on O. Intersect with J' before pulling the test back twice.
      let F := J' ∩ O
      have of' : IsOpen F := e'.old.srcOpen.inter oo
      have cf : f1IsConic F := rs912_inter e'.old.srcConic co
      have fj : F ⊆ J := fun _ hz => oj hz.2
      have fj' : F ⊆ J' := inter_subset_left
      have hf := rs912_analytic_mono of' cf inter_subset_right hP
      have wim : MapsTo (Ψi p) W M := fun _ hz => e.outI.maps p (ob h) (dz (wd hz))
      have wim' : MapsTo (Ψi' p) W M' := fun _ hz => e'.outI.maps p (ob' h') (dz' (wd' hz))
      have changeI := fun {z} (hz : z ∈ W) => eqi p (di hp) (wi hz)
      have wf : MapsTo (fun z => Φ p (Ψi p z)) W F := by
        intro z hz
        refine ⟨?_,wm hz⟩
        change Φ p (Ψi p z) ∈ J'
        rw [← changeI hz]
        exact e'.old.maps p (ob' h') (wim' hz)
      have wf' : MapsTo (fun z => Φ p (Ψi' p z)) W F := by
        intro z hz
        change Φ p (Ψi' p z) ∈ F
        rw [changeI hz]
        exact wf hz
      -- Old i and new j are separate intermediate domains.
      let Y := M' ∩ (M ∩ Φ p ⁻¹' F)
      obtain ⟨oy',cy'⟩ := rs912_pre e.old (ob h) of' cf
      have oy : IsOpen Y := e'.old.tgtOpen.inter oy'
      have cy : f1IsConic Y := rs912_inter e'.old.tgtConic cy'
      have ym : Y ⊆ M := fun _ hz => hz.2.1
      have yf : MapsTo (Φ p) Y F := fun _ hz => hz.2.2
      have wy : MapsTo (Ψi p) W Y := by
        intro z hz
        refine ⟨?_,wim hz,wf hz⟩
        rw [← changeI hz]
        exact wim' hz
      let H := I ∩ (N ∩ Ψj p ⁻¹' F)
      obtain ⟨oh',ch'⟩ := rs912_pre e.outJ (ob h) of' cf
      have oh : IsOpen H := oi.inter oh'
      have ch : f1IsConic H := rs912_inter ci ch'
      have hh : H ⊆ I := inter_subset_left
      have hF : MapsTo (Ψj p) H F := fun _ hz => hz.2.2
      have wh : MapsTo (t p) W H := by
        intro z hz
        have x := maps p hp hz
        refine ⟨x,in' x,show Ψj p (t p z) ∈ F from ?_⟩
        rw [← phase p h (wd hz), e.phaseEq p (ob h) z (dz (wd hz))]
        exact wf hz
      have fX := fj.trans e.sub
      have al := a.sheaf p (ot h) H W oh ch (hh.trans ist) ow cw wu wh
      have bl := e.outJ.sheaf p (ob h) F H of' cf fX oh ch (hh.trans in') hF
      have cl := e.old.sheaf p (ob h) F Y of' cf fj oy cy ym yf
      have old := g.comparison.sections p h F W of' cf fX ow cw wd wf 0 P hf
      have new := g'.comparison.sections p h' F W of' cf (fj'.trans e'.sub) ow cw wd' wf' 0 P hf
      have left := li.sections p (di hp) Y W oy cy
        (fun _ hz => mi ⟨hz.1,hz.2.1⟩) ow cw wi wy 0 (φ p P) (cl.2.2.2.2.1 0 P hf).1
      have right := lj.sections p (dj hp) F H of' cf
        (fun _ hz => jj ⟨hz.1,oj hz.2⟩) oh ch (hh.trans ij) hF 0 P hf
      exact rs912_test alg al ht ht' hi (restrict _ H _ oh ch hh hj)
        (bl.2.2.2.2.1 0 P hf).1 old new left right
    have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W ow 0 0
    exact ⟨hr,hq,rs912_trans (rs912_sym (rs912_cancel alg hi.1
      (rs912_adj alg hi.1) hr.1 hi.2.2.2)) (mult _ _ _ _ (rs912_same (Pi p)) eu)⟩
  have anR : f4FamilyIsAnalytic 0 Δ W R := rs912_prod mul
    (rs912_narrow g'.symbol oΔ d₂ ow cw wd')
    (a.transport Δ I W oΔ (d₁.trans ot) oi ci ist ow cw wu maps 0 _
      (rs912_narrow aj oΔ dj oi ci ij))
  have anQ : f4FamilyIsAnalytic 0 Δ W Q := rs912_prod mul
    (rs912_narrow ai oΔ di ow cw wi) (rs912_narrow g.symbol oΔ d₁ ow cw wd)
  exact ⟨fun p hp => ⟨(norm p hp).1,(norm p hp).2.1⟩,
    rs912_eq jets anR anQ (fun p hp => (norm p hp).2.2),
    rs912_eq jets (adj Δ W R anR) (adj Δ W Q anQ) (fun p hp =>
      alg.2.2.2.2.2.2.2.2.2.2.2.2.1 W ow cw 0 _ _ (norm p hp).2.2)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
