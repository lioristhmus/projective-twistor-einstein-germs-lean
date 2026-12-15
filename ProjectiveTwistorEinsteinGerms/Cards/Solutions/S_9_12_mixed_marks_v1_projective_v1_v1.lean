module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_marks_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_leg_module_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix

private lemma etaQ (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q :=
  funext fun i => by fin_cases i <;> rfl

private lemma member {X : Set H3ModQ} {q : H3ModQ} {l : ℂ} (hq : q ∈ X) (hl : l ≠ 0) :
    ((q 0,q 1),l) ∈ h1SymbolCone X := ⟨by simpa only [etaQ] using hq,hl⟩

private lemma axisIn {X : Set H3ModQ} {q : H3ModQ} {l : ℂ} {z h : ℝ}
    (hq : q ∈ X) (hl : l ≠ 0) (hz : 0 < z) (hh : 0 < h) :
    ((![0,q 0,q 1],![l,0,0]) : F1PhasePt) ∈ h3Tube X z h :=
  ⟨hl,by change ![q 0,q 1] ∈ X; rwa [etaQ],by simp [hz],by simp [hh],by simp [hh]⟩

private lemma conical (X : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone X, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone X :=
  fun _ h => ⟨h.2,fun _ hn => ⟨h.1,mul_ne_zero hn h.2⟩⟩

-- Elementary cone and tube facts as in the intrinsic H.4 principal calculation.
private theorem coneOpen {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem tubeOpen {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem tubeConic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem modelAct : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private lemma constantGen (H : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X : Set H3ModQ} (ox : IsOpen X) (c : ℂ) :
    opModIsAnalytic 0 (h1SymbolCone X) (opModSmul c opModGen0) := by
  have aux := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := aux (h1SymbolCone X) (fun _ => c) (coneOpen ox) (conical X)
    (fun _ _ => analyticAt_const)
  have he : opModSmul c opModGen0 = (fun j _ _ => if j = 0 then c else 0) := by
    funext j q l
    by_cases hj : j = 0 <;> simp [opModSmul,opModGen0,hj]
  rwa [he]

private lemma generator (H : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X : Set H3ModQ} (ox : IsOpen X) : opModIsAnalytic 0 (h1SymbolCone X) opModGen0 :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (coneOpen ox) (conical X)

-- G.1 represents the entire section by a single operator, before
-- restricting the target phase to the inverse image of the source tube.
private lemma cyclic (G : T_g_1_local_model_v1) (H : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X : Set H3ModQ} {z h : ℝ} (ox : IsOpen X) (pz : 0 < z) (ph : 0 < h)
    (v : OpModSec) (hv : opModIsAnalytic 0 (h1SymbolCone X) v) :
    ∃ P, f1ZIsAnalytic 0 (h3Tube X z h) P ∧
      opModIsAnalytic 0 (h1SymbolCone X) (h4GermStdModAct P opModGen0) ∧
      opModEqOn (h1SymbolCone X) (h4GermStdModAct P opModGen0) v := by
  have h1 := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (tubeOpen ox z h) (tubeConic X z h)).1
  have hdiv := G.2.2.1 X z h 0 f1ZOne ox pz ph h1
  let form := opModToH3Form 0 v
  have hform : g1ModIsAnalytic 0 (g1ConeDom X) form := by
    have he : opModToH3Set (h1SymbolCone X) = g1ConeDom X := by
      ext ⟨w,l⟩
      simp [opModToH3Set,h1SymbolCone,g1ConeDom,etaQ]
    rw [← he]
    exact hv.2
  let P := g1FormToSym 0 form
  obtain ⟨hp,hact⟩ := hdiv.2.2.2.2.2.2.1 form hform
  have gen := generator H ox
  have laws := H.2.2.1 _ _ (tubeOpen ox z h) (tubeConic X z h) (coneOpen ox) (conical X)
    (fun _ hx => axisIn hx.1 hx.2 pz ph)
  have hmodel := H.1.2.2 X z h _ 0 0 P opModGen0 ox pz ph (coneOpen ox)
    (fun _ hx => ⟨hx.2,hx.1⟩) hp gen
  refine ⟨P,hp,laws.2.1 0 0 P opModGen0 hp gen,?_⟩
  intro k x hx
  refine (hmodel k x hx).trans ?_
  by_cases hk : k ≤ 0
  · have hxG : ((![x.1.1,x.1.2] : G1Q),x.2) ∈ g1ConeDom X := ⟨hx.1,hx.2⟩
    have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
      funext r w t
      by_cases hr : r = 0
      · subst hr; simp [opModToH3Form,opModGen0,g1ModGen]
      · simp [opModToH3Form,opModGen0,g1ModGen,hr]
    simp only [opStdModAct,opModOfH3Form,zero_add,hk,↓reduceIte,modelAct,hgen,P]
    rw [hact (0 - k).toNat ((![x.1.1,x.1.2] : G1Q),x.2) hxG]
    have hidx : (0 : ℤ) - ((0 - k).toNat : ℤ) = k := by omega
    change v ((0 : ℤ) - ((0 - k).toNat : ℤ)) x.1 x.2 = v k x.1 x.2
    rw [hidx]
  · simp only [opStdModAct,opModOfH3Form,zero_add,hk,↓reduceIte]
    exact (hv.1 k (by omega) x hx).symm

private lemma action (H : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {X : Set H3ModQ} (ou : IsOpen U) (cu : f1IsConic U) (ox : IsOpen X)
    (axis : ∀ q ∈ X, ∀ t : ℂ, t ≠ 0 → ((![0,q 0,q 1],![t,0,0]) : F1PhasePt) ∈ U)
    {P : F1ZSym} {v : OpModSec} (hp : f1ZIsAnalytic 0 U P)
    (hv : opModIsAnalytic 0 (h1SymbolCone X) v)
    {q : H3ModQ} {l : ℂ} (hq : q ∈ X) (hl : l ≠ 0) :
    opModPrincipal 0 (h4GermStdModAct P v) (q 0,q 1) l =
      f1Principal 0 P (![0,q 0,q 1],![l,0,0]) * opModPrincipal 0 v (q 0,q 1) l := by
  have h := H.2.2.1 U _ ou cu (coneOpen ox) (conical X)
    (fun pt hx => axis _ hx.1 pt.2 hx.2)
  exact h.2.2.2.2.2.2.2.2 P v hp hv _ (member hq hl)

private lemma principal (G : T_g_1_local_model_v1) (H : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X Y Vs Vt : Set H3ModQ} {zs hs zt ht : ℝ} {Φ : F1PhasePt → F1PhasePt}
    {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ} {ψ : F1ZSym → F1ZSym}
    {B : OpModSec → OpModSec}
    (ox : IsOpen X) (xs : X ⊆ Vs) (oy : IsOpen Y) (yt : Y ⊆ Vt)
    (pz : 0 < zs) (ph : 0 < hs) (pt : 0 < zt) (pu : 0 < ht)
    (map : MapsTo χ Y X)
    (cont : ContinuousOn Φ (h3Tube Vt zt ht))
    (op : f1IsSheafLocalOpMap (h3Tube Vs zs hs) (h3Tube Vt zt ht) ψ Φ)
    (hom : ∀ y ∈ h3Tube Vt zt ht, ∀ a : ℂ, a ≠ 0 → Φ (y.1,a • y.2) = ((Φ y).1,a • (Φ y).2))
    (scale : ∀ q ∈ Y, lam q ≠ 0)
    (axis : ∀ q ∈ Y, ∀ l : ℂ, l ≠ 0 →
      Φ (![0,q 0,q 1],![l,0,0]) = (![0,χ q 0,χ q 1],![lam q * l,0,0]))
    (semi : h4IsOpModSemiOn (h3Tube X zs hs) (h1SymbolCone X) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ B)
    {q : H3ModQ} {l : ℂ} (hq : q ∈ Y) (hl : l ≠ 0)
    (v : OpModSec) (hv : opModIsAnalytic 0 (h1SymbolCone X) v) :
    opModPrincipal 0 (B v) (q 0,q 1) l =
      opModPrincipal 0 (B opModGen0) (q 0,q 1) l *
        opModPrincipal 0 v (χ q 0,χ q 1) (lam q * l) := by
  let U := h3Tube X zs hs
  let D := h3Tube Y zt ht ∩ Φ ⁻¹' U
  have sub : h3Tube Y zt ht ⊆ h3Tube Vt zt ht := fun _ hy => ⟨hy.1,yt hy.2.1,hy.2.2⟩
  have ou : IsOpen U := tubeOpen ox zs hs
  have cu : f1IsConic U := tubeConic X zs hs
  have od : IsOpen D := (cont.mono sub).isOpen_inter_preimage (tubeOpen oy zt ht) ou
  have cd : f1IsConic D := by
    intro y hy a ha
    refine ⟨tubeConic Y zt ht y hy.1 a ha,?_⟩
    change Φ (y.1,a • y.2) ∈ U
    rw [hom y (sub hy.1) a ha]
    exact cu _ hy.2 a ha
  have hit (r) (hr : r ∈ Y) (t : ℂ) (hn : t ≠ 0) :
      ((![0,r 0,r 1],![t,0,0]) : F1PhasePt) ∈ D := by
    refine ⟨axisIn hr hn pt pu,?_⟩
    change Φ _ ∈ U
    rw [axis r hr t hn]
    exact axisIn (map hr) (mul_ne_zero (scale r hr) hn) pz ph
  obtain ⟨P,hp,ha,he⟩ := cyclic G H ox pz ph v hv
  have hp' := (op U D ou cu (fun _ hu => ⟨hu.1,xs hu.2.1,hu.2.2⟩) od cd
    (fun _ hd => sub hd.1) (fun _ hd => hd.2)).2.2.2.2.1 0 P hp
  have hgen := generator H ox
  have hg := semi.2.2.2.1 0 _ hgen
  have src := action H ou cu ox (fun _ hx _ hn => axisIn hx hn pz ph)
    hp hgen (map hq) (mul_ne_zero (scale _ hq) hl)
  have vl := (he 0 _ (member (map hq) (mul_ne_zero (scale _ hq) hl))).symm.trans src
  have vt := action H od cd oy hit hp'.1 hg hq hl
  have hpq := hp'.2 _ (hit q hq l hl)
  change f1Principal 0 (ψ P) _ = f1Principal 0 P (Φ _) at hpq
  rw [axis q hq l hl] at hpq
  rw [hpq] at vt
  have vb := ((semi.1 0 _ _ ha hv he 0 _ (member hq hl)).symm.trans
    (semi.2.2.2.2 0 0 P opModGen0 hp hgen 0 _ (member hq hl))).trans vt
  rw [show opModPrincipal 0 opModGen0 (χ q 0,χ q 1) (lam q * l) = 1 by
    simp [opModPrincipal,opModGen0],mul_one] at vl
  rw [show opModPrincipal 0 v (χ q 0,χ q 1) (lam q * l) = _ from vl,mul_comm]
  exact vb

private lemma lin (L : ℂ ≃ₗ[ℂ] ℂ) (v : ℂ) : L v = v * L 1 := by
  simpa only [smul_eq_mul,mul_one] using L.map_smul v (1 : ℂ)

private lemma modelAnalytic (q : H3ModQ) :
    AnalyticAt ℂ (fun r : H3ModQ => (![0,0,r 0,0,r 1] : P9Pt)) q := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q

-- The chosen old chart acts on exactly the punctured cone over X.
private lemma oldAnalytic {ι : Type} {Q : IndependentOperatorTuple ι} {j : ι}
    {p₀ : ℂ × ℂ} {V X : Set H3ModQ} {z t : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym}
    {iso inv : OpModSec → OpModSec}
    (hO : OpIsLocallyStandardModuleAtV2 Q 0)
    (hc : H1ChosenStraighteningV1 Q 0 j p₀ V z t phase straight iso inv)
    (ho : IsOpen X) (hs : X ⊆ V) :
    ∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
      opModIsAnalytic 0 (h1SymbolCone X) (iso v) ∧ opModIsAnalytic 0 (h1SymbolCone X) (inv v) := by
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 X ho hs
  have hw : {p ∈ Q.modDom 0 j | (![p.1.1,p.1.2] : H3ModQ) ∈ X} = h1SymbolCone X := by
    ext p
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hO.1 j).2 p hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![p.1.1,p.1.2] (hs hv) p.2 hn,hv⟩
  rw [hw] at hl
  exact hl.2.2.2.1 0

/-- Transport the given root by its angular Jacobian and evaluate the
physical leg on the old marked class. The inverse principal formula
uses cancellation on the actual angular image. -/
theorem S_9_12_mixed_marks_v1_projective_v1_v1
    (model : T_g_1_local_model_v1)
    (laws : T_h_4b2a_linear_and_sheaf_mod_v1)
    (jet : T_h_5_finite_analytic_jets_v1)
    (leg : T_9_12_mixed_leg_module_v1) : T_9_12_mixed_marks_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D Λ O sites F s₀ z₀ a₁ r₀ B₀ U₀ I
    Ω St Rs Vt Vs zt ht zs hs z t ρ χ lam R c Φ ψ ψInv B C'
    P Q site j fr Z q₀ x e sky line sq base old contact m gr d b jac root T S W
    hZ oΩ _hs₀ hsite ot hq₀ subT subS subI pzt pht pzs phs pz pt hΩ hSt hc hχ hR
    nz phase fibre localMaps unit jets oldGen newGen
  have ow : IsOpen W := oΩ.prod ot
  have centre (u : P × H3ModQ) (hu : u ∈ W) : (u.1,q₀) ∈ W := ⟨hu.1,hq₀⟩
  have rootSite (s) (h : s ∈ Ω) := I.root (hsite h)
  have parent (s) (h : s ∈ Ω) := F.base.rootParent_inside a₁ (rootSite s h)
  have rootAngle (s) (h : s ∈ Ω) (q) (hq : q ∈ St) : χ s q ∈ ball r₀ I.rV :=
    subI (subS ((fibre s h).2.1 (mem_image_of_mem _ hq)))
  have xin (u) (hu : u ∈ W) : x u ∈ F.base.rootAtlas.X a₁ ×ˢ F.base.rootAtlas.V a₁ :=
    ⟨rootSite u.1 hu.1,I.angles (rootAngle _ hu.1 _ hu.2)⟩
  have ap (u : P × H3ModQ) : AnalyticAt ℂ (fun v : P × H3ModQ => site v.1) u :=
    analyticAt_fst.prod analyticAt_const
  have ax : AnalyticOnNhd ℂ x W := fun u hu => (ap u).prod (hχ u hu)
  have ae : AnalyticOnNhd ℂ (fun u : P × H3ModQ => e u.1) W :=
    fun u hu => (F.base.coneVector_joint _ (parent _ hu.1)).comp_of_eq (ap u) rfl
  have asky : AnalyticOnNhd ℂ sky W :=
    fun u hu => (F.base.skyFrame_joint a₁ _ (xin u hu)).comp_of_eq (ax u hu) rfl
  have al : AnalyticOnNhd ℂ line W :=
    fun u hu => (fr.line_analytic _ (xin u hu)).comp_of_eq (ax u hu) rfl
  have nl (u) (_hu : u ∈ W) : line u ≠ 0 := fun h =>
    one_ne_zero ((fr.line (x u)).injective (h.trans (map_zero (fr.line (x u))).symm))
  have mkUnit (f : P × H3ModQ → ℂ) (ha : AnalyticOnNhd ℂ f W) (hn : ∀ u ∈ W, f u ≠ 0) :
      unit f := ⟨ha,fun u hu => (ha u hu).inv (hn u hu),hn⟩
  have usq : unit sq := mkUnit sq
    (fun u hu => (fr.relativeSquare_analytic _ (xin u hu)).comp_of_eq (ax u hu) rfl)
    (fun u hu => fr.relativeSquare_ne _ (xin u hu))
  have ubase : unit base := mkUnit base
    (fun u hu => (fr.baseFrame_analytic _ (xin u hu).1).comp_of_eq (ap u) rfl)
    (fun u hu => fr.baseFrame_ne _ (xin u hu).1)
  have uold : unit old := mkUnit old
    (fun u hu => ((ae u hu).mul (asky u hu)).div (al u hu) (nl u hu))
    (fun u hu => div_ne_zero (mul_ne_zero (nz u hu).1 (nz u hu).2.1) (nl u hu))
  have uc : unit contact := by
    refine mkUnit contact ?_ (fun u hu => (nz u hu).2.2.1)
    intro u hu
    have az : AnalyticAt ℂ (fun v : P × H3ModQ => (v.1,Z v.2)) u :=
      analyticAt_fst.prod ((modelAnalytic u.2).comp_of_eq
        (analyticAt_snd : AnalyticAt ℂ Prod.snd u) rfl)
    exact (hc _ ⟨hΩ hu.1,hSt hu.2⟩).comp_of_eq az rfl
  have em (s : P) : m s = contact (s,q₀) / old (s,q₀) := by
    change c s z₀ * line (s,q₀) / _ = c s (Z q₀) / (_ / line (s,q₀))
    rw [hZ,div_div_eq_mul_div]
  have nr (u) (h : u ∈ W) := (nz u h).2.2.2.1
  have gen (s) (h : s ∈ Ω) (q) (hq : q ∈ St) (l : ℂ) (hl : l ≠ 0) :
      gr (B s opModGen0) q l = (m s / R s q₀) * R s q := by
    have hg := (fibre s h).2.2 _ (member hq hl)
    simpa only [etaQ] using hg
  have ed (u) (hu : u ∈ W) : d u = (m u.1 / R u.1 q₀) * R u.1 u.2 :=
    gen _ hu.1 _ hu.2 1 one_ne_zero
  have ud : unit d := by
    refine mkUnit d ?_ ?_
    · intro u hu
      have a₀ : AnalyticAt ℂ (fun v : P × H3ModQ => (v.1,q₀)) u :=
        analyticAt_fst.prod analyticAt_const
      have ha := ((uc.1 _ (centre u hu)).div (uold.1 _ (centre u hu))
        (uold.2.2 _ (centre u hu))).div (hR _ (centre u hu)) (nr _ (centre u hu))
      have hreg : AnalyticAt ℂ (fun v : P × H3ModQ =>
          (contact (v.1,q₀) / old (v.1,q₀) / R v.1 q₀) * R v.1 v.2) u :=
        (ha.comp_of_eq a₀ rfl).mul (hR _ hu)
      apply hreg.congr
      filter_upwards [ow.mem_nhds hu] with v hv
      rw [ed v hv,em]
    · intro u hu
      rw [ed u hu,em]
      exact mul_ne_zero (div_ne_zero (div_ne_zero (uc.2.2 _ (centre u hu))
        (uold.2.2 _ (centre u hu))) (nr _ (centre u hu))) (nr _ hu)
  have ub : unit b := mkUnit b
    (fun u hu => ((ud.1 u hu).mul (uold.1 u hu)).div (uc.1 u hu) (uc.2.2 u hu))
    (fun u hu => div_ne_zero (mul_ne_zero (ud.2.2 u hu) (uold.2.2 u hu)) (uc.2.2 u hu))
  have eroot (u : P × H3ModQ) : root u 1 = R u.1 u.2 * ((d u)⁻¹ * line u) := by
    change _ * fr.line (x u) ((d u)⁻¹ * 1) = _
    rw [mul_one,lin]
  have ur : unit (fun u => root u 1) := by
    refine mkUnit _ ?_ ?_
    · intro u hu
      exact ((hR u hu).mul ((ud.2.1 u hu).mul (al u hu))).congr
        (Eventually.of_forall fun v => (eroot v).symm)
    · intro u hu
      rw [eroot]
      exact mul_ne_zero (nr _ hu) (mul_ne_zero (inv_ne_zero (ud.2.2 _ hu)) (nl _ hu))
  have rel (u) (hu : u ∈ W) : d u * old u = contact u * b u :=
    by rw [mul_comm (contact u)]; exact (div_mul_cancel₀ _ (uc.2.2 _ hu)).symm
  have back (u) (hu : u ∈ W) : (d u)⁻¹ * (contact u * b u) = old u := by
    rw [← rel u hu,inv_mul_cancel_left₀ (ud.2.2 _ hu)]
  have cal (u) (hu : u ∈ W) : fr.line (x u) (old u) = e u.1 * sky u := by
    rw [lin]
    exact div_mul_cancel₀ _ (nl _ hu)
  have rootCal (u) (hu : u ∈ W) :
      root u (contact u * b u) = R u.1 u.2 * (e u.1 * sky u) := by
    change _ * fr.line (x u) _ = _
    rw [back u hu,cal u hu]
  have square (u) (hu : u ∈ W) (v : ℂ) :
      sq u * (R u.1 u.2 * v)^2 * base u = jac u.1 u.2 * (sq u * v^2 * base u) := by
    rw [mul_pow,(nz u hu).2.2.2.2.1]
    ring
  have pair (s) (h : s ∈ Ω) (X Y : Set H3ModQ)
      (ox : IsOpen X) (sx : X ⊆ Rs) (oy : IsOpen Y) (sy : Y ⊆ St)
      (im : χ s '' Y = X) (q) (hq : q ∈ Y) (l : ℂ) (hl : l ≠ 0) :
      (∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
        gr (B s v) q l = d (s,q) * gr v (χ s q) (lam s q * l)) ∧
      (∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w →
        gr (C' s w) (χ s q) (lam s q * l) = (d (s,q))⁻¹ * gr w q l) ∧
      gr (B s (oldGen (s,q))) q l = contact (s,q) * b (s,q) ∧
      gr (C' s (newGen (s,q))) (χ s q) (lam s q * l) = old (s,q) := by
    have hsq : (s,q) ∈ W := ⟨h,sy hq⟩
    have map : MapsTo (χ s) Y X := fun _ hy => im ▸ mem_image_of_mem _ hy
    have localPair := localMaps s h X Y ox sx oy sy
    have fwd := localPair.1 map zs hs pzs le_rfl phs le_rfl
    have bwd := localPair.2.1 (subset_of_eq im.symm) z t pz le_rfl pt le_rfl
    have hphi := phase s h
    have coef := principal model laws ox (sx.trans subS) oy (sy.trans subT) pzs phs pzt pht
      map hphi.1 hphi.2.1 hphi.2.2.1 (lam := lam s)
      (fun y hy => (nz (s,y) ⟨h,sy hy⟩).2.2.2.2.2)
      (fun _ hy => hphi.2.2.2 _ (sy hy)) fwd hq hl
    have hf (v) (hv : opModIsAnalytic 0 (h1SymbolCone X) v) :
        gr (B s v) q l = d (s,q) * gr v (χ s q) (lam s q * l) := by
      rw [ed _ hsq,← gen s h q (sy hq) l hl]
      exact coef v hv
    have hg (w) (hw : opModIsAnalytic 0 (h1SymbolCone Y) w) :
        gr (C' s w) (χ s q) (lam s q * l) = (d (s,q))⁻¹ * gr w q l := by
      have hcancel : gr (B s (C' s w)) q l = gr w q l :=
        (localPair.2.2 im).2 0 w hw 0 _ (member hq hl)
      rw [← hcancel,hf _ (bwd.2.2.2.1 0 _ hw),inv_mul_cancel_left₀ (ud.2.2 _ hsq)]
    refine ⟨hf,hg,?_,?_⟩
    · rw [hf _ (constantGen laws ox (old (s,q)))]
      simpa only [gr,oldGen,opModPrincipal,opModSmul,opModGen0,↓reduceIte,mul_one] using rel _ hsq
    · rw [hg _ (constantGen laws oy (contact (s,q) * b (s,q)))]
      simpa only [gr,newGen,opModPrincipal,opModSmul,opModGen0,↓reduceIte,mul_one] using back _ hsq
  refine ⟨⟨uold,uc,usq,ubase,ud,ub,ur⟩,?_,?_,pair,?_,?_⟩
  · intro s h
    have h₀ : (s,q₀) ∈ W := ⟨h,hq₀⟩
    have hd : d (s,q₀) = m s := (ed _ h₀).trans (div_mul_cancel₀ _ (nr _ h₀))
    refine ⟨hd,em s,?_⟩
    change d (s,q₀) * old (s,q₀) / contact (s,q₀) = 1
    rw [hd,em,div_mul_cancel₀ _ (uold.2.2 _ h₀),div_self (uc.2.2 _ h₀)]
  · intro u hu
    have hd : (b u)⁻¹ * d u = contact u / old u := by
      apply (eq_div_iff (uold.2.2 _ hu)).2
      rw [mul_assoc,rel u hu,mul_comm (contact u),inv_mul_cancel_left₀ (ub.2.2 _ hu)]
    refine ⟨rel u hu,back u hu,hd,?_,?_,cal u hu,rootCal u hu,?_⟩
    · rw [← mul_pow,hd,div_mul_cancel₀ _ (uold.2.2 _ hu)]
    · rw [ed u hu,mul_pow,(nz u hu).2.2.2.2.1]
    · intro v
      have hr : root u (d u * v) = R u.1 u.2 * fr.line (x u) v := by
        change _ * fr.line (x u) ((d u)⁻¹ * (d u * v)) = _
        rw [inv_mul_cancel_left₀ (ud.2.2 _ hu)]
      exact ⟨hr,by rw [hr]; exact square u hu _⟩
  · have via (u) (hu : u ∈ W) :=
      pair u.1 hu.1 _ St (fibre u.1 hu.1).1 (fibre u.1 hu.1).2.1 ot Subset.rfl
        rfl u.2 hu.2 1 one_ne_zero
    have same (f g : P × H3ModQ → ℂ) (ha : AnalyticOnNhd ℂ g W)
        (he : ∀ u ∈ W, f u = g u) : jets f g := by
      intro n u hu
      have eq : f =ᶠ[𝓝 u] g := Filter.eventually_of_mem (ow.mem_nhds hu) (fun v hv => he v hv)
      exact (jet _ ℂ ℂ).2.1 n u f g ((ha u hu).congr eq.symm) eq
    have target : AnalyticOnNhd ℂ (fun u => contact u * b u) W :=
      fun u hu => (uc.1 u hu).mul (ub.1 u hu)
    have aj : AnalyticOnNhd ℂ (fun u : P × H3ModQ => jac u.1 u.2) W := by
      intro u hu
      exact ((hR u hu).pow 2).congr (Filter.eventually_of_mem (ow.mem_nhds hu)
        (fun v hv => (nz v hv).2.2.2.2.1))
    refine ⟨?_,same _ _ ud.2.1 ?_,same _ _ target (fun u hu => (via u hu).2.2.1),
      same _ _ uold.1 ?_,same _ _ target rel,same _ _ ?_ ?_,?_⟩
    · intro n u hu
      exact (jet _ ℂ ℂ).2.1 n u _ _ (ud.1 u hu)
        (Filter.eventually_of_mem (ow.mem_nhds hu) (fun v hv => ed v hv))
    · intro u hu
      have h := (via u hu).2.1 opModGen0 (generator laws ot)
      simpa only [mul_one,gr,opModPrincipal,opModGen0,↓reduceIte] using h
    · intro u hu
      simpa only [mul_one] using (via u hu).2.2.2
    · intro u hu
      exact (aj u hu).mul (((usq.1 u hu).mul (((ae u hu).mul (asky u hu)).pow 2)).mul (ubase.1 u hu))
    · intro u hu
      rw [rootCal u hu]
      exact square _ hu _
    · intro D' sub openD
      have readOn (f g : P × H3ModQ → ℂ) (ha : AnalyticOnNhd ℂ g W)
          (he : ∀ u ∈ D', f u = g u) (n) (u) (hu : u ∈ D') : h5JetEq n u f g := by
        have eq : f =ᶠ[𝓝 u] g :=
          Filter.eventually_of_mem (openD.mem_nhds hu) (fun v hv => he v hv)
        exact (jet _ ℂ ℂ).2.1 n u f g ((ha u (sub hu)).congr eq.symm) eq
      exact ⟨fun reading h => readOn reading _ target
        (fun u hu => (h u hu).trans (via _ (sub hu)).2.2.1),
        fun reading h => readOn reading _ uold.1 h⟩
  · intro s h q hq r u iso inv std κ δ α' β' _ _ J H ref f g rs rt Cs Ct W₁ W₂ i j' v w n
      R₁ R₂ cR cS UR US a₀ b₀ P₁ P₂ V' D' G G' A k' read X₀ hx L₀ hl K₀ hk M KOp act
    have chart := I.chosen (site s) (hsite h)
    have hO : OpIsLocallyStandardModuleAtV2 (Q s) 0 := F.base.locally_standard _ (parent s h)
    have cont : ContinuousOn (χ s) St := by
      intro y hy
      have ha : ContinuousAt (fun v : H3ModQ => (s,v)) y :=
        continuousAt_const.prodMk continuousAt_id
      exact ((hχ (s,y) ⟨h,hy⟩).continuousAt.comp_of_eq ha rfl).continuousWithinAt
    have hr : (![u.1,u.2] : H3ModQ) = r := etaQ r
    have hrI : (![u.1,u.2] : H3ModQ) ∈ ball r₀ I.rV := hr.symm ▸ rootAngle s h q hq
    have hx' : X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ) := by rw [hr]; exact hx
    obtain ⟨Y₀,N,M₀,T₀,X,L,K,win,Fv,Tv,all⟩ :=
      leg (Q s) J H ref f g Cs Ct W₁ W₂ j i j' u v w R₁ R₂ cR cS UR US a₀ b₀ P₁ P₂
        V' D' G G' A k' (r₀ 0,r₀ 1) (ball r₀ I.rV) I.rZ I.rTh (I.phi (site s))
        (I.straight (site s)) iso inv (χ s) q St Rs zs hs z t (ψ s) (ψInv s)
        (B s) (C' s) (d (s,q)) read hO chart hrI ot hq cont hr.symm
        (fibre s h).1 (fibre s h).2.1 pzs phs pz pt rfl (localMaps s h) X₀ hx' L₀ hl K₀ hk
    refine ⟨N,X,L,K,Fv,Tv,?_⟩
    intro Rv Y toStd fromStd Xi Xt Yc
    have angles := all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have lower := angles.2.2.2.2.2.2.2.2.2
    have window := lower.2.2.2.2.2.2.2
    have ops := window.2.2.2.2.2.2.2.2.2
    have frames := ops.2.2.2.2.2.2.2.2.2
    have modData := frames.2.2.2.2.2.1
    have target := frames.2.2.2.2.2.2
    have coord := target.2.2.2.1
    have ox := angles.2.2.2.1
    have sub := angles.2.2.2.2.2.2.1
    have sx : X ⊆ Rs := fun _ hu => (fibre s h).2.1 (sub hu).2
    have vi : X ⊆ ball r₀ I.rV := fun _ hu => (sub hu).1.2
    have oy : IsOpen Y := target.1
    have im : χ s '' Y = X := target.2.2.1
    have bw := (localMaps s h X Y ox sx oy inter_subset_left).2.1
      (subset_of_eq im.symm) z t pz le_rfl pt le_rfl
    have ha := oldAnalytic hO chart ox vi
    refine ⟨all.2.2.2.1,all.2.2.2.2.2.1,fun l hn => (all.1 l hn).2.1,
      ox,fun _ hu => (sub hu).1.1,angles.2.2.2.2.1,angles.2.1,angles.2.2.2.2.2.2.2.1,
      angles.2.2.2.2.2.1,angles.2.2.1,angles.2.2.2.2.2.2.2.2.1,oy,target.2.1,im,
      frames.2.1,frames.2.2.1,frames.2.2.2.1,?_,?_,?_,?_,?_,target.2.2.2.2.2.2.1,?_⟩
    · intro j p hp
      exact ⟨(modData.2.2.2.1 j p hp).2.2.2.1,(coord.2.2.1 j p hp).2⟩
    · intro j p hp
      exact ⟨(modData.2.2.2.2.1 j p hp).2.1,(coord.2.2.2.1 j p hp).2⟩
    · intro j p hp
      have hc' := coord.2.2.2.2 j p hp
      exact ⟨hc'.2.1,hc'.2.2.1⟩
    · intro j m' P' hp p hv
      exact ((target.2.2.2.2.2.2.2 j m' P' hp).1 p hv).2 Y Subset.rfl
    · intro j m' P' hp p hv
      exact ((target.2.2.2.2.2.2.2 j m' P' hp).2 p hv).2 Y Subset.rfl
    · intro y hy l hn r' a' p
      have hh : (s,y) ∈ W := ⟨h,hy.1⟩
      have hx' : r' ∈ X := hy.2
      have han : a' ≠ 0 := mul_ne_zero (nz _ hh).2.2.2.2.2 hn
      have hpt := member hx' han
      have hyt := member hy hn
      have ho : opModIsAnalytic 0 Xi (oldGen (s,y)) := constantGen laws ox _
      have hn' : opModIsAnalytic 0 Yc (newGen (s,y)) := constantGen laws oy _
      have hg := pair s h X Y ox sx oy inter_subset_left im y hy l hn
      have hread : gr (std p) r' a' = old (s,y) := by
        refine (I.gr_backward _ (hsite h) X ox vi _ ho _ hpt).trans ?_
        simp [oldGen,opModPrincipal,opModSmul,opModGen0]
      have prodEq : gr (toStd (M p)) y l = gr (B s (oldGen (s,y))) y l :=
        (coord.2.2.1 0 _ ho).2.2 0 _ hyt
      refine ⟨(ha _ ho).2,hread,by rw [hread,cal _ hh],prodEq,prodEq.trans hg.2.2.1,
        (I.gr_backward _ (hsite h) X ox vi _ (bw.2.2.2.1 0 _ hn') _ hpt).trans hg.2.2.2,
        ((coord.2.2.2.2 0 _ hn').2.2.2 0 _ hpt).trans hg.2.2.2,?_⟩
      intro v' hv
      exact ((coord.2.2.1 0 v' hv).2.1 0 _ hyt).trans ((hg.1 _ (ha _ hv).1).trans
        (congrArg (d (s,y) * ·) (I.gr_forward _ (hsite h) X ox vi _ hv _ hpt)))

end ProjectiveTwistorEinsteinGerms.Cards
end
