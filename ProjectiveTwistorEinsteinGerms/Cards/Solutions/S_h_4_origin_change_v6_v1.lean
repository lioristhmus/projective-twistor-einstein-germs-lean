module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_change_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

-- Fibrewise analytic closure as in the old standard module charts.
private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]

private structure Action (act : F1ZSym → OpModSec → OpModSec) (N : Set F1PhasePt)
    (Z : Set ((ℂ × ℂ) × ℂ)) : Prop where
  newOpen : IsOpen N
  newConic : f1IsConic N
  congr : ∀ m d P Q v w, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q →
    opModIsAnalytic d Z v → opModIsAnalytic d Z w → f1ZEqOn N P Q → opModEqOn Z v w →
    opModEqOn Z (act P v) (act Q w)
  filtered : ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModIsAnalytic (m + d) Z (act P v)
  one : ∀ d v, opModIsAnalytic d Z v → opModEqOn Z (act f1ZOne v) v
  mul : ∀ m n d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic n N Q → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZProd m n P Q) v)
      (act P (act Q v))
  addOp : ∀ m d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZAdd P Q) v)
      (opModAdd (act P v) (act Q v))
  smulOp : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZSmul c P) v)
      (opModSmul c (act P v))
  addSec : ∀ m d P v w, f1ZIsAnalytic m N P → opModIsAnalytic d Z v → opModIsAnalytic d Z w →
    opModEqOn Z (act P (opModAdd v w))
      (opModAdd (act P v) (act P w))
  smulSec : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (act P (opModSmul c v))
      (opModSmul c (act P v))

  principal : ∀ P v, f1ZIsAnalytic 0 N P → f1FirstUnitClass N P → opModIsAnalytic 0 Z v →
    ∀ y ∈ Z, opModPrincipal 0 (act P v) y.1 y.2 = opModPrincipal 0 v y.1 y.2

private lemma getAction {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : H3JointVertexV5 E} {p : E} {V : Set H3ModQ} {z t : ℝ} {Z : Set F1PhasePt}
    (h : H3OriginActionLawsV6 a) (hp : p ∈ a.W)
    (hv : IsOpen V) (hz : 0 < z) (ht : 0 < t) (sub : h3Tube V z t ⊆ h3Tube a.V a.z a.θ)
    (o : IsOpen Z) (c : f1IsConic Z) (s : Z ⊆ a.old) (im : MapsTo (a.f p) (h3Tube V z t) Z) :
    Action (h3OriginActionV6 a p) Z (h1SymbolCone V) := by
  obtain ⟨eq,m,un,pr,ad,sm,as',ss,sym⟩ := (h V z t Z hv hz ht sub o c s).1 p hp im
  refine ⟨o,c,eq,m,un,pr,ad,sm,as',ss,?_⟩
  intro P v hP hu hb y hy
  have h' := sym P v hP hb y hy
  have h₁ : f1Principal 0 P (a.f p (![0,y.1.1,y.1.2], ![y.2,0,0])) = 1 :=
    hu.2 _ (im (coneLift hz ht y hy))
  exact h'.trans (by rw [h₁, one_mul])

section
variable {Ac Bc : F1ZSym → OpModSec → OpModSec} {A : F1ZSym → F1ZSym}
    {Z S : Set F1PhasePt} {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {U : F1ZSym}
private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

private lemma orderZero (mi : Action Ac Z Zi)
    {d : ℤ} {b : OpModSec} (hU : f1ZIsAnalytic 0 Z U) (hb : opModIsAnalytic d Zi b) :
    opModIsAnalytic d Zi (Ac U b) := by
  simpa only [zero_add] using mi.filtered 0 d _ _ hU hb

private lemma cancelAct (alg : T_f_1_local_model_v1)
    (mi : Action Ac Z Zi)
    {V : F1ZSym} (hU : f1ZIsAnalytic 0 Z U) (hV : f1ZIsAnalytic 0 Z V)
    (e : f1ZEqOn Z (f1ZProd 0 0 U V) f1ZOne) {d : ℤ} {b : OpModSec}
    (hb : opModIsAnalytic d Zi b) :
    let act := Ac
    opModEqOn Zi (act U (act V b)) b := by
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have one := cl.2.1 Z mi.newOpen mi.newConic
  have prod := cl.2.2.2.2.2.2.2.1 Z 0 0 U V hU hV
  exact chainSec (revSec (mi.mul 0 0 d _ _ _ hU hV hb))
    (chainSec (mi.congr 0 d _ _ _ _ prod one hb hb e (fun _ _ _ => rfl)) (mi.one d _ hb))

-- Intertwine the actual action by applying U* after the old transition.
-- The identity used here is (U B) U* acting on a section.
private lemma conjugateAct (alg : T_f_1_local_model_v1)
    (mi : Action Ac Z Zi)
    (hU : g5IsNormalizedUnitary Z U) (hV : f1ZIsAnalytic 0 Z (f1ZAdjoint 0 U))
    {m d : ℤ} {B C : F1ZSym} {b : OpModSec} (hB : f1ZIsAnalytic m Z B)
    (hC : f1ZIsAnalytic m Z C) (e : f1ZEqOn Z C (g5Ad U m B)) (hb : opModIsAnalytic d Zi b) :
    let act := Ac
    let V := f1ZAdjoint 0 U
    opModEqOn Zi (act V (act C b)) (act B (act V b)) := by
  intro act V
  have prod := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have hUB : f1ZIsAnalytic m Z (f1ZProd 0 m U B) := by
    simpa only [zero_add] using prod Z 0 m _ _ hU.1 hB
  have hAd : f1ZIsAnalytic m Z (g5Ad U m B) := by
    simpa only [g5Ad,add_zero] using prod Z m 0 _ _ hUB hV
  have hvb := orderZero mi hV hb
  have hbv := mi.filtered m d _ _ hB hvb
  have he : opModEqOn Zi (act C b) (act U (act B (act V b))) :=
    chainSec (mi.congr m d _ _ _ _ hC hAd hb hb e (fun _ _ _ => rfl))
      (chainSec (mi.mul m 0 d _ _ _ hUB hV hb) (mi.mul 0 m d _ _ _ hU.1 hB hvb))
  exact chainSec (mi.congr 0 (m + d) _ _ _ _ hV hV (mi.filtered m d _ _ hC hb)
    (orderZero mi hU.1 hbv) (fun _ _ _ => rfl) he)
    (cancelAct alg mi hV hU.1 hU.2.2.1 hbv)
private lemma third (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : Action Ac Z Zi)
    {T : F1ZSym} (ht : g5IsNormalizedUnitary Z T) (hu : g5IsNormalizedUnitary Z U)
    (eq : f1ZEqOn Z T U) {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Zi v) :
    let act := Ac
    let b := act (f1ZAdjoint 0 T) v
    opModIsAnalytic d Zi b ∧ opModEqOn Zi v (act U b) := by
  have ha := (tools.1.2.1 Z _ ht).1
  have hb := orderZero mi ha hv
  exact ⟨hb,chainSec (revSec (cancelAct alg mi ht.1 ha ht.2.2.2 hv))
    (mi.congr 0 d _ _ _ _ ht.1 hu.1 hb hb eq (fun _ _ _ => rfl))⟩

private lemma injectiveAct (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : Action Ac Z Zi)
    (hu : g5IsNormalizedUnitary Z U) {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d Zi v) (hw : opModIsAnalytic d Zi w)
    (e : opModEqOn Zi (Ac U v) (Ac U w)) :
    opModEqOn Zi v w := by
  have ha := (tools.1.2.1 Z _ hu).1
  exact chainSec (revSec (cancelAct alg mi ha hu.1 hu.2.2.1 hv)) (chainSec
    (mi.congr 0 d _ _ _ _ ha ha (orderZero mi hu.1 hv) (orderZero mi hu.1 hw)
      (fun _ _ _ => rfl) e) (cancelAct alg mi ha hu.1 hu.2.2.1 hw))

-- The old composite is expanded with the first two doubles and with
-- the direct double. The order of factors in both products matters.
private lemma compose (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : Action Ac Z Zi)
    (mj : Action Bc S Zj)
    {tr₀ : OpModSec → OpModSec}
    {T₁ U₁ T₂ U₂ T₃ U₃ Cs Ct : F1ZSym}
    (ht : g5IsNormalizedUnitary Z T₁) (hu : g5IsNormalizedUnitary Z U₁)
    (e₁ : f1ZEqOn Z T₁ U₁)
    (ht₂ : g5IsNormalizedUnitary S T₂) (hu₂ : g5IsNormalizedUnitary S U₂)
    (e₂ : f1ZEqOn S T₂ U₂)
    (ht₃ : g5IsNormalizedUnitary Z T₃) (hu₃ : g5IsNormalizedUnitary Z U₃)
    (e₃ : f1ZEqOn Z T₃ U₃)
    (cs : f1ZIsAnalytic 0 Z Cs) (ct : g5IsNormalizedUnitary Z Ct)
    (ha : g5IsNormalizedUnitary Z (A U₂)) :
    let act := Ac
    let actJ := Bc
    let tr := tr₀
    let a := fun v => act (f1ZAdjoint 0 T₁) (tr v)
    let R := f1ZProd 0 0 U₁ (A U₂)
    let X := f1ZProd 0 0 R Ct
    let Y := f1ZProd 0 0 Cs U₃
    f1ZEqOn Z X Y →
    h4IsOpModSemiOn S Zj Zi actJ act A a →
    (∀ d v, opModIsAnalytic d Zj v → opModEqOn Zi (tr v) (act T₁ (a v))) →
    ∀ d v w, opModIsAnalytic d Zj v → opModIsAnalytic d Zi w →
    opModEqOn Zi (tr v) (act Cs w) →
    let b := actJ (f1ZAdjoint 0 T₂) v
    let c := act (f1ZAdjoint 0 T₃) w
    let u := a b
    let z := act Ct c
    opModIsAnalytic d Zj b ∧ opModIsAnalytic d Zi c ∧
    opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi z ∧
    opModEqOn Zi (tr v) (act R u) ∧ opModEqOn Zi (tr v) (act Y c) ∧
    opModEqOn Zi (tr v) (act X c) ∧ opModEqOn Zi u z := by
  intro act actJ tr a R X Y xy semi first d v w hv hw old b c u z
  have hr : g5IsNormalizedUnitary Z R := tools.1.2.2.1 Z _ _ hu ha
  have hx : g5IsNormalizedUnitary Z X := tools.1.2.2.1 Z _ _ hr ct
  have hy : f1ZIsAnalytic 0 Z Y := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 Z 0 0 _ _ cs hu₃.1
  obtain ⟨hb,eb⟩ := third alg tools mj ht₂ hu₂ e₂ hv
  obtain ⟨hc,ec⟩ := third alg tools mi ht₃ hu₃ e₃ hw
  have hu' := semi.2.2.2.1 d b hb
  have hz := orderZero mi ct.1 hc
  have hv' := semi.2.2.2.1 d v hv
  have mid : opModEqOn Zi (a v) (act (A U₂) u) :=
    chainSec (semi.1 d _ _ hv (orderZero mj hu₂.1 hb) eb)
      (semi.2.2.2.2 0 d _ _ hu₂.1 hb)
  have er : opModEqOn Zi (tr v) (act R u) :=
    chainSec (first d v hv) (chainSec
      (mi.congr 0 d _ _ _ _ ht.1 hu.1 hv' (orderZero mi ha.1 hu') e₁ mid)
      (revSec (mi.mul 0 0 d _ _ _ hu.1 ha.1 hu')))
  have ey : opModEqOn Zi (tr v) (act Y c) :=
    chainSec old (chainSec
      (mi.congr 0 d _ _ _ _ cs cs hw (orderZero mi hu₃.1 hc) (fun _ _ _ => rfl) ec)
      (revSec (mi.mul 0 0 d _ _ _ cs hu₃.1 hc)))
  have ex : opModEqOn Zi (tr v) (act X c) :=
    chainSec ey (revSec (mi.congr 0 d _ _ _ _ hx.1 hy hc hc xy (fun _ _ _ => rfl)))
  exact ⟨hb,hc,hu',hz,er,ey,ex,injectiveAct alg tools mi hr hu' hz
    (chainSec (revSec er) (chainSec ex (mi.mul 0 0 d _ _ _ hr.1 ct.1 hc)))⟩

private lemma forwardAct (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : Action Ac Z Zi) (hU : g5IsNormalizedUnitary Z U)
    {m d : ℤ} {B : F1ZSym} {v : OpModSec} (hB : f1ZIsAnalytic m Z B)
    (hv : opModIsAnalytic d Zi v) :
    opModEqOn Zi (Ac U (Ac B v)) (Ac (g5Ad U m B) (Ac U v)) := by
  have ha := (tools.1.2.1 Z _ hU).1
  have a := orderZero mi hU.1 hv
  have b := orderZero mi ha a
  have prod := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have ub : f1ZIsAnalytic m Z (f1ZProd 0 m U B) := by
    simpa only [zero_add] using prod Z 0 m _ _ hU.1 hB
  exact chainSec (revSec (mi.mul 0 m d _ _ _ hU.1 hB hv))
    (chainSec (mi.congr m d _ _ _ _ ub ub hv b (fun _ _ _ => rfl)
      (revSec (cancelAct alg mi ha hU.1 hU.2.2.1 hv)))
      (revSec (mi.mul m 0 d _ _ _ ub ha a)))
end

theorem S_h_4_origin_change_v6_v1 (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) : T_h_4_origin_change_v6 := by
  intro E _ _ a b p V W z t u w Z S U Zi Zj act actJ mul adj
    ha hb hp hq ov hz ht sv ow hu hw sw oz cz sz iz os cs ss is' hU
  have mi := getAction ha hp ov hz ht sv oz cz sz iz
  have mj := getAction hb hq ow hu hw sw os cs ss is'
  constructor
  · intro P hP
    have h := tools.1.2.1 _ _ hP
    refine ⟨?_,fun v hv => mi.principal _ _ hP.1 hP.2.1 hv⟩
    intro d v hv
    exact ⟨orderZero mi hP.1 hv,orderZero mi h.1 hv,
      cancelAct alg mi h.1 hP.1 hP.2.2.1 hv,cancelAct alg mi hP.1 h.1 hP.2.2.2 hv,
      fun _ _ hB => forwardAct alg tools mi hP hB hv⟩
  intro K A tr tr' inner sem
  obtain ⟨congr,add,scale,an,semi⟩ := sem
  let F := f1ZAdjoint 0 U
  have hV : g5IsNormalizedUnitary Z F := tools.1.2.1 _ _ hU
  have twist : h4IsOpModSemiOn S Zj Zi actJ act A tr' := by
    refine ⟨?_,?_,?_,fun l b hb => orderZero mi hV.1 (an l b hb),?_⟩
    · intro l b c hb hc e
      exact mi.congr 0 l _ _ _ _ hV.1 hV.1 (an l b hb) (an l c hc)
        (fun _ _ _ => rfl) (congr l b c hb hc e)
    · intro l b c hb hc
      exact chainSec (mi.congr 0 l _ _ _ _ hV.1 hV.1 (an l _ (opModAdd_analytic hb hc))
        (opModAdd_analytic (an l b hb) (an l c hc)) (fun _ _ _ => rfl) (add l b c hb hc))
        (mi.addSec 0 l _ _ _ hV.1 (an l b hb) (an l c hc))
    · intro l c b hb
      exact chainSec (mi.congr 0 l _ _ _ _ hV.1 hV.1 (an l _ (opModSmul_analytic c hb))
        (opModSmul_analytic c (an l b hb)) (fun _ _ _ => rfl) (scale l c b hb))
        (mi.smulSec 0 l c _ _ hV.1 (an l b hb))
    · intro m l P b hP hb
      obtain ⟨hk,e⟩ := And.intro (inner m P hP).2.1 (semi m l P b hP hb)
      obtain ⟨ha,_,ea⟩ := inner m P hP
      exact chainSec (mi.congr 0 (m+l) _ _ _ _ hV.1 hV.1
        (an _ _ (mj.filtered m l _ _ hP hb)) (mi.filtered m l _ _ hk (an l b hb))
        (fun _ _ _ => rfl) e) (conjugateAct alg mi hU hV.1 ha hk ea (an l b hb))
  have third (l b) (hb : opModIsAnalytic l Zj b) : opModEqOn Zi (tr b) (act U (tr' b)) :=
    revSec (cancelAct alg mi hU.1 hV.1 hU.2.2.2 (an l b hb))

  refine ⟨twist,?_,fun v hv => mi.principal _ _ hV.1 hV.2.1 (an _ _ hv),?_⟩
  · intro d v hv
    refine ⟨third _ _ hv,?_,?_⟩
    · intro r hr e
      exact chainSec (mi.congr 0 d _ _ _ _ hV.1 hV.1 (an d _ hv) (orderZero mi hU.1 hr)
        (fun _ _ _ => rfl) e) (cancelAct alg mi hV.1 hU.1 hU.2.2.1 hr)
    intro P Q U' hP hQ hU' e
    have ht' := twist.2.2.2.1 _ _ hv
    have hq' := (inner 0 Q hQ.1).1
    have prod := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
    refine chainSec (mi.congr 0 d _ _ _ _ hP.1 hP.1 (an _ _ hv)
      (orderZero mi hU.1 ht') (fun _ _ _ => rfl) (third _ _ hv)) ?_
    refine chainSec (revSec (mi.mul 0 0 d _ _ _ hP.1 hU.1 ht')) ?_
    refine chainSec (revSec (mi.congr 0 d _ _ _ _ (prod _ 0 0 _ _ hU'.1 hq')
      (prod _ 0 0 _ _ hP.1 hU.1) ht' ht' e (fun _ _ _ => rfl))) ?_
    exact chainSec (mi.mul 0 0 d _ _ _ hU'.1 hq' ht')
      (revSec (mi.congr 0 d _ _ _ _ hU'.1 hU'.1 (twist.2.2.2.1 _ _ (orderZero mj hQ.1 hv))
        (orderZero mi hq' ht') (fun _ _ _ => rfl) (twist.2.2.2.2 0 d Q v hQ.1 hv)))
  intro T₂ U₂ T₃ U₃ Cs Ct R X Y h₂ a₂ e₂ h₃ a₃ e₃ cs' ct aa eq
  exact compose alg tools mi mj (tr₀ := tr) (A := A) hU hU (fun _ _ _ => rfl)
    h₂ a₂ e₂ h₃ a₃ e₃ cs' ct aa eq twist third

end ProjectiveTwistorEinsteinGerms.Cards

end
