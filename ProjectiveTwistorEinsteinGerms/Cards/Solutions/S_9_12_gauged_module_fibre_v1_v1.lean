module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_module_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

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

section
variable {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {Ai Aj K A : F1ZSym → F1ZSym} {M Z J S : Set F1PhasePt}
    {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {U : F1ZSym}

private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

private lemma orderZero (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    {d : ℤ} {b : OpModSec} (hU : f1ZIsAnalytic 0 Z U) (hb : opModIsAnalytic d Zi b) :
    opModIsAnalytic d Zi (h912RechartActV1 O x i Ai U b) := by
  simpa only [zero_add] using mi.filtered 0 d _ _ hU hb

private lemma cancelAct (alg : T_f_1_local_model_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    {V : F1ZSym} (hU : f1ZIsAnalytic 0 Z U) (hV : f1ZIsAnalytic 0 Z V)
    (e : f1ZEqOn Z (f1ZProd 0 0 U V) f1ZOne) {d : ℤ} {b : OpModSec}
    (hb : opModIsAnalytic d Zi b) :
    let act := h912RechartActV1 O x i Ai
    opModEqOn Zi (act U (act V b)) b := by
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have one := cl.2.1 Z mi.newOpen mi.newConic
  have prod := cl.2.2.2.2.2.2.2.1 Z 0 0 U V hU hV
  exact chainSec (revSec (mi.mul 0 0 d _ _ _ hU hV hb))
    (chainSec (mi.congr 0 d _ _ _ _ prod one hb hb e (fun _ _ _ => rfl)) (mi.one d _ hb))

-- Intertwine the actual action by applying U* after the old transition.
-- The identity used here is (U B) U* acting on a section.
private lemma conjugateAct (alg : T_f_1_local_model_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    (hU : g5IsNormalizedUnitary Z U) (hV : f1ZIsAnalytic 0 Z (f1ZAdjoint 0 U))
    {m d : ℤ} {B C : F1ZSym} {b : OpModSec} (hB : f1ZIsAnalytic m Z B)
    (hC : f1ZIsAnalytic m Z C) (e : f1ZEqOn Z C (g5Ad U m B)) (hb : opModIsAnalytic d Zi b) :
    let act := h912RechartActV1 O x i Ai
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

end

set_option maxHeartbeats 430000 in
/-- Apply the old descent and action laws. Use the inverse in the input for
the formula, and the sheaf inverse for injectivity. -/
theorem S_9_12_gauged_module_fibre_v1_v1 (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) : T_9_12_gauged_module_fibre_v1 := by
  intro ι O x i j Ai Aj K A M Z J S Zi Zj U law pair rev mi mj hU inner semi R right
    act actJ tr tr' back
  let V := f1ZAdjoint 0 U
  have hV : g5IsNormalizedUnitary Z V := tools.1.2.1 _ _ hU
  have desc := law.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨congr,add,scale,an⟩ := desc.1 i j Zj Zi pair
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
      obtain ⟨hk,e⟩ := semi l b hb m P hP
      obtain ⟨ha,ea⟩ := inner m P hP
      exact chainSec (mi.congr 0 (m+l) _ _ _ _ hV.1 hV.1
        (an _ _ (mj.filtered m l _ _ hP hb)) (mi.filtered m l _ _ hk (an l b hb))
        (fun _ _ _ => rfl) e) (conjugateAct alg mi hU hV.1 ha hk ea (an l b hb))
  -- Use the old sheaf inverse to prove injectivity. The inverse in the
  -- conclusion is the one from the input moving charts.
  obtain ⟨R₀,hR₀⟩ := desc.2.1 i j
  obtain ⟨rcon,_,_,_,rleft,_⟩ := hR₀ Zj Zi pair rev
  have inj {l b c} (hb : opModIsAnalytic l Zj b) (hc : opModIsAnalytic l Zj c)
      (e : opModEqOn Zi (tr b) (tr c)) : opModEqOn Zj b c :=
    chainSec (revSec (rleft l _ hb)) (chainSec
      (rcon l _ _ (an l _ hb) (an l _ hc) e) (rleft l _ hc))
  have third (l b) (hb : opModIsAnalytic l Zj b) : opModEqOn Zi (tr b) (act U (tr' b)) :=
    revSec (cancelAct alg mi hU.1 hV.1 hU.2.2.2 (an l b hb))
  have inject {l b c} (hb : opModIsAnalytic l Zj b) (hc : opModIsAnalytic l Zj c)
      (e : opModEqOn Zi (tr' b) (tr' c)) : opModEqOn Zj b c :=
    inj hb hc (chainSec (third l b hb) (chainSec
      (mi.congr 0 l _ _ _ _ hU.1 hU.1 (twist.2.2.2.1 l b hb) (twist.2.2.2.1 l c hc)
        (fun _ _ _ => rfl) e) (revSec (third l c hc))))
  have inv (l a) (ha : opModIsAnalytic l Zi a) :
      opModIsAnalytic l Zj (back a) ∧ opModEqOn Zi (tr' (back a)) a := by
    obtain ⟨hr,er⟩ := right l _ (orderZero mi hU.1 ha)
    exact ⟨hr,chainSec (mi.congr 0 l _ _ _ _ hV.1 hV.1 (an l _ hr)
      (orderZero mi hU.1 ha) (fun _ _ _ => rfl) er) (cancelAct alg mi hV.1 hU.1 hU.2.2.1 ha)⟩
  refine ⟨twist,?_,?_,?_⟩
  · intro l b hb
    have aux := inv l _ (twist.2.2.2.1 l b hb)
    refine ⟨third l b hb,inject aux.1 hb aux.2,?_⟩
    intro a ha e
    exact chainSec (revSec (cancelAct alg mi hV.1 hU.1 hU.2.2.1 ha))
      (mi.congr 0 l _ _ _ _ hV.1 hV.1 (orderZero mi hU.1 ha)
        (an l _ hb) (fun _ _ _ => rfl) (revSec e))
  · intro l a ha
    obtain ⟨ba,ea⟩ := inv l a ha
    refine ⟨ba,ea,?_⟩
    intro m P hP
    have hA := (inner m P hP).1
    have aux := inv _ _ (mi.filtered m l _ _ hA ha)
    have test := mi.congr m l _ _ _ _ hA hA (twist.2.2.2.1 l _ ba) ha (fun _ _ _ => rfl) ea
    exact inject aux.1 (mj.filtered m l _ _ hP ba)
      (chainSec aux.2 (revSec (chainSec (twist.2.2.2.2 m l P _ hP ba) test)))
  · intro b
    have hb := an 0 _ b.property
    obtain ⟨hv,eg⟩ := mi.germ _ hV.1 hV.2.1 ⟨_,hb⟩
    exact ⟨mi.principal _ _ hV.1 hV.2.1 hb,hv,hb,fun y hy _ => eg y hy⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
