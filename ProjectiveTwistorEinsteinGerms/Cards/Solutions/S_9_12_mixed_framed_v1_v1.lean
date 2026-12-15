module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_framed_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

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

private lemma conicInter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

section
variable {Zi : Set ((ℂ × ℂ) × ℂ)}
private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

-- The same calculation works in the module in the old coordinates and
-- in any straightening. No identification of the two actions is used.
private lemma unitAction
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Z : Set F1PhasePt} {U : F1ZSym}
    (act : F1ZSym → OpModSec → OpModSec) (oZ : IsOpen Z) (cZ : f1IsConic Z)
    (un : g5IsNormalizedUnitary Z U)
    (con : ∀ m d P Q a b, f1ZIsAnalytic m Z P → f1ZIsAnalytic m Z Q →
      opModIsAnalytic d Zi a → opModIsAnalytic d Zi b → f1ZEqOn Z P Q → opModEqOn Zi a b →
      opModEqOn Zi (act P a) (act Q b))
    (fil : ∀ m d P a, f1ZIsAnalytic m Z P → opModIsAnalytic d Zi a →
      opModIsAnalytic (m+d) Zi (act P a))
    (one : ∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (act f1ZOne a) a)
    (mul : ∀ m n d P Q a, f1ZIsAnalytic m Z P → f1ZIsAnalytic n Z Q → opModIsAnalytic d Zi a →
      opModEqOn Zi (act (f1ZProd m n P Q) a) (act P (act Q a))) :
    let f := act U
    let g := act (f1ZAdjoint 0 U)
    (∀ d a, opModIsAnalytic d Zi a → opModIsAnalytic d Zi (f a)) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModIsAnalytic d Zi (g a)) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (g (f a)) a) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (f (g a)) a) ∧
    ∀ m d B C a, f1ZIsAnalytic m Z B → f1ZIsAnalytic m Z C →
      f1ZEqOn Z C (g5Ad U m B) → opModIsAnalytic d Zi a →
      opModEqOn Zi (f (act B a)) (act C (f a)) := by
  intro f g
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have prod := cl.2.2.2.2.2.2.2.1
  have hv := (tools.1.2.1 _ _ un).1
  have zero {P d a} (hp : f1ZIsAnalytic 0 Z P) (ha : opModIsAnalytic d Zi a) :
      opModIsAnalytic d Zi (act P a) := by
    simpa only [zero_add] using fil 0 d _ _ hp ha
  have cancel {P Q} (hp : f1ZIsAnalytic 0 Z P) (hq : f1ZIsAnalytic 0 Z Q)
      (eq : f1ZEqOn Z (f1ZProd 0 0 P Q) f1ZOne) (d a) (ha : opModIsAnalytic d Zi a) :
      opModEqOn Zi (act P (act Q a)) a :=
    chainSec (revSec (mul 0 0 d _ _ _ hp hq ha)) (chainSec
      (con 0 d _ _ _ _ (prod Z 0 0 _ _ hp hq) (cl.2.1 Z oZ cZ) ha ha eq
        (fun _ _ _ => rfl)) (one _ _ ha))
  have left := cancel hv un.1 un.2.2.1
  refine ⟨fun _ _ ha => zero un.1 ha,fun _ _ ha => zero hv ha,
    left,cancel un.1 hv un.2.2.2,?_⟩
  intro m d B C a hB hC eq ha
  have ub : f1ZIsAnalytic m Z (f1ZProd 0 m U B) := by
    simpa only [zero_add] using prod Z 0 m _ _ un.1 hB
  have ad : f1ZIsAnalytic m Z (g5Ad U m B) := by
    simpa only [g5Ad,add_zero] using prod Z m 0 _ _ ub hv
  have hf := zero un.1 ha
  exact revSec (chainSec (con m d _ _ _ _ hC ad hf hf eq (fun _ _ _ => rfl))
    (chainSec (mul m 0 d _ _ _ ub hv hf) (chainSec
      (con m d _ _ _ _ ub ub (zero hv hf) ha (fun _ _ _ => rfl) (left d _ ha))
      (mul 0 m d _ _ _ un.1 hB ha))))

end

-- Adapt the framed calculation to an arbitrary open cone containing
-- the entire punctured axis, not necessarily a tube of constant width.
set_option maxHeartbeats 900000 in
private lemma framed
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Y V : Set H3ModQ} {r t : ℝ} {T : Set F1PhasePt}
    {R : F1ZSym} {ψ ψ' : F1ZSym → F1ZSym} {B B' C C' : OpModSec → OpModSec}
    (oY : IsOpen Y) (ot : IsOpen T) (ct : f1IsConic T)
    (axis : ∀ u ∈ h1SymbolCone Y, h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2 ∈ T)
    (un : g5IsNormalizedUnitary T R)
    (oV : IsOpen V) (conn : IsPreconnected V) (ne : V.Nonempty) (hr : 0 < r) (ht : 0 < t)
    (ha : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ B)
    (hb : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ' B')
    (ad : ∀ m A, f1ZIsAnalytic m (h3Tube V r t) A → f1ZIsAnalytic m T (ψ A) ∧
      f1ZIsAnalytic m T (ψ' A) ∧ f1ZEqOn T (ψ' A) (g5Ad R m (ψ A)))
    (left : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModEqOn (h1SymbolCone V) (C (B v)) v)
    (right : ∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModIsAnalytic d (h1SymbolCone V) (C v) ∧ opModEqOn (h1SymbolCone Y) (B (C v)) v)
    (cc : ∀ d u v, opModIsAnalytic d (h1SymbolCone Y) u → opModIsAnalytic d (h1SymbolCone Y) v →
      opModEqOn (h1SymbolCone Y) u v → opModEqOn (h1SymbolCone V) (C u) (C v))
    (cs : ∀ d a v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModEqOn (h1SymbolCone V) (C (opModSmul a v)) (opModSmul a (C v)))
    (inv : ∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModIsAnalytic d (h1SymbolCone V) (C' v) ∧ opModEqOn (h1SymbolCone Y) (B' (C' v)) v)
    (mark : ∃ u ∈ h1SymbolCone Y, opModPrincipal 0 (B opModGen0) u.1 u.2 ≠ 0 ∧
      opModPrincipal 0 (B' opModGen0) u.1 u.2 = opModPrincipal 0 (B opModGen0) u.1 u.2) :
    (∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
      opModEqOn (h1SymbolCone Y) (B' v) (h4GermStdModAct R (B v))) ∧
    (∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
      opModEqOn (h1SymbolCone V) (C' w) (C (h4GermStdModAct (f1ZAdjoint 0 R) w))) ∧
    ∀ u ∈ h1SymbolCone Y, opModPrincipal 0 (B' opModGen0) u.1 u.2 =
      opModPrincipal 0 (B opModGen0) u.1 u.2 := by
  let W := h1SymbolCone Y
  let f := h4GermStdModAct R
  let g := h4GermStdModAct (f1ZAdjoint 0 R)
  obtain ⟨con,fil,one,mul,_,_,plus,scale,pr⟩ :=
    lin.2.2.1 T W ot ct (h1SymbolCone_open oY) h1SymbolCone_conic axis
  obtain ⟨hf,hg,gf,fg,changeAct⟩ :=
    unitAction alg tools h4GermStdModAct ot ct un con fil one mul
  have hu := (tools.1.2.1 _ _ un).1
  have cf {d a b} (aa : opModIsAnalytic d W a) (ab : opModIsAnalytic d W b)
      (e : opModEqOn W a b) : opModEqOn W (f a) (f b) :=
    con 0 d _ _ _ _ un.1 un.1 aa ab (fun _ _ _ => rfl) e
  have cg {d a b} (aa : opModIsAnalytic d W a) (ab : opModIsAnalytic d W b)
      (e : opModEqOn W a b) : opModEqOn W (g a) (g b) :=
    con 0 d _ _ _ _ hu hu aa ab (fun _ _ _ => rfl) e
  have an := ha.2.2.2.1
  have semi : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) W
      h4GermStdModAct h4GermStdModAct ψ' (fun v => f (B v)) := by
    refine ⟨fun d a b h₁ h₂ e => cf (an d a h₁) (an d b h₂) (ha.1 _ _ _ h₁ h₂ e),?_,?_,
      fun d a h₁ => hf d _ (an d a h₁),?_⟩
    · intro d a b aa ab
      exact chainSec (cf (an d _ (opModAdd_analytic aa ab))
        (opModAdd_analytic (an d _ aa) (an d _ ab)) (ha.2.1 _ _ _ aa ab))
        (plus 0 d _ _ _ un.1 (an d _ aa) (an d _ ab))
    · intro d c a aa
      exact chainSec (cf (an d _ (opModSmul_analytic c aa))
        (opModSmul_analytic c (an d _ aa)) (ha.2.2.1 _ c _ aa))
        (scale 0 d c _ _ un.1 (an d _ aa))
    · intro m d A v hA hv
      have src := lin.2.2.1 (h3Tube V r t) (h1SymbolCone V) (h3Tube_open oV r t)
        (h3Tube_conic V r t) (h1SymbolCone_open oV) h1SymbolCone_conic
        (fun u h => h3Tube_lam0_mem (q := ![u.1.1,u.1.2]) h.1 hr ht h.2)
      obtain ⟨hψ,hψ',e⟩ := ad m A hA
      exact chainSec (cf (an _ _ (src.2.1 m d _ _ hA hv))
        (fil m d _ _ hψ (an d _ hv)) (ha.2.2.2.2 m d A v hA hv))
        (changeAct m d _ _ _ hψ hψ' e (an d _ hv))
  have gen : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 :=
    lin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open oV) h1SymbolCone_conic
  have principal (u) (hu' : u ∈ W) :
      opModPrincipal 0 (f (B opModGen0)) u.1 u.2 = opModPrincipal 0 (B opModGen0) u.1 u.2 := by
    have e := pr R _ un.1 (an 0 _ gen) u hu'
    have et : f1Principal 0 R (h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2) = 1 :=
      un.2.1.2 _ (axis u hu')
    change _ = f1Principal 0 R (h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2) * _ at e
    rw [et,one_mul] at e
    exact e
  have back (d v) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
      opModEqOn (h1SymbolCone V) (C (g (f (B v)))) v := by
    have h := an d _ hv
    exact chainSec (cc d _ _ (hg d _ (hf d _ h)) h (gf d _ h)) (left d _ hv)
  have forward : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModEqOn W (B' v) (f (B v)) := by
    refine lin.2.1 V Y r t ψ' (fun v => f (B v)) B' (fun w => C (g w))
      oV conn ne oY hr ht semi hb back ?_ ?_ ?_ ?_
    · intro d a ha'
      obtain ⟨h₁,e⟩ := right d _ (hg d _ ha')
      exact ⟨h₁,chainSec (cf (an d _ h₁) (hg d _ ha') e) (fg d _ ha')⟩
    · intro d a b aa ab e
      exact cc d _ _ (hg d _ aa) (hg d _ ab) (cg aa ab e)
    · intro d c v hv
      exact chainSec (cc d _ _ (hg d _ (opModSmul_analytic c hv))
        (opModSmul_analytic c (hg d _ hv)) (scale 0 d c _ _ hu hv)) (cs d c _ (hg d _ hv))
    · obtain ⟨u,hu',hn,hm⟩ := mark
      exact ⟨u,hu',(principal u hu').trans_ne hn,hm.trans (principal u hu').symm⟩
  refine ⟨forward,?_,fun u hu' => (forward 0 _ gen 0 u hu').trans (principal u hu')⟩
  intro d w hw
  obtain ⟨hc,he⟩ := inv d w hw
  have eq := chainSec (revSec (forward d _ hc)) he
  have a := hf d _ (an d _ hc)
  exact chainSec (revSec (back d _ hc)) (cc d _ _ (hg d _ a) (hg d _ hw) (cg a hw eq))

private lemma restrictSymbol {Y I : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (h : f1ZIsAnalytic m Y P) (o : IsOpen I) (c : f1IsConic I) (s : I ⊆ Y) :
    f1ZIsAnalytic m I P :=
  ⟨fun d hd q hq => h.1 d hd q (s hq), o, c,
    fun r => ⟨fun q hq => (h.2.2.2.1 r).1 q (s hq),
      fun q hq => (h.2.2.2.1 r).2 q (s hq)⟩,
    fun K hk hki => h.2.2.2.2 K hk (hki.trans s)⟩

private lemma openImage (inv : T_6_3_analytic_local_right_of_left)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {f g : E → E} {I : Set E} (o : IsOpen I) (af : AnalyticOnNhd ℂ f I)
    (ag : ∀ x ∈ I, AnalyticAt ℂ g (f x)) (left : ∀ x ∈ I, g (f x) = x) :
    IsOpen (f '' I) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have h := inv f g x (af x hx) (ag x hx) (eventually_of_mem (o.mem_nhds hx) left)
  have hg : ∀ᶠ y in 𝓝 (f x), g y ∈ I :=
    (ag x hx).continuousAt (o.mem_nhds (show g (f x) ∈ I by rwa [left x hx]))
  exact (h.and hg).mono fun y hy => ⟨g y,hy.2,hy.1⟩

private lemma constantFamily {U : Set F1PhasePt} {A : F1ZSym} (a : f1ZIsAnalytic 0 U A) :
    h2FamilyIsAnalytic 0 (univ : Set ℂ) U (fun _ => A) := by
  refine ⟨⟨isOpen_univ,a.2.1,a.2.2.1,fun _ _ => a.1,
    fun r => ⟨fun x hx => ((a.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd,
      fun _ _ => (a.2.2.2.1 r).2⟩⟩,?_⟩
  intro _ L _ _ hc hs
  obtain ⟨M,N,b⟩ := a.2.2.2.2 L hc hs
  exact ⟨M,N,b.1,b.2.1,fun _ _ => b⟩

private lemma zeroFibre {U : Set F1PhasePt} {P : ℂ → F1ZSym}
    (a : h2FamilyIsAnalytic 0 univ U P) : f1ZIsAnalytic 0 U (P 0) := by
  refine ⟨a.1.2.2.2.1 0 (mem_univ _),a.1.2.1,a.1.2.2.1,fun r => ⟨fun q hq => ?_,
      (a.1.2.2.2.2 r).2 0 (mem_univ _)⟩,?_⟩
  · exact ((a.1.2.2.2.2 r).1 (0,q) ⟨mem_univ _,hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · intro L hc hs
    obtain ⟨M,N,b⟩ := a.2 {0} L isCompact_singleton (subset_univ _) hc hs
    exact ⟨M,N,b.2.2 0 rfl⟩

-- Restrict to the actual phase image. In particular, each additional
-- open invariant pair needed for the two inverse identities is obtained
-- from one side alone, without assuming that H sends S into T.
set_option maxHeartbeats 1100000 in
private lemma compareOnCone
    (quant : T_h_4a_sheaf_contact_quant_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (inv : T_6_3_analytic_local_right_of_left)
    {G H : F1PhasePt → F1PhasePt} {A R K : F1ZSym → F1ZSym}
    {I : Set F1PhasePt} (oI : IsOpen I) (cI : f1IsConic I) (sI : I ⊆ f1ConicSector)
    (sJ : G '' I ⊆ f1ConicSector)
    (aG : AnalyticOnNhd ℂ G I) (aH : AnalyticOnNhd ℂ H (G '' I))
    (left : ∀ q ∈ I, H (G q) = q)
    (hom : ∀ q ∈ I, ∀ c : ℂ, c ≠ 0 → G (q.1,c • q.2) = ((G q).1,c • (G q).2))
    (a : f1IsSheafLocalOpMap (G '' I) I A G)
    (r : f1IsSheafLocalOpMap I (G '' I) R H)
    (k : f1IsSheafLocalOpMap (G '' I) I K G)
    (cancel : ∀ X Y, IsOpen X → f1IsConic X → X ⊆ G '' I →
      IsOpen Y → f1IsConic Y → Y ⊆ I →
      MapsTo G Y X → MapsTo H X Y →
      (∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (R (A P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m Y Q → f1ZEqOn Y (A (R Q)) Q)) :
    IsOpen (G '' I) ∧ f1IsConic (G '' I) ∧ MapsTo H (G '' I) I ∧
    (∀ p ∈ G '' I, G (H p) = p) ∧
    ∃ P : F1ZSym, g5IsNormalizedUnitary I P ∧
      (∀ W Z, IsOpen W → f1IsConic W → IsOpen Z → f1IsConic Z → Z ⊆ I →
        MapsTo G Z W → ∀ m L, f1ZIsAnalytic m W L →
        f1ZIsAnalytic m Z (A L) ∧ f1ZIsAnalytic m Z (K L) ∧
        f1ZEqOn Z (K L) (g5Ad P m (A L))) ∧
      ∀ Q, g5IsNormalizedUnitary I Q →
        (∀ m L, f1ZIsAnalytic m (G '' I) L → f1ZEqOn I (K L) (g5Ad Q m (A L))) →
        f1ZEqOn I Q P := by
  let J := G '' I
  have g : MapsTo G I J := mapsTo_image _ _
  have h : MapsTo H J I := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [left x hx]
  have right : ∀ p ∈ J, G (H p) = p := by
    rintro _ ⟨x,hx,rfl⟩
    exact congrArg G (left x hx)
  have oJ := openImage inv oI aG (fun x hx => aH _ (g hx)) left
  have cJ : f1IsConic J := by
    rintro _ ⟨x,hx,rfl⟩ b hb
    exact ⟨_,cI x hx b hb,hom x hx b hb⟩
  have homH : ∀ p ∈ J, ∀ c : ℂ, c ≠ 0 → H (p.1,c • p.2) = ((H p).1,c • (H p).2) := by
    rintro _ ⟨x,hx,rfl⟩ b hb
    rw [← hom x hx b hb,left _ (cI x hx b hb),left x hx]
  refine ⟨oJ,cJ,h,right,?_⟩
  have ri (Y : Set F1PhasePt) (oY : IsOpen Y) (cY : f1IsConic Y) (ys : Y ⊆ I) :
      ∀ m L, f1ZIsAnalytic m Y L → f1ZEqOn Y (A (R L)) L := by
    let X := {x ∈ J | H x ∈ Y}
    have ox : IsOpen X := aH.continuousOn.isOpen_inter_preimage oJ oY
    have cx : f1IsConic X := fun x hx b hb =>
      ⟨cJ x hx.1 b hb,by rw [homH x hx.1 b hb]; exact cY _ hx.2 b hb⟩
    exact (cancel X Y ox cx (fun _ hp => hp.1) oY cY ys
      (fun q hq => ⟨g (ys hq),by rwa [left q (ys hq)]⟩) (fun _ hp => hp.2)).2
  have li (X : Set F1PhasePt) (oX : IsOpen X) (cX : f1IsConic X) (xs : X ⊆ J) :
      ∀ m L, f1ZIsAnalytic m X L → f1ZEqOn X (R (A L)) L := by
    let Y := {x ∈ I | G x ∈ X}
    have oy : IsOpen Y := aG.continuousOn.isOpen_inter_preimage oI oX
    have cy : f1IsConic Y := fun x hx b hb =>
      ⟨cI x hx.1 b hb,by rw [hom x hx.1 b hb]; exact cX _ hx.2 b hb⟩
    exact (cancel X Y oX cX xs oy cy (fun _ hp => hp.1)
      (fun _ hp => hp.2) (fun q hq => ⟨h (xs hq),by rwa [right q (xs hq)]⟩)).1
  have coords := (lin.2.2.2.2.2.2.2.2.2.2.2.2.1 I oI cI).2.1
  have imageY (i : Fin 3) : f1ZIsAnalytic 0 J (R (f1ZCoordY i)) :=
    ((r I J oI cI Subset.rfl oJ cJ Subset.rfl h).2.2.2.2.1 0 _ (coords i)).1
  have finalY (i : Fin 3) : f1ZIsAnalytic 0 I (K (R (f1ZCoordY i))) :=
    ((k J I oJ cJ Subset.rfl oI cI Subset.rfl g).2.2.2.2.1 0 _ (imageY i)).1
  obtain ⟨P,pa,_,spec⟩ := quant.2 ℂ univ J I (fun _ => G) (fun _ => H)
    (fun _ => A) (fun _ => R) (fun _ => K) isOpen_univ oJ cJ sJ oI cI sI
    (fun _ _ => ⟨aG.continuousOn,aH.continuousOn,hom,homH,g,h,left,right⟩)
    (fun _ _ => a) (fun _ _ => r) (fun _ _ => k) (fun _ _ => ri) (fun _ _ => li)
    (fun i => constantFamily (finalY i))
  obtain ⟨norm,lt,rt,ad,uniq⟩ := spec 0 (mem_univ _)
  refine ⟨P 0,⟨zeroFibre pa,norm,lt,rt⟩,?_,?_⟩
  · intro W Z ow cw oz cz zi mp m L hl
    have ov := oJ.inter ow
    have cv := conicInter cJ cw
    have mt : MapsTo G Z (J ∩ W) := fun _ hp => ⟨g (zi hp),mp hp⟩
    have al := restrictSymbol hl ov cv inter_subset_right
    exact ⟨((a _ Z ov cv inter_subset_left oz cz zi mt).2.2.2.2.1 m L al).1,
      ((k _ Z ov cv inter_subset_left oz cz zi mt).2.2.2.2.1 m L al).1,
      ad _ Z ov cv inter_subset_left oz cz zi mt m L al⟩
  · intro Q hQ eq
    refine uniq Q hQ.1 hQ.2.1 hQ.2.2.1 ?_
    intro i
    have prodEq := lin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 I 0 0
    have mid := prodEq Q Q _ _ oI (fun _ _ _ => rfl) (ri I oI cI Subset.rfl 0 _ (coords i))
    have last := prodEq _ _ (f1ZAdjoint 0 Q) (f1ZAdjoint 0 Q) oI mid (fun _ _ _ => rfl)
    exact fun n p hp => (eq 0 _ (imageY i) n p hp).trans (last n p hp)

set_option maxHeartbeats 1700000 in
/-- On each open subcone use its actual image and restrict the two
cancellation laws to matching pairs. For the module calculation intersect
the target cone with the preimage of the source tube. All the axes remain
in this intersection even when there is no uniform transverse radius. -/
theorem S_9_12_mixed_framed_v1_v1
    (quant : T_h_4a_sheaf_contact_quant_v1)
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (inv : T_6_3_analytic_local_right_of_left)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1) :
    T_9_12_mixed_framed_v1 := by
  intro Vs Vt q₀ zs hs zt ht G H χ η lam A R T S axis ot hq zpos hpos
    aG aH ac ae ang gm left hom ax a r cancel D U F K ou cu ut qu e fm k
  have gs (I : Set F1PhasePt) (iu : I ⊆ U) : G '' I ⊆ S :=
    (show MapsTo G I S from fun _ hp => gm (ut (iu hp))).image_subset
  have gd (I : Set F1PhasePt) (iu : I ⊆ U) : G '' I ⊆ D := by
    rintro _ ⟨q,hp,rfl⟩
    rw [← e (iu hp)]
    exact fm (iu hp)
  have run (I : Set F1PhasePt) (oi : IsOpen I) (ci : f1IsConic I) (iu : I ⊆ U) :
    IsOpen (G '' I) ∧ f1IsConic (G '' I) ∧ MapsTo H (G '' I) I ∧
    (∀ p ∈ G '' I, G (H p) = p) ∧
    ∃ P : F1ZSym, g5IsNormalizedUnitary I P ∧
      (∀ W Z, IsOpen W → f1IsConic W → IsOpen Z → f1IsConic Z → Z ⊆ I →
        MapsTo G Z W → ∀ m L, f1ZIsAnalytic m W L →
        f1ZIsAnalytic m Z (A L) ∧ f1ZIsAnalytic m Z (K L) ∧
        f1ZEqOn Z (K L) (g5Ad P m (A L))) ∧
      ∀ Q, g5IsNormalizedUnitary I Q →
        (∀ m L, f1ZIsAnalytic m (G '' I) L → f1ZEqOn I (K L) (g5Ad Q m (A L))) →
        f1ZEqOn I Q P := by
    have it := iu.trans ut
    have a' : f1IsSheafLocalOpMap (G '' I) I A G :=
      fun X Y ox cx xs oy cy ys => a X Y ox cx (xs.trans (gs I iu)) oy cy (ys.trans it)
    have r' : f1IsSheafLocalOpMap I (G '' I) R H :=
      fun X Y ox cx xs oy cy ys => r X Y ox cx (xs.trans it) oy cy (ys.trans (gs I iu))
    have k' : f1IsSheafLocalOpMap (G '' I) I K G := by
      intro X Y ox cx xs oy cy ys mp
      have mp' : MapsTo F Y X := by
        intro q h
        rw [e (iu (ys h))]
        exact mp h
      have l := k X Y ox cx (xs.trans (gd I iu)) oy cy (ys.trans iu) mp'
      refine ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1,?_,l.2.2.2.2.2⟩
      intro m L hl
      have b := l.2.2.2.2.1 m L hl
      exact ⟨b.1,fun q h => (b.2 q h).trans (congrArg (f1Principal m L) (e (iu (ys h))))⟩
    exact compareOnCone quant lin inv oi ci (fun _ h => (it h).1)
      (fun _ h => (gs I iu h).1) (aG.mono it) (aH.mono (gs I iu))
      (fun q h => left q (it h)) (fun q h => hom q (it h)) a' r' k'
      (fun X Y ox cx xs oy cy ys => cancel X Y ox cx (xs.trans (gs I iu)) oy cy (ys.trans it))
  obtain ⟨_,_,_,_,P,un,ad,_⟩ := run U ou cu Subset.rfl
  refine ⟨P,un,ad,?_,?_,?_⟩
  · intro I oi ci iu
    obtain ⟨oj,cj,mh,rh,Q,_,_,uniq⟩ := run I oi ci iu
    refine ⟨oj,cj,subset_inter (gs I iu) (gd I iu),mh,rh,?_⟩
    intro L hl imp
    have pe := uniq P (tools.1.1 _ _ _ oi ci iu un)
      (fun m M hM => (ad _ _ oj cj oi ci iu (mapsTo_image _ _) m M hM).2.2)
    exact fun n p hp => (uniq L hl imp n p hp).trans (pe n p hp).symm
  · obtain ⟨Ω,ρ,z,b,_,hzero,_,pρ,sub,pz,sz,pb,sb,h⟩ :=
      tube.1.2 (Ω := (univ : Set ℂ)) (V := Vt) (rZ := zt) (rTh := ht)
        (W := U) (f := fun _ => id) (μ₀ := 0) (q₀ := q₀)
        isOpen_univ ot zpos hpos ou cu continuous_snd.continuousOn
        (fun _ _ _ _ _ _ => rfl) (mem_univ _) hq qu
    exact ⟨ρ,z,b,pρ,sub,pz,sz,pb,sb,h 0 hzero⟩
  intro Y z h X oy conn yt qy hz hh yu
  have ox : IsOpen X := openImage inv oy (ac.mono yt)
    (fun q h => ae _ (ang q (yt h)).1) (fun q h => (ang q (yt h)).2.1)
  have cx : IsPreconnected X := conn.image χ (ac.continuousOn.mono yt)
  have qx : χ q₀ ∈ X := mem_image_of_mem _ qy
  refine ⟨ox,cx,qx,?_,?_,?_⟩
  · rintro _ ⟨q,hq',rfl⟩
    exact (ang q (yt hq')).1
  · rintro _ ⟨q,hq',rfl⟩
    rwa [(ang q (yt hq')).2.1]
  intro s t B B' C C' ps pt b b' c cb bc b'c' hn he
  let W := h3Tube X s t
  let Z := {p ∈ U | G p ∈ W}
  have ow := h3Tube_open ox s t
  have cw := h3Tube_conic X s t
  have oz : IsOpen Z := (aG.continuousOn.mono ut).isOpen_inter_preimage ou ow
  have cz : f1IsConic Z := fun p hp d hd =>
    ⟨cu p hp.1 d hd,by rw [hom p (ut hp.1) d hd]; exact cw _ hp.2 d hd⟩
  have zu : Z ⊆ U := fun _ hp => hp.1
  have axes (u) (hu : u ∈ h1SymbolCone Y) : axis ![u.1.1,u.1.2] u.2 ∈ Z := by
    let q : H3ModQ := ![u.1.1,u.1.2]
    have hq' : q ∈ Y := hu.1
    refine ⟨yu (h3Tube_lam0_mem hq' hz hh hu.2),?_⟩
    change G (axis q u.2) ∈ W
    rw [ax q (yt hq') _ hu.2]
    exact h3Tube_lam0_mem (mem_image_of_mem χ hq') ps pt (mul_ne_zero (ang q (yt hq')).2.2 hu.2)
  have hmark : ((q₀ 0,q₀ 1),(1 : ℂ)) ∈ h1SymbolCone Y := by
    have e' : (![q₀ 0,q₀ 1] : H3ModQ) = q₀ := funext fun i => by fin_cases i <;> rfl
    exact ⟨e'.symm ▸ qy,one_ne_zero⟩
  exact framed alg tools lin oy oz cz axes (tools.1.1 _ _ _ oz cz zu un) ox cx ⟨_,qx⟩
    ps pt b b' (ad W Z ow cw oz cz zu (fun _ hp => hp.2))
    cb (fun d w hw => ⟨c.2.2.2.1 d w hw,bc d w hw⟩) c.1 c.2.2.1 b'c'
    ⟨_,hmark,hn,he⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
