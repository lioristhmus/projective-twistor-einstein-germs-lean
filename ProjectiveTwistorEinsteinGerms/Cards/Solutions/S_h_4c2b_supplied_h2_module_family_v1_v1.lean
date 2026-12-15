module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_supplied_h2_module_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_normalized_module_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private lemma h2_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

private lemma h2_family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hQ : h2FamilyIsAnalytic m Ω U Q) :
    h2FamilyIsAnalytic m Ω U (fun μ => f1ZSub (P μ) (Q μ)) := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      simp [f1ZSub, hP.1.2.2.2.1 μ hμ d hd q hq, hQ.1.2.2.2.1 μ hμ d hd q hq],
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).sub ((hQ.1.2.2.2.2 r).1 x hx),
      fun μ hμ q hq c hc => by
        have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
        have hq' := (hQ.1.2.2.2.2 r).2 μ hμ q hq c hc
        simp only [f1ZPiece, f1ZSub] at hp hq' ⊢
        rw [hp, hq']; ring⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2 S K hS hSΩ hK hKU
  obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2 S K hS hSΩ hK hKU
  let A : ℝ := max AP AQ
  have hApos : 0 < A := lt_of_lt_of_le hAP (le_max_left _ _)
  refine ⟨MP + MQ, A, add_nonneg hMP hMQ, hApos, fun μ hμ =>
    ⟨add_nonneg hMP hMQ, hApos, fun r q hq => ?_⟩⟩
  have hp := (hGP μ hμ).2.2 r q hq
  have hq' := (hGQ μ hμ).2.2 r q hq
  have hAp : AP ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAP) (le_max_left _ _) r
  have hAq : AQ ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAQ) (le_max_right _ _) r
  have hfac : 0 ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
  calc
    ‖f1ToDrop m (f1ZSub (P μ) (Q μ)) r q.1 q.2‖
      = ‖f1ToDrop m (P μ) r q.1 q.2 - f1ToDrop m (Q μ) r q.1 q.2‖ := rfl
    _ ≤ ‖f1ToDrop m (P μ) r q.1 q.2‖ + ‖f1ToDrop m (Q μ) r q.1 q.2‖ := norm_sub_le _ _
    _ ≤ MP * AP ^ r * (r.factorial : ℝ) + MQ * AQ ^ r * (r.factorial : ℝ) := add_le_add hp hq'
    _ ≤ MP * A ^ r * (r.factorial : ℝ) + MQ * A ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp hMP) hfac)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAq hMQ) hfac)
    _ = (MP + MQ) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h2_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (P μ) (Q μ)) :
    h2FamilyIsAnalytic m Ω U Q := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      rw [← hEq μ hμ d q hq]; exact hP.1.2.2.2.1 μ hμ d hd q hq,
    fun r => ⟨fun x hx => ?_, fun μ hμ q hq c hc => ?_⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  · have hev : (fun y : E × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2) =ᶠ[𝓝 x]
        (fun y : E × F1PhasePt => Q y.1 (m - r) y.2.1 y.2.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω ×ˢ U, (hP.1.1.prod hP.1.2.1).mem_nhds hx, fun y hy => hEq y.1 hy.1 (m - r) y.2 hy.2⟩
    exact ((hP.1.2.2.2.2 r).1 x hx).congr hev
  · have hcq : (q.1, c • q.2) ∈ U := hP.1.2.2.1 q hq c hc
    have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
    simp only [f1ZPiece] at hp ⊢
    rw [← hEq μ hμ (m - r) (q.1, c • q.2) hcq, ← hEq μ hμ (m - r) q hq]; exact hp
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K hS hSΩ hK hKU
    exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => by
      dsimp only
      have : f1ToDrop m (Q μ) r q.1 q.2 = f1ToDrop m (P μ) r q.1 q.2 :=
        (hEq μ (hSΩ hμ) (m - r) q (hKU hq)).symm
      rw [this]; exact (hG μ hμ).2.2 r q hq⟩⟩

private lemma h2_f1ZIsAnalytic_coordY {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZCoordY, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | r
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q : F1PhasePt => q.1 i := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]
      intro q _
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]; exact analyticOnNhd_const
  · intro q _ c _
    rcases r with _ | r
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply i).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    rcases r with _ | r
    · simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hM q hq).trans (le_max_left M 0)
    · have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hne : ((0 : ℤ) - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
      positivity

private lemma h2_family_coordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hOΩ : IsOpen Ω) (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : h2FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY i) := by
  have hy := h2_f1ZIsAnalytic_coordY hOpen hConic i
  refine ⟨⟨hOΩ, hOpen, hConic, fun _ _ => hy.1, fun r => ⟨?_, fun _ _ => (hy.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  · intro x hx
    exact AnalyticAt.comp (f := fun p : E × F1PhasePt => p.2) ((hy.2.2.2.1 r).1 x.2 hx.2) analyticAt_snd
  · obtain ⟨M, A, hM, hA, hG⟩ := hy.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma h4b2_g1Act_eq_h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) :
    g1Act m P f = h3Act m P f := by
  funext r q t
  unfold g1Act h3Act
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rfl

private def opModProjCLM : F1PhasePt →L[ℂ] H3ModPt :=
  (ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj (R := ℂ) i.succ).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
  ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))

private lemma moving_presented_joint_of_eqOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (han : ∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (v μ))
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ))
    (hw : h4JointModuleFamilyV1 Ω V d w) :
    h4JointModuleFamilyV1 Ω V d v := by
  have hDom : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hCoeff (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form d (v μ) r p.1 p.2 = opModToH3Form d (w μ) r p.1 p.2 := by
    have hp' : ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      have heq : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by
        funext i
        fin_cases i <;> rfl
      rwa [heq]
    exact he μ hμ (d - (r : ℤ)) _ hp'
  refine ⟨han, ?_, ?_⟩
  · intro r p hp
    exact (hw.2.1 r p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V, (hΩ.prod hDom).mem_nhds hp, fun y hy => (hCoeff y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K W hK hKs hW hWs
    obtain ⟨M,A,hM,hA,hb⟩ := hw.2.2 K W hK hKs hW hWs
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form d (v μ) r p.1 p.2‖ ≤ _
    rw [hCoeff μ (hKs hμ) p (hWs hp) r]
    exact (hb μ hμ).2.2 r p hp

private theorem inverse_semilinearity_on_same_pair
    {Us Ut : Set F1PhasePt} {Ws Wt : Set ((ℂ × ℂ) × ℂ)}
    {actS actT : F1ZSym → OpModSec → OpModSec}
    {k kInv : F1ZSym → F1ZSym} {F FInv : OpModSec → OpModSec}
    (hF : h4IsOpModSemiOn Us Ws Wt actS actT k F)
    (hInvCongr : ∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
      opModEqOn Wt v w → opModEqOn Ws (FInv v) (FInv w))
    (hInvAn : ∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (FInv w))
    (hLeft : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (FInv (F v)) v)
    (hRight : ∀ d w, opModIsAnalytic d Wt w → opModEqOn Wt (F (FInv w)) w)
    (hBack : ∀ m Q, f1ZIsAnalytic m Ut Q → f1ZIsAnalytic m Us (kInv Q) ∧
      f1ZEqOn Ut (k (kInv Q)) Q)
    (hK : ∀ m, ∀ P, f1ZIsAnalytic m Us P → f1ZIsAnalytic m Ut (k P))
    (hActS : ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModIsAnalytic (m + d) Ws (actS P v))
    (hActT : ∀ m d P v, f1ZIsAnalytic m Ut P → opModIsAnalytic d Wt v →
      opModIsAnalytic (m + d) Wt (actT P v))
    (hCongrT : ∀ m d P Q v w, f1ZIsAnalytic m Ut P → f1ZIsAnalytic m Ut Q →
      opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
      f1ZEqOn Ut P Q → opModEqOn Wt v w → opModEqOn Wt (actT P v) (actT Q w)) :
    ∀ m d Q w, f1ZIsAnalytic m Ut Q → opModIsAnalytic d Wt w →
      opModEqOn Ws (FInv (actT Q w)) (actS (kInv Q) (FInv w)) := by
  intro m d Q w hQ hw
  obtain ⟨hki,hkiK⟩ := hBack m Q hQ
  have hwi := hInvAn d w hw
  have hv := hActS m d (kInv Q) (FInv w) hki hwi
  have ha := hF.2.2.2.2 m d (kInv Q) (FInv w) hki hwi
  have hb := hCongrT m d _ Q _ w (hK m _ hki) hQ
    (hF.2.2.2.1 d _ hwi) hw hkiK (hRight d w hw)
  have hc := hInvCongr (m + d) _ _ (hF.2.2.2.1 _ _ hv) (hActT m d Q w hQ hw)
    (fun n p hp => (ha n p hp).trans (hb n p hp))
  have hd := hLeft (m + d) _ hv
  exact fun n p hp => (hc n p hp).symm.trans (hd n p hp)

private theorem standard_action_family
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hU : T_g_1_family_act_uniform_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ}
    {P : E → F1ZSym} {u : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hP : h2FamilyIsAnalytic 0 Ω (h3Tube V rZ rTh) P)
    (hu : h4JointModuleFamilyV1 Ω V 0 u) :
    h4JointModuleFamilyV1 Ω V 0 (fun μ => h4GermStdModAct (P μ) (u μ)) := by
  let W := h1SymbolCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ W :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩
  have hLift : ∀ pt ∈ W, ((![0,pt.1.1,pt.1.2],![pt.2,0,0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
    fun _ hp => ⟨hp.2,hp.1,by simpa using hZ,by simpa using hTh,by simpa using hTh⟩
  have hAct := hA.2.2.1 _ W (h4c2_isOpen_h3Tube hV _ _) (h4c2_isConic_h3Tube _ _ _) hWo hWc hLift
  have hDomain : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have he (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form 0 (h4GermStdModAct (P μ) (u μ)) r p.1 p.2 =
        g1Act 0 (P μ) (opModToH3Form 0 (u μ)) r p.1 p.2 := by
    let p' : (ℂ × ℂ) × ℂ := ((p.1 0,p.1 1),p.2)
    have hp' : p' ∈ W := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      rw [h4c2_vec2_eta]
      exact hp
    have h := hA.1.2.2 V rZ rTh W 0 0 (P μ) (u μ) hV hZ hTh hWo
      (fun _ hp₀ => ⟨hp₀.2,hp₀.1⟩) (h2_family_pointwise hP hμ) (hu.1 μ hμ)
      (0 - (r : ℤ)) p' hp'
    change h4GermStdModAct (P μ) (u μ) (0 - (r : ℤ)) p'.1 p'.2 = _
    exact h.trans (by
      simp [opStdModAct,opModOfH3Form,p',h4c2_vec2_eta,h4b2_g1Act_eq_h3Act])
  refine ⟨fun μ hμ => by
    simpa using hAct.2.1 0 0 (P μ) (u μ) (h2_family_pointwise hP hμ) (hu.1 μ hμ), ?_, ?_⟩
  · intro r x hx
    have ha := hB1.2.1 E Ω V rZ rTh 0 P (fun μ => opModToH3Form 0 (u μ))
      hΩ hV hZ hTh (fun l => (hP.1.2.2.2.2 l).1) hu.2.1 r
    exact (ha x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V,(hΩ.prod hDomain).mem_nhds hx,fun y hy =>
        (he y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K K' hK hKs hK' hK's
    have hSet : opModToH3Set W = h3ConeDom V := by
      ext q
      change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
      rw [h4c2_vec2_eta]
    obtain ⟨M,B,hM,hB,hBd⟩ := hU E K V rZ rTh 0 0 P (fun μ => opModToH3Form 0 (u μ)) hV hZ hTh
      (fun μ hμ => h2_family_pointwise hP (hKs hμ))
      (fun μ hμ => by
        have h := (hu.1 μ (hKs hμ)).2
        rw [hSet] at h
        exact h)
      (fun J hJ hJs => hP.2 K J hK hKs hJ hJs)
      (fun J hJ hJs => hu.2.2 K J hK hKs hJ hJs) K' hK' hK's
    refine ⟨M,B,hM,hB,fun μ hμ => ⟨hM,hB,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form 0 (h4GermStdModAct (P μ) (u μ)) r p.1 p.2‖ ≤ _
    rw [he μ (hKs hμ) p (hK's hp) r]
    simpa using (hBd μ hμ).2.2 r p hp

private theorem standard_generator_family
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} (hV : IsOpen V) :
    h4JointModuleFamilyV1 Ω V 0 (fun _ => opModGen0) := by
  obtain ⟨_,_,_,_,hLib⟩ := hA
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGen⟩ := hLib
  have han : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 :=
    hGen _ (h4c2_isOpen_opCone hV)
      (fun pt hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩)
  have hSet : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext p
    change ((![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ p.1 ∈ V ∧ p.2 ≠ 0
    rw [h4c2_vec2_eta]
  have hh := han.2
  rw [hSet] at hh
  refine ⟨fun _ _ => han,fun r p hp => ((hh.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd,?_⟩
  intro K W _ _ hW hWs
  obtain ⟨M,B,hM,hB,hBound⟩ := hh.2.2.2.2 W hW hWs
  exact ⟨M,B,hM,hB,fun _ _ => ⟨hM,hB,hBound⟩⟩

private theorem inverse_comparison_through_unit
    {Ut : Set F1PhasePt} {Ws Wt : Set ((ℂ × ℂ) × ℂ)}
    {A AI B BI : OpModSec → OpModSec} {P : F1ZSym}
    (hF : ∀ d v, opModIsAnalytic d Ws v →
      opModEqOn Wt (B v) (h4GermStdModAct P (A v)))
    (hAA : ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (A v))
    (hBA : ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (B v))
    (hAInv : ∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (AI w) ∧
      opModEqOn Wt (A (AI w)) w)
    (hBLeft : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (BI (B v)) v)
    (hBCongr : ∀ d w w', opModIsAnalytic d Wt w → opModIsAnalytic d Wt w' →
      opModEqOn Wt w w' → opModEqOn Ws (BI w) (BI w'))
    (hP : f1ZIsAnalytic 0 Ut P) (hPa : f1ZIsAnalytic 0 Ut (f1ZAdjoint 0 P))
    (hPPa : f1ZEqOn Ut (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne)
    (hProd : f1ZIsAnalytic 0 Ut (f1ZProd 0 0 P (f1ZAdjoint 0 P)))
    (hOne : f1ZIsAnalytic 0 Ut f1ZOne)
    (hTf : ∀ m d Q w, f1ZIsAnalytic m Ut Q → opModIsAnalytic d Wt w →
      opModIsAnalytic (m+d) Wt (h4GermStdModAct Q w))
    (hTc : ∀ m d Q Q' w w', f1ZIsAnalytic m Ut Q → f1ZIsAnalytic m Ut Q' →
      opModIsAnalytic d Wt w → opModIsAnalytic d Wt w' →
      f1ZEqOn Ut Q Q' → opModEqOn Wt w w' →
      opModEqOn Wt (h4GermStdModAct Q w) (h4GermStdModAct Q' w'))
    (hTId : ∀ d w, opModIsAnalytic d Wt w → opModEqOn Wt (h4GermStdModAct f1ZOne w) w)
    (hTa : ∀ m n d Q Q' w, f1ZIsAnalytic m Ut Q → f1ZIsAnalytic n Ut Q' →
      opModIsAnalytic d Wt w → opModEqOn Wt (h4GermStdModAct (f1ZProd m n Q Q') w)
        (h4GermStdModAct Q (h4GermStdModAct Q' w))) :
    ∀ d w, opModIsAnalytic d Wt w →
      opModEqOn Ws (BI w) (AI (h4GermStdModAct (f1ZAdjoint 0 P) w)) := by
  intro d w hw
  let w' := h4GermStdModAct (f1ZAdjoint 0 P) w
  let v := AI w'
  have hw' : opModIsAnalytic d Wt w' := by simpa only [zero_add] using hTf 0 d _ w hPa hw
  obtain ⟨hv,hAv⟩ := hAInv d w' hw'
  have h1 := hF d v hv
  have h2 := hTc 0 d P P (A v) w' hP hP (hAA d v hv) hw' (fun _ _ _ => rfl) hAv
  have h3 := hTa 0 0 d P (f1ZAdjoint 0 P) w hP hPa hw
  have h4 := hTc 0 d (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne w w hProd hOne hw hw
    hPPa (fun _ _ _ => rfl)
  have h5 := hTId d w hw
  have hEq : opModEqOn Wt (B v) w := fun n p hp => calc
    B v n p.1 p.2 = h4GermStdModAct P (A v) n p.1 p.2 := h1 n p hp
    _ = h4GermStdModAct P w' n p.1 p.2 := h2 n p hp
    _ = h4GermStdModAct (f1ZProd 0 0 P (f1ZAdjoint 0 P)) w n p.1 p.2 := (h3 n p hp).symm
    _ = h4GermStdModAct f1ZOne w n p.1 p.2 := h4 n p hp
    _ = w n p.1 p.2 := h5 n p hp
  have hEqI := hBCongr d (B v) w (hBA d v hv) hw hEq
  exact fun n p hp => (hEqI n p hp).symm.trans (hBLeft d v hv n p hp)

theorem S_h_4c2b_supplied_h2_module_family_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hSquare : T_h_4c2c_normalized_module_square_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hU : T_g_1_family_act_uniform_v1) :
    T_h_4c2b_supplied_h2_module_family_v1 := by
  intro E _ _ _ ι κ Os h i j Ω Vs Vt rZ rTh RZ RTh Ubig Urev
    φsi φt φti φs phInv Lsi Lt Lti Ls K KI Kold KoldI A AI B BI root J
    Us Ut Ws Wt Φ ΦInv k kInv old φInv hΩ hVs hVsPre hVsNe hVt hZ hTh hRZ hRTh
    hUrUs hUrSec hUtBig hK hKI hKISh hφSh hGeo hKKI hφY hOldInv hMod hAGen hAInvFam
  have hAData := hA
  obtain ⟨_,_,hAlgebra,_,hLib⟩ := hAData
  obtain ⟨hCompose,_,_,_,_,_,hSymRestr,_,hSymBase,hSymProd,hSymAdj,hSymProdEq,_⟩ := hLib
  obtain ⟨_,_,_,_,_,_,hF8Anal⟩ := hF8
  have hUsO : IsOpen Us := h4c2_isOpen_h3Tube hVs _ _
  have hUsC : f1IsConic Us := h4c2_isConic_h3Tube _ _ _
  have hWtO : IsOpen Wt := h4c2_isOpen_opCone hVt
  have hWtC : ∀ pt ∈ Wt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c*pt.2) ∈ Wt :=
    fun _ hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩
  have hWtLift : ∀ pt ∈ Wt, ((![0,pt.1.1,pt.1.2],![pt.2,0,0]) : F1PhasePt) ∈ Ut :=
    fun _ hp => ⟨hp.2,hp.1,by simpa using hRZ,by simpa using hRTh,by simpa using hRTh⟩
  have hWsLift : ∀ pt ∈ Ws, ((![0,pt.1.1,pt.1.2],![pt.2,0,0]) : F1PhasePt) ∈ Us :=
    fun _ hp => ⟨hp.2,hp.1,by simpa using hZ,by simpa using hTh,by simpa using hTh⟩
  obtain ⟨hTc,hTa,hTId,hTAssoc,_⟩ := hAlgebra Ut Wt hK.2.2.1 hK.2.2.2.1 hWtO hWtC hWtLift
  have hSAct := (hAlgebra Us Ws hUsO hUsC (h4c2_isOpen_opCone hVs)
    (fun _ hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩) hWsLift).2.1
  let ρ := fun μ Q => kInv μ (old μ Q)
  have hφLoc (μ : E) (hμ : μ ∈ Ω) :=
    hφSh μ hμ Us Ubig hUsO hUsC Subset.rfl hKI.1 hKI.2.1 Subset.rfl (hGeo μ hμ).2.2.1
  have hOldAn (μ : E) (hμ : μ ∈ Ω) (m : ℤ) (Q : F1ZSym)
      (hQ : f1ZIsAnalytic m Us Q) : f1ZIsAnalytic m Ut (old μ Q) :=
    hSymRestr m Ubig Ut _ hK.2.2.1 hK.2.2.2.1 hUtBig ((hφLoc μ hμ).2.2.2.2.1 m Q hQ).1
  have hNewAn (μ : E) (hμ : μ ∈ Ω) (m : ℤ) (Q : F1ZSym)
      (hQ : f1ZIsAnalytic m Us Q) : f1ZIsAnalytic m Ut (k μ Q) :=
    ((hK.2.2.2.2.1 μ hμ).2.2.2.2.1 m Q (hSymRestr m Us Urev _ hK.1 hK.2.1 hUrUs hQ)).1
  have hAuto (μ : E) (hμ : μ ∈ Ω) (W : Set F1PhasePt) (hW : W ⊆ Urev)
      (hWo : IsOpen W) (hWc : f1IsConic W) : f1IsLocalOpMap W W (ρ μ) id := by
    have hg := hGeo μ hμ
    have hSh := hCompose Us Ubig Urev (old μ) (kInv μ) (Φ μ) (ΦInv μ)
      hKI.1 hKI.2.1 hg.1 hg.2.1 hg.2.2.2.2.1 (hφSh μ hμ) (hKISh μ hμ)
    have hAct := hSh W W hWo hWc (hW.trans hUrUs) hWo hWc hW (by
      intro p hp
      change Φ μ (ΦInv μ p) ∈ W
      rw [hg.2.2.2.2.2 p (hW hp)]
      exact hp)
    refine ⟨hAct.1,hAct.2.1,hAct.2.2.1,hAct.2.2.2.1,?_,hAct.2.2.2.2.2.1,hAct.2.2.2.2.2.2⟩
    intro m Q hQ
    obtain ⟨ha,hp⟩ := hAct.2.2.2.2.1 m Q hQ
    exact ⟨ha, fun p hmem => by simpa only [hg.2.2.2.2.2 p (hW hmem),id_eq] using hp p hmem⟩
  have hΔ (a : Fin 3) : f4FamilyIsAnalytic 0 Ω Urev (fun μ => f4CoordDiff ρ μ a) :=
    h2_family_sub (hKI.2.2.2.2.2 0 _ (hφY a)) (h2_family_coordY hΩ hK.1 hK.2.1 a)
  let Q := fun μ => f1EulerInnerUnit (f4CoordDiff ρ μ)
  have hInner := hF8Anal E Ω Urev ρ hΩ hK.1 hK.2.1 hUrSec hAuto hΔ
  have hQ : h2FamilyIsAnalytic 0 Ω Urev Q := hInner.1
  have hQa : h2FamilyIsAnalytic 0 Ω Urev (fun μ => f1ZAdjoint 0 (Q μ)) := hInner.2.1
  let P := fun μ => k μ (Q μ)
  have hP : h2FamilyIsAnalytic 0 Ω Ut P := hK.2.2.2.2.2 0 Q hQ
  have hPa : h2FamilyIsAnalytic 0 Ω Ut (fun μ => f1ZAdjoint 0 (P μ)) :=
    h2_family_congr (hK.2.2.2.2.2 0 _ hQa) (fun μ hμ =>
      (hK.2.2.2.2.1 μ hμ).2.2.2.2.2.2 0 (Q μ) (h2_family_pointwise hQ hμ))
  have hUnitAndConj (μ : E) (hμ : μ ∈ Ω) :
      f1FirstUnitClass Ut (P μ) ∧
      f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
      f1ZEqOn Ut (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
      (∀ m D, f1ZIsAnalytic m Us D → f1ZEqOn Ut (old μ D)
        (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ D)) (f1ZAdjoint 0 (P μ)))) := by
    have hki := hK.2.2.2.2.1 μ hμ
    have hq := h2_family_pointwise hQ hμ
    have hqa := h2_family_pointwise hQa hμ
    have hUnit := hInner.2.2.1 μ hμ
    have hpAn := h2_family_pointwise hP hμ
    have hAdj := hki.2.2.2.2.2.2 0 (Q μ) hq
    have hFirst : f1FirstUnitClass Ut (P μ) := by
      refine ⟨hpAn.1,fun p hp => ?_⟩
      exact ((hki.2.2.2.2.1 0 (Q μ) hq).2 p hp).trans
        (hUnit.1.2 _ ((hGeo μ hμ).2.2.2.1 hp))
    have hLeft : f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne :=
      fun n p hp => calc
        _ = f1ZProd 0 0 (k μ (f1ZAdjoint 0 (Q μ))) (k μ (Q μ)) n p.1 p.2 :=
          hSymProdEq Ut 0 0 _ _ _ _ hK.2.2.1 (fun a q hmem => (hAdj a q hmem).symm)
            (fun _ _ _ => rfl) n p hp
        _ = k μ (f1ZProd 0 0 (f1ZAdjoint 0 (Q μ)) (Q μ)) n p.1 p.2 :=
          (hki.2.2.2.2.2.1 0 0 _ _ hqa hq n p hp).symm
        _ = f1ZOne n p.1 p.2 := (hki.1 _ _ hUnit.2.1 n p hp).trans (hki.2.1 n p hp)
    have hRight : f1ZEqOn Ut (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne :=
      fun n p hp => calc
        _ = f1ZProd 0 0 (k μ (Q μ)) (k μ (f1ZAdjoint 0 (Q μ))) n p.1 p.2 :=
          hSymProdEq Ut 0 0 _ _ _ _ hK.2.2.1 (fun _ _ _ => rfl)
            (fun a q hmem => (hAdj a q hmem).symm) n p hp
        _ = k μ (f1ZProd 0 0 (Q μ) (f1ZAdjoint 0 (Q μ))) n p.1 p.2 :=
          (hki.2.2.2.2.2.1 0 0 _ _ hq hqa n p hp).symm
        _ = f1ZOne n p.1 p.2 := (hki.1 _ _ hUnit.2.2.1 n p hp).trans (hki.2.1 n p hp)
    refine ⟨hFirst,hLeft,hRight,?_⟩
    intro m D hD
    have hD' := hSymRestr m Us Urev D hK.1 hK.2.1 hUrUs hD
    have hQD : f1ZIsAnalytic m Urev (f1ZProd 0 m (Q μ) D) := by
      simpa only [zero_add] using hSymProd 0 m Urev (Q μ) D hq hD'
    have hPhiD := ((hφLoc μ hμ).2.2.2.2.1 m D hD).1
    have hConj := hUnit.2.2.2.2.1 m D hD'
    have hKQD := hki.2.2.2.2.2.1 0 m (Q μ) D hq hD'
    intro n p hp
    calc
      _ = k μ (ρ μ D) n p.1 p.2 := (hKKI μ hμ m _ hPhiD n p hp).symm
      _ = k μ (f1ZProd m 0 (f1ZProd 0 m (Q μ) D) (f1ZAdjoint 0 (Q μ))) n p.1 p.2 :=
        hki.1 _ _ hConj n p hp
      _ = f1ZProd m 0 (k μ (f1ZProd 0 m (Q μ) D)) (k μ (f1ZAdjoint 0 (Q μ))) n p.1 p.2 :=
        hki.2.2.2.2.2.1 m 0 _ _ hQD hqa n p hp
      _ = f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ D)) (f1ZAdjoint 0 (P μ)) n p.1 p.2 :=
        hSymProdEq Ut m 0 _ _ _ _ hK.2.2.1 hKQD hAdj n p hp
  have hForward (μ : E) (hμ : μ ∈ Ω) :
      ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (B μ v) (h4GermStdModAct (P μ) (A μ v)) := by
    obtain ⟨hMA,hMB,_,hBL,hBR,hBC,hBS,hroot,hJe,hJₐ,hJᵦ⟩ := hMod μ hμ
    have hUConj := hUnitAndConj μ hμ
    exact hSquare Vs Vt rZ rTh Ut (k μ) (old μ) (P μ) (A μ) (B μ) id id (BI μ) (root μ)
      hVs hVsPre hVsNe hVt hZ hTh hK.2.2.1 hK.2.2.2.1 hWtLift (h2_family_pointwise hP hμ)
      hUConj.1 hUConj.2.1
      (fun m D hD => ⟨hNewAn μ hμ m D hD,hOldAn μ hμ m D hD,hUConj.2.2.2 m D hD⟩)
      hMA hMB hBL hBR hBC hBS hroot (fun h0 => hJe (hJᵦ.symm.trans h0)) (hJₐ.trans hJᵦ.symm)
  have hReverse (μ : E) (hμ : μ ∈ Ω) :
      ∀ d w, opModIsAnalytic d Wt w →
        opModEqOn Ws (BI μ w) (AI μ (h4GermStdModAct (f1ZAdjoint 0 (P μ)) w)) := by
    obtain ⟨hMA,hMB,hAR,hBL,_,hBC,_⟩ := hMod μ hμ
    have hp := h2_family_pointwise hP hμ
    have hpa := h2_family_pointwise hPa hμ
    exact inverse_comparison_through_unit (hForward μ hμ) hMA.2.2.2.1 hMB.2.2.2.1 hAR hBL hBC hp hpa
      (hUnitAndConj μ hμ).2.2.1 (hSymProd 0 0 Ut _ _ hp hpa)
      (hSymBase Ut hK.2.2.1 hK.2.2.2.1).1 hTa hTc hTId hTAssoc
  have hGenS := standard_generator_family hA (E := E) (Ω := Ω) hVs
  have hGenT := standard_generator_family hA (E := E) (Ω := Ω) hVt
  have hBFam := moving_presented_joint_of_eqOn hΩ hVt
    (fun μ hμ => (hMod μ hμ).2.1.2.2.2.1 0 _ (hGenS.1 μ hμ))
    (fun μ hμ => hForward μ hμ 0 _ (hGenS.1 μ hμ))
    (standard_action_family hA hB1 hU hΩ hVt hRZ hRTh hP hAGen)
  have hBIFam := moving_presented_joint_of_eqOn hΩ hVs
    (fun μ hμ => ((hMod μ hμ).2.2.2.2.1 0 _ (hGenT.1 μ hμ)).1)
    (fun μ hμ => hReverse μ hμ 0 _ (hGenT.1 μ hμ))
    (hAInvFam _ (standard_action_family hA hB1 hU hΩ hVt hRZ hRTh hPa hGenT))
  refine ⟨P,hP,hPa,hBFam,hBIFam,fun μ hμ => ?_⟩
  have hUnits := hUnitAndConj μ hμ
  obtain ⟨_,hMB,_,hBL,hBR,hBC,_⟩ := hMod μ hμ
  exact ⟨hUnits.1,hUnits.2.1,hUnits.2.2.1,hForward μ hμ,hReverse μ hμ,
    inverse_semilinearity_on_same_pair hMB hBC (fun d w hw => (hBR d w hw).1) hBL
      (fun d w hw => (hBR d w hw).2) (hOldInv μ hμ)
      (hOldAn μ hμ) hSAct hTa hTc⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
