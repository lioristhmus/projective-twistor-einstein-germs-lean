module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_root_germ_coordinate_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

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

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private theorem h4_mark_restrict_analytic
    {d : ℤ} {W Z : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (ho : IsOpen Z) (hc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Z)
    (hZW : Z ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d Z v := by
  have hsub : opModToH3Set Z ⊆ opModToH3Set W := fun _ h => hZW h
  exact ⟨fun k hk pt hp => hv.1 k hk pt (hZW hp),
    by rw [h4c2_opModToH3Set_eq]; exact ho.preimage h4c2_h3ToOpPt.continuous,
    fun pt hp c hc0 => (hc _ hp).2 c hc0, fun pt hp => (hc _ hp).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub,
      fun pt hp c hc0 => (hv.2.2.2.2.1 r).2 pt (hsub hp) c hc0⟩,
    fun Z' hZ' hKW => hv.2.2.2.2.2 Z' hZ' (hKW.trans hsub)⟩

private theorem rp_analytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩
private lemma h4s_f1ZIsAnalytic_ofDropQ0 {m : ℤ} {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hf_ana : AnalyticOnNhd ℂ f U) (hf_hom : f1IsHomog m U f) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, not_le.mpr hd], hOU, hCU,
    fun r => by
      have hle : m - (r : ℤ) ≤ m := by omega
      have hn : (m - (m - (r : ℤ))).toNat = r := by omega
      by_cases hr : r = 0
      · subst hr
        have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) 0 = f :=
          funext fun q => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        refine ⟨by rw [heq]; exact hf_ana, fun q hq c hc => by
          simpa only [heq, Nat.cast_zero, sub_zero] using hf_hom q hq c hc⟩
      · have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) r = fun _ => 0 :=
          funext fun _ => by simp [f1Piece, f1ToDrop, f1OfDrop, hle, f1DropQ0, hr]
        exact ⟨by rw [heq]; exact analyticOnNhd_const,
          fun q _ c _ => by simp [heq]⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf_ana.continuousOn.mono hKU)
  refine ⟨max C 0, 1, le_max_right C 0, zero_lt_one, fun r q hq => ?_⟩
  have hle : m - (r : ℤ) ≤ m := by omega
  have hn : (m - (m - (r : ℤ))).toNat = r := by omega
  by_cases hr : r = 0
  · subst hr
    simpa only [f1ToDrop, Nat.cast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
      Int.toNat_zero, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using
      (hC q hq).trans (le_max_left C 0)
  · simp only [f1ToDrop, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]; positivity

private theorem root_lower_order {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) (hz : ∀ p ∈ W, v 0 p.1 p.2 = 0) :
    opModIsAnalytic (-1) W v := by
  have hs (r : ℕ) : (-1 : ℤ) - (r : ℤ) = 0 - ((r + 1 : ℕ) : ℤ) := by omega
  have hf (r : ℕ) : h3ModPiece (opModToH3Form (-1) v) r =
      h3ModPiece (opModToH3Form 0 v) (r + 1) := by
    funext p
    simp only [h3ModPiece, opModToH3Form, hs]
  refine ⟨fun d hd p hp => ?_, hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => by rw [hf, hs]; exact hv.2.2.2.2.1 (r + 1), ?_⟩
  · by_cases hd0 : d = 0
    · subst d; exact hz p hp
    · exact hv.1 d (by omega) p hp
  intro K hK hKsub
  obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKsub
  refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r p hp => ?_⟩
  change ‖v ((-1 : ℤ) - (r : ℤ)) (p.1 0, p.1 1) p.2‖ ≤ _
  rw [hs]
  have h1 := hG (r + 1) p hp
  change ‖v (0 - ((r + 1 : ℕ) : ℤ)) (p.1 0, p.1 1) p.2‖ ≤ _ at h1
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hfac : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _)
  calc
    _ ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
    _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ, pow_succ]; ring

private theorem root_extend {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (angle : F1PhasePt → ℂ × ℂ) (hAngle : AnalyticOnNhd ℂ angle (O.UOp i))
    (hScale : ∀ w ∈ O.UOp i, ∀ c : ℂ, c ≠ 0 → angle (w.1, c • w.2) = angle w)
    (hRet : ∀ p ∈ O.modDom x i, angle (h1SymbolSkyLift O x i p) = p.1)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (hL : OpModDomLiftsInto O x i U W)
    (v : H1SymbolSection W) :
    ∃ U' ⊆ U, OpModDomLiftsInto O x i U' W ∧
      ∃ P, f1ZIsAnalytic 0 U' P ∧
        ∀ p ∈ W, f1Principal 0 P (h1SymbolSkyLift O x i p) = opModPrincipal 0 v.val p.1 p.2 := by
  obtain ⟨hUo,hUc,hUU,hWo,hWc,hWW,hWl⟩ := hL
  let B := fun w : F1PhasePt => (angle w, (1 : ℂ))
  let U' := U ∩ B ⁻¹' W
  have hB : AnalyticOnNhd ℂ B U := fun w hw => (hAngle w (hUU hw)).prod analyticAt_const
  have hU'o : IsOpen U' := hB.continuousOn.isOpen_inter_preimage hUo hWo
  have hU'c : f1IsConic U' := by
    intro w hw c hc
    refine ⟨hUc w hw.1 c hc, ?_⟩
    change (angle (w.1, c • w.2), (1 : ℂ)) ∈ W
    rw [hScale w (hUU hw.1) c hc]
    exact hw.2
  have hL' : OpModDomLiftsInto O x i U' W := by
    refine ⟨hU'o,hU'c,inter_subset_left.trans hUU,hWo,hWc,hWW,?_⟩
    intro p hp
    obtain ⟨hChart,hPhase⟩ := hWl p hp
    refine ⟨hChart,hPhase,?_⟩
    change (angle (h1SymbolSkyLift O x i p), (1 : ℂ)) ∈ W
    rw [hRet p (hWW hp)]
    simpa only [div_mul_cancel₀ _ (hWc p hp).1] using (hWc p hp).2 (1 / p.2)
      (div_ne_zero one_ne_zero (hWc p hp).1)
  let a : F1PhasePt → ℂ := fun w => v.val 0 (angle w) 1
  have ha : AnalyticOnNhd ℂ a U' := by
    intro w hw
    let ψ : F1PhasePt → H3ModPt := fun w => (![ (angle w).1, (angle w).2 ], 1)
    have hψ : AnalyticAt ℂ ψ w := by
      refine (analyticAt_pi_iff.mpr (fun j => ?_)).prod analyticAt_const
      fin_cases j
      · exact analyticAt_fst.comp (hAngle w (hUU hw.1))
      · exact analyticAt_snd.comp (hAngle w (hUU hw.1))
    have hMem : ψ w ∈ opModToH3Set W := by simpa [ψ,opModToH3Set,B] using hw.2
    have hAnalytic := (((v.property.2.2.2.2.1 0).1 (ψ w) hMem).comp hψ)
    simpa [a,ψ,Function.comp_def,h3ModPiece,opModToH3Form] using hAnalytic
  have hah : f1IsHomog 0 U' a := by
    intro w hw c hc
    simp [a,hScale w (hUU hw.1) c hc]
  let P := f1OfDrop 0 (f1DropQ0 a)
  refine ⟨U',inter_subset_left,hL',P,h4s_f1ZIsAnalytic_ofDropQ0 hU'o hU'c ha hah,?_⟩
  intro p hp
  have hp1 : (![p.1.1,p.1.2], p.2) ∈ opModToH3Set W := by
    simpa [opModToH3Set] using hp
  have hs := (v.property.2.2.2.2.1 0).2 (![p.1.1,p.1.2], p.2) hp1 (1 / p.2)
    (div_ne_zero one_ne_zero (hWc p hp).1)
  have hscaled : p.2⁻¹ * p.2 = 1 := inv_mul_cancel₀ (hWc p hp).1
  have ha1 : a (h1SymbolSkyLift O x i p) = v.val 0 p.1 1 := by
    rw [show a (h1SymbolSkyLift O x i p) = v.val 0 (angle (h1SymbolSkyLift O x i p)) 1 from rfl,
      hRet p (hWW hp)]
  rw [show f1Principal 0 P (h1SymbolSkyLift O x i p) = a (h1SymbolSkyLift O x i p) by
    simp [P, f1Principal, f1OfDrop, f1DropQ0], ha1]
  simpa [h3ModPiece,opModToH3Form,opModPrincipal,hscaled] using hs

private theorem root_fibre_read {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ W) (hL : OpModDomLiftsInto O x i U W)
    (hLaw : h4HasOrder0SymbolLawAt O x)
    {a b : H1SymbolSection W} (h : H1SymbolFiberRel O x i U W p a b) :
    opModPrincipal 0 a.val p.1 p.2 = opModPrincipal 0 b.val p.1 p.2 := by
  cases h with
  | agree he => exact he 0 p hp
  | lower v hv he =>
    change a.val 0 p.1 p.2 = b.val 0 p.1 p.2
    rw [he 0 p hp]
    change b.val 0 p.1 p.2 + v.val 0 p.1 p.2 = _
    rw [hv.1 0 (by norm_num) p hp, add_zero]
  | balance P hP v w ha hb =>
    change a.val 0 p.1 p.2 = b.val 0 p.1 p.2
    rw [ha 0 p hp, hb 0 p hp]
    exact congrArg (fun c => w.val 0 p.1 p.2 + c) (hLaw i U W P v.val hL hP v.property p hp)

private theorem root_generator_class {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hp : p ∈ W) (hL : OpModDomLiftsInto O x i U W)
    (hStd : OpIsLocallyStandardModuleAtV2 O x) (hLaw : h4HasOrder0SymbolLawAt O x)
    (v : H1SymbolSection W)
    (P : F1ZSym) (hP : f1ZIsAnalytic 0 U P)
    (hLift : ∀ y ∈ W, f1Principal 0 P (h1SymbolSkyLift O x i y) = opModPrincipal 0 v.val y.1 y.2) :
    ∃ u : H1SymbolSection W,
      u.val = opModSmul (opModPrincipal 0 v.val p.1 p.2) opModGen0 ∧
      (Quot.mk _ v : H1SymbolFiber O x i U W p) = Quot.mk _ u := by
  have hg : opModIsAnalytic 0 W opModGen0 := h4c2_opModGen0_analytic hL.2.2.2.1 hL.2.2.2.2.1
  let g : H1SymbolSection W := ⟨opModGen0,hg⟩
  let z : H1SymbolSection W := ⟨opModSmul 0 opModGen0,h4c2_opModIsAnalytic_smul 0 hg⟩
  let w : H1SymbolSection W := ⟨O.modAct x i P opModGen0, by
    simpa only [add_zero] using hStd.2.2.2.2.2.1 i U W 0 0 P opModGen0 hL hP hg⟩
  let u : H1SymbolSection W := ⟨opModSmul (opModPrincipal 0 v.val p.1 p.2) opModGen0,
    h4c2_opModIsAnalytic_smul _ hg⟩
  let R : H1SymbolSection W := ⟨opModAdd v.val (opModSmul (-1) w.val),
    rp_analytic_add v.property (h4c2_opModIsAnalytic_smul (-1) w.property)⟩
  have hLow : opModIsAnalytic (-1) W R.val := root_lower_order R.property (fun q hq => by
    have h := hLaw i U W P opModGen0 hL hP hg q hq
    change w.val 0 q.1 q.2 =
      f1Principal 0 P (h1SymbolSkyLift O x i q) * opModGen0 0 q.1 q.2 at h
    simp only [opModGen0,ite_true,mul_one] at h
    change v.val 0 q.1 q.2 + -1 * w.val 0 q.1 q.2 = 0
    rw [h, hLift q hq]
    simp [opModPrincipal])
  have hEq : (Quot.mk _ v : H1SymbolFiber O x i U W p) = Quot.mk _ w :=
    Quot.sound (.lower R hLow (fun d q _ => by
      change v.val d q.1 q.2 = w.val d q.1 q.2 + (v.val d q.1 q.2 + -1 * w.val d q.1 q.2)
      ring))
  refine ⟨u,rfl,hEq.trans (Quot.sound (.balance P hP g z ?_ ?_))⟩
  · intro d q _
    simp [w,z,g,opModAdd,opModSmul]
  · intro d q _
    simp [u,z,g,opModAdd,opModSmul,hLift p hp]

private theorem root_inter_pair {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U V : Set F1PhasePt} {W Z : Set ((ℂ × ℂ) × ℂ)}
    (h : OpModDomLiftsInto O x i U W) (k : OpModDomLiftsInto O x i V Z) :
    OpModDomLiftsInto O x i (U ∩ V) (W ∩ Z) := by
  obtain ⟨hU,hUc,hU',hW,hWc,hW',hL⟩ := h
  obtain ⟨kV,kVc,kV',kZ,kZc,kZ',kL⟩ := k
  refine ⟨hU.inter kV,fun w hw c hc => ⟨hUc w hw.1 c hc,kVc w hw.2 c hc⟩,
    fun _ hp => hU' hp.1,hW.inter kZ,?_,fun _ hp => hW' hp.1,?_⟩
  · intro p hp
    exact ⟨(hWc p hp.1).1,fun c hc => ⟨(hWc p hp.1).2 c hc,(kZc p hp.2).2 c hc⟩⟩
  · intro p hp
    exact ⟨(hL p hp.1).1,(hL p hp.1).2,(kL p hp.2).2⟩

theorem S_h_1_generated_root_germ_coordinate_v1_v1 : T_h_1_generated_root_germ_coordinate_v1 := by
  intro ι O x i angle hOpen hConic hAngle hScale hRet hStd hLaw
  have hExt := root_extend O x i angle hAngle hScale hRet
  refine ⟨hExt,?_⟩
  intro p hp
  let ev : H1RootGermV1 O x i p → ℂ :=
    Quot.lift (fun a => opModPrincipal 0 a.rep.val p.1 p.2) (by
      intro a b h
      obtain ⟨U,W,hL,hp',_,_,_,_,v,w,hv,hw,he⟩ := h
      let evW : H1SymbolFiber O x i U W p → ℂ :=
        Quot.lift (fun v => opModPrincipal 0 v.val p.1 p.2) (fun _ _ => root_fibre_read hp' hL hLaw)
      exact (hv 0 p hp').trans ((congrArg evW he).trans (hw 0 p hp').symm))
  let V := O.UOp i
  let Z := O.modDom x i
  have hLocal (a : H1RootGermRepV1 O x i p) :
      ∃ (U : Set F1PhasePt) (hU : U ⊆ a.U) (hL : OpModDomLiftsInto O x i U a.W)
        (u : H1SymbolSection a.W), u.val = opModSmul (opModPrincipal 0 a.rep.val p.1 p.2) opModGen0 ∧
        Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) a =
          Quot.mk _ ⟨U,a.W,hL,a.at_point,u⟩ := by
    obtain ⟨U,hU,hL,P,hP,hP'⟩ := hExt a.U a.W a.lift a.rep
    obtain ⟨u,hu,he⟩ := root_generator_class a.at_point hL hStd hLaw a.rep P hP hP'
    exact ⟨U,hU,hL,u,hu,Quot.sound ⟨U,a.W,hL,a.at_point,hU,Subset.rfl,Subset.rfl,Subset.rfl,
      a.rep,u,fun _ _ _ => rfl,fun _ _ _ => rfl,he⟩⟩
  have hInject : Function.Injective ev := by
    intro a b hab
    revert hab
    refine Quot.inductionOn a (fun ar => Quot.inductionOn b (fun br => ?_))
    intro hab
    obtain ⟨U,_,hL,u,hu,ha⟩ := hLocal ar
    obtain ⟨V,_,hR,v,hv,hb⟩ := hLocal br
    rw [ha,hb]
    have huv : u.val = v.val := by
      rw [hu,hv]
      exact congrArg (fun c => opModSmul c opModGen0) hab
    have hUV := root_inter_pair hL hR
    let r : H1SymbolSection (ar.W ∩ br.W) :=
      ⟨u.val,h4_mark_restrict_analytic hUV.2.2.2.1 hUV.2.2.2.2.1 inter_subset_left u.property⟩
    exact Quot.sound ⟨U ∩ V,ar.W ∩ br.W,hUV,⟨ar.at_point,br.at_point⟩,
      inter_subset_left,inter_subset_right,inter_subset_left,inter_subset_right,r,r,
      fun _ _ _ => rfl,fun d y _ => congrFun (congrFun (congrFun huv.symm d) y.1) y.2,rfl⟩
  -- The full chart cone is a compatible representative window.
  have hLZ : OpModDomLiftsInto O x i V Z := ⟨hOpen,hConic,Subset.rfl,(hStd.1 i).1,
    (hStd.1 i).2,Subset.rfl,fun q hq => ⟨((hStd.2.1 i q.1 q.2).mp hq).2,hStd.2.2.1 i q hq⟩⟩
  have hSurj : Function.Surjective ev := by
    intro c
    let g : H1SymbolSection Z := ⟨opModSmul c opModGen0,
      h4c2_opModIsAnalytic_smul c (h4c2_opModGen0_analytic (hStd.1 i).1 (hStd.1 i).2)⟩
    refine ⟨Quot.mk _ ⟨V,Z,hLZ,hp,g⟩,?_⟩
    change opModPrincipal 0 g.val p.1 p.2 = c
    simp [g,opModPrincipal,opModSmul,opModGen0]
  exact ⟨Equiv.ofBijective ev ⟨hInject,hSurj⟩,fun _ => rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
