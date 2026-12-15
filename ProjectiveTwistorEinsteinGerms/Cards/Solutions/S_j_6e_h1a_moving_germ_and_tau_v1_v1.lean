module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h1a_moving_germ_and_tau_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of S4 Helper H1a (`S_j_6e_h1a_moving_germ_and_tau_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6e_h1a_moving_germ_and_tau_v1_v1`), zero `S_extra_defs`,
zero `C_*`/`S_*`/direct-`D_*` imports, 1 `--uses` theorem card (`T_h_4b1_darboux_refinement_v2`),
zero warnings, zero division by `Λ`, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Module, Phase-Space, and Contact Helpers -/

private def h1a_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h1a_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h1a_h3ToOpPt ⁻¹' W := by
  ext qt; rfl

private theorem h1a_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h1a_opModToH3Set_eq]; exact hWo.preimage h1a_h3ToOpPt.continuous,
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

private theorem h1a_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem h1a_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

private theorem h1a_restrict_analytic {d : ℤ} {W Z : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (ho : IsOpen Z) (hc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Z)
    (hZW : Z ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d Z v := by
  have hsub : opModToH3Set Z ⊆ opModToH3Set W := fun _ h => hZW h
  exact ⟨fun k hk pt hp => hv.1 k hk pt (hZW hp),
    by rw [h1a_opModToH3Set_eq]; exact ho.preimage h1a_h3ToOpPt.continuous,
    fun pt hp c hc0 => (hc _ hp).2 c hc0, fun pt hp => (hc _ hp).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub,
      fun pt hp c hc0 => (hv.2.2.2.2.1 r).2 pt (hsub hp) c hc0⟩,
    fun Z' hZ' hKW => hv.2.2.2.2.2 Z' hZ' (hKW.trans hsub)⟩

private theorem h1a_lower_order {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) (hz : ∀ p ∈ W, v 0 p.1 p.2 = 0) :
    opModIsAnalytic (-1) W v := by
  have hs (r : ℕ) : (-1 : ℤ) - (r : ℤ) = 0 - ((r + 1 : ℕ) : ℤ) := by omega
  have hf (r : ℕ) : h3ModPiece (opModToH3Form (-1) v) r =
      h3ModPiece (opModToH3Form 0 v) (r + 1) := by
    funext p; simp only [h3ModPiece, opModToH3Form, hs]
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
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  have hfac : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _)
  calc _ ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
    _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ, pow_succ]; ring

private lemma h1a_f1ZIsAnalytic_ofDropQ0 {m : ℤ} {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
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
        exact ⟨by rw [heq]; exact analyticOnNhd_const, fun _ _ _ _ => by simp [heq]⟩,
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

private lemma h1a_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h1a_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h1a_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) :=
  h1a_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc) hq)

private lemma h1a_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h1a_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring

private lemma h1a_phaseToContact_analyticAt {w : F1PhasePt} (hw : w ∈ f1ConicSector) :
    AnalyticAt ℂ f1PhaseToContact w := by
  rw [analyticAt_pi_iff]
  intro i
  have hfst : AnalyticAt ℂ (fun q : F1PhasePt => q.1) w := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : F1PhasePt => q.2) w := analyticAt_snd
  have hproj : ∀ k : Fin 3, AnalyticAt ℂ (fun v : Fin 3 → ℂ => v k) w.1 := fun k =>
    (ContinuousLinearMap.proj (R := ℂ) k).analyticAt w.1
  have hproj2 : ∀ k : Fin 3, AnalyticAt ℂ (fun v : Fin 3 → ℂ => v k) w.2 := fun k =>
    (ContinuousLinearMap.proj (R := ℂ) k).analyticAt w.2
  fin_cases i
  · exact (hproj 0).comp hfst
  · exact (hproj 1).comp hfst
  · exact ((hproj2 1).comp hsnd).div ((hproj2 0).comp hsnd) hw
  · exact ((hproj2 2).comp hsnd).div ((hproj2 0).comp hsnd) hw
  · exact (hproj 2).comp hfst

private lemma h1a_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := fun w hw =>
    (h1a_phaseToContact_analyticAt (hU hw)).continuousAt.continuousWithinAt
  have hPhiU : ContinuousOn (fun q => phi (f1PhaseToContact q)) U := hphi.comp hP hMap
  have hcU : ContinuousOn (fun q => (c (f1PhaseToContact q))⁻¹ * q.2 0) U :=
    ((hc.comp hP hMap).inv₀ fun q hq => hcnz _ (hMap hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact ((continuous_apply (0 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (1 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (4 : Fin 5)).comp_continuousOn hPhiU)
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact hcU
    · exact hcU.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiU)
    · exact hcU.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiU)

private def h1a_p9ToH2_clm : P9Pt →L[ℂ] H2ContactPt :=
  let e : P9Pt →ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  e.toContinuousLinearMap

private lemma h1a_p9ToH2_h2ToP9 (z : H2ContactPt) : p9ToH2Pt (h2ToP9Pt z) = z :=
  Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private theorem h1a_p1p1_same (a b : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → q.1 ≠ 0) (h2 : a.2 ≠ b.2 → q.2 ≠ 0) :
    P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := by
  refine ⟨?_, ?_⟩
  · by_cases he : a.1 = b.1
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  · by_cases he : a.2 = b.2
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩

private theorem h1a_inter_pair {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U V : Set F1PhasePt} {W Z : Set ((ℂ × ℂ) × ℂ)}
    (h : OpModDomLiftsInto O x i U W) (k : OpModDomLiftsInto O x i V Z) :
    OpModDomLiftsInto O x i (U ∩ V) (W ∩ Z) := by
  obtain ⟨hU, hUc, hU', hW, hWc, hW', hL⟩ := h
  obtain ⟨kV, kVc, _, kZ, kZc, _, kL⟩ := k
  refine ⟨hU.inter kV, fun w hw c hc => ⟨hUc w hw.1 c hc, kVc w hw.2 c hc⟩,
    fun _ hp => hU' hp.1, hW.inter kZ, ?_, fun _ hp => hW' hp.1, ?_⟩
  · intro p hp
    exact ⟨(hWc p hp.1).1, fun c hc => ⟨(hWc p hp.1).2 c hc, (kZc p hp.2).2 c hc⟩⟩
  · intro p hp
    exact ⟨(hL p hp.1).1, (hL p hp.1).2, (kL p hp.2).2⟩

/-! ### 2. Local Darboux Angle Retraction, Germ Coordinates, and Moving `tauMod` Law -/

private theorem h1a_local_angle_retraction {ι : Type}
    (O : IndependentOperatorTuple ι) (Lam : ℂ)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hDarb : h4IsDarbouxCalibratedAffine (opToCalibratedAffine O))
    (h4b1 : T_h_4b1_darboux_refinement_v2) :
    ∃ W_st : Set MPt, W_st ∈ 𝓝 (0 : MPt) ∧ IsOpen W_st ∧
      ∀ (x : MPt), x ∈ W_st → OpIsLocallyStandardModuleAtV2 O x →
        ∀ (i : ι) (pt0 : (ℂ × ℂ) × ℂ), pt0 ∈ O.modDom x i →
          ∃ (U_loc : Set F1PhasePt) (W_loc : Set ((ℂ × ℂ) × ℂ)) (angle : F1PhasePt → ℂ × ℂ),
            OpModDomLiftsInto O x i U_loc W_loc ∧ pt0 ∈ W_loc ∧
            AnalyticOnNhd ℂ angle U_loc ∧
            (∀ w ∈ U_loc, ∀ c : ℂ, c ≠ 0 → angle (w.1, c • w.2) = angle w) ∧
            ∀ p ∈ W_loc, angle (h1SymbolSkyLift O x i p) = p.1 := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_st, hWst_nhds, hWst_o, hSt⟩ := h4b1.2.1 Lam ι (opToCalibratedAffine O) hCal hDarb
  refine ⟨W_st, hWst_nhds, hWst_o, fun x hx hStd i pt0 hpt0 => ?_⟩
  let σ := O.modPatch i
  have hIn0 : AtlasInChart O.OY (O.Q x σ.1 σ.2 pt0.1) i := ((hStd.2.1 i pt0.1 pt0.2).mp hpt0).2
  have ht0_ne : pt0.2 ≠ 0 := ((hStd.2.1 i pt0.1 pt0.2).mp hpt0).1
  obtain ⟨W_x, V, rZ, rTheta, r_c, Phi_st, PhiInv_st, c_st,
    _, hxW, _, hVo, _, hq0V, hrZ, hrTh, hrc, hPhiAn, hInvAn, hcAn, hcnz, hPhi0, _, hLeft, _,
    _, _, _, _, _, _, hAxis⟩ := hSt x hx σ.1 σ.2 pt0.1 i hIn0
  have hPhi_x_an : AnalyticOnNhd ℂ (Phi_st x) (Metric.ball (0 : H2ContactPt) r_c) := fun u hu =>
    (hPhiAn (x, u) ⟨hxW, hu⟩).comp (analyticAt_const.prod analyticAt_id)
  have hInv_x_an : AnalyticOnNhd ℂ (PhiInv_st x) (Metric.ball (Phi_st x 0) r_c) := fun u hu =>
    (hInvAn (x, u) ⟨hxW, hu⟩).comp (analyticAt_const.prod analyticAt_id)
  have hc_x_an : AnalyticOnNhd ℂ (c_st x) (Metric.ball (0 : H2ContactPt) r_c) := fun u hu =>
    (hcAn (x, u) ⟨hxW, hu⟩).comp (analyticAt_const.prod analyticAt_id)
  have hLeft_x : ∀ᶠ u : H2ContactPt in 𝓝 (0 : H2ContactPt), PhiInv_st x (Phi_st x u) = u :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hLeft
  have hcnz_ev : ∀ᶠ u : H2ContactPt in 𝓝 (0 : H2ContactPt), c_st x u ≠ 0 :=
    (hc_x_an 0 (Metric.mem_ball_self hrc)).continuousAt.eventually_ne hcnz
  have hball_ev : ∀ᶠ u : H2ContactPt in 𝓝 (0 : H2ContactPt),
      Phi_st x u ∈ Metric.ball (Phi_st x 0) r_c :=
    (hPhi_x_an 0 (Metric.mem_ball_self hrc)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (Phi_st x 0) hrc)
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.eventually_nhds_iff.mp
    ((hLeft_x.and hcnz_ev).and (hball_ev.and (Metric.ball_mem_nhds (0 : H2ContactPt) hrc)))
  let q0 : H3ModQ := ![pt0.1.1, pt0.1.2]
  let a_neg : H2ContactPt := (0, ![-pt0.1.1, -pt0.1.2], ![0, 0])
  let toU : H3ModQ → H2ContactPt := fun q => (0, fun k => q k + (![-pt0.1.1, -pt0.1.2] : H3ModQ) k, ![0, 0])
  have htoU_cont : Continuous toU :=
    continuous_const.prodMk ((continuous_pi fun k => (continuous_apply k).add continuous_const).prodMk
      continuous_const)
  have htoU_q0 : toU q0 = 0 := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
    · fin_cases k <;> simp [toU, q0]
    · fin_cases k <;> rfl
  let V0 : Set H3ModQ :=
    V ∩ (toU ⁻¹' Metric.ball (0 : H2ContactPt) r1) ∩
      {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i}
  have hV0_o : IsOpen V0 :=
    (hVo.inter (Metric.isOpen_ball.preimage htoU_cont)).inter
      ((hStd.1 i).1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const))
  have hq0V0 : q0 ∈ V0 := by
    refine ⟨⟨hq0V, by simp only [Set.mem_preimage, htoU_q0]; exact Metric.mem_ball_self hr1_pos⟩, ?_⟩
    exact (hStd.2.1 i pt0.1 1).mpr ⟨one_ne_zero, hIn0⟩
  have hSky_eq : ∀ q ∈ V0,
      atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) i = h2ToP9Pt (Phi_st x (toU q)) := by
    intro q hq
    let ax : F1PhasePt := h1SymbolAxis q
    have hBas : h3BaseQ ax = q := funext fun k => by fin_cases k <;> rfl
    have hax_tube : ax ∈ h3Tube V rZ rTheta := by
      refine ⟨one_ne_zero, by rw [hBas]; exact hq.1.1, ?_, ?_, ?_⟩
      · simpa [ax, h1SymbolAxis] using hrZ
      · simpa [ax, h1SymbolAxis] using hrTh
      · simpa [ax, h1SymbolAxis] using hrTh
    have hax_lam : ax ∈ h3Lambda0Set := ⟨rfl, rfl, rfl, one_ne_zero⟩
    obtain ⟨t', ht', heq⟩ := hAxis x hxW ax ⟨hax_tube, hax_lam⟩
    have htr : h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact ax)) = toU q := by
      refine Prod.ext (by simp [toU, a_neg, h2ContactTrans, p9ToH2Pt, f1PhaseToContact, ax, h1SymbolAxis])
        (Prod.ext (funext fun k => by fin_cases k <;> rfl)
          (funext fun k => by fin_cases k <;> simp [toU, a_neg, h2ContactTrans, p9ToH2Pt, f1PhaseToContact, ax, h1SymbolAxis]))
    have hu1 : dist (toU q) 0 < r1 := Metric.mem_ball.mp hq.1.2
    have hcne : c_st x (h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact ax))) ≠ 0 := by
      rw [htr]; exact (hr1 hu1).1.2
    have hP1 := congrArg f1PhaseToContact heq
    rw [h1a_phaseToContact_symplect _ _ one_ne_zero hcne,
      h1a_phaseToContact_contactToPhase _ ht', htr] at hP1
    have hq2 : (h3BaseQ ax 0, h3BaseQ ax 1) = (q 0, q 1) := by rw [hBas]
    rw [hq2] at hP1
    exact hP1.symm
  let U_loc : Set F1PhasePt :=
    O.UOp i ∩ {w ∈ f1ConicSector | p9ToH2Pt (f1PhaseToContact w) ∈ Metric.ball (Phi_st x 0) r_c}
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V0
  let angle : F1PhasePt → ℂ × ℂ := fun w =>
    let v := (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.1
    (v 0 + pt0.1.1, v 1 + pt0.1.2)
  have hConic_open : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have hUloc_o : IsOpen U_loc := by
    have hCont : ContinuousOn (fun w => p9ToH2Pt (f1PhaseToContact w)) f1ConicSector := fun w hw => by
      change ContinuousWithinAt (h1a_p9ToH2_clm ∘ f1PhaseToContact) f1ConicSector w
      exact (h1a_p9ToH2_clm.continuous.continuousAt.comp
        (h1a_phaseToContact_analyticAt hw).continuousAt).continuousWithinAt
    exact (hO.1.1 i).1.inter (hCont.isOpen_inter_preimage hConic_open Metric.isOpen_ball)
  have hUloc_c : f1IsConic U_loc := by
    intro w hw c hc
    refine ⟨(hO.1.1 i).2 w hw.1 c hc, mul_ne_zero hc hw.2.1, ?_⟩
    simpa only [h1a_phaseToContact_conic hc] using hw.2.2
  have hWloc_o : IsOpen W_loc :=
    (hV0_o.preimage (continuous_pi fun k => by
      fin_cases k
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  have hWloc_c : ∀ p ∈ W_loc, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_loc :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hWloc_sub : W_loc ⊆ O.modDom x i := fun p hp =>
    (hStd.2.1 i p.1 p.2).mpr ⟨hp.2, ((hStd.2.1 i p.1 1).mp hp.1.2).2⟩
  have hLloc : OpModDomLiftsInto O x i U_loc W_loc := by
    refine ⟨hUloc_o, hUloc_c, inter_subset_left, hWloc_o, hWloc_c, hWloc_sub, fun p hp => ?_⟩
    have hmod : p ∈ O.modDom x i := hWloc_sub hp
    have hIn : AtlasInChart O.OY (O.Q x σ.1 σ.2 p.1) i := ((hStd.2.1 i p.1 p.2).mp hmod).2
    refine ⟨hIn, hStd.2.2.1 i p hmod, ?_, ?_⟩
    · simpa [f1ConicSector, f1ContactToPhase] using hp.2
    · rw [h1a_phaseToContact_contactToPhase _ hp.2]
      have hy := hSky_eq (![p.1.1, p.1.2]) hp.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy
      rw [hy, h1a_p9ToH2_h2ToP9]
      exact (hr1 (Metric.mem_ball.mp hp.1.1.2)).2.1
  have hAngle_an : AnalyticOnNhd ℂ angle U_loc := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) w := by
      change AnalyticAt ℂ (h1a_p9ToH2_clm ∘ f1PhaseToContact) w
      exact (h1a_p9ToH2_clm.analyticAt _).comp (h1a_phaseToContact_analyticAt hw.2.1)
    have h2 : AnalyticAt ℂ (fun q => PhiInv_st x (p9ToH2Pt (f1PhaseToContact q))) w :=
      AnalyticAt.comp (f := fun q => p9ToH2Pt (f1PhaseToContact q)) (hInv_x_an _ hw.2.2) h1
    have h3 : AnalyticAt ℂ (fun q => (PhiInv_st x (p9ToH2Pt (f1PhaseToContact q))).2.1) w :=
      analyticAt_fst.comp (analyticAt_snd.comp h2)
    have hp0 : AnalyticAt ℂ (fun v : H3ModQ => v 0) ((PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.1) :=
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt _
    have hp1 : AnalyticAt ℂ (fun v : H3ModQ => v 1) ((PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.1) :=
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt _
    exact ((AnalyticAt.comp (f := fun q => (PhiInv_st x (p9ToH2Pt (f1PhaseToContact q))).2.1) hp0 h3).add
        analyticAt_const).prod
      ((AnalyticAt.comp (f := fun q => (PhiInv_st x (p9ToH2Pt (f1PhaseToContact q))).2.1) hp1 h3).add
        analyticAt_const)
  refine ⟨U_loc, W_loc, angle, hLloc, ⟨hq0V0, ht0_ne⟩, hAngle_an,
    fun w _ c hc => by simp only [angle, h1a_phaseToContact_conic hc], fun p hp => ?_⟩
  dsimp only [angle, h1SymbolSkyLift]
  rw [h1a_phaseToContact_contactToPhase _ hp.2]
  have hy := hSky_eq (![p.1.1, p.1.2]) hp.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy
  rw [hy, h1a_p9ToH2_h2ToP9, (hr1 (Metric.mem_ball.mp hp.1.1.2)).1.1]
  ext <;> simp [toU]

private theorem h1a_local_symbol_extend {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) {U_loc : Set F1PhasePt} {W_loc : Set ((ℂ × ℂ) × ℂ)}
    {angle : F1PhasePt → ℂ × ℂ}
    (hLloc : OpModDomLiftsInto O x i U_loc W_loc)
    (hAngle : AnalyticOnNhd ℂ angle U_loc)
    (hScale : ∀ w ∈ U_loc, ∀ c : ℂ, c ≠ 0 → angle (w.1, c • w.2) = angle w)
    (hRet : ∀ p ∈ W_loc, angle (h1SymbolSkyLift O x i p) = p.1)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {pt0 : (ℂ × ℂ) × ℂ}
    (hL : OpModDomLiftsInto O x i U W) (hpt0 : pt0 ∈ W) (hpt0_loc : pt0 ∈ W_loc)
    (v : H1SymbolSection W) :
    ∃ (U' : Set F1PhasePt) (W' : Set ((ℂ × ℂ) × ℂ)),
      U' ⊆ U ∧ W' ⊆ W ∧ pt0 ∈ W' ∧ OpModDomLiftsInto O x i U' W' ∧
      ∃ P : F1ZSym, f1ZIsAnalytic 0 U' P ∧
        ∀ p ∈ W', f1Principal 0 P (h1SymbolSkyLift O x i p) = opModPrincipal 0 v.val p.1 p.2 := by
  have hL1 := h1a_inter_pair hL hLloc
  let U1 := U ∩ U_loc
  let W1 := W ∩ W_loc
  let B : F1PhasePt → (ℂ × ℂ) × ℂ := fun w => (angle w, (1 : ℂ))
  let U' := U1 ∩ B ⁻¹' W1
  have hB : AnalyticOnNhd ℂ B U1 := fun w hw => (hAngle w hw.2).prod analyticAt_const
  have hU'o : IsOpen U' := hB.continuousOn.isOpen_inter_preimage hL1.1 hL1.2.2.2.1
  have hU'c : f1IsConic U' := by
    intro w hw c hc
    refine ⟨hL1.2.1 w hw.1 c hc, ?_⟩
    change (angle (w.1, c • w.2), (1 : ℂ)) ∈ W1
    rw [hScale w hw.1.2 c hc]
    exact hw.2
  have hL' : OpModDomLiftsInto O x i U' W1 := by
    refine ⟨hU'o, hU'c, inter_subset_left.trans hL1.2.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1,
      hL1.2.2.2.2.2.1, fun p hp => ?_⟩
    obtain ⟨hChart, hPhase⟩ := hL1.2.2.2.2.2.2 p hp
    refine ⟨hChart, hPhase, ?_⟩
    change (angle (h1SymbolSkyLift O x i p), (1 : ℂ)) ∈ W1
    rw [hRet p hp.2]
    simpa only [div_mul_cancel₀ _ (hL1.2.2.2.2.1 p hp).1] using
      (hL1.2.2.2.2.1 p hp).2 (1 / p.2) (div_ne_zero one_ne_zero (hL1.2.2.2.2.1 p hp).1)
  let a : F1PhasePt → ℂ := fun w => v.val 0 (angle w) 1
  have ha : AnalyticOnNhd ℂ a U' := by
    intro w hw
    let ψ : F1PhasePt → H3ModPt := fun q => (![(angle q).1, (angle q).2], 1)
    have hψ : AnalyticAt ℂ ψ w := by
      refine (analyticAt_pi_iff.mpr fun j => ?_).prod analyticAt_const
      fin_cases j
      · exact analyticAt_fst.comp (hAngle w hw.1.2)
      · exact analyticAt_snd.comp (hAngle w hw.1.2)
    have hMem : ψ w ∈ opModToH3Set W := by simpa [ψ, opModToH3Set, B] using hw.2.1
    simpa [a, ψ, Function.comp_def, h3ModPiece, opModToH3Form] using
      ((v.property.2.2.2.2.1 0).1 (ψ w) hMem).comp hψ
  have hah : f1IsHomog 0 U' a := fun w hw c hc => by simp [a, hScale w hw.1.2 c hc]
  let P := f1OfDrop 0 (f1DropQ0 a)
  refine ⟨U', W1, inter_subset_left.trans inter_subset_left, inter_subset_left,
    ⟨hpt0, hpt0_loc⟩, hL', P, h1a_f1ZIsAnalytic_ofDropQ0 hU'o hU'c ha hah, fun p hp => ?_⟩
  have hp1 : (![p.1.1, p.1.2], p.2) ∈ opModToH3Set W := by simpa [opModToH3Set] using hp.1
  have hs := (v.property.2.2.2.2.1 0).2 (![p.1.1, p.1.2], p.2) hp1 (1 / p.2)
    (div_ne_zero one_ne_zero (hL1.2.2.2.2.1 p hp).1)
  have hscaled : p.2⁻¹ * p.2 = 1 := inv_mul_cancel₀ (hL1.2.2.2.2.1 p hp).1
  have ha1 : a (h1SymbolSkyLift O x i p) = v.val 0 p.1 1 := by
    change v.val 0 (angle (h1SymbolSkyLift O x i p)) 1 = _; rw [hRet p hp.2]
  rw [show f1Principal 0 P (h1SymbolSkyLift O x i p) = a (h1SymbolSkyLift O x i p) by
    simp [P, f1Principal, f1OfDrop, f1DropQ0], ha1]
  simpa [h3ModPiece, opModToH3Form, opModPrincipal, hscaled] using hs

private theorem h1a_fibre_read {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ W) (hL : OpModDomLiftsInto O x i U W)
    (hLaw : h4HasOrder0SymbolLawAt O x)
    {a b : H1SymbolSection W} (h : H1SymbolFiberRel O x i U W p a b) :
    opModPrincipal 0 a.val p.1 p.2 = opModPrincipal 0 b.val p.1 p.2 := by
  cases h with
  | agree he => exact he 0 p hp
  | lower v hv he =>
    change a.val 0 p.1 p.2 = b.val 0 p.1 p.2
    rw [he 0 p hp]; change b.val 0 p.1 p.2 + v.val 0 p.1 p.2 = _
    rw [hv.1 0 (by norm_num) p hp, add_zero]
  | balance P hP v w ha hb =>
    change a.val 0 p.1 p.2 = b.val 0 p.1 p.2
    rw [ha 0 p hp, hb 0 p hp]
    exact congrArg (fun c => w.val 0 p.1 p.2 + c) (hLaw i U W P v.val hL hP v.property p hp)

private theorem h1a_generator_class {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hp : p ∈ W) (hL : OpModDomLiftsInto O x i U W)
    (hStd : OpIsLocallyStandardModuleAtV2 O x) (hLaw : h4HasOrder0SymbolLawAt O x)
    (v : H1SymbolSection W) (P : F1ZSym) (hP : f1ZIsAnalytic 0 U P)
    (hLift : ∀ y ∈ W, f1Principal 0 P (h1SymbolSkyLift O x i y) = opModPrincipal 0 v.val y.1 y.2) :
    ∃ u : H1SymbolSection W,
      u.val = opModSmul (opModPrincipal 0 v.val p.1 p.2) opModGen0 ∧
      (Quot.mk _ v : H1SymbolFiber O x i U W p) = Quot.mk _ u := by
  have hg : opModIsAnalytic 0 W opModGen0 := h1a_opModGen0_analytic hL.2.2.2.1 hL.2.2.2.2.1
  let g : H1SymbolSection W := ⟨opModGen0, hg⟩
  let z : H1SymbolSection W := ⟨opModSmul 0 opModGen0, h1a_opModIsAnalytic_smul 0 hg⟩
  let w : H1SymbolSection W := ⟨O.modAct x i P opModGen0, by
    simpa only [add_zero] using hStd.2.2.2.2.2.1 i U W 0 0 P opModGen0 hL hP hg⟩
  let u : H1SymbolSection W := ⟨opModSmul (opModPrincipal 0 v.val p.1 p.2) opModGen0,
    h1a_opModIsAnalytic_smul _ hg⟩
  let R : H1SymbolSection W := ⟨opModAdd v.val (opModSmul (-1) w.val),
    h1a_opModIsAnalytic_add v.property (h1a_opModIsAnalytic_smul (-1) w.property)⟩
  have hLow : opModIsAnalytic (-1) W R.val := h1a_lower_order R.property (fun q hq => by
    have h := hLaw i U W P opModGen0 hL hP hg q hq
    change w.val 0 q.1 q.2 =
      f1Principal 0 P (h1SymbolSkyLift O x i q) * opModGen0 0 q.1 q.2 at h
    simp only [opModGen0, ite_true, mul_one] at h
    change v.val 0 q.1 q.2 + -1 * w.val 0 q.1 q.2 = 0
    rw [h, hLift q hq]; simp [opModPrincipal])
  have hEq : (Quot.mk _ v : H1SymbolFiber O x i U W p) = Quot.mk _ w :=
    Quot.sound (.lower R hLow (fun d q _ => by
      change v.val d q.1 q.2 = w.val d q.1 q.2 + (v.val d q.1 q.2 + -1 * w.val d q.1 q.2); ring))
  refine ⟨u, rfl, hEq.trans (Quot.sound (.balance P hP g z ?_ ?_))⟩
  · intro d q _; simp [w, z, g, opModAdd, opModSmul]
  · intro d q _; simp [u, z, g, opModAdd, opModSmul, hLift p hp]

private theorem h1a_moving_germ_coord {ι : Type} (O : IndependentOperatorTuple ι) (Lam : ℂ)
    (hO : IsIndependentOperatorObjectV2 Lam O) (x : MPt) (i : ι) (p : (ℂ × ℂ) × ℂ)
    (hp : p ∈ O.modDom x i) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hLaw : h4HasOrder0SymbolLawAt O x)
    {U_loc : Set F1PhasePt} {W_loc : Set ((ℂ × ℂ) × ℂ)} {angle : F1PhasePt → ℂ × ℂ}
    (hLloc : OpModDomLiftsInto O x i U_loc W_loc) (hp_loc : p ∈ W_loc)
    (hAngle : AnalyticOnNhd ℂ angle U_loc)
    (hScale : ∀ w ∈ U_loc, ∀ c : ℂ, c ≠ 0 → angle (w.1, c • w.2) = angle w)
    (hRet : ∀ q ∈ W_loc, angle (h1SymbolSkyLift O x i q) = q.1) :
    ∃ E : H1RootGermV1 O x i p ≃ ℂ,
      ∀ v : H1RootGermRepV1 O x i p, E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2 := by
  let ev : H1RootGermV1 O x i p → ℂ :=
    Quot.lift (fun a => opModPrincipal 0 a.rep.val p.1 p.2) (by
      intro a b h
      obtain ⟨U, W, hL, hp', _, _, _, _, v, w, hv, hw, he⟩ := h
      let evW : H1SymbolFiber O x i U W p → ℂ :=
        Quot.lift (fun s => opModPrincipal 0 s.val p.1 p.2) (fun _ _ => h1a_fibre_read hp' hL hLaw)
      exact (hv 0 p hp').trans ((congrArg evW he).trans (hw 0 p hp').symm))
  have hLocal (a : H1RootGermRepV1 O x i p) :
      ∃ (U' : Set F1PhasePt) (W' : Set ((ℂ × ℂ) × ℂ))
        (hL' : OpModDomLiftsInto O x i U' W') (hp' : p ∈ W') (u : H1SymbolSection W'),
        u.val = opModSmul (opModPrincipal 0 a.rep.val p.1 p.2) opModGen0 ∧
        Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) a =
          Quot.mk _ ⟨U', W', hL', hp', u⟩ := by
    obtain ⟨U', W', hU', hW', hp', hL', P, hP, hP'⟩ :=
      h1a_local_symbol_extend O x i hLloc hAngle hScale hRet a.lift a.at_point hp_loc a.rep
    let a' : H1SymbolSection W' :=
      ⟨a.rep.val, h1a_restrict_analytic hL'.2.2.2.1 hL'.2.2.2.2.1 hW' a.rep.property⟩
    obtain ⟨u, hu, he⟩ := h1a_generator_class hp' hL' hStd hLaw a' P hP hP'
    exact ⟨U', W', hL', hp', u, hu, Quot.sound ⟨U', W', hL', hp', hU', Subset.rfl, hW', Subset.rfl,
      a', u, fun _ _ _ => rfl, fun _ _ _ => rfl, he⟩⟩
  have hInject : Function.Injective ev := by
    intro a b hab
    revert hab
    refine Quot.inductionOn a fun ar => Quot.inductionOn b fun br hab => ?_
    obtain ⟨U1, W1, hL1, hp1, u, hu, ha⟩ := hLocal ar
    obtain ⟨U2, W2, hL2, hp2, v, hv, hb⟩ := hLocal br
    rw [ha, hb]
    have huv : u.val = v.val := by
      rw [hu, hv]; exact congrArg (fun c => opModSmul c opModGen0) hab
    have hUV := h1a_inter_pair hL1 hL2
    let r : H1SymbolSection (W1 ∩ W2) :=
      ⟨u.val, h1a_restrict_analytic hUV.2.2.2.1 hUV.2.2.2.2.1 inter_subset_left u.property⟩
    exact Quot.sound ⟨U1 ∩ U2, W1 ∩ W2, hUV, ⟨hp1, hp2⟩,
      inter_subset_left, inter_subset_right, inter_subset_left, inter_subset_right, r, r,
      fun _ _ _ => rfl, fun d y _ => congrFun (congrFun (congrFun huv.symm d) y.1) y.2, rfl⟩
  have hLZ : OpModDomLiftsInto O x i (O.UOp i) (O.modDom x i) :=
    ⟨(hO.1.1 i).1, (hO.1.1 i).2, Subset.rfl, (hStd.1 i).1, (hStd.1 i).2, Subset.rfl,
      fun q hq => ⟨((hStd.2.1 i q.1 q.2).mp hq).2, hStd.2.2.1 i q hq⟩⟩
  have hSurj : Function.Surjective ev := fun c => by
    let g : H1SymbolSection (O.modDom x i) :=
      ⟨opModSmul c opModGen0, h1a_opModIsAnalytic_smul c (h1a_opModGen0_analytic (hStd.1 i).1 (hStd.1 i).2)⟩
    refine ⟨Quot.mk _ ⟨O.UOp i, O.modDom x i, hLZ, hp, g⟩, ?_⟩
    simp [ev, g, opModPrincipal, opModSmul, opModGen0]
  exact ⟨Equiv.ofBijective ev ⟨hInject, hSurj⟩, fun _ => rfl⟩

private theorem h1a_phase_pair {ι : Type} {O : IndependentOperatorTuple ι}
    (Lam : ℂ) (hO : IsIndependentOperatorObjectV2 Lam O) (x : MPt)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (i j : ι) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv O x i j) :
    ∃ c : ℂ, c ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i p) =
        h1SymbolSkyLift O x j (p1p1Coord (O.modPatch i) (O.modPatch j) p.1, c * p.2) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let q := O.Q x σ.1 σ.2 p.1
  let r := O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)
  let y := atlasCoord O.phiY q i
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hSector : f1ContactToPhase y p.2 ∈ f1ConicSector :=
    (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hp.2.2.2.2.2.1)
  have ht : p.2 ≠ 0 := by simpa [f1ConicSector, f1ContactToPhase] using hSector
  have hProj : f1PhaseToContact (f1ContactToPhase y p.2) = y := h1a_phaseToContact_contactToPhase y ht
  have hy : y ∈ O.OY i j := by
    have h := (hO.2.2.2.2.2.1 i j).1 hp.2.2.2.2.2.1
    rwa [hProj] at h
  have hSame : AtlasSame O.OY O.phiY q r :=
    hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 _ (h1a_p1p1_same σ τ p.1 hp.2.1 hp.2.2.1)
  have hc : O.cY i j y ≠ 0 := by
    have h := hCon.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
    rw [hCon.1.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  have htr : O.phiY i j y = atlasCoord O.phiY r j := by
    have h1 := (hAtlas.2.2.2.2.2.2.1 q.1 i j q.2 hp.2.2.2.1 hy).2
    have hBack : AtlasSame O.OY O.phiY r q :=
      ⟨by simpa [hSame.2] using hAtlas.2.2.2.2.1 q.1 r.1 hSame.1,
       by simpa [hSame.2] using hAtlas.2.2.2.2.2.1 q.1 r.1 q.2 hSame.1⟩
    have hz : O.phiY q.1 r.1 q.2 ∈ O.OY r.1 j := by
      rw [hSame.2]
      have hmem : O.phiY r.1 q.1 r.2 ∈ O.OY q.1 j := by rw [hBack.2]; exact hp.2.2.2.2.1
      exact (hAtlas.2.2.2.2.2.2.1 r.1 q.1 j r.2 hBack.1 hmem).1
    have h2 := (hAtlas.2.2.2.2.2.2.1 q.1 r.1 j q.2 hSame.1 hz).2
    exact h1.trans (by simpa only [atlasCoord, hSame.2] using h2.symm)
  refine ⟨(O.cY i j y)⁻¹, inv_ne_zero hc, ?_⟩
  change f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y p.2) =
    f1ContactToPhase (atlasCoord O.phiY r j) ((O.cY i j y)⁻¹ * p.2)
  simp only [f1ContactSymplect, hProj, htr]; rfl

private theorem h1a_phase_continuous_on {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hNon (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
    have h := hCon.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
    rw [hCon.1.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  exact h1a_symplect_continuousOn
    ((hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1) (hO.2.2.2.2.2.1 i j).1
    (hAtlas.2.2.2.1 i j).continuousOn (hCon.1.1 i j).continuousOn hNon

private theorem h1a_moving_tau_read {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (x : MPt)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hStd : OpIsLocallyStandardModuleAtV2 O x) (hLaw : h4HasOrder0SymbolLawAt O x)
    (i j : ι) (U_s U_t : Set F1PhasePt) (W_s W_t : Set ((ℂ × ℂ) × ℂ))
    (hPair : OpModOvPair O x i j W_s W_t)
    (hLs : OpModDomLiftsInto O x j U_s W_s) (hLt : OpModDomLiftsInto O x i U_t W_t)
    (v : H1SymbolSection W_s) (P : F1ZSym) (hP : f1ZIsAnalytic 0 U_s P)
    (hPlead : ∀ p ∈ W_s, f1Principal 0 P (h1SymbolSkyLift O x j p) =
      opModPrincipal 0 v.val p.1 p.2) :
    ∀ p ∈ W_t, opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p.1 *
        opModPrincipal 0 v.val (p1p1Coord (O.modPatch i) (O.modPatch j) p.1) p.2 := by
  obtain ⟨_, _, _, _, _, hAna, _, _, _, _, _, _, _, _, hTau, _, hSemi, _, _, hRen, _, _⟩ := hStd
  let Φ := f1ContactSymplect (O.phiY i j) (O.cY i j)
  let W := O.OOp i j ∩ Φ ⁻¹' U_s
  have hOij := hO.1.2.1 i j
  have ht₀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W_t) : h1SymbolSkyLift O x i p ∈ W := by
    have hOv := hPair.2.2.2.2.2.1 hp
    obtain ⟨c, hc, he⟩ := h1a_phase_pair Lam hO x hSky i j p hOv
    refine ⟨hOv.2.2.2.2.2.1, ?_⟩
    change Φ (h1SymbolSkyLift O x i p) ∈ U_s
    rw [show Φ (h1SymbolSkyLift O x i p) = _ from he]
    exact (hLs.2.2.2.2.2.2 _ ((hPair.2.1 _ (hPair.2.2.2.2.2.2 p hp)).2 c hc)).2
  have hWo : IsOpen W := (h1a_phase_continuous_on Lam O hO i j).isOpen_inter_preimage hOij.1 hLs.1
  have hWc : f1IsConic W := fun q hq c hc =>
    ⟨hOij.2.1 q hq.1 c hc, by
      change f1ContactSymplect (O.phiY i j) (O.cY i j) (q.1, c • q.2) ∈ U_s
      rw [h1a_symplect_conic (O.phiY i j) (O.cY i j) hc]
      exact hLs.2.1 _ hq.2 c hc⟩
  have hLw : OpModDomLiftsInto O x i W W_t :=
    ⟨hWo, hWc, inter_subset_left.trans hOij.2.2, hLt.2.2.2.1, hLt.2.2.2.2.1,
      hLt.2.2.2.2.2.1, fun p hp => ⟨(hLt.2.2.2.2.2.2 p hp).1, ht₀ p hp⟩⟩
  have mapΦ : MapsTo Φ W U_s := fun _ hz => hz.2
  have hOp := hO.2.1 i j U_s W hLs.1 hLs.2.1 hLs.2.2.1 hWo hWc inter_subset_left mapΦ
  have hPhi := hOp.2.2.2.2.1 0 P hP
  have hg := h1a_opModGen0_analytic hLs.2.2.2.1 hLs.2.2.2.2.1
  let v' := O.modAct x j P opModGen0
  have hv' : opModIsAnalytic 0 W_s v' := by simpa only [add_zero] using hAna j U_s W_s 0 0 P _ hLs hP hg
  let r := opModAdd v.val (opModSmul (-1) v')
  have hr : opModIsAnalytic (-1) W_s r := h1a_lower_order
    (h1a_opModIsAnalytic_add v.property (h1a_opModIsAnalytic_smul (-1) hv')) (fun p hp => by
      have he := hLaw j U_s W_s P opModGen0 hLs hP hg p hp
      change opModPrincipal 0 v' p.1 p.2 =
        f1Principal 0 P (h1SymbolSkyLift O x j p) * opModPrincipal 0 opModGen0 p.1 p.2 at he
      rw [show opModPrincipal 0 opModGen0 p.1 p.2 = 1 by simp [opModPrincipal, opModGen0],
        mul_one, hPlead p hp] at he
      change v.val 0 p.1 p.2 + -1 * v' 0 p.1 p.2 = 0
      change v' 0 p.1 p.2 = v.val 0 p.1 p.2 at he
      rw [he]; ring)
  have hr₀ := h1a_opModIsAnalytic_add v.property (h1a_opModIsAnalytic_smul (-1) hv')
  have hvEq : opModEqOn W_s v.val (opModAdd v' r) := fun d p _ => by
    change v.val d p.1 p.2 = v' d p.1 p.2 + (v.val d p.1 p.2 + -1 * v' d p.1 p.2); ring
  obtain ⟨hc, hadd, _, ha⟩ := hTau i j W_s W_t hPair
  intro p hp
  have hRead : opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      opModPrincipal 0 (O.tauMod x i j v') p.1 p.2 := by
    rw [show opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      (O.tauMod x i j (opModAdd v' r)) 0 p.1 p.2 from
      hc 0 _ _ v.property (h1a_opModIsAnalytic_add hv' hr₀) hvEq 0 p hp]
    rw [hadd 0 _ _ hv' hr₀ 0 p hp]
    change (O.tauMod x i j v') 0 p.1 p.2 + (O.tauMod x i j r) 0 p.1 p.2 = _
    rw [(ha (-1) r hr).1 0 (by norm_num) p hp, add_zero]; rfl
  have hSemiEq := hSemi i j U_s W W_s W_t hPair hLs hLw inter_subset_left mapΦ
      0 0 P opModGen0 hP hg 0 p hp
  have hAA : opModIsAnalytic 0 W_t (O.tauMod x i j opModGen0) := ha 0 _ hg
  have hOv := hPair.2.2.2.2.2.1 hp
  obtain ⟨c, hc_ne, he⟩ := h1a_phase_pair Lam hO x hSky i j p hOv
  let p' := p1p1Coord (O.modPatch i) (O.modPatch j) p.1
  have hp' : (p', p.2) ∈ W_s := hPair.2.2.2.2.2.2 p hp
  have hpc : (p', c * p.2) ∈ W_s := (hPair.2.1 _ hp').2 c hc_ne
  have hom := (v.property.2.2.2.2.1 0).2 (![p'.1, p'.2], p.2)
    (by simpa [opModToH3Set] using hp') c hc_ne
  have hH : opModPrincipal 0 v.val p' (c * p.2) = opModPrincipal 0 v.val p' p.2 := by
    simpa [h3ModPiece, opModToH3Form, opModPrincipal] using hom
  calc _ = opModPrincipal 0 (O.tauMod x i j v') p.1 p.2 := hRead
    _ = opModPrincipal 0 (O.modAct x i (O.phiOp i j P) (O.tauMod x i j opModGen0)) p.1 p.2 := hSemiEq
    _ = _ := by
      rw [hLaw i W W_t _ _ hLw hPhi.1 hAA p hp]
      change f1Principal 0 (O.phiOp i j P) (h1SymbolSkyLift O x i p) * _ = _
      rw [hPhi.2 _ (ht₀ p hp)]
      change f1Principal 0 P (f1ContactSymplect (O.phiY i j) (O.cY i j)
        (h1SymbolSkyLift O x i p)) * _ = _
      rw [he, hPlead _ hpc, hH, hRen i j p.1 p.2 hOv]
      exact mul_comm _ _

/-- Main theorem of S4 Helper H1a (`T_j_6e_h1a_moving_germ_and_tau_v1`). -/
theorem S_j_6e_h1a_moving_germ_and_tau_v1_v1
    (h4b1 : T_h_4b1_darboux_refinement_v2) :
    T_j_6e_h1a_moving_germ_and_tau_v1 := by
  intro ι Lam O hO hDarb
  obtain ⟨W_st, hWst_nhds, hWst_o, hRet_all⟩ := h1a_local_angle_retraction O Lam hO hDarb h4b1
  refine ⟨W_st, hWst_nhds, hWst_o, fun x hx hSky hStd hLaw => ⟨?_, ?_⟩⟩
  · intro i p hp
    obtain ⟨U_loc, W_loc, angle, hLloc, hp_loc, hAngle, hScale, hRet⟩ := hRet_all x hx hStd i p hp
    exact h1a_moving_germ_coord O Lam hO x i p hp hStd hLaw hLloc hp_loc hAngle hScale hRet
  · intro i j Uₐ Uᵦ Wₐ Wᵦ hPair hLa hLb pₐ pᵦ he hpa hpb v
    let pᵦ' : (ℂ × ℂ) × ℂ := (pᵦ.1, pₐ.2)
    have hpᵦ'_mem : pᵦ' ∈ Wᵦ := by
      have := hPair.2.2.2.2.2.2 pₐ hpa; rwa [he] at this
    have hpᵦ'_dom : pᵦ' ∈ O.modDom x j := hLb.2.2.2.2.2.1 hpᵦ'_mem
    obtain ⟨U_loc, W_loc, angle, hLloc, hp_loc, hAngle, hScale, hRet⟩ :=
      hRet_all x hx hStd j pᵦ' hpᵦ'_dom
    obtain ⟨Us, Ws, _, hWs_sub, hpᵦ'_Ws, hLs, P, hP, hPlead⟩ :=
      h1a_local_symbol_extend O x j hLloc hAngle hScale hRet hLb hpᵦ'_mem hp_loc v
    let σ := O.modPatch i
    let τ := O.modPatch j
    let φ_coord : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ := fun q => (p1p1Coord σ τ q.1, q.2)
    let Wt : Set ((ℂ × ℂ) × ℂ) := Wₐ ∩ φ_coord ⁻¹' Ws
    have hφ_cont : ContinuousOn φ_coord Wₐ := by
      intro q hq
      have hOv := hPair.2.2.2.2.2.1 hq
      have hc1 : ContinuousAt (fun u : (ℂ × ℂ) × ℂ => p1FactorCoord σ.1 τ.1 u.1.1) q := by
        unfold p1FactorCoord; split_ifs with h
        · exact continuousAt_fst.comp continuousAt_fst
        · exact (continuousAt_fst.comp continuousAt_fst).inv₀ (hOv.2.1 h)
      have hc2 : ContinuousAt (fun u : (ℂ × ℂ) × ℂ => p1FactorCoord σ.2 τ.2 u.1.2) q := by
        unfold p1FactorCoord; split_ifs with h
        · exact continuousAt_snd.comp continuousAt_fst
        · exact (continuousAt_snd.comp continuousAt_fst).inv₀ (hOv.2.2.1 h)
      exact ((hc1.prodMk hc2).prodMk continuousAt_snd).continuousWithinAt
    have hWt_o : IsOpen Wt := hφ_cont.isOpen_inter_preimage hPair.2.2.2.1 hLs.2.2.2.1
    have hWt_c : ∀ q ∈ Wt, q.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (q.1, c * q.2) ∈ Wt :=
      fun q hq => ⟨(hPair.2.2.2.2.1 q hq.1).1, fun c hc =>
        ⟨(hPair.2.2.2.2.1 q hq.1).2 c hc, (hLs.2.2.2.2.1 _ hq.2).2 c hc⟩⟩
    have hPair' : OpModOvPair O x i j Ws Wt :=
      ⟨hLs.2.2.2.1, hLs.2.2.2.2.1, hWs_sub.trans hPair.2.2.1,
       hWt_o, hWt_c, inter_subset_left.trans hPair.2.2.2.2.2.1, fun q hq => hq.2⟩
    have hLa' : OpModDomLiftsInto O x i Uₐ Wt :=
      ⟨hLa.1, hLa.2.1, hLa.2.2.1, hWt_o, hWt_c, inter_subset_left.trans hLa.2.2.2.2.2.1,
       fun q hq => hLa.2.2.2.2.2.2 q hq.1⟩
    let vWs : H1SymbolSection Ws :=
      ⟨v.val, h1a_restrict_analytic hLs.2.2.2.1 hLs.2.2.2.2.1 hWs_sub v.property⟩
    have hpa_Wt : pₐ ∈ Wt := ⟨hpa, by change (p1p1Coord σ τ pₐ.1, pₐ.2) ∈ Ws; rw [he]; exact hpᵦ'_Ws⟩
    have hτ := h1a_moving_tau_read Lam O hO x hSky hStd hLaw i j Us Uₐ Ws Wt
      hPair' hLs hLa' vWs P hP hPlead pₐ hpa_Wt
    have hScale_v : opModPrincipal 0 v.val pᵦ.1 pₐ.2 = opModPrincipal 0 v.val pᵦ.1 pᵦ.2 := by
      have ha := (hPair.2.1 _ hpᵦ'_mem).1
      have hb := (hPair.2.1 pᵦ hpb).1
      have h := (v.property.2.2.2.2.1 0).2 (![pᵦ.1.1, pᵦ.1.2], pᵦ.2)
        (by simpa [opModToH3Set] using hpb) (pₐ.2 / pᵦ.2) (div_ne_zero ha hb)
      have hsc : (pₐ.2 / pᵦ.2) * pᵦ.2 = pₐ.2 := div_mul_cancel₀ _ hb
      simp only [h3ModPiece, opModToH3Form, Nat.cast_zero, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsc, zpow_zero, one_mul] at h
      exact h
    rw [he, hScale_v] at hτ
    exact hτ

end ProjectiveTwistorEinsteinGerms.Cards

end
