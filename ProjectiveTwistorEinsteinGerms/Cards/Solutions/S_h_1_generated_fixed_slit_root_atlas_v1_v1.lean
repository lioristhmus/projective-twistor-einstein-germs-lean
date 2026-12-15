module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_fixed_slit_root_atlas_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]


private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h4c1_contactToPhase_in_sector (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y t ∈ f1ConicSector := by
  simpa [f1ConicSector, f1ContactToPhase] using ht


private lemma h4c1_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c1_phaseToContact_contactToPhase _ ht


private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring


private lemma h4c1_phaseToContact_continuousOn :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn


private lemma h4c1_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c1_phaseToContact_continuousOn.mono hU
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
private theorem root_p1p1_same (a b : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → q.1 ≠ 0) (h2 : a.2 ≠ b.2 → q.2 ≠ 0) :
    P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := by
  refine ⟨?_, ?_⟩
  · by_cases he : a.1 = b.1
    · exact Or.inl ⟨he, by simp [p1p1Coord,p1FactorCoord,he]⟩
    · exact Or.inr ⟨he,h1 he,by simp [p1p1Coord,p1FactorCoord,he]⟩
  · by_cases he : a.2 = b.2
    · exact Or.inl ⟨he, by simp [p1p1Coord,p1FactorCoord,he]⟩
    · exact Or.inr ⟨he,h2 he,by simp [p1p1Coord,p1FactorCoord,he]⟩

private theorem root_square_jac (a b : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → q.1 ≠ 0) (h2 : a.2 ≠ b.2 → q.2 ≠ 0) :
    (h4P1RootTrans a b q) ^ 2 = h1RootRelJacV1 a b q := by
  have hsq : ∀ (a b : Bool) (z : ℂ),
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) ^ 2 =
        if a = b then 1 else -(z ^ 2)⁻¹ := by
    intro a b z
    cases a <;> cases b <;> simp [h4P1Phase]
    · rw [mul_pow, Complex.I_sq]; ring
    · field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hd1 : HasFDerivAt (fun w => (p1p1Coord a b w).1)
      ((if a.1 = b.1 then (1 : ℂ) else -(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ) q := by
    by_cases h : a.1 = b.1
    · simpa [p1p1Coord,p1FactorCoord,h] using (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := q)
    · have he : (fun w => (p1p1Coord a b w).1) = fun w : ℂ × ℂ => w.1⁻¹ := by
        funext w
        simp [p1p1Coord,p1FactorCoord,h]
      rw [he]
      simp only [h,ite_false]
      exact (hasDerivAt_inv (h1 h)).comp_hasFDerivAt q (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hd2 : HasFDerivAt (fun w => (p1p1Coord a b w).2)
      ((if a.2 = b.2 then (1 : ℂ) else -(q.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ) q := by
    by_cases h : a.2 = b.2
    · simpa [p1p1Coord,p1FactorCoord,h] using (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := q)
    · have he : (fun w => (p1p1Coord a b w).2) = fun w : ℂ × ℂ => w.2⁻¹ := by
        funext w
        simp [p1p1Coord,p1FactorCoord,h]
      rw [he]
      simp only [h,ite_false]
      exact (hasDerivAt_inv (h2 h)).comp_hasFDerivAt q (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have hd := hd1.prodMk hd2
  have hf : (fun w => ((p1p1Coord a b w).1, (p1p1Coord a b w).2)) = p1p1Coord a b := rfl
  rw [hf] at hd
  unfold h1RootRelJacV1
  rw [hd.fderiv]
  rw [h4P1RootTrans,mul_pow,hsq,hsq]
  by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
    simp [ha,hb,smul_eq_mul]

private theorem root_phase_pair {ι : Type} {O : IndependentOperatorTuple ι}
    (Lam : ℂ) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0)
    (i j : ι) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv O 0 i j) :
    ∃ c : ℂ, c ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O 0 i p) =
        h1SymbolSkyLift O 0 j (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,c * p.2) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let q := O.Q 0 σ.1 σ.2 p.1
  let r := O.Q 0 τ.1 τ.2 (p1p1Coord σ τ p.1)
  let y := atlasCoord O.phiY q i
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hSector : f1ContactToPhase y p.2 ∈ f1ConicSector :=
    (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hp.2.2.2.2.2.1)
  have ht : p.2 ≠ 0 := by simpa [f1ConicSector, f1ContactToPhase] using hSector
  have hProj : f1PhaseToContact (f1ContactToPhase y p.2) = y := by
    ext k
    fin_cases k <;> simp [f1PhaseToContact,f1ContactToPhase,ht]
  have hy : y ∈ O.OY i j := by
    have h := (hO.2.2.2.2.2.1 i j).1 hp.2.2.2.2.2.1
    rwa [hProj] at h
  have hSame : AtlasSame O.OY O.phiY q r :=
    hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 _ (root_p1p1_same σ τ p.1 hp.2.1 hp.2.2.1)
  have hc : O.cY i j y ≠ 0 := by
    have h := hCon.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
    rw [hCon.1.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  have htr : O.phiY i j y = atlasCoord O.phiY r j := by
    have h1 := (hAtlas.2.2.2.2.2.2.1 q.1 i j q.2 hp.2.2.2.1 hy).2
    have hBack : AtlasSame O.OY O.phiY r q :=
      ⟨by simpa [hSame.2] using hAtlas.2.2.2.2.1 q.1 r.1 hSame.1,
       by simpa [hSame.2] using hAtlas.2.2.2.2.2.1 q.1 r.1 q.2 hSame.1⟩
    have hz : O.phiY q.1 r.1 q.2 ∈ O.OY r.1 j := by
      rw [hSame.2]
      have hmem : O.phiY r.1 q.1 r.2 ∈ O.OY q.1 j := by
        rw [hBack.2]
        exact hp.2.2.2.2.1
      exact (hAtlas.2.2.2.2.2.2.1 r.1 q.1 j r.2 hBack.1 hmem).1
    have h2 := (hAtlas.2.2.2.2.2.2.1 q.1 r.1 j q.2 hSame.1 hz).2
    exact h1.trans (by simpa only [atlasCoord,hSame.2] using h2.symm)
  refine ⟨(O.cY i j y)⁻¹,inv_ne_zero hc,?_⟩
  change f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y p.2) =
    f1ContactToPhase (atlasCoord O.phiY r j) ((O.cY i j y)⁻¹ * p.2)
  simp only [f1ContactSymplect,hProj,htr]
  rfl

private theorem root_phase_continuous_on {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hNon (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
    have h := hCon.1.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
    rw [hCon.1.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  exact h4c1_symplect_continuousOn
    ((hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1) (hO.2.2.2.2.2.1 i j).1
    (hAtlas.2.2.2.1 i j).continuousOn (hCon.1.1 i j).continuousOn hNon

private theorem root_tau_read {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0)
    (hLaw : h4HasOrder0SymbolLawAt O 0)
    (i j : ι) (U_s U_t : Set F1PhasePt) (W_s W_t : Set ((ℂ × ℂ) × ℂ))
    (hPair : OpModOvPair O 0 i j W_s W_t)
    (hLs : OpModDomLiftsInto O 0 j U_s W_s) (hLt : OpModDomLiftsInto O 0 i U_t W_t)
    (v : H1SymbolSection W_s) (P : F1ZSym) (hP : f1ZIsAnalytic 0 U_s P)
    (hPlead : ∀ p ∈ W_s, f1Principal 0 P (h1SymbolSkyLift O 0 j p) =
      opModPrincipal 0 v.val p.1 p.2)
    (hStd : OpIsLocallyStandardModuleAtV2 O 0) :
    ∀ p ∈ W_t, opModPrincipal 0 (O.tauMod 0 i j v.val) p.1 p.2 =
      O.rootTrans i j 0 (O.modPatch i).1 (O.modPatch i).2 p.1 *
        opModPrincipal 0 v.val (p1p1Coord (O.modPatch i) (O.modPatch j) p.1) p.2 := by
  obtain ⟨_,_,_,_,_,hAna,_,_,_,_,_,_,_,_,hTau,_,hSemi,_,_,hRen,_,_⟩ := hStd
  let Φ := f1ContactSymplect (O.phiY i j) (O.cY i j)
  let W := O.OOp i j ∩ Φ ⁻¹' U_s
  have hOij := hO.1.2.1 i j
  have ht₀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W_t) :
      h1SymbolSkyLift O 0 i p ∈ W := by
    have hOv := hPair.2.2.2.2.2.1 hp
    obtain ⟨c,hc,he⟩ := root_phase_pair Lam hO hSky i j p hOv
    refine ⟨hOv.2.2.2.2.2.1,?_⟩
    change Φ (h1SymbolSkyLift O 0 i p) ∈ U_s
    rw [show Φ (h1SymbolSkyLift O 0 i p) = _ from he]
    exact (hLs.2.2.2.2.2.2 _ ((hPair.2.1 _ (hPair.2.2.2.2.2.2 p hp)).2 c hc)).2
  have hCont : ContinuousOn Φ (O.OOp i j) := by
    exact root_phase_continuous_on Lam O hO i j
  have hWo : IsOpen W := hCont.isOpen_inter_preimage hOij.1 hLs.1
  have hWc : f1IsConic W := by
    intro q hq c hc
    refine ⟨hOij.2.1 q hq.1 c hc,?_⟩
    change f1ContactSymplect (O.phiY i j) (O.cY i j) (q.1,c • q.2) ∈ U_s
    rw [h4c1_symplect_conic (O.phiY i j) (O.cY i j) hc]
    exact hLs.2.1 _ hq.2 c hc
  have hLw : OpModDomLiftsInto O 0 i W W_t :=
    ⟨hWo,hWc,inter_subset_left.trans hOij.2.2,hLt.2.2.2.1,hLt.2.2.2.2.1,
      hLt.2.2.2.2.2.1,fun p hp => ⟨(hLt.2.2.2.2.2.2 p hp).1,ht₀ p hp⟩⟩
  have mapΦ : MapsTo Φ W U_s := fun _ hz => hz.2
  have hOp := hO.2.1 i j U_s W hLs.1 hLs.2.1 hLs.2.2.1 hWo hWc inter_subset_left mapΦ
  have hPhi := hOp.2.2.2.2.1 0 P hP
  have hg := h4c2_opModGen0_analytic hLs.2.2.2.1 hLs.2.2.2.2.1
  let v' := O.modAct 0 j P opModGen0
  have hv' : opModIsAnalytic 0 W_s v' := by simpa only [add_zero] using hAna j U_s W_s 0 0 P _ hLs hP hg
  let r := opModAdd v.val (opModSmul (-1) v')
  have hr : opModIsAnalytic (-1) W_s r := root_lower_order
    (rp_analytic_add v.property (h4c2_opModIsAnalytic_smul (-1) hv')) (fun p hp => by
      have he := hLaw j U_s W_s P opModGen0 hLs hP hg p hp
      change opModPrincipal 0 v' p.1 p.2 =
        f1Principal 0 P (h1SymbolSkyLift O 0 j p) * opModPrincipal 0 opModGen0 p.1 p.2 at he
      rw [show opModPrincipal 0 opModGen0 p.1 p.2 = 1 by simp [opModPrincipal,opModGen0],
        mul_one,hPlead p hp] at he
      change v.val 0 p.1 p.2 + -1 * v' 0 p.1 p.2 = 0
      change v' 0 p.1 p.2 = v.val 0 p.1 p.2 at he
      rw [he]; ring)
  have hr₀ := rp_analytic_add v.property (h4c2_opModIsAnalytic_smul (-1) hv')
  have hvEq : opModEqOn W_s v.val (opModAdd v' r) := fun d p _ => by
    change v.val d p.1 p.2 = v' d p.1 p.2 + (v.val d p.1 p.2 + -1 * v' d p.1 p.2)
    ring
  obtain ⟨hc,hadd,_,ha⟩ := hTau i j W_s W_t hPair
  intro p hp
  have hRead : opModPrincipal 0 (O.tauMod 0 i j v.val) p.1 p.2 =
      opModPrincipal 0 (O.tauMod 0 i j v') p.1 p.2 := by
    rw [show opModPrincipal 0 (O.tauMod 0 i j v.val) p.1 p.2 =
      (O.tauMod 0 i j (opModAdd v' r)) 0 p.1 p.2 from
      hc 0 _ _ v.property (rp_analytic_add hv' hr₀) hvEq 0 p hp]
    rw [hadd 0 _ _ hv' hr₀ 0 p hp]
    change (O.tauMod 0 i j v') 0 p.1 p.2 + (O.tauMod 0 i j r) 0 p.1 p.2 = _
    rw [(ha (-1) r hr).1 0 (by norm_num) p hp,add_zero]
    rfl
  have hSemiEq := hSemi i j U_s W W_s W_t hPair hLs hLw inter_subset_left mapΦ
      0 0 P opModGen0 hP hg 0 p hp
  have hAA : opModIsAnalytic 0 W_t (O.tauMod 0 i j opModGen0) := ha 0 _ hg
  have hOv := hPair.2.2.2.2.2.1 hp
  obtain ⟨c,hc,he⟩ := root_phase_pair Lam hO hSky i j p hOv
  let p' := p1p1Coord (O.modPatch i) (O.modPatch j) p.1
  have hp' : (p',p.2) ∈ W_s := hPair.2.2.2.2.2.2 p hp
  have hpc : (p',c * p.2) ∈ W_s := (hPair.2.1 _ hp').2 c hc
  have hom := (v.property.2.2.2.2.1 0).2 (![p'.1,p'.2],p.2)
    (by simpa [opModToH3Set] using hp') c hc
  have hH : opModPrincipal 0 v.val p' (c * p.2) = opModPrincipal 0 v.val p' p.2 := by
    simpa [h3ModPiece,opModToH3Form,opModPrincipal] using hom
  calc
    _ = opModPrincipal 0 (O.tauMod 0 i j v') p.1 p.2 := hRead
    _ = opModPrincipal 0 (O.modAct 0 i (O.phiOp i j P) (O.tauMod 0 i j opModGen0)) p.1 p.2 := hSemiEq
    _ = _ := by
      rw [hLaw i W W_t _ _ hLw hPhi.1 hAA p hp]
      change f1Principal 0 (O.phiOp i j P) (h1SymbolSkyLift O 0 i p) * _ = _
      rw [hPhi.2 _ (ht₀ p hp)]
      change f1Principal 0 P (f1ContactSymplect (O.phiY i j) (O.cY i j)
        (h1SymbolSkyLift O 0 i p)) * _ = _
      rw [he,hPlead _ hpc,hH,hRen i j p.1 p.2 hOv]
      exact mul_comm _ _

private theorem root_cover_mod_dom {ι : Type} {O : IndependentOperatorTuple ι}
    (hStd : OpIsLocallyStandardModuleAtV2 O 0) (i : ι) :
    h1SymbolCone {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i} = O.modDom 0 i := by
  ext p
  change ((((![p.1.1,p.1.2] : H3ModQ) 0, (![p.1.1,p.1.2] : H3ModQ) 1), (1 : ℂ)) ∈
    O.modDom 0 i ∧ p.2 ≠ 0) ↔ p ∈ O.modDom 0 i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hStd.2.1 i p.1 1,hStd.2.1 i p.1 p.2]
  simp [and_comm]

theorem S_h_1_generated_fixed_slit_root_atlas_v1_v1 :
    T_h_1_generated_fixed_slit_root_atlas_v1 := by
  intro ι _ Lam O hO hLaw hRoot hGerm keep
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := hCal.1.2.2.2.self_of_nhds
  obtain ⟨X,hX,_,hAt,_,hSquare,_,_,_,hBase,_,hBaseCoc,_,_,_,_,flat,hFlat,_,hFlat0⟩ :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx := mem_of_mem_nhds hX
  have hStd := hAt 0 hx
  let V : ι → Set H3ModQ := fun i => {q | keep 0 i q}
  have hV (i : ι) : IsOpen (V i) := (hStd.1 i).1.preimage
    (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hVeq (i : ι) : h1SymbolCone (V i) = O.modDom 0 i := root_cover_mod_dom hStd i
  have hL (i : ι) : OpModDomLiftsInto O 0 i (O.UOp i) (h1SymbolCone (V i)) := by
    rw [hVeq]
    refine ⟨(hO.1.1 i).1,(hO.1.1 i).2,Subset.rfl,(hStd.1 i).1,(hStd.1 i).2,Subset.rfl,?_⟩
    intro p hp
    exact ⟨((hStd.2.1 i p.1 p.2).mp hp).2,hStd.2.2.1 i p hp⟩
  obtain ⟨i₀,_hi₀⟩ := hStd.2.2.2.1 false false (0,0)
  let L (i : ι) : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ => (0 : MPt)) i
      univ (V i) (fun _ => id) :=
    { frame :=
        { line := fun _ => LinearEquiv.refl ℂ ℂ
          line_analytic := analyticOnNhd_const
          relativeSquare := fun _ => 1
          relativeSquare_analytic := analyticOnNhd_const
          relativeSquare_ne := fun _ _ => one_ne_zero
          baseFrame := fun _ => O.baseCanonFactor i₀ i 0
          baseFrame_analytic := analyticOnNhd_const
          baseFrame_ne := fun _ _ => (hBase i₀ i).2 0 hx }
      model := fun _ _ p hp => ((hGerm i).2 p (hVeq i ▸ hp)).choose
      model_reads := fun _ _ p hp v _ => ((hGerm i).2 p (hVeq i ▸ hp)).choose_spec v }
  let A : H1SlitProjectiveCalibrationAtlasV1 (α := ι) (fun _ : MPt => O)
      (fun _ => (0 : MPt)) keep :=
    { index := id
      X := fun _ => univ
      V := V
      open_base := fun _ => isOpen_univ
      open_angle := hV
      standard := fun _ _ => id
      line := L
      lift := fun i _ _ => ⟨O.UOp i,hL i⟩
      cover := fun _ i q hq => ⟨i,rfl,mem_univ _,hq⟩
      flat := fun _ => flat 0
      flat_iso := fun _ _ => hFlat 0 hx
      square := by
        intro i j
        unfold h1HasActualRootSquareTransitionV1
        intro s _hs p hp
        dsimp only [id_eq]
        intro _h1 _h2
        obtain ⟨_,_,hsq,htot⟩ := hSquare i j (O.modPatch i).1 (O.modPatch i).2 0
          hx p.1 hp.2.2.2.1 hp.2.2.2.2.1
        have hd := root_square_jac (O.modPatch i) (O.modPatch j) p.1 hp.2.1 hp.2.2.1
        have hRel := (hsq.symm.trans ((congrArg (fun z : ℂ => z ^ 2) (hRoot i j p.1)).trans hd))
        refine ⟨hsq,?_,?_,htot⟩
        · simpa only [L,mul_one] using hRel
        · exact (mul_comm _ _).trans (hBaseCoc i₀ i j 0 hx)
      angular := by
        intro i j s hsi hsj Uₐ Uᵦ Wₐ Wᵦ hPair hLa hLb hWa hWb pₐ pᵦ he hpa hpb rₐ rᵦ v hv
        have hr₁ := (L i).model_reads s hsi pₐ rₐ ⟨Uₐ,Wₐ,hLa,hpa,⟨_,hv⟩⟩ hWa
        have hr₂ := (L j).model_reads s hsj pᵦ rᵦ ⟨Uᵦ,Wᵦ,hLb,hpb,v⟩ hWb
        obtain ⟨Us,_,hLs,P,hP,hPlead⟩ := (hGerm j).1 Uᵦ Wᵦ hLb v
        have hτ := root_tau_read Lam O hO hSky hLaw i j Us Uₐ Wᵦ Wₐ hPair hLs hLa v P hP hPlead hStd pₐ hpa
        have hScale : opModPrincipal 0 v.val pᵦ.1 pₐ.2 = opModPrincipal 0 v.val pᵦ.1 pᵦ.2 := by
          have hp' := hPair.2.2.2.2.2.2 pₐ hpa
          rw [he] at hp'
          have ha := (hPair.2.1 _ hp').1
          have hb := (hPair.2.1 pᵦ hpb).1
          have h := (v.property.2.2.2.2.1 0).2 (![pᵦ.1.1,pᵦ.1.2],pᵦ.2)
            (by simpa [opModToH3Set] using hpb) (pₐ.2 / pᵦ.2) (div_ne_zero ha hb)
          have hscale : (pₐ.2 / pᵦ.2) * pᵦ.2 = pₐ.2 := div_mul_cancel₀ _ hb
          simp only [h3ModPiece,opModToH3Form,Nat.cast_zero, sub_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, hscale, zpow_zero, one_mul] at h
          exact h
        change p1p1Coord (O.modPatch i) (O.modPatch j) pₐ.1 = pᵦ.1 at he
        rw [he,hScale] at hτ
        simpa only [h1GermAngularReadV1, L, LinearEquiv.refl_apply, id_eq] using
          hr₁.trans (hτ.trans (congrArg (fun z => _ * z) hr₂.symm)) }
  exact ⟨A,fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => hFlat0 0 hx⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
