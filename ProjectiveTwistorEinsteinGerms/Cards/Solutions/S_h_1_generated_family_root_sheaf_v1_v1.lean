module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_family_root_sheaf_v1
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

private theorem root_phase_pair {ι : Type} {x : MPt} {O : IndependentOperatorTuple ι}
    (Lam : ℂ) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (i j : ι) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv O x i j) :
    ∃ c : ℂ, c ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (h1SymbolSkyLift O x i p) =
        h1SymbolSkyLift O x j (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,c * p.2) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let q := O.Q x σ.1 σ.2 p.1
  let r := O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)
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

private theorem root_tau_read {ι : Type} (x : MPt) (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hLaw : h4HasOrder0SymbolLawAt O x)
    (i j : ι) (U_s U_t : Set F1PhasePt) (W_s W_t : Set ((ℂ × ℂ) × ℂ))
    (hPair : OpModOvPair O x i j W_s W_t)
    (hLs : OpModDomLiftsInto O x j U_s W_s) (hLt : OpModDomLiftsInto O x i U_t W_t)
    (v : H1SymbolSection W_s) (P : F1ZSym) (hP : f1ZIsAnalytic 0 U_s P)
    (hPlead : ∀ p ∈ W_s, f1Principal 0 P (h1SymbolSkyLift O x j p) =
      opModPrincipal 0 v.val p.1 p.2)
    (hStd : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ p ∈ W_t, opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p.1 *
        opModPrincipal 0 v.val (p1p1Coord (O.modPatch i) (O.modPatch j) p.1) p.2 := by
  obtain ⟨_,_,_,_,_,hAna,_,_,_,_,_,_,_,_,hTau,_,hSemi,_,_,hRen,_,_⟩ := hStd
  let Φ := f1ContactSymplect (O.phiY i j) (O.cY i j)
  let W := O.OOp i j ∩ Φ ⁻¹' U_s
  have hOij := hO.1.2.1 i j
  have ht₀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W_t) :
      h1SymbolSkyLift O x i p ∈ W := by
    have hOv := hPair.2.2.2.2.2.1 hp
    obtain ⟨c,hc,he⟩ := root_phase_pair Lam hO hSky i j p hOv
    refine ⟨hOv.2.2.2.2.2.1,?_⟩
    change Φ (h1SymbolSkyLift O x i p) ∈ U_s
    rw [show Φ (h1SymbolSkyLift O x i p) = _ from he]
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
  have hLw : OpModDomLiftsInto O x i W W_t :=
    ⟨hWo,hWc,inter_subset_left.trans hOij.2.2,hLt.2.2.2.1,hLt.2.2.2.2.1,
      hLt.2.2.2.2.2.1,fun p hp => ⟨(hLt.2.2.2.2.2.2 p hp).1,ht₀ p hp⟩⟩
  have mapΦ : MapsTo Φ W U_s := fun _ hz => hz.2
  have hOp := hO.2.1 i j U_s W hLs.1 hLs.2.1 hLs.2.2.1 hWo hWc inter_subset_left mapΦ
  have hPhi := hOp.2.2.2.2.1 0 P hP
  have hg := h4c2_opModGen0_analytic hLs.2.2.2.1 hLs.2.2.2.2.1
  let v' := O.modAct x j P opModGen0
  have hv' : opModIsAnalytic 0 W_s v' := by simpa only [add_zero] using hAna j U_s W_s 0 0 P _ hLs hP hg
  let r := opModAdd v.val (opModSmul (-1) v')
  have hr : opModIsAnalytic (-1) W_s r := root_lower_order
    (rp_analytic_add v.property (h4c2_opModIsAnalytic_smul (-1) hv')) (fun p hp => by
      have he := hLaw j U_s W_s P opModGen0 hLs hP hg p hp
      change opModPrincipal 0 v' p.1 p.2 =
        f1Principal 0 P (h1SymbolSkyLift O x j p) * opModPrincipal 0 opModGen0 p.1 p.2 at he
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
  have hRead : opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      opModPrincipal 0 (O.tauMod x i j v') p.1 p.2 := by
    rw [show opModPrincipal 0 (O.tauMod x i j v.val) p.1 p.2 =
      (O.tauMod x i j (opModAdd v' r)) 0 p.1 p.2 from
      hc 0 _ _ v.property (rp_analytic_add hv' hr₀) hvEq 0 p hp]
    rw [hadd 0 _ _ hv' hr₀ 0 p hp]
    change (O.tauMod x i j v') 0 p.1 p.2 + (O.tauMod x i j r) 0 p.1 p.2 = _
    rw [(ha (-1) r hr).1 0 (by norm_num) p hp,add_zero]
    rfl
  have hSemiEq := hSemi i j U_s W W_s W_t hPair hLs hLw inter_subset_left mapΦ
      0 0 P opModGen0 hP hg 0 p hp
  have hAA : opModIsAnalytic 0 W_t (O.tauMod x i j opModGen0) := ha 0 _ hg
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
    _ = opModPrincipal 0 (O.tauMod x i j v') p.1 p.2 := hRead
    _ = opModPrincipal 0 (O.modAct x i (O.phiOp i j P) (O.tauMod x i j opModGen0)) p.1 p.2 := hSemiEq
    _ = _ := by
      rw [hLaw i W W_t _ _ hLw hPhi.1 hAA p hp]
      change f1Principal 0 (O.phiOp i j P) (h1SymbolSkyLift O x i p) * _ = _
      rw [hPhi.2 _ (ht₀ p hp)]
      change f1Principal 0 P (f1ContactSymplect (O.phiY i j) (O.cY i j)
        (h1SymbolSkyLift O x i p)) * _ = _
      rw [he,hPlead _ hpc,hH,hRen i j p.1 p.2 hOv]
      exact mul_comm _ _

theorem S_h_1_generated_family_root_sheaf_v1_v1 :
    T_h_1_generated_family_root_sheaf_v1 := by
  -- Choose the angular window inside the joint open chart. Only its
  -- transverse thickness, irrelevant to the common symbol, can vary.
  intro B ι _ _ i₀ P O x K ho hk hd h
  let symbol : B → ι → (ℂ × ℂ) → OpModSec → ℂ :=
    fun _ _ q v => opModPrincipal 0 v q 1
  have hchart (i : ι) (p : B × H3ModQ) (hp : p ∈ K i) :
      ∃ C : H1FamilyRootSheafChartV1 P O x symbol i, p.1 ∈ C.X ∧ p.2 ∈ C.V := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hd i hp))
    let X := P ∩ Metric.ball p.1 r
    let D := Metric.ball p.2 (r / 2)
    have hkD : IsCompact (closure D) :=
      (isCompact_closedBall p.2 (r/2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    have hr' := half_pos hr
    have hmem : (![p.2 0,p.2 1] : H3ModQ) ∈ D := by
      rw [show (![p.2 0,p.2 1] : H3ModQ) = p.2 by ext j; fin_cases j <;> rfl]
      exact Metric.mem_ball_self hr'
    have hD (s : B) (hs : s ∈ X) (z : H3ModQ) (hz : z ∈ closure D) :
        ((z 0,z 1),(1 : ℂ)) ∈ (O s).modDom (x s) i := by
      have hz' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
      have he : (s,z) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hs.2) (hz'.trans_lt (half_lt_self hr))
      exact (hball he).2
    let C : H1FamilyRootSheafChartV1 P O x symbol i :=
      { X := X
        V := D
        X_open := ho.inter Metric.isOpen_ball
        V_open := Metric.isOpen_ball
        X_subset := inter_subset_left
        standard := fun _ => id
        inverse := fun _ => id
        straightening := by
          intro s hs
          obtain ⟨_,_,_,_,_,_,_,_,hWin,_⟩ := h s hs.1
          exact ⟨(p.2 0,p.2 1), hWin i (p.2 0,p.2 1) D Metric.isOpen_ball
            (convex_ball _ _).isPreconnected hmem hkD (hD s hs)⟩
        unit := fun _ => 1
        unit_analytic := fun _ _ => analyticAt_const
        unit_ne := fun _ _ => one_ne_zero
        symbol_reads := fun _ _ _ _ _ => (one_mul _).symm }
    exact ⟨C,⟨(interior_subset (hd i hp)).1,Metric.mem_ball_self hr⟩,Metric.mem_ball_self hr'⟩
  have hEdge (s : B) (hs : s ∈ P) (i j : ι) (Ws Wt : Set ((ℂ × ℂ) × ℂ))
      (hPair : OpModOvPair (O s) (x s) i j Ws Wt) (q : ℂ × ℂ) (hq : (q,(1 : ℂ)) ∈ Wt)
      (v : H1SymbolSection Ws) :
      symbol s i q ((O s).tauMod (x s) i j v.val) =
        (O s).rootTrans i j (x s) ((O s).modPatch i).1 ((O s).modPatch i).2 q *
          symbol s j (p1p1Coord ((O s).modPatch i) ((O s).modPatch j) q) v.val := by
    obtain ⟨⟨Λ,hO⟩,hSky,_,_,_,_,hStd,hLaw,_,hGerm⟩ := h s hs
    have hL (a : ι) (W : Set ((ℂ × ℂ) × ℂ)) (hWo : IsOpen W)
        (hWc : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c * p.2) ∈ W)
        (hW : W ⊆ (O s).modDom (x s) a) :
        OpModDomLiftsInto (O s) (x s) a ((O s).UOp a) W :=
      ⟨(hO.1.1 a).1, (hO.1.1 a).2, Subset.rfl, hWo, hWc, hW, fun p hp =>
        ⟨((hStd.2.1 a p.1 p.2).mp (hW hp)).2,hStd.2.2.1 a p (hW hp)⟩⟩
    have hSrc := hL j Ws hPair.1 hPair.2.1 (fun _ hp => (hPair.2.2.1 hp).1)
    have hTgt := hL i Wt hPair.2.2.2.1 hPair.2.2.2.2.1 (fun _ hp => (hPair.2.2.2.2.2.1 hp).1)
    obtain ⟨U,_,hU,R,hR,hE⟩ := hGerm j _ _ hSrc v
    exact root_tau_read (x s) Λ (O s) hO hSky hLaw i j U _ Ws Wt hPair hU hTgt v R hR hE hStd _ hq
  have hFlat : g4IsRelConeLocalSystem P (fun s => (O s).coneLocSys (x s)) := by
    refine ⟨ho,fun s hs => ?_,fun I J z _ => ?_⟩
    · change f1IsConeLocalSystem ((O s).coneLocSys (x s))
      rw [(h s hs).2.2.1]
      exact ⟨fun _ _ _ _ => ⟨1,one_pos,fun _ _ _ => rfl⟩,fun _ _ _ _ => one_ne_zero,
        fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul _⟩
    · exact AnalyticOnNhd.congr ho (show AnalyticOnNhd ℂ (fun _ : B => (1 : ℂ)) P from fun _ _ => analyticAt_const)
        (fun s hs => by change 1 = (O s).coneLocSys (x s) I J z; rw [(h s hs).2.2.1]; rfl)
  let χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K :=
    { parent_open := ho
      UOp_open := fun s hs i => (((h s hs).1.choose_spec).1.1 i).1
      UOp_conic := fun s hs i => (((h s hs).1.choose_spec).1.1 i).2
      UOp_sector := fun s hs i => (((h s hs).1.choose_spec).2.2.2.2.1 i).1
      locally_standard := fun s hs => (h s hs).2.2.2.2.2.2.1
      root_square_id := by
        intro s hs i j p _
        obtain ⟨_,_,_,_,hb,hr,_⟩ := h s hs
        obtain ⟨_,he,ht⟩ := hr i j p.1
        exact ⟨he.symm,ht.trans (by rw [hb i j,mul_one])⟩
      baseCanon_analytic := fun i j => AnalyticOnNhd.congr ho
        (show AnalyticOnNhd ℂ (fun _ : B => (1 : ℂ)) P from fun _ _ => analyticAt_const)
        (fun s hs => ((h s hs).2.2.2.2.1 i j).symm)
      baseCanon_ne := fun i j s hs => by rw [(h s hs).2.2.2.2.1 i j]; exact one_ne_zero
      baseCanon_cocycle := fun i j l s hs => by
        have hb := (h s hs).2.2.2.2.1
        rw [hb i j,hb j l,hb i l,one_mul]
      flat_transition_joint := hFlat
      coneFrame_analytic := AnalyticOnNhd.congr ho
        (show AnalyticOnNhd ℂ (fun _ : B => (1 : ℂ)) P from fun _ _ => analyticAt_const)
        (fun s hs => (h s hs).2.2.2.1.symm)
      coneFrame_ne := fun s hs => by rw [(h s hs).2.2.2.1]; exact one_ne_zero
      core_compact := hk
      core_in_parent := fun i _ hp => by have hmem := interior_subset (hd i hp); exact hmem
      symbol := symbol
      local_chart := hchart
      symbol_edge := fun s hs i j W Z hW q hq v _ => hEdge s hs i j W Z hW q hq v
      square := fun _ _ _ => 1
      square_analytic := fun _ _ _ _ => analyticAt_const
      square_edge := by
        intro s hs i j p hp
        have he := ((h s hs).2.2.2.2.2.1 i j p.1).1
        dsimp only
        rw [he,root_square_jac _ _ _ hp.2.1 hp.2.2.1,Units.val_one,one_mul,mul_one]
      baseChart := i₀
      baseCoordinate := fun _ => 1
      baseCoordinate_analytic := fun _ _ => analyticAt_const }
  exact ⟨χ,rfl,rfl,rfl,rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
