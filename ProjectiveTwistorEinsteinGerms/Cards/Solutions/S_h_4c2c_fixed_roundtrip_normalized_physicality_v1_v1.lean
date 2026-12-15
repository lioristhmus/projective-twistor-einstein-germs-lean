module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_normalized_physicality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2_f1PhaseToContact_contactToPhase_overlap (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_overlap {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_overlap (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_overlap (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul_overlap (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul_overlap _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul_overlap]
  congr 1; ring

private lemma h4c2c_ov_continuousOn_f1PhaseToContact_overlap :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2c_ov_continuous_f1ContactToPhase_overlap :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private theorem h4c2c_transition_phase_laws_overlap {Lam : ℂ} {κ : Type} {O : IndependentOperatorTuple κ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : κ) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    ContinuousOn χ (O.OOp i j) ∧
    (∀ q ∈ O.OOp i j, f1PhaseToContact (χ q) = O.phiY i j (f1PhaseToContact q)) ∧
    (∀ q ∈ O.OOp i j, ∀ s : ℂ, s ≠ 0 → χ (q.1, s • q.2) = ((χ q).1, s • (χ q).2)) := by
  intro χ
  obtain ⟨hSQ, _, _, _, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hMaps := (hOverlap i j).1
  have hSub : O.OOp i j ⊆ f1ConicSector := ((hSQ.2.1 i j).2.2).trans (hSector i).1
  have hc : ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro y hy
    have h := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hqCont := h4c2c_ov_continuousOn_f1PhaseToContact_overlap.mono hSub
  have hPhi := (hAt.2.2.2.1 i j).continuousOn.comp hqCont hMaps
  have hUnit := (hCon.1.1 i j).continuousOn.comp hqCont hMaps
  have ht : ContinuousOn (fun q : F1PhasePt => (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)
      (O.OOp i j) :=
    (hUnit.inv₀ fun _ hq => hc _ (hMaps hq)).mul (((continuous_apply 0).comp continuous_snd).continuousOn)
  refine ⟨h4c2c_ov_continuous_f1ContactToPhase_overlap.comp_continuousOn (hPhi.prodMk ht), ?_, ?_⟩
  · intro q hq
    exact h4c2_f1PhaseToContact_contactToPhase_overlap _
      (mul_ne_zero (inv_ne_zero (hc _ (hMaps hq))) (hSub hq))
  · exact fun q _ s hs => h4c2_f1ContactSymplect_smul_overlap _ _ q hs

private lemma conic_inter {U V : Set F1PhasePt} (hU : f1IsConic U) (hV : f1IsConic V) :
    f1IsConic (U ∩ V) := fun q hq c hc => ⟨hU q hq.1 c hc, hV q hq.2 c hc⟩

private lemma conic_inter_preimage {U V : Set F1PhasePt} {F : F1PhasePt → F1PhasePt}
    (hU : f1IsConic U) (hV : f1IsConic V)
    (hF : ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → F (q.1, c • q.2) = ((F q).1, c • (F q).2)) :
    f1IsConic (U ∩ F ⁻¹' V) := by
  intro q hq c hc
  refine ⟨hU q hq.1 c hc, ?_⟩
  change F (q.1, c • q.2) ∈ V
  rw [hF q hq.1 c hc]
  exact hV _ hq.2 c hc

private lemma phase_transition_inverse {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let χInv := f1ContactSymplect (O.phiY j i) (O.cY j i)
    MapsTo χ (O.OOp i j) (O.OOp j i) ∧ ∀ q ∈ O.OOp i j, χInv (χ q) = q := by
  intro χ χInv
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  refine ⟨(hO.2.2.2.2.2.1 i j).2, ?_⟩
  intro q hq
  let y := f1PhaseToContact q
  have hy : y ∈ O.OY i j := (hO.2.2.2.2.2.1 i j).1 hq
  have hsec := (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq)
  have hc := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at hc
  have hχ := (h4c2c_transition_phase_laws_overlap hO i j).2.1 q hq
  change f1PhaseToContact (χ q) = O.phiY i j y at hχ
  change f1ContactToPhase (O.phiY j i (f1PhaseToContact (χ q)))
      ((O.cY j i (f1PhaseToContact (χ q)))⁻¹ * (χ q).2 0) = q
  rw [hχ, hAt.2.2.2.2.2.1 i j y hy]
  change f1ContactToPhase y ((O.cY j i (O.phiY i j y))⁻¹ * ((O.cY i j y)⁻¹ * q.2 0)) = q
  rw [← mul_assoc, ← mul_inv, hc, inv_one, one_mul]
  exact h4c2_f1ContactToPhase_phaseToContact_overlap hsec

private lemma h4a_f1ContactToPhase_continuous :
    Continuous (fun yt : (Fin 5 → ℂ) × ℂ => f1ContactToPhase yt.1 yt.2) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 0
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 1
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.1 4
      exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun r => ?_; fin_cases r
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2
      exact continuous_snd
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 2
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun yt : (Fin 5 → ℂ) × ℂ => yt.2 * yt.1 3
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma same_sky_chart_relation {ι : Type} {U : ι → Set P9Pt}
    {A : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U A φ)
    {p : ι × P9Pt} {b i : ι} (hb : AtlasInChart A p b) (hi : AtlasInChart A p i) :
    atlasCoord φ p b ∈ A b i ∧ φ b i (atlasCoord φ p b) = atlasCoord φ p i := by
  have h1 := hAt.2.2.2.2.1 p.1 b hb
  have h2 := hAt.2.2.2.2.2.1 p.1 b p.2 hb
  have hc := hAt.2.2.2.2.2.2.1 b p.1 i (atlasCoord φ p b) h1
    (by dsimp only [atlasCoord]; rw [h2]; exact hi)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private theorem chosen_module_at_mark {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hMod,_⟩ := hO
  obtain ⟨W,hW,_,hStd,_⟩ := hMod
  exact hStd 0 (mem_of_mem_nhds hW)

private lemma h4a_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h4a_f1DropOne_eq : f1ToDrop 0 f1ZOne = f1DropOne :=
  h4a_f1ToDrop_ofDrop 0 f1DropOne

private lemma h4a_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega], hOU, hCU,
    fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
        have hp : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
          funext q; simp [f1Piece, h4a_f1DropOne_eq, f1DropOne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
        have hp : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => (0 : ℂ) := by
          funext q; simp [f1Piece, h4a_f1DropOne_eq, f1DropOne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · cases r with
    | zero => simp [h4a_f1DropOne_eq, f1DropOne]
    | succ r => simp [h4a_f1DropOne_eq, f1DropOne]

private lemma h4a_f1DropIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1DropIsAnalytic 0 U f1DropOne :=
  h4a_f1DropOne_eq ▸ (h4a_f1ZIsAnalytic_one hOU hCU).2

private lemma h4a_f1ZIsAnalytic_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hdrop := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).1
  have htd : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) :=
    h4a_f1ToDrop_ofDrop m _
  exact ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, show ¬ d ≤ m by omega],
    htd.symm ▸ hdrop⟩

private lemma h4c2cUnitSquare_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma h4c2cUnitSquare_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity

private lemma h4a_f1ZIsAnalytic_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hdrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.2.2
  have htd : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) :=
    h4a_f1ToDrop_ofDrop (m + n) _
  exact ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, show ¬ d ≤ m + n by omega],
    htd.symm ▸ hdrop⟩

private lemma h4a_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (h1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) :
    opModIsAnalytic d W v2 := by
  refine ⟨fun k hk pt hpt => (heq k pt hpt).symm.trans (h1.1 k hk pt hpt),
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · have hce : Set.EqOn (h3ModPiece (opModToH3Form d v1) r) (h3ModPiece (opModToH3Form d v2) r)
        (opModToH3Set W) := fun pt hpt => heq (d - r) ((pt.1 0, pt.1 1), pt.2) hpt
    exact ⟨fun pt hpt => ((h1.2.2.2.2.1 r).1 pt hpt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, h1.2.1.mem_nhds hpt, hce⟩),
      fun pt hpt c hc => by
        rw [← hce (h1.2.2.1 pt hpt c hc), ← hce hpt]
        exact (h1.2.2.2.2.1 r).2 pt hpt c hc⟩
  · obtain ⟨M, A, hM, hA, hG⟩ := h1.2.2.2.2.2 K hK hKW
    exact ⟨M, A, hM, hA, fun r pt hpt => by
      have hpe := heq (d - r) ((pt.1 0, pt.1 1), pt.2) (hKW hpt)
      simpa [opModToH3Form, ← hpe] using hG r pt hpt⟩

private lemma h4a_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun r hr pt hpt => by simp [opModAdd, h1.1 r hr pt hpt, h2.1 r hr pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ⟨(h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1,
      fun pt hpt c hc => by
        have hm1 := (h1.2.2.2.2.1 r).2 pt hpt c hc
        have hm2 := (h2.2.2.2.2.1 r).2 pt hpt c hc
        simp only [h3ModPiece, opModToH3Form, opModAdd] at hm1 hm2 ⊢
        rw [hm1, hm2, mul_add]⟩,
    fun K hK hKW => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hK hKW
      obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hK hKW
      refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r pt hpt => ?_⟩
      have hA1le : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
      have hA2le : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
      calc ‖opModToH3Form d (opModAdd m1 m2) r pt.1 pt.2‖
          ≤ ‖opModToH3Form d m1 r pt.1 pt.2‖ + ‖opModToH3Form d m2 r pt.1 pt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hG1 r pt hpt) (hG2 r pt hpt)
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4a_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun r hr pt hpt => by simp [opModSmul, hv.1 r hr pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1,
      fun pt hpt s hs => by
        have hmv := (hv.2.2.2.2.1 r).2 pt hpt s hs
        simp only [h3ModPiece, opModToH3Form, opModSmul] at hmv ⊢
        rw [hmv]; ring⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKW
      exact ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r pt hpt => by
        simpa [opModToH3Form, opModSmul, norm_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left (hG r pt hpt) (norm_nonneg c)⟩⟩

private lemma h4c2cUnitSquare_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma normalized_restrict {A W : Set F1PhasePt} (ho : IsOpen W)
    (hc : f1IsConic W) (hsub : W ⊆ A) {P : F1ZSym} (hP : g5IsNormalizedUnitary A P) :
    g5IsNormalizedUnitary W P :=
  ⟨h4c2cUnitSquare_f1ZIsAnalytic_mono ho hc hsub hP.1,
    ⟨fun d hd q hq => hP.2.1.1 d hd q (hsub hq), fun q hq => hP.2.1.2 q (hsub hq)⟩,
    fun d q hq => hP.2.2.1 d q (hsub hq),
    fun d q hq => hP.2.2.2 d q (hsub hq)⟩

private lemma h4a_f1DP_congr {U : Set F1PhasePt} (hOU : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U := fun q hq => by
  have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, huv⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4a_f1IterP_congr {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), Set.EqOn f g U →
      Set.EqOn ((f1DP i)^[k] f) ((f1DP i)^[k] g) U := by
    intro i k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro f g hfg; simpa [Function.iterate_succ_apply'] using h4a_f1DP_congr hOU i (ih f g hfg)
  exact hstep 2 _ _ _ (hstep 1 _ _ _ (hstep 0 _ _ _ huv))

private lemma h4a_f1DY_congr {U : Set F1PhasePt} (hOU : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U := fun q hq => by
  have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, huv⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4a_f1IterY_congr {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U := by
  have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), Set.EqOn f g U →
      Set.EqOn ((f1DY i)^[k] f) ((f1DY i)^[k] g) U := by
    intro i k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro f g hfg; simpa [Function.iterate_succ_apply'] using h4a_f1DY_congr hOU i (ih f g hfg)
  exact hstep 2 _ _ _ (hstep 1 _ _ _ (hstep 0 _ _ _ huv))

private lemma h4a_f1ZProd_congr {m n : ℤ} {U : Set F1PhasePt} (hOU : IsOpen U)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  by_cases hd : d ≤ m + n
  · simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte, f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    · congr 1
      exact h4a_f1IterP_congr hOU _ (fun z hz => hP (m - r) z hz) hq
    · exact h4a_f1IterY_congr hOU _ (fun z hz => hQ (n - s) z hz) hq
  · simp only [f1ZProd, f1OfDrop, hd, ↓reduceIte]

private lemma h4a_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n l : ℤ} {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  by_cases hd : d ≤ m + n + l
  · have hassoc := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
      hP.2 hQ.2 hR.2).2.2.1 (m + n + l - d).toNat q hq
    have hPQ : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) :=
      h4a_f1ToDrop_ofDrop (m + n) _
    have hQR : f1ToDrop (n + l) (f1ZProd n l Q R) = f1DropProd (f1ToDrop n Q) (f1ToDrop l R) :=
      h4a_f1ToDrop_ofDrop (n + l) _
    have hd' : d ≤ m + (n + l) := by omega
    have heq : (m + (n + l) - d).toNat = (m + n + l - d).toNat := by omega
    change (if d ≤ m + n + l then f1DropProd (f1ToDrop (m + n) (f1ZProd m n P Q)) (f1ToDrop l R) (m + n + l - d).toNat q.1 q.2 else 0) =
      (if d ≤ m + (n + l) then f1DropProd (f1ToDrop m P) (f1ToDrop (n + l) (f1ZProd n l Q R)) (m + (n + l) - d).toNat q.1 q.2 else 0)
    rw [hPQ, hQR, heq]
    simp only [hd, hd', ↓reduceIte]
    exact hassoc
  · have hd' : ¬ d ≤ m + (n + l) := by omega
    simp only [f1ZProd, f1OfDrop, hd, hd', ↓reduceIte]

private lemma h4a_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · have h1 := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
      (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1) (h4a_f1DropIsAnalytic_one hP.2.1 hP.2.2.1)).2.1
      (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ZProd, f1OfDrop, add_zero, hd, ↓reduceIte, h4a_f1DropOne_eq]
    rw [h1]; simp only [f1ToDrop, hsub]
  · have hnot : ¬ d ≤ m + 0 := by omega
    simp only [f1ZProd, f1OfDrop, hnot, ↓reduceIte]
    exact (hP.1 d (by omega) q hq).symm

private lemma h4a_p1p1_continuousOn (σ τ : P1P1Chart) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2))
      {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
    by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.1 h
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
    by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.2 h

private lemma h4a_p1p1_dom_isOpen (σ τ : P1P1Chart) :
    IsOpen {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  have h1 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} := by
    by_cases h : σ.1 = τ.1
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.1) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} := by
    by_cases h : σ.2 = τ.2
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.2) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_snd.comp continuous_fst)
  exact h1.inter h2

private lemma h4a_p1p1_continuousAt (σ τ : P1P1Chart) {pt : (ℂ × ℂ) × ℂ}
    (h1 : σ.1 ≠ τ.1 → pt.1.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → pt.1.2 ≠ 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt :=
  (h4a_p1p1_continuousOn σ τ).continuousAt ((h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨h1, h2⟩)

/-! ### Part 3b: Unitary Cocycle Twisting `h4TwistOpTuple` -/

private lemma h4a_opModGen0_isAnalytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun k hk _ _ => by simp [opModGen0, show k ≠ 0 by omega],
    hOW.preimage (Continuous.prodMk
      (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
        ((continuous_apply 1).comp continuous_fst)) continuous_snd),
    fun _ hpt c hc => (hCW _ hpt).2 c hc,
    fun _ hpt => (hCW _ hpt).1,
    fun r => ?_, fun K _ _ => ?_⟩
  · cases r with
    | zero =>
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) (r + 1) = fun _ => (0 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0, hne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => ?_⟩
    cases r with
    | zero => simp [opModToH3Form, opModGen0]
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        simp [opModToH3Form, opModGen0, hne]

private lemma h4a_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private lemma identity_atlas_maps {ν : Type} {Lam : ℂ} (O : IndependentOperatorTuple ν)
    (hO : IsCalibratedAffineObject Lam (opToCalibratedAffine O)) {p q : ν × P9Pt}
    {i : ν} (hi : AtlasInChart O.OY p i) (hs : AtlasSame O.OY O.phiY p q) :
    AtlasMapsTo O.OY O.phiY O.OY O.phiY O.UY id p q := by
  have hAt := hO.1.1
  let z := atlasCoord O.phiY p i
  have h : AtlasSame O.OY O.phiY p (i,z) := ⟨hi,rfl⟩
  exact ⟨(i,z),h,(hAt.2.1 i p.1).2 (hAt.2.2.2.2.1 p.1 i hi),
    ar_atlasSame_trans hAt (ar_atlasSame_symm hAt h) hs⟩

private lemma coordinates_of_same_sky (σ τ : P1P1Chart) (p q : ℂ × ℂ)
    (h : P1P1Same σ.1 σ.2 p τ.1 τ.2 q) :
    (σ.1 ≠ τ.1 → p.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.2 ≠ 0) ∧ p1p1Coord σ τ p = q := by
  have h1 : (σ.1 ≠ τ.1 → p.1 ≠ 0) ∧ (p1p1Coord σ τ p).1 = q.1 := by
    rcases h.1 with ⟨he,hq⟩ | ⟨he,hn,hq⟩
    · exact ⟨fun h => (h he).elim,by simp only [p1p1Coord,p1FactorCoord,he,ite_true,hq]⟩
    · exact ⟨fun _ => hn,by simp only [p1p1Coord,p1FactorCoord,he,ite_false,hq]⟩
  have h2 : (σ.2 ≠ τ.2 → p.2 ≠ 0) ∧ (p1p1Coord σ τ p).2 = q.2 := by
    rcases h.2 with ⟨he,hq⟩ | ⟨he,hn,hq⟩
    · exact ⟨fun h => (h he).elim,by simp only [p1p1Coord,p1FactorCoord,he,ite_true,hq]⟩
    · exact ⟨fun _ => hn,by simp only [p1p1Coord,p1FactorCoord,he,ite_false,hq]⟩
  exact ⟨h1.1,h2.1,Prod.ext h1.2 h2.2⟩

private lemma identity_module_domain_equivalences {ν : Type} {Lam : ℂ}
    (O : IndependentOperatorTuple ν) (hO : IsIndependentOperatorObjectV2 Lam O)
    (h2 : ∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b})
    (hPhase : ∀ a b, opCompDtgt O O (idCalibratedAffineHom (opToCalibratedAffine O)) a b = O.OOp b a)
    (a b : ν) :
    let e := idCalibratedAffineHom (opToCalibratedAffine O)
    opCompModDtgtV2 O O e a b = opModDomOv O 0 b a ∧ opCompModDsrcV2 O O e a b = opModDomOv O 0 a b := by
  intro e
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt := hCal.1.1
  have hCo := hCal.1.2.1
  have hSky := hCal.1.2.2.2.self_of_nhds
  let p := fun i (u : ℂ × ℂ) => O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u
  have hOvl (i j : ν) (u : ℂ × ℂ) (t : ℂ) (ht : t ≠ 0)
      (hi : AtlasInChart O.OY (p i u) i) (hj : AtlasInChart O.OY (p i u) j) :
      f1ContactToPhase (atlasCoord O.phiY (p i u) i) t ∈ O.OOp i j := by
    rw [h2]
    exact ⟨ht,by rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ ht]; exact (same_sky_chart_relation hAt hi hj).1⟩
  have hSrc (q : (ℂ × ℂ) × ℂ) (h : q ∈ opModDomOv O 0 a b) : q ∈ opCompModDsrc O O e a b := by
    have ha : AtlasInChart O.OY (p a q.1) a := h.2.2.2.1
    have hb : AtlasInChart O.OY (p a q.1) b := h.2.2.2.2.1
    have ht := ((chosen_module_at_mark hO).1 a).2 q h.1 |>.1
    let y := atlasCoord O.phiY (p a q.1) a
    let z := O.phiY a b y
    have hy := (same_sky_chart_relation hAt ha hb).1
    have hz := hAt.2.2.2.2.1 a b hy
    have hc : O.cY a b y ≠ 0 := by
      have hc := hCo.1.2.2 a b a y hy hz
      rw [hCo.1.2.1 a y ((hAt.2.1 a b).2 hy)] at hc
      exact right_ne_zero_of_mul_eq_one hc
    refine ⟨h.1,ha,(hAt.2.1 a b).2 hy,hy,?_⟩
    change f1ContactToPhase z ((O.cY a b y)⁻¹ * q.2) ∈ opCompDtgt O O e a b
    rw [hPhase a b,h2 b a]
    have hscale := mul_ne_zero (inv_ne_zero hc) ht
    refine ⟨hscale,?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ hscale]
    exact hz
  have hTgt (q : (ℂ × ℂ) × ℂ) (h : q ∈ opModDomOv O 0 b a) : q ∈ opCompModDtgt O O e a b := by
    refine ⟨h.1,h.2.2.2.1,?_⟩
    rw [hPhase]
    exact h.2.2.2.2.2.1
  have hPair (i j : ν) (q : (ℂ × ℂ) × ℂ) (h : q ∈ opModDomOv O 0 i j) :
      let w := p1p1Coord (O.modPatch i) (O.modPatch j) q.1
      AtlasSame O.OY O.phiY (p i q.1) (p j w) ∧ (w,q.2) ∈ opModDomOv O 0 j i := by
    intro w
    have hP := h4c1_p1p1Same_coord (O.modPatch i) (O.modPatch j) q.1 h.2.1 h.2.2.1
    have hS := hSky.1 _ _ _ _ _ _ hP
    have hR := ar_atlasSame_symm hAt hS
    have hA := (h4c2_atlasInChart_of_same hAt hS h.2.2.2.1).1
    have hB := (h4c2_atlasInChart_of_same hAt hS h.2.2.2.2.1).1
    have hg := coordinates_of_same_sky (O.modPatch j) (O.modPatch i) w q.1 (hSky.2.1.1 _ _ _ _ _ _ hR)
    have ht := ((chosen_module_at_mark hO).1 i).2 q h.1 |>.1
    exact ⟨hS,h.2.2.2.2.2.2,hg.1,hg.2.1,hB,hA,hOvl j i w q.2 ht hB hA,by rw [hg.2.2]; exact h.1⟩
  constructor
  · ext q
    constructor
    · rintro ⟨h, u, hu, hm⟩
      obtain ⟨r,hr,_,hr'⟩ := hm
      have hS := ar_atlasSame_trans hAt hr hr'
      have hR := ar_atlasSame_symm hAt hS
      have hq := coordinates_of_same_sky (O.modPatch b) (O.modPatch a) q.1 u (hSky.2.1.1 _ _ _ _ _ _ hR)
      have hp : AtlasInChart O.OY (p b q.1) a := (h4c2_atlasInChart_of_same hAt hS hu.2.1).1
      exact ⟨h.1,hq.1,hq.2.1,h.2.1,hp,(hPhase a b) ▸ h.2.2,by rw [hq.2.2]; exact hu.1⟩
    · intro h
      let u := p1p1Coord (O.modPatch b) (O.modPatch a) q.1
      obtain ⟨hs,ho⟩ := hPair b a q h
      exact ⟨hTgt _ h,u,hSrc _ ho,identity_atlas_maps O hCal ho.2.2.2.1 (ar_atlasSame_symm hAt hs)⟩
  · ext q
    constructor
    · rintro ⟨h,u,hu,hm⟩
      obtain ⟨r,hr,_,hr'⟩ := hm
      have hS := ar_atlasSame_trans hAt hr hr'
      have hq := coordinates_of_same_sky (O.modPatch a) (O.modPatch b) q.1 u (hSky.2.1.1 _ _ _ _ _ _ hS)
      have hp : AtlasInChart O.OY (p a q.1) b := (h4c2_atlasInChart_of_same hAt (ar_atlasSame_symm hAt hS) hu.2.1).1
      have ht := ((chosen_module_at_mark hO).1 a).2 q h.1 |>.1
      exact ⟨h.1,hq.1,hq.2.1,h.2.1,hp,hOvl a b q.1 q.2 ht h.2.1 hp,by rw [hq.2.2]; exact hu.1⟩
    · intro h
      let u := p1p1Coord (O.modPatch a) (O.modPatch b) q.1
      obtain ⟨hs,ho⟩ := hPair a b q h
      exact ⟨hSrc _ h,u,hTgt _ ho,identity_atlas_maps O hCal h.2.2.2.1 hs⟩

private theorem normalized_counit_module_basic
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {ν : Type} (R : IndependentOperatorTuple ν) (hStd : OpIsLocallyStandardModuleAtV2 R 0)
    (a b : ν) (e : CalibratedAffineHom ν ν) (he : e.base 0 = 0)
    (F₀ F : OpModSec → OpModSec) (U : F1ZSym) (D : Set F1PhasePt)
    (hDo : IsOpen D) (hDc : f1IsConic D) (hD : D ⊆ R.UOp b)
    (hInc : opCompDtgt R R e a b ⊆ D)
    (hU : g5IsNormalizedUnitary D U)
    (hF₀ : ∀ Ws Wt, OpCompModPair R R e a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Ws v w → opModEqOn Wt (F₀ v) (F₀ w)) ∧
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Wt (F₀ (opModAdd v w)) (opModAdd (F₀ v) (F₀ w))) ∧
      (∀ d c v, opModIsAnalytic d Ws v → opModEqOn Wt (F₀ (opModSmul c v)) (opModSmul c (F₀ v))) ∧
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (F₀ v))
    (hI₀ : ∃ J₀ : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair R R e a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Wt v w → opModEqOn Ws (J₀ v) (J₀ w)) ∧
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Ws (J₀ (opModAdd v w)) (opModAdd (J₀ v) (J₀ w))) ∧
      (∀ d c v, opModIsAnalytic d Wt v → opModEqOn Ws (J₀ (opModSmul c v)) (opModSmul c (J₀ v))) ∧
      (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (J₀ v)) ∧
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (J₀ (F₀ v)) v) ∧
      ∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (F₀ (J₀ v)) v)
    (hM : ∀ Ws Wt, OpCompModPair R R e a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (F v) (R.modAct 0 b U (F₀ v))) :
    (∀ Ws Wt, OpCompModPair R R e a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Ws v w → opModEqOn Wt (F v) (F w)) ∧
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Wt (F (opModAdd v w)) (opModAdd (F v) (F w))) ∧
      (∀ d c v, opModIsAnalytic d Ws v → opModEqOn Wt (F (opModSmul c v)) (opModSmul c (F v))) ∧
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (F v)) ∧
    ∃ J : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair R R e a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Wt v w → opModEqOn Ws (J v) (J w)) ∧
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Ws (J (opModAdd v w)) (opModAdd (J v) (J w))) ∧
      (∀ d c v, opModIsAnalytic d Wt v → opModEqOn Ws (J (opModSmul c v)) (opModSmul c (J v))) ∧
      (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (J v)) ∧
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (J (F v)) v) ∧
      ∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (F (J v)) v := by
  obtain ⟨J₀,hJ₀⟩ := hI₀
  obtain ⟨_,_,_,_,hCong,hAn,hOne,hProd,_,_,hAdd,hSmul,_⟩ := hStd
  let B := R.modAct 0 b
  let V := f1ZAdjoint 0 U
  let J := J₀ ∘ B V
  have hV : f1ZIsAnalytic 0 D V := h4a_f1ZIsAnalytic_adjoint hF1 hU.1
  have hUnit : f1ZIsAnalytic 0 D f1ZOne := h4c2cUnitSquare_f1ZOne_analytic hDo hDc
  have hLift (Ws Wt) (hP : OpCompModPair R R e a b Ws Wt) : OpModDomLiftsInto R 0 b D Wt := by
    have hWt := hP.2.2.2.2.2.1
    refine ⟨hDo,hDc,hD,hP.2.2.2.1,hP.2.2.2.2.1,?_,?_⟩
    · intro pt hp
      have hx : pt ∈ R.modDom (e.base 0) b := (hWt hp).1.1
      rwa [he] at hx
    · intro pt hp
      have hx := (hWt hp).1.2
      change AtlasInChart R.OY (R.Q (e.base 0) (R.modPatch b).1 (R.modPatch b).2 pt.1) b ∧
        f1ContactToPhase (atlasCoord R.phiY (R.Q (e.base 0) (R.modPatch b).1 (R.modPatch b).2 pt.1) b) pt.2 ∈
        opCompDtgt R R e a b at hx
      have hf : ∀ x : MPt, AtlasInChart R.OY (R.Q x (R.modPatch b).1 (R.modPatch b).2 pt.1) b ∧
        f1ContactToPhase (atlasCoord R.phiY (R.Q x (R.modPatch b).1 (R.modPatch b).2 pt.1) b) pt.2 ∈
        opCompDtgt R R e a b → AtlasInChart R.OY (R.Q x (R.modPatch b).1 (R.modPatch b).2 pt.1) b ∧
        f1ContactToPhase (atlasCoord R.phiY (R.Q x (R.modPatch b).1 (R.modPatch b).2 pt.1) b) pt.2 ∈ D :=
        fun _ hq => ⟨hq.1,hInc hq.2⟩
      have hh := hf _ hx
      rwa [he] at hh
  have hAn0 {Wt} (hL : OpModDomLiftsInto R 0 b D Wt) {A d v} (hA : f1ZIsAnalytic 0 D A)
      (hv : opModIsAnalytic d Wt v) : opModIsAnalytic d Wt (B A v) := by
    simpa only [B,zero_add] using hAn b D Wt 0 d A v hL hA hv
  have hCong0 {Wt} (hL : OpModDomLiftsInto R 0 b D Wt) {A d v w} (hA : f1ZIsAnalytic 0 D A)
      (hv : opModIsAnalytic d Wt v) (hw : opModIsAnalytic d Wt w) (h : opModEqOn Wt v w) :
      opModEqOn Wt (B A v) (B A w) := hCong b D Wt 0 d A A v w hL hA hA hv hw (fun _ _ _ => rfl) h
  have hCancel {Wt} (hL : OpModDomLiftsInto R 0 b D Wt) {A A' : F1ZSym}
      (hA : f1ZIsAnalytic 0 D A) (hA' : f1ZIsAnalytic 0 D A')
      (hC : f1ZEqOn D (f1ZProd 0 0 A A') f1ZOne) {d v} (hv : opModIsAnalytic d Wt v) :
      opModEqOn Wt (B A (B A' v)) v := by
    intro n p hp
    exact ((hProd b D Wt 0 0 d A A' v hL hA hA' hv n p hp).symm.trans
      (hCong b D Wt 0 d _ _ v v hL (h4a_f1ZIsAnalytic_prod hF1 hA hA') hUnit hv hv hC
        (fun _ _ _ => rfl) n p hp)).trans (hOne b D Wt d v hL hv n p hp)
  have hFan (Ws Wt) (hP : OpCompModPair R R e a b Ws Wt) d v (hv : opModIsAnalytic d Ws v) :
      opModIsAnalytic d Wt (F v) :=
    h4a_opModIsAnalytic_congr (hAn0 (hLift Ws Wt hP) hU.1 ((hF₀ Ws Wt hP).2.2.2 d v hv))
      (fun n p hp => (hM Ws Wt hP d v hv n p hp).symm)
  refine ⟨?_,J,?_⟩
  · intro Ws Wt hP
    have hL := hLift Ws Wt hP
    obtain ⟨hC,hA,hS,hF₀an⟩ := hF₀ Ws Wt hP
    have hE := hM Ws Wt hP
    refine ⟨?_,?_,?_,hFan Ws Wt hP⟩
    · intro d v w hv hw hwv n p hp
      exact (hE d v hv n p hp).trans
        ((hCong0 hL hU.1 (hF₀an d v hv) (hF₀an d w hw) (hC d v w hv hw hwv) n p hp).trans
          (hE d w hw n p hp).symm)
    · intro d v w hv hw n p hp
      have h0 := hE d _ (h4a_opModIsAnalytic_add hv hw) n p hp
      have h1 := hCong0 hL hU.1 (hF₀an d _ (h4a_opModIsAnalytic_add hv hw))
        (h4a_opModIsAnalytic_add (hF₀an d _ hv) (hF₀an d _ hw)) (hA d v w hv hw) n p hp
      have h2 := hAdd b D Wt 0 d U _ _ hL hU.1 (hF₀an d _ hv) (hF₀an d _ hw) n p hp
      exact h0.trans (h1.trans (h2.trans (congrArg₂ (· + ·) (hE d v hv n p hp).symm (hE d w hw n p hp).symm)))
    · intro d c v hv n p hp
      have h0 := hE d _ (h4a_opModIsAnalytic_smul c hv) n p hp
      have h1 := hCong0 hL hU.1 (hF₀an d _ (h4a_opModIsAnalytic_smul c hv))
        (h4a_opModIsAnalytic_smul c (hF₀an d _ hv)) (hS d c v hv) n p hp
      have h2 := hSmul b D Wt 0 d c U _ hL hU.1 (hF₀an d _ hv) n p hp
      exact h0.trans (h1.trans (h2.trans (congrArg (c * ·) (hE d v hv n p hp).symm)))
  · intro Ws Wt hP
    have hL := hLift Ws Wt hP.1
    obtain ⟨hC,hA,hS,hJ₀an,hG₀,hF₀J₀⟩ := hJ₀ Ws Wt hP
    have hF₀an := (hF₀ Ws Wt hP.1).2.2.2
    have hJAn d v (hv : opModIsAnalytic d Wt v) : opModIsAnalytic d Ws (J v) :=
      hJ₀an d (B V v) (hAn0 hL hV hv)
    refine ⟨?_,?_,?_,hJAn,?_,?_⟩
    · intro d v w hv hw h
      exact hC d _ _ (hAn0 hL hV hv) (hAn0 hL hV hw) (hCong0 hL hV hv hw h)
    · intro d v w hv hw n p hp
      have h0 := hA d _ _ (hAn0 hL hV hv) (hAn0 hL hV hw)
      exact (hC d _ _ (hAn0 hL hV (h4a_opModIsAnalytic_add hv hw))
        (h4a_opModIsAnalytic_add (hAn0 hL hV hv) (hAn0 hL hV hw))
        (hAdd b D Wt 0 d V v w hL hV hv hw) n p hp).trans (h0 n p hp)
    · intro d c v hv n p hp
      have h0 := hS d c _ (hAn0 hL hV hv)
      exact (hC d _ _ (hAn0 hL hV (h4a_opModIsAnalytic_smul c hv))
        (h4a_opModIsAnalytic_smul c (hAn0 hL hV hv)) (hSmul b D Wt 0 d c V v hL hV hv) n p hp).trans (h0 n p hp)
    · intro d v hv n p hp
      have ha := hF₀an d v hv
      have he := hCong0 hL hV (hFan Ws Wt hP.1 d v hv) (hAn0 hL hU.1 ha) (hM Ws Wt hP.1 d v hv)
      have hc := hCancel hL hV hU.1 hU.2.2.1 ha
      exact (hC d _ _ (hAn0 hL hV (hFan Ws Wt hP.1 d v hv)) ha
        (fun j q hq => (he j q hq).trans (hc j q hq)) n p hp).trans (hG₀ d v hv n p hp)
    · intro d v hv n p hp
      have hj := hJAn d v hv
      have he := hCong0 hL hU.1 (hF₀an d (J v) hj) (hAn0 hL hV hv) (hF₀J₀ d _ (hAn0 hL hV hv))
      exact (hM Ws Wt hP.1 d (J v) hj n p hp).trans ((he n p hp).trans (hCancel hL hU.1 hV hU.2.2.2 hv n p hp))

private theorem normalized_counit_module_action
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {ν : Type} (R : IndependentOperatorTuple ν) (hStd : OpIsLocallyStandardModuleAtV2 R 0)
    (a b : ν) (e : CalibratedAffineHom ν ν)
    (F₀ F : OpModSec → OpModSec) (K : F1ZSym → F1ZSym) (U : F1ZSym)
    (hK : f1IsSheafLocalOpMap (R.UOp a) (opCompDtgt R R e a b) K (opCompPhaseMap R e a b))
    (hK₀ : f1IsSheafLocalOpMap (R.UOp a) (opCompDtgt R R e a b) (R.phiOp b a) (opCompPhaseMap R e a b))
    (D : Set F1PhasePt) (hU : g5IsNormalizedUnitary D U) (hInc : opCompDtgt R R e a b ⊆ D)
    (hIso : ∀ Us Ut, IsOpen Us → f1IsConic Us → Us ⊆ R.UOp a →
      IsOpen Ut → f1IsConic Ut → Ut ⊆ opCompDtgt R R e a b → MapsTo (opCompPhaseMap R e a b) Ut Us →
      ∀ m A, f1ZIsAnalytic m Us A → f1ZEqOn Ut (K A) (g5Ad U m (R.phiOp b a A)))
    (hM : ∀ Ws Wt, OpCompModPair R R e a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (F v) (R.modAct 0 b U (F₀ v)))
    (hF₀ : ∀ Ws Wt, OpCompModPair R R e a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (F₀ v))
    (hAct₀ : ∀ Us Ut Ws Wt, OpCompModPair R R e a b Ws Wt →
      OpModDomLiftsInto R 0 a Us Ws → OpModDomLiftsInto R 0 b Ut Wt →
      Ut ⊆ opCompDtgt R R e a b → MapsTo (opCompPhaseMap R e a b) Ut Us →
      ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModEqOn Wt (F₀ (R.modAct 0 a P v)) (R.modAct 0 b (R.phiOp b a P) (F₀ v))) :
    ∀ Us Ut Ws Wt, OpCompModPair R R e a b Ws Wt →
      OpModDomLiftsInto R 0 a Us Ws → OpModDomLiftsInto R 0 b Ut Wt →
      Ut ⊆ opCompDtgt R R e a b → MapsTo (opCompPhaseMap R e a b) Ut Us →
      ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModEqOn Wt (F (R.modAct 0 a P v)) (R.modAct 0 b (K P) (F v)) := by
  intro Us Ut Ws Wt hPair hs ht hSub hMap m d P v hP hv
  have hUi : g5IsNormalizedUnitary Ut U := normalized_restrict ht.1 ht.2.1 (hSub.trans hInc) hU
  have hUStar := h4a_f1ZIsAnalytic_adjoint hF1 hUi.1
  have hQ := ((hK₀ Us Ut hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 hSub hMap).2.2.2.2.1 m P hP).1
  have hKP := ((hK Us Ut hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 hSub hMap).2.2.2.2.1 m P hP).1
  have hEq := hIso Us Ut hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 hSub hMap m P hP
  let Q := R.phiOp b a P
  have hMul : f1ZEqOn Ut (f1ZProd m 0 (K P) U) (f1ZProd 0 m U Q) := by
    have hG : f1ZIsAnalytic m Ut (f1ZProd 0 m U Q) := by
      simpa only [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUi.1 hQ
    intro n p hp
    simpa only [zero_add,add_zero] using ((h4a_f1ZProd_congr ht.1 hEq (fun _ _ _ => rfl) n p hp).trans
      ((h4a_f1ZProd_assoc hF1 hG hUStar hUi.1 n p hp).trans
        (h4a_f1ZProd_congr ht.1 (fun _ _ _ => rfl) hUi.2.2.1 n p hp))).trans
      (h4a_f1ZProd_one_right hF1 hG n p hp)
  obtain ⟨_,_,_,_,hCong,hAn,_,hProd,_⟩ := hStd
  have hAp := hAn a Us Ws m d P v hs hP hv
  have hFv := hF₀ Ws Wt hPair d v hv
  have hFpv := hF₀ Ws Wt hPair (m+d) _ hAp
  have hActQ := hAn b Ut Wt m d Q _ ht hQ hFv
  have hVU : opModIsAnalytic d Wt (R.modAct 0 b U (F₀ v)) := by
    simpa only [zero_add] using hAn b Ut Wt 0 d U _ ht hUi.1 hFv
  have hVF := h4a_opModIsAnalytic_congr hVU (fun n p hp => (hM Ws Wt hPair d v hv n p hp).symm)
  intro n pt hpt
  calc
    F (R.modAct 0 a P v) n pt.1 pt.2 = R.modAct 0 b U (F₀ (R.modAct 0 a P v)) n pt.1 pt.2 :=
      hM Ws Wt hPair (m+d) _ hAp n pt hpt
    _ = R.modAct 0 b U (R.modAct 0 b Q (F₀ v)) n pt.1 pt.2 :=
      hCong b Ut Wt 0 (m+d) _ _ _ _ ht hUi.1 hUi.1 hFpv hActQ
        (fun _ _ _ => rfl) (hAct₀ Us Ut Ws Wt hPair hs ht hSub hMap m d P v hP hv) n pt hpt
    _ = R.modAct 0 b (f1ZProd 0 m U Q) (F₀ v) n pt.1 pt.2 :=
      (hProd b Ut Wt 0 m d U Q _ ht hUi.1 hQ hFv n pt hpt).symm
    _ = R.modAct 0 b (f1ZProd m 0 (K P) U) (F₀ v) n pt.1 pt.2 :=
      hCong b Ut Wt m d _ _ _ _ ht
        (by simpa only [zero_add] using h4a_f1ZIsAnalytic_prod hF1 hUi.1 hQ)
        (by simpa only [add_zero] using h4a_f1ZIsAnalytic_prod hF1 hKP hUi.1) hFv hFv
        (fun r q hq => (hMul r q hq).symm) (fun _ _ _ => rfl) n pt hpt
    _ = R.modAct 0 b (K P) (R.modAct 0 b U (F₀ v)) n pt.1 pt.2 :=
      hProd b Ut Wt m 0 d (K P) U _ ht hKP hUi.1 hFv n pt hpt
    _ = R.modAct 0 b (K P) (F v) n pt.1 pt.2 :=
      hCong b Ut Wt m d _ _ _ _ ht hKP hKP hVU hVF (fun _ _ _ => rfl)
        (fun r p hp => (hM Ws Wt hPair d v hv r p hp).symm) n pt hpt

private theorem normalized_counit_module_overlap_action
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {ν : Type} (R : IndependentOperatorTuple ν) (hStd : OpIsLocallyStandardModuleAtV2 R 0)
    (a a' b b' : ν)
    (F₁ F₂ : OpModSec → OpModSec) (U₁ U₂ T₀ T : F1ZSym)
    (Ws Wt Ws₁ Wt₂ : Set ((ℂ × ℂ) × ℂ)) (D V : Set F1PhasePt)
    (hL : OpModDomLiftsInto R 0 b D Wt) (hL' : OpModDomLiftsInto R 0 b' V Wt₂)
    (hS : OpModOvPair R 0 a a' Ws Ws₁) (hTgt : OpModOvPair R 0 b b' Wt₂ Wt)
    (hδ : MapsTo (f1ContactSymplect (R.phiY b b') (R.cY b b')) D V)
    (hOp : D ⊆ R.OOp b b')
    (hU₁ : f1ZIsAnalytic 0 D U₁) (hU₂ : f1ZIsAnalytic 0 V U₂)
    (hT₀ : f1ZIsAnalytic 0 D T₀) (hT : f1ZIsAnalytic 0 D T)
    (hDbl : f1ZEqOn D (f1ZProd 0 0 T (R.phiOp b b' U₂)) (f1ZProd 0 0 U₁ T₀))
    (hF₁ : ∀ d v, opModIsAnalytic d Ws₁ v → opModEqOn Wt (F₁ v) (R.modAct 0 b U₁ (R.tauMod 0 b a v)))
    (hF₂ : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt₂ (F₂ v) (R.modAct 0 b' U₂ (R.tauMod 0 b' a' v)))
    (hF₀₁ : ∀ d v, opModIsAnalytic d Ws₁ v → opModIsAnalytic d Wt (R.tauMod 0 b a v))
    (hF₀₂ : ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt₂ (R.tauMod 0 b' a' v))
    (hφ : f1IsLocalOpMap V D (R.phiOp b b') (fun s q => s (f1ContactSymplect (R.phiY b b') (R.cY b b') q)))
    (hOld : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt
      (R.tauMod 0 b a (R.tauMod 0 a a' v)) (R.modAct 0 b T₀ (R.tauMod 0 b b' (R.tauMod 0 b' a' v)))) :
    ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt
      (F₁ (R.tauMod 0 a a' v)) (R.modAct 0 b T (R.tauMod 0 b b' (F₂ v))) := by
  intro d v hv
  obtain ⟨_,_,_,_,hActCong,hActAn,_,hActProd,_,_,_,_,_,_,hTauBasic,_,hTauSemi,_⟩ := hStd
  let v₂ := R.tauMod 0 b' a' v
  let v₁ := R.tauMod 0 b b' v₂
  have hV₂ := hF₀₂ d v hv
  have hV₁ := (hTauBasic b b' Wt₂ Wt hTgt).2.2.2 d v₂ hV₂
  have hA₁ := (hTauBasic a a' Ws Ws₁ hS).2.2.2 d v hv
  have hA₂ := hF₀₁ d _ hA₁
  have hU₂v : opModIsAnalytic d Wt₂ (R.modAct 0 b' U₂ v₂) := by
    simpa only [zero_add] using hActAn b' V Wt₂ 0 d U₂ v₂ hL' hU₂ hV₂
  have hF₂v := h4a_opModIsAnalytic_congr hU₂v (fun n p hp => (hF₂ d v hv n p hp).symm)
  have hLeft : opModIsAnalytic d Wt (R.modAct 0 b T₀ v₁) := by
    simpa only [zero_add] using hActAn b D Wt 0 d T₀ v₁ hL hT₀ hV₁
  have hTransfer := hTauSemi b b' V D Wt₂ Wt hTgt hL' hL hOp hδ 0 d U₂ v₂ hU₂ hV₂
  have hU₂D := (hφ.2.2.2.2.1 0 U₂ hU₂).1
  have hRight : opModIsAnalytic d Wt (R.modAct 0 b (R.phiOp b b' U₂) v₁) := by
    simpa only [zero_add] using hActAn b D Wt 0 d (R.phiOp b b' U₂) v₁ hL hU₂D hV₁
  have hCanonical := hOld d v hv
  have hF₂τ := (hTauBasic b b' Wt₂ Wt hTgt).1 d _ _ hU₂v hF₂v
    (fun n p hp => (hF₂ d v hv n p hp).symm)
  have hTarget := (hTauBasic b b' Wt₂ Wt hTgt).2.2.2 d _ hF₂v
  intro n p hp
  calc F₁ (R.tauMod 0 a a' v) n p.1 p.2 =
      R.modAct 0 b U₁ (R.tauMod 0 b a (R.tauMod 0 a a' v)) n p.1 p.2 := hF₁ d _ hA₁ n p hp
  _ = R.modAct 0 b U₁ (R.modAct 0 b T₀ v₁) n p.1 p.2 :=
    hActCong b D Wt 0 d _ _ _ _ hL hU₁ hU₁ hA₂ hLeft (fun _ _ _ => rfl) hCanonical n p hp
  _ = R.modAct 0 b (f1ZProd 0 0 U₁ T₀) v₁ n p.1 p.2 :=
    (hActProd b D Wt 0 0 d U₁ T₀ v₁ hL hU₁ hT₀ hV₁ n p hp).symm
  _ = R.modAct 0 b (f1ZProd 0 0 T (R.phiOp b b' U₂)) v₁ n p.1 p.2 :=
    hActCong b D Wt 0 d _ _ _ _ hL (h4a_f1ZIsAnalytic_prod hF1 hU₁ hT₀)
      (h4a_f1ZIsAnalytic_prod hF1 hT hU₂D) hV₁ hV₁ (fun r q hq => (hDbl r q hq).symm) (fun _ _ _ => rfl) n p hp
  _ = R.modAct 0 b T (R.modAct 0 b (R.phiOp b b' U₂) v₁) n p.1 p.2 :=
    hActProd b D Wt 0 0 d T (R.phiOp b b' U₂) v₁ hL hT hU₂D hV₁ n p hp
  _ = R.modAct 0 b T (R.tauMod 0 b b' (F₂ v)) n p.1 p.2 :=
    hActCong b D Wt 0 d _ _ _ _ hL hT hT hRight hTarget (fun _ _ _ => rfl)
      (fun r q hq => (hTransfer r q hq).symm.trans (hF₂τ r q hq)) n p hp

private theorem identity_module_overlap_windows
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    {Lam : ℂ} {ν : Type} (R : IndependentOperatorTuple ν) (hR : IsIndependentOperatorObjectV2 Lam R)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {K : ν → ν → F1ZSym → F1ZSym}
    (hK : h4c2cIsQuantizedOperatorArrow R R rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine R)) 1 K)
    (hSat : ∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b})
    (hPhase : ∀ a b, opCompDtgt R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b = R.OOp b a)
    (a a' b b' : ν) (Ws Wt : Set ((ℂ × ℂ) × ℂ))
    (hWs : IsOpen Ws ∧ (∀ p ∈ Ws, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Ws))
    (hWt : IsOpen Wt ∧ (∀ p ∈ Wt, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Wt))
    (hWsrc : Ws ⊆ opCompModDsrcV2 R R (idCalibratedAffineHom (opToCalibratedAffine R)) a' b' ∩ opModDomOv R 0 a' a)
    (hWtgt : Wt ⊆ opCompModDovV2 R R (idCalibratedAffineHom (opToCalibratedAffine R)) a a' b b')
    (hTop : ∀ pt ∈ Wt, ∀ u : ℂ × ℂ,
      AtlasMapsTo R.OY R.phiY R.OY R.phiY R.UY id (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 u)
        (R.Q 0 (R.modPatch b).1 (R.modPatch b).2 pt.1) →
      (p1p1Coord (R.modPatch a) (R.modPatch a') u,pt.2) ∈ Ws) :
    let e := idCalibratedAffineHom (opToCalibratedAffine R)
    let D := opCompDov R R e a a' b b'
    ∃ (Ws₁ Wt₂ : Set ((ℂ × ℂ) × ℂ)) (V : Set F1PhasePt),
      OpCompModPair R R e a b Ws₁ Wt ∧ OpCompModPair R R e a' b' Ws Wt₂ ∧
      OpModOvPair R 0 a a' Ws Ws₁ ∧ OpModOvPair R 0 b b' Wt₂ Wt ∧
      OpModDomLiftsInto R 0 b D Wt ∧ OpModDomLiftsInto R 0 b' V Wt₂ ∧
      MapsTo (f1ContactSymplect (R.phiY b b') (R.cY b b')) D V ∧ V ⊆ R.OOp b' a' ∧ D ⊆ R.OOp b a ∧ D ⊆ R.OOp b b' := by
  intro e D
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine R) := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt := hCal.1.1
  have hSky := hCal.1.2.2.2.self_of_nhds
  have hStd := chosen_module_at_mark hR
  let σ := R.modPatch
  let Y := fun i (u : ℂ × ℂ) => R.Q 0 (σ i).1 (σ i).2 u
  let c := fun i j (p : (ℂ × ℂ) × ℂ) => (p1p1Coord (σ i) (σ j) p.1,p.2)
  let ω := fun i j => {p : (ℂ × ℂ) × ℂ | ((σ i).1 ≠ (σ j).1 → p.1.1 ≠ 0) ∧ ((σ i).2 ≠ (σ j).2 → p.1.2 ≠ 0)}
  let W := fun i j => ω j i ∩ c j i ⁻¹' Wt
  let χ := fun i j => f1ContactSymplect (R.phiY i j) (R.cY i j)
  let V := (R.OOp b' a' ∩ R.OOp b' b) ∩ χ b' b ⁻¹' D
  have hwOpen (i j : ν) : IsOpen (W i j) :=
    (h4a_p1p1_continuousOn (σ j) (σ i)).isOpen_inter_preimage (h4a_p1p1_dom_isOpen (σ j) (σ i)) hWt.1
  have hwCon (i j : ν) : ∀ p ∈ W i j, p.2 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → (p.1,z*p.2) ∈ W i j :=
    fun p hp => ⟨(hWt.2 _ hp.2).1,fun z hz => ⟨hp.1,(hWt.2 _ hp.2).2 z hz⟩⟩
  have hInv (i j : ν) (p : (ℂ × ℂ) × ℂ) : c j i (c i j p) = p := by
    apply Prod.ext
    · apply Prod.ext
      · by_cases he : (σ i).1 = (σ j).1 <;> simp [c,p1p1Coord,p1FactorCoord,he,Ne.symm,inv_inv]
      · by_cases he : (σ i).2 = (σ j).2 <;> simp [c,p1p1Coord,p1FactorCoord,he,Ne.symm,inv_inv]
    · rfl
  have hω (i j : ν) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ ω i j) : c i j p ∈ ω j i :=
    ⟨fun hn => by simp [c,p1p1Coord,p1FactorCoord,Ne.symm hn,inv_ne_zero (hp.1 (Ne.symm hn))],
      fun hn => by simp [c,p1p1Coord,p1FactorCoord,Ne.symm hn,inv_ne_zero (hp.2 (Ne.symm hn))]⟩
  have hy (i j : ν) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ ω i j) : AtlasSame R.OY R.phiY (Y i p.1) (Y j (c i j p).1) :=
    hSky.1 _ _ _ _ _ _ (h4c1_p1p1Same_coord (σ i) (σ j) p.1 hp.1 hp.2)
  have hRepr (i j : ν) {x y : (ℂ × ℂ) × ℂ} (hxy : x.2 = y.2)
      (hSame : AtlasSame R.OY R.phiY (Y i x.1) (Y j y.1)) : x ∈ ω i j ∧ c i j x = y := by
    have h := coordinates_of_same_sky (σ i) (σ j) x.1 y.1 (hSky.2.1.1 _ _ _ _ _ _ hSame)
    exact ⟨⟨h.1,h.2.1⟩,Prod.ext h.2.2 hxy⟩
  have hLiftOv (i j : ν) (p : (ℂ × ℂ) × ℂ) (hi : AtlasInChart R.OY (Y i p.1) i)
      (hj : AtlasInChart R.OY (Y i p.1) j) (hn : p.2 ≠ 0) :
      f1ContactToPhase (atlasCoord R.phiY (Y i p.1) i) p.2 ∈ R.OOp i j := by
    rw [hSat]
    exact ⟨hn,by rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ hn]; exact (same_sky_chart_relation hAt hi hj).1⟩
  have hReverse (i j : ν) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ opModDomOv R 0 i j) : c i j p ∈ opModDomOv R 0 j i := by
    let q := c i j p
    have h := hy i j p ⟨hp.2.1,hp.2.2.1⟩
    have hi := (h4c2_atlasInChart_of_same hAt h hp.2.2.2.1).1
    have hj := (h4c2_atlasInChart_of_same hAt h hp.2.2.2.2.1).1
    have hn := (hStd.1 i).2 p hp.1 |>.1
    have hd := hω i j p ⟨hp.2.1,hp.2.2.1⟩
    refine ⟨hp.2.2.2.2.2.2,hd.1,hd.2,hj,hi,hLiftOv j i q hj hi hn,?_⟩
    change c j i (c i j p) ∈ R.modDom 0 i
    rw [hInv]
    exact hp.1
  have hBase (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Wt) :
      p ∈ opModDomOv R 0 b a ∧ p ∈ opModDomOv R 0 b b' ∧ c b b' p ∈ opModDomOv R 0 b' a' ∧
      c b a p ∈ opModDomOv R 0 a a' ∧ c a a' (c b a p) ∈ Ws ∧ c b' a' (c b b' p) ∈ Ws := by
    have hh := hWtgt hp
    have hba : p ∈ opModDomOv R 0 b a := by
      rw [← (identity_module_domain_equivalences R hR hSat hPhase a b).1]
      exact hh.2.1
    have hbb' : p ∈ opModDomOv R 0 b b' :=
      ⟨hh.1.1.1,hh.1.2.1,hh.1.2.2.1,hh.1.1.2.1,hh.1.2.2.2.1,hh.1.2.2.2.2.2.1,hh.1.2.2.2.2.1.1⟩
    have hb'a' : c b b' p ∈ opModDomOv R 0 b' a' := by
      rw [← (identity_module_domain_equivalences R hR hSat hPhase a' b').1]
      exact hh.2.2
    have hi := hReverse b a p hba
    have hMb : AtlasMapsTo R.OY R.phiY R.OY R.phiY R.UY id (Y a (c b a p).1) (Y b p.1) :=
      identity_atlas_maps R hCal hi.2.2.2.1 (ar_atlasSame_symm hAt (hy b a p ⟨hba.2.1,hba.2.2.1⟩))
    have hMs : c a a' (c b a p) ∈ Ws := hTop p hp (c b a p).1 hMb
    have hs : c a a' (c b a p) ∈ opModDomOv R 0 a' a := (hWsrc hMs).2
    have ha' : c b a p ∈ opModDomOv R 0 a a' := by
      have hr := hReverse a' a _ hs
      rwa [hInv] at hr
    have hQ := ar_atlasSame_trans hAt (hy b a p ⟨hba.2.1,hba.2.2.1⟩)
      (hy a a' (c b a p) ⟨ha'.2.1,ha'.2.2.1⟩)
    have hQ' := ar_atlasSame_trans hAt (hy b b' p ⟨hbb'.2.1,hbb'.2.2.1⟩)
      (hy b' a' (c b b' p) ⟨hb'a'.2.1,hb'a'.2.2.1⟩)
    have H := hRepr a' a' (x := c b' a' (c b b' p)) (y := c a a' (c b a p)) rfl
      (ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hQ') hQ)
    have hcself (u : (ℂ × ℂ) × ℂ) : c a' a' u = u := by
      apply Prod.ext
      · simp [c,p1p1Coord,p1FactorCoord]
      · rfl
    have he : c b' a' (c b b' p) = c a a' (c b a p) := (hcself _).symm.trans H.2
    exact ⟨hba,hbb',hb'a',ha',hMs,he.symm ▸ hMs⟩
  have hpW (i j : ν) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W i j) : c j i p ∈ Wt := hp.2
  have hMem (i j : ν) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Wt) (hωp : p ∈ ω i j) : c i j p ∈ W i j :=
    ⟨hω i j p hωp,by change c j i (c i j p) ∈ Wt; rwa [hInv]⟩
  have hTa : ∀ p ∈ Wt, c b a p ∈ W b a := fun p hp =>
    hMem b a p hp ⟨(hBase p hp).1.2.1,(hBase p hp).1.2.2.1⟩
  have hTb : ∀ p ∈ Wt, c b b' p ∈ W b b' := fun p hp =>
    hMem b b' p hp ⟨(hBase p hp).2.1.2.1,(hBase p hp).2.1.2.2.1⟩
  have hwA : W b a ⊆ opModDomOv R 0 a b := by
    intro p hp
    have h := hReverse b a _ (hBase _ (hpW b a p hp)).1
    rwa [hInv] at h
  have hwX : W b a ⊆ opModDomOv R 0 a a' := by
    intro p hp
    have h := (hBase _ (hpW b a p hp)).2.2.2.1
    rwa [hInv] at h
  have hwB : W b b' ⊆ opModDomOv R 0 b' a' := by
    intro p hp
    have h := (hBase _ (hpW b b' p hp)).2.2.1
    rwa [hInv] at h
  have hwB' : W b b' ⊆ opModDomOv R 0 b' b := by
    intro p hp
    have h := hReverse b b' _ (hBase _ (hpW b b' p hp)).2.1
    rwa [hInv] at h
  have hPa : OpCompModPair R R e a b (W b a) Wt := by
    refine ⟨hwOpen _ _,hwCon _ _,?_,hWt.1,hWt.2,(fun p hp => (hWtgt hp).2.1),?_⟩
    · rw [(identity_module_domain_equivalences R hR hSat hPhase a b).2]
      exact hwA
    · intro p hp
      have hh := (hBase p hp).1
      exact ⟨(c b a p).1,hTa p hp,identity_atlas_maps R hCal (hwA (hTa p hp)).2.2.2.1
        (ar_atlasSame_symm hAt (hy b a p ⟨hh.2.1,hh.2.2.1⟩))⟩
  have hPb : OpCompModPair R R e a' b' Ws (W b b') := by
    refine ⟨hWs.1,hWs.2,fun _ hp => (hWsrc hp).1,hwOpen _ _,hwCon _ _,?_,?_⟩
    · rw [(identity_module_domain_equivalences R hR hSat hPhase a' b').1]
      exact hwB
    · intro p hp
      have hh := (hBase _ (hpW b b' p hp)).2.2.2.2.2
      rw [hInv] at hh
      have hb := hwB hp
      have hh' := hReverse b' a' p hb
      exact ⟨(c b' a' p).1,hh,identity_atlas_maps R hCal hh'.2.2.2.1
        (ar_atlasSame_symm hAt (hy b' a' p ⟨hb.2.1,hb.2.2.1⟩))⟩
  have hTA : OpModOvPair R 0 a a' Ws (W b a) := by
    refine ⟨hWs.1,hWs.2,fun _ hp => (hWsrc hp).2,hwOpen _ _,hwCon _ _,hwX,?_⟩
    intro p hp
    have hh := (hBase _ (hpW b a p hp)).2.2.2.2.1
    rwa [hInv] at hh
  have hTB : OpModOvPair R 0 b b' (W b b') Wt :=
    ⟨hwOpen _ _,hwCon _ _,hwB',hWt.1,hWt.2,fun p hp => (hBase p hp).2.1,hTb⟩
  have hGeoD := (hGeo hR hR hK).2 a a' b b'
  obtain ⟨hDeq,hDo,hDc,_,_⟩ := hGeoD
  have hDb : D ⊆ R.OOp b b' := fun _ hq => hq.1
  have hDba : D ⊆ R.OOp b a := by
    intro q hq
    change q ∈ opCompDov R R e a a' b b' at hq
    rw [hDeq] at hq
    have hz : q ∈ opCompDtgt R R e a b := hq.1.1.2
    rwa [hPhase] at hz
  have hδ : MapsTo (χ b b') D V := by
    intro q hq
    have hq' : q ∈ opCompDov R R e a a' b b' := hq
    rw [hDeq] at hq'
    have hv : χ b b' q ∈ opCompDtgt R R e a' b' := hq'.1.2
    rw [hPhase] at hv
    have hχ := phase_transition_inverse R hR b b'
    refine ⟨⟨hv,hχ.1 (hDb hq)⟩,?_⟩
    change χ b' b (χ b b' q) ∈ D
    have he : χ b' b (χ b b' q) = q := hχ.2 q (hDb hq)
    exact he.symm ▸ hq
  have hO₁ := hR.1.2.1 b' a'
  have hO₂ := hR.1.2.1 b' b
  have hV : IsOpen V ∧ f1IsConic V := by
    have hc := h4c2c_transition_phase_laws_overlap hR b' b
    exact ⟨(hc.1.mono inter_subset_right).isOpen_inter_preimage (hO₁.1.inter hO₂.1) hDo,
      conic_inter_preimage (conic_inter hO₁.2.1 hO₂.2.1) hDc (fun q hq c (hc' : c ≠ 0) => hc.2.2 q hq.2 c hc')⟩
  have hLD : OpModDomLiftsInto R 0 b D Wt :=
    ⟨hDo,hDc,hDb.trans (hR.1.2.1 b b').2.2,hWt.1,hWt.2,
      fun p hp => (hWtgt hp).1.1.1,fun p hp => ⟨(hWtgt hp).1.1.2.1,(hWtgt hp).1.2.2.2.2.2⟩⟩
  have hLV : OpModDomLiftsInto R 0 b' V (W b b') := by
    refine ⟨hV.1,hV.2,fun q hq => hO₁.2.2 hq.1.1,hwOpen _ _,hwCon _ _,fun p hp => (hwB hp).1,?_⟩
    intro p hp
    have hi := (hwB hp).2.2.2.1
    refine ⟨hi,?_⟩
    let p' := c b' b p
    let x := atlasCoord R.phiY (Y b p'.1) b
    let y := atlasCoord R.phiY (Y b' p.1) b'
    let q := f1ContactToPhase x p'.2
    have hp'W : p' ∈ Wt := hp.2
    have hq : q ∈ D := (hLD.2.2.2.2.2.2 p' hp'W).2
    have hz : p'.2 ≠ 0 := (hWt.2 _ hp'W).1
    have hbb' := (hBase p' hp'W).2.1
    have he : c b b' p' = p := hInv b' b p
    have hxy : R.phiY b b' x = y := by
      have hs := hy b b' p' ⟨hbb'.2.1,hbb'.2.2.1⟩
      rw [he] at hs
      have hCool := same_sky_chart_relation hAt hbb'.2.2.2.1 hbb'.2.2.2.2.1
      exact hCool.2.trans (h4c2_atlasInChart_of_same hAt hs hbb'.2.2.2.2.1).2.symm
    have hx := (same_sky_chart_relation hAt hbb'.2.2.2.1 hbb'.2.2.2.2.1).1
    have hCo := hCal.1.2.1
    have hc : R.cY b b' x ≠ 0 := by
      have hc := hCo.1.2.2 b b' b x hx (hAt.2.2.2.2.1 b b' hx)
      rw [hCo.1.2.1 b x ((hAt.2.1 b b').2 hx)] at hc
      exact right_ne_zero_of_mul_eq_one hc
    have hLift : χ b b' q = f1ContactToPhase y ((R.cY b b' x)⁻¹ * p.2) := by
      change f1ContactToPhase (R.phiY b b' (f1PhaseToContact (f1ContactToPhase x p'.2)))
        ((R.cY b b' (f1PhaseToContact (f1ContactToPhase x p'.2)))⁻¹ * p'.2) = _
      rw [h4c2_f1PhaseToContact_contactToPhase_overlap _ hz,hxy]
    have hva : f1ContactToPhase y ((R.cY b b' x)⁻¹ * p.2) ∈ V := hLift ▸ hδ hq
    have hs := hV.2 _ hva (R.cY b b' x) hc
    rw [h4c2_f1ContactToPhase_smul_overlap,← mul_assoc,mul_inv_cancel₀ hc,one_mul] at hs
    exact hs
  exact ⟨W b a,W b b',V,hPa,hPb,hTA,hTB,hLD,hLV,hδ,inter_subset_left.trans inter_subset_left,hDba,hDb⟩

private theorem central_module_overlap_open_conic {ν : Type} {Lam : ℂ}
    (R : IndependentOperatorTuple ν) (hR : IsIndependentOperatorObjectV2 Lam R) :
    ∀ i j, IsOpen (opModDomOv R 0 i j) ∧
      ∀ p ∈ opModDomOv R 0 i j, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ opModDomOv R 0 i j := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine R) := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt := hCal.1.1
  have hD := (chosen_module_at_mark hR).1
  obtain ⟨W,hW,hHol⟩ := hCal.1.2.2.1
  have hContQ (a : ν) (q : ℂ × ℂ) (hq : AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q) a) :
      ContinuousAt (fun q' : ℂ × ℂ => atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') a) q := by
    obtain ⟨k,hk,hd⟩ := hHol (R.modPatch a).1 (R.modPatch a).2 (0,q) ⟨mem_of_mem_nhds hW,trivial⟩
    have hka := (same_sky_chart_relation hAt hk.self_of_nhds hq).1
    have hcont_k : ContinuousAt (fun q' : ℂ × ℂ => atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') k) q :=
      (hd.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
    have hcont_phi := ((hAt.2.2.2.1 k a).differentiableAt ((hAt.2.1 k a).1.mem_nhds hka)).continuousAt
    have hev_k : ∀ᶠ q' in 𝓝 q, AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') k := by
      have hcomp : Filter.Tendsto (fun q' : ℂ × ℂ => ((0 : MPt), q')) (𝓝 q) (𝓝 ((0 : MPt), q)) :=
        continuousAt_const.prodMk continuousAt_id
      exact hcomp hk
    have hev_ka := hcont_k.eventually ((hAt.2.1 k a).1.mem_nhds hka)
    have hev_eq : (fun q' : ℂ × ℂ => atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') a) =ᶠ[𝓝 q]
        (fun q' : ℂ × ℂ => R.phiY k a (atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') k)) := by
      filter_upwards [hev_k,hev_ka] with q' h1 h2
      exact (hAt.2.2.2.2.2.2.1 _ k a _ h1 h2).2.symm
    exact (hcont_phi.comp (f := fun q' : ℂ × ℂ => atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q') k)
      hcont_k).congr hev_eq.symm
  intro i j
  refine ⟨?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro p hp
    let σ := R.modPatch i
    let τ := R.modPatch j
    have hi := hp.2.2.2.1
    have hph := h4a_f1ContactToPhase_continuous.continuousAt.comp
      (((hContQ i p.1 hi).comp continuousAt_fst).prodMk continuousAt_snd)
    filter_upwards [(hD i).1.mem_nhds hp.1,(h4a_p1p1_dom_isOpen σ τ).mem_nhds ⟨hp.2.1,hp.2.2.1⟩,
      (h4a_p1p1_continuousAt σ τ hp.2.1 hp.2.2.1).preimage_mem_nhds ((hD j).1.mem_nhds hp.2.2.2.2.2.2),
      hph.preimage_mem_nhds ((hR.1.2.1 i j).1.mem_nhds hp.2.2.2.2.2.1)] with u h1 h2 h3 h4
    have hi' := ((chosen_module_at_mark hR).2.1 i u.1 u.2).1 h1
    have hj' := ((chosen_module_at_mark hR).2.1 j _ u.2).1 h3
    have hS := (hCal.1.2.2.2.self_of_nhds).1 _ _ _ _ _ _ (h4c1_p1p1Same_coord σ τ u.1 h2.1 h2.2)
    exact ⟨h1,h2.1,h2.2,hi'.2,(h4c2_atlasInChart_of_same hAt (ar_atlasSame_symm hAt hS) hj'.2).1,h4,h3⟩
  · intro p hp
    refine ⟨((hD i).2 p hp.1).1,?_⟩
    intro c hc
    have hph := (hR.1.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc
    rw [h4c2_f1ContactToPhase_smul_overlap] at hph
    exact ⟨((hD i).2 p hp.1).2 c hc,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hph,
      ((hD j).2 _ hp.2.2.2.2.2.2).2 c hc⟩

private lemma full_identity_module_pair {ν : Type} {Lam : ℂ}
    (R : IndependentOperatorTuple ν) (hR : IsIndependentOperatorObjectV2 Lam R)
    (h2 : ∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b})
    (hPhase : ∀ a b, opCompDtgt R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b = R.OOp b a)
    (a b : ν) :
    OpCompModPair R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b (opModDomOv R 0 a b) (opModDomOv R 0 b a) := by
  have hEquiv := identity_module_domain_equivalences R hR h2 hPhase a b
  have hU := central_module_overlap_open_conic R hR a b
  have hV := central_module_overlap_open_conic R hR b a
  refine ⟨hU.1,hU.2,by rw [hEquiv.2],hV.1,hV.2,by rw [hEquiv.1],?_⟩
  intro p hp
  have ht : p ∈ opCompModDtgtV2 R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b :=
    hEquiv.1.symm ▸ hp
  obtain ⟨u,hu,hm⟩ := ht.2
  have hs : (u,p.2) ∈ opCompModDsrcV2 R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b := ⟨hu,p.1,ht.1,hm⟩
  exact ⟨u,hEquiv.2 ▸ hs,hm⟩

private theorem normalized_identity_framing_eq {ν : Type} {Lam : ℂ}
    (R : IndependentOperatorTuple ν) (hR : IsIndependentOperatorObjectV2 Lam R)
    (h2 : ∀ a b, R.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b})
    (hPhase : ∀ a b, opCompDtgt R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b = R.OOp b a)
    (M : ν → ν → OpModSec → OpModSec) (U : ν → ν → F1ZSym)
    (hIdBasic : ∀ a b Ws Wt, OpCompModPair R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (R.tauMod 0 b a v))
    (hU : ∀ a b, g5IsNormalizedUnitary (R.OOp b a) (U a b))
    (hM : ∀ a b Ws Wt, OpCompModPair R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (M a b v) (R.modAct 0 b (U a b) (R.tauMod 0 b a v))) :
    ∀ a b u v, (v,(1 : ℂ)) ∈ opCompModDtgtV2 R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b →
      let w := opModSmul (R.coneFrame 0 * R.skyFrame 0 a u) opModGen0
      opModPrincipal 0 (M a b w) v 1 = opModPrincipal 0 (R.tauMod 0 b a w) v 1 := by
  intro a b u v hv w
  let Ws := opModDomOv R 0 a b
  let Wt := opModDomOv R 0 b a
  have hPair := full_identity_module_pair R hR h2 hPhase a b
  have hWs := central_module_overlap_open_conic R hR a b
  have hWt := central_module_overlap_open_conic R hR b a
  have hLift : OpModDomLiftsInto R 0 b (R.OOp b a) Wt :=
    ⟨(hR.1.2.1 b a).1,(hR.1.2.1 b a).2.1,(hR.1.2.1 b a).2.2,hWt.1,hWt.2,
      fun _ hp => hp.1,fun _ hp => ⟨hp.2.2.2.1,hp.2.2.2.2.2.1⟩⟩
  have hv' : (v,(1 : ℂ)) ∈ Wt := by
    change (v,(1 : ℂ)) ∈ opModDomOv R 0 b a
    rw [← (identity_module_domain_equivalences R hR h2 hPhase a b).1]
    exact hv
  have hw : opModIsAnalytic 0 Ws w := h4a_opModIsAnalytic_smul _ (h4a_opModGen0_isAnalytic hWs.1 hWs.2)
  have hOld := hIdBasic a b Ws Wt hPair 0 w hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hFirst,_⟩ := chosen_module_at_mark hR
  exact (hM a b Ws Wt hPair 0 w hw 0 (v,1) hv').trans
    (hFirst b (R.OOp b a) Wt (U a b) (R.tauMod 0 b a w) hLift (hU a b).1 (hU a b).2.1 hOld (v,1) hv')

theorem S_h_4c2c_fixed_roundtrip_normalized_physicality_v1_v1
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1) (hF1 : T_f_1_local_model_and_finite_descent_v1) : T_h_4c2c_fixed_roundtrip_normalized_physicality_v1 := by
  intro Lam ν R rho E phi psi K T M U e c hR hK hT hId hSat hPhase hU hIso hM hDouble
  obtain ⟨_,hStd,hSrc,hTgt,hK₀,hT₀,_,hMd,hOld,hMark⟩ := hId
  refine ⟨hK.1,hStd,hSrc,hTgt,hK.2.2.2.2.2,hT.1,hT.2,?_,?_,?_⟩
  · intro a b
    obtain ⟨hBasic,hInv,hSemi⟩ := hMd a b
    have hD : opCompDtgt R R e a b ⊆ R.OOp b a := (hPhase a b).subset
    obtain ⟨hBasic',hInv'⟩ := normalized_counit_module_basic hF1 R hStd a b e rfl (R.tauMod 0 b a) (M a b)
      (U a b) (R.OOp b a) (hR.1.2.1 b a).1 (hR.1.2.1 b a).2.1 (hR.1.2.1 b a).2.2 hD
      (hU a b) hBasic hInv (hM a b)
    exact ⟨hBasic',hInv',normalized_counit_module_action hF1 R hStd a b e (R.tauMod 0 b a) (M a b) (K a b)
      (U a b) (hK.2.2.2.2.2 a b) (hK₀ a b) (R.OOp b a) (hU a b) hD (hIso a b) (hM a b)
      (fun Ws Wt hP => (hBasic Ws Wt hP).2.2.2) hSemi⟩
  · intro a a' b b' Ws Wt hWs hWsrc hWt hWtgt hTop d v hv
    let D := opCompDov R R e a a' b b'
    have hO := hOld a a' b b' Ws Wt hWs hWsrc hWt hWtgt hTop
    obtain ⟨Ws₁,Wt₂,V,hP₁,hP₂,hOvS,hOvT,hL,hL',hδ,hV,hDa,hDb⟩ :=
      identity_module_overlap_windows hGeo R hR hK hSat hPhase a a' b b' Ws Wt hWs hWt hWsrc hWtgt hTop
    have hV₁ := h4a_f1ZIsAnalytic_mono hL.1 hL.2.1 hDa (hU a b).1
    have hV₂ := h4a_f1ZIsAnalytic_mono hL'.1 hL'.2.1 hV (hU a' b').1
    have hφ := hR.2.1 b b' V D hL'.1 hL'.2.1 hL'.2.2.1 hL.1 hL.2.1 hDb hδ
    exact normalized_counit_module_overlap_action hF1 R hStd a a' b b' (M a b) (M a' b') (U a b) (U a' b')
      ((h4IdOpComparison R 1).TOp a a' b b') (T a a' b b') Ws Wt Ws₁ Wt₂ D V hL hL' hOvS hOvT hδ hDb
      hV₁ hV₂ (hT₀ a a' b b').1 (hT.1 a a' b b').1 (hDouble a a' b b')
      (hM a b Ws₁ Wt hP₁) (hM a' b' Ws Wt₂ hP₂) (fun d v hv => ((hMd a b).1 Ws₁ Wt hP₁).2.2.2 d v hv)
      (fun d v hv => ((hMd a' b').1 Ws Wt₂ hP₂).2.2.2 d v hv) hφ hO d v hv
  · obtain ⟨J,hF0,hF1,hF2⟩ := hMark
    refine ⟨J,hF0,hF1,?_⟩
    intro a b u v σ τ p p' hi hv hm hw
    have hE := normalized_identity_framing_eq R hR hSat hPhase M U
      (fun a b Ws Wt hPair => ((hMd a b).1 Ws Wt hPair).2.2.2) hU hM a b u v hw
    exact hE.trans (hF2 a b u v hi hv hm hw)

end ProjectiveTwistorEinsteinGerms.Cards

end
