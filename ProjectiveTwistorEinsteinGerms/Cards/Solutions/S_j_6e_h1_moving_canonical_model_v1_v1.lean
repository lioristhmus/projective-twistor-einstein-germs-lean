module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h1_moving_canonical_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h1a_moving_germ_and_tau_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proof of S4 Helper H1 (`S_j_6e_h1_moving_canonical_model_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6e_h1_moving_canonical_model_v1_v1`), zero
`S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*` imports, zero warnings, zero division by `Λ`, and
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Phase-Space and `ℙ¹ × ℙ¹` Helpers -/

private lemma h1m_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h1m_p1p1_same (a b : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → q.1 ≠ 0) (h2 : a.2 ≠ b.2 → q.2 ≠ 0) :
    P1P1Same a.1 a.2 q b.1 b.2 (p1p1Coord a b q) := by
  refine ⟨?_, ?_⟩
  · by_cases he : a.1 = b.1
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩
  · by_cases he : a.2 = b.2
    · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩

private theorem h1m_root_square_jac (a b : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → q.1 ≠ 0) (h2 : a.2 ≠ b.2 → q.2 ≠ 0) :
    (h4P1RootTrans a b q) ^ 2 = h1RootRelJacV1 a b q := by
  have hsq : ∀ (u v : Bool) (z : ℂ),
      (if u = v then (1 : ℂ) else (h4P1Phase u / h4P1Phase v) * z⁻¹) ^ 2 =
        if u = v then 1 else -(z ^ 2)⁻¹ := by
    intro u v z
    cases u <;> cases v <;> simp [h4P1Phase]
    · rw [mul_pow, Complex.I_sq]; ring
    · field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hd1 : HasFDerivAt (fun w => (p1p1Coord a b w).1)
      ((if a.1 = b.1 then (1 : ℂ) else -(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ) q := by
    by_cases h : a.1 = b.1
    · simpa [p1p1Coord, p1FactorCoord, h] using (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := q)
    · have he : (fun w => (p1p1Coord a b w).1) = fun w : ℂ × ℂ => w.1⁻¹ := by
        funext w; simp [p1p1Coord, p1FactorCoord, h]
      rw [he]; simp only [h, ite_false]
      exact (hasDerivAt_inv (h1 h)).comp_hasFDerivAt q (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hd2 : HasFDerivAt (fun w => (p1p1Coord a b w).2)
      ((if a.2 = b.2 then (1 : ℂ) else -(q.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ) q := by
    by_cases h : a.2 = b.2
    · simpa [p1p1Coord, p1FactorCoord, h] using (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := q)
    · have he : (fun w => (p1p1Coord a b w).2) = fun w : ℂ × ℂ => w.2⁻¹ := by
        funext w; simp [p1p1Coord, p1FactorCoord, h]
      rw [he]; simp only [h, ite_false]
      exact (hasDerivAt_inv (h2 h)).comp_hasFDerivAt q (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have hd := hd1.prodMk hd2
  change HasFDerivAt (p1p1Coord a b) _ q at hd
  unfold h1RootRelJacV1
  rw [hd.fderiv, h4P1RootTrans, mul_pow, hsq, hsq]
  by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;> simp [ha, hb, smul_eq_mul]

/-! ### 2. Moving `relativeSquare` and Endpoint Original Root Atlas `oldQ_can x` -/

private theorem h1m_p1Phase_ne_zero (b : Bool) : h4P1Phase b ≠ 0 := by
  cases b <;> simp [h4P1Phase, Complex.I_ne_zero]

private theorem h1m_skyLineSection_p1p1_trans {ι : Type}
    {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {c : ι → ι → P9Pt → ℂ} {Q : Bool → Bool → ℂ × ℂ → ι × P9Pt}
    {s : Bool → Bool → ℂ × ℂ → ι → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hCompat : IsSkyChartCompatible O phi Q)
    (hSec : IsSkyLineSection O phi c Q (-1) (-1) s)
    {j : ι} {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (hIn : AtlasInChart O (Q σ.1 σ.2 q) j) :
    h4P1Phase σ.1 * h4P1Phase σ.2 * s σ.1 σ.2 q j =
      h4P1RootTrans σ τ q *
        (h4P1Phase τ.1 * h4P1Phase τ.2 * s τ.1 τ.2 (p1p1Coord σ τ q) j) := by
  have hIn_of_same : ∀ {a' b' : Bool} {z' : ℂ × ℂ},
      P1P1Same σ.1 σ.2 q a' b' z' → AtlasInChart O (Q a' b' z') j := by
    intro a' b' z' hP
    have hS := hCompat σ.1 σ.2 q a' b' z' hP
    have hBack : AtlasSame O phi (Q a' b' z') (Q σ.1 σ.2 q) :=
      ⟨by simpa [hS.2] using hAt.2.2.2.2.1 _ _ hS.1,
       by simpa [hS.2] using hAt.2.2.2.2.2.1 _ _ _ hS.1⟩
    exact (hAt.2.2.2.2.2.2.1 _ _ j _ hBack.1 (by rw [hBack.2]; exact hIn)).1
  -- Step 1: change first factor σ.1 → τ.1
  let z1 : ℂ := p1FactorCoord σ.1 τ.1 q.1
  have hP1 : P1P1Same σ.1 σ.2 q τ.1 σ.2 (z1, q.2) := by
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    by_cases he : σ.1 = τ.1
    · exact Or.inl ⟨he, by simp [z1, p1FactorCoord, he]⟩
    · exact Or.inr ⟨he, h1 he, by simp [z1, p1FactorCoord, he]⟩
  have hIn1 : AtlasInChart O (Q τ.1 σ.2 (z1, q.2)) j := hIn_of_same hP1
  have hStep1 : s σ.1 σ.2 q j =
      (if σ.1 = τ.1 then (1 : ℂ) else q.1⁻¹) * s τ.1 σ.2 (z1, q.2) j := by
    cases hσ1 : σ.1 <;> cases hτ1 : τ.1
    · simp [z1, p1FactorCoord, hσ1, hτ1]
    · have hq1 : q.1 ≠ 0 := h1 (by rw [hσ1, hτ1]; decide)
      have h := hSec.2.2.1 σ.2 q j hq1 (by simpa [hσ1] using hIn)
        (by simpa [z1, p1FactorCoord, hσ1, hτ1] using hIn1)
      simpa [z1, p1FactorCoord, hσ1, hτ1, zpow_neg_one] using h
    · have hq1 : q.1 ≠ 0 := h1 (by rw [hσ1, hτ1]; decide)
      have h := hSec.2.2.1 σ.2 (q.1⁻¹, q.2) j (inv_ne_zero hq1)
        (by simpa [z1, p1FactorCoord, hσ1, hτ1] using hIn1)
        (by simpa [hσ1, inv_inv] using hIn)
      simp only [zpow_neg_one, inv_inv] at h
      have h' : s true σ.2 q j = q.1⁻¹ * s false σ.2 (q.1⁻¹, q.2) j := by
        rw [h]; field_simp [hq1]
      simpa [z1, p1FactorCoord, hσ1, hτ1] using h'
    · simp [z1, p1FactorCoord, hσ1, hτ1]
  -- Step 2: change second factor σ.2 → τ.2
  have hP2 : P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := h1m_p1p1_same σ τ q h1 h2
  have hIn2 : AtlasInChart O (Q τ.1 τ.2 (p1p1Coord σ τ q)) j := hIn_of_same hP2
  have hStep2 : s τ.1 σ.2 (z1, q.2) j =
      (if σ.2 = τ.2 then (1 : ℂ) else q.2⁻¹) * s τ.1 τ.2 (p1p1Coord σ τ q) j := by
    cases hσ2 : σ.2 <;> cases hτ2 : τ.2
    · simp [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2]
    · have hq2 : q.2 ≠ 0 := h2 (by rw [hσ2, hτ2]; decide)
      have h := hSec.2.2.2 τ.1 (z1, q.2) j hq2 (by simpa [hσ2] using hIn1)
        (by simpa [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2] using hIn2)
      simpa [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2, zpow_neg_one] using h
    · have hq2 : q.2 ≠ 0 := h2 (by rw [hσ2, hτ2]; decide)
      have h := hSec.2.2.2 τ.1 (z1, q.2⁻¹) j (inv_ne_zero hq2)
        (by simpa [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2] using hIn2)
        (by simpa [hσ2, inv_inv] using hIn1)
      simp only [zpow_neg_one, inv_inv] at h
      have h' : s τ.1 true (z1, q.2) j = q.2⁻¹ * s τ.1 false (z1, q.2⁻¹) j := by
        rw [h]; field_simp [hq2]
      simpa [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2] using h'
    · simp [p1p1Coord, z1, p1FactorCoord, hσ2, hτ2]
  have hPh : ∀ (a b : Bool) (z : ℂ),
      h4P1Phase a * (if a = b then (1 : ℂ) else z⁻¹) =
        (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) * h4P1Phase b := by
    intro a b z
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false]
      have hb := h1m_p1Phase_ne_zero b
      field_simp [hb]
  rw [hStep1, hStep2]
  unfold h4P1RootTrans
  calc h4P1Phase σ.1 * h4P1Phase σ.2 *
        ((if σ.1 = τ.1 then (1 : ℂ) else q.1⁻¹) *
          ((if σ.2 = τ.2 then (1 : ℂ) else q.2⁻¹) * s τ.1 τ.2 (p1p1Coord σ τ q) j))
      = (h4P1Phase σ.1 * (if σ.1 = τ.1 then (1 : ℂ) else q.1⁻¹)) *
        (h4P1Phase σ.2 * (if σ.2 = τ.2 then (1 : ℂ) else q.2⁻¹)) *
        s τ.1 τ.2 (p1p1Coord σ τ q) j := by ring
    _ = ((if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) * h4P1Phase τ.1) *
        ((if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹) * h4P1Phase τ.2) *
        s τ.1 τ.2 (p1p1Coord σ τ q) j := by rw [hPh σ.1 τ.1 q.1, hPh σ.2 τ.2 q.2]
    _ = _ := by ring

/-- Constructs the moving endpoint original root atlas `H4OriginalRootAtEndpointV1 (α := Fin n) Q x`
at any point `x` in the open neighborhood where `Q` has locally standard modules, moving germ
coordinates, angular `tauMod` principal-symbol gluing, and sky incidence (matching `keep` verbatim
and satisfying `J6SkyCoveringRootAtlas` at `x = 0`). -/
private theorem h1m_build_moving_original_root {n : ℕ} {Lam : ℂ}
    (Q : IndependentOperatorTuple (Fin n)) (hQ : IsIndependentOperatorObjectV2 Lam Q)
    (h4c2a : T_h_4c2a_local_quant_and_unitary_v1)
    {x : MPt} {f_flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hSky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (hStd : OpIsLocallyStandardModuleAtV2 Q x)
    (hSquare : ∀ (i j : Fin n) (ab1 ab2 : Bool) (p : ℂ × ℂ),
      AtlasInChart Q.OY (Q.Q x ab1 ab2 p) i → AtlasInChart Q.OY (Q.Q x ab1 ab2 p) j →
      AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => Q.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
      Q.rootTrans i j x ab1 ab2 p ≠ 0 ∧
      (Q.rootTrans i j x ab1 ab2 p) ^ 2 = Q.rootSquareId i j x ab1 ab2 p ∧
      Q.totalCanonCocycle i j x ab1 ab2 p = Q.rootSquareId i j x ab1 ab2 p * Q.baseCanonFactor i j x)
    (hBase_ne : ∀ i j : Fin n, Q.baseCanonFactor i j x ≠ 0)
    (hBase_coc : ∀ i j k : Fin n,
      Q.baseCanonFactor i j x * Q.baseCanonFactor j k x = Q.baseCanonFactor i k x)
    (hf_iso : f1IsConeLocalSystemIso (Q.coneLocSys x) f1TrivialConeLocalSystem f_flat)
    (hf_cal : f_flat ((false, false), false) f1CalibratedConePt = Q.coneFrame x)
    (hGerm : ∀ (i : Fin n) (p : (ℂ × ℂ) × ℂ), p ∈ Q.modDom x i →
      ∃ E : H1RootGermV1 Q x i p ≃ ℂ,
        ∀ v : H1RootGermRepV1 Q x i p,
          E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2)
    (hTau : ∀ (i j : Fin n) (Uₐ Uᵦ : Set F1PhasePt) (Wₐ Wᵦ : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair Q x i j Wᵦ Wₐ →
      OpModDomLiftsInto Q x i Uₐ Wₐ →
      OpModDomLiftsInto Q x j Uᵦ Wᵦ →
      ∀ (pₐ pᵦ : (ℂ × ℂ) × ℂ),
        p1p1Coord (Q.modPatch i) (Q.modPatch j) pₐ.1 = pᵦ.1 →
        pₐ ∈ Wₐ → pᵦ ∈ Wᵦ →
        ∀ (v : H1SymbolSection Wᵦ),
          opModPrincipal 0 (Q.tauMod x i j v.val) pₐ.1 pₐ.2 =
            Q.rootTrans i j x (Q.modPatch i).1 (Q.modPatch i).2 pₐ.1 *
              opModPrincipal 0 v.val pᵦ.1 pᵦ.2) :
    ∃ (old : H4OriginalRootAtEndpointV1 (α := Fin n) Q x),
      old.keep = (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom x i) ∧
      (∀ i, old.atlas.index i = i ∧ old.atlas.X i = univ ∧
        old.atlas.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom x i}) ∧
      (∀ i s, old.atlas.standard i s = id) ∧
      old.atlas.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame x := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine Q) :=
    hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := hCal.1.1
  have hCon : IsHoloContact Q.UY Q.OY Q.phiY Q.alphaY Q.cY := hCal.1.2.1
  let keep : MPt → Fin n → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom x i
  let V : Fin n → Set H3ModQ := fun i => {q | keep 0 i q}
  have hV_open (i : Fin n) : IsOpen (V i) :=
    (hStd.1 i).1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have hVeq (i : Fin n) : h1SymbolCone (V i) = Q.modDom x i := by
    ext p
    change ((((![p.1.1, p.1.2] : H3ModQ) 0, (![p.1.1, p.1.2] : H3ModQ) 1), (1 : ℂ)) ∈
      Q.modDom x i ∧ p.2 ≠ 0) ↔ p ∈ Q.modDom x i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hStd.2.1 i p.1 1, hStd.2.1 i p.1 p.2]; simp [and_comm]
  have hL (i : Fin n) : OpModDomLiftsInto Q x i (Q.UOp i) (h1SymbolCone (V i)) := by
    rw [hVeq]
    exact ⟨(hQ.1.1 i).1, (hQ.1.1 i).2, Subset.rfl, (hStd.1 i).1, (hStd.1 i).2, Subset.rfl,
      fun p hp => ⟨((hStd.2.1 i p.1 p.2).mp hp).2, hStd.2.2.1 i p hp⟩⟩
  obtain ⟨i₀, _⟩ := hStd.2.2.2.1 false false (0, 0)
  -- Nowhere-zero holomorphic section s of 𝓛|_{Q_x} ⊗ 𝒪(-1, -1) from IsSkyAt
  obtain ⟨s, hSec, hSnz⟩ := hSky.2.2.2.1
  let tSec : Fin n → ℂ × ℂ → ℂ := fun i q =>
    h4P1Phase (Q.modPatch i).1 * h4P1Phase (Q.modPatch i).2 *
      s (Q.modPatch i).1 (Q.modPatch i).2 q i
  let ratio : Fin n → ℂ × ℂ → ℂ := fun i q => tSec i q / Q.skyFrame x i q
  have hD_open (i : Fin n) : IsOpen {z : ℂ × ℂ | AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 z) i} := by
    have hEq : {z : ℂ × ℂ | AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 z) i} =
        (fun z : ℂ × ℂ => (z, (1 : ℂ))) ⁻¹' Q.modDom x i := by
      ext z; simp [hStd.2.1 i z 1]
    rw [hEq]
    exact (hStd.1 i).1.preimage (continuous_id.prodMk continuous_const)
  have hs_an (i : Fin n) : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => s (Q.modPatch i).1 (Q.modPatch i).2 z i)
      {z : ℂ × ℂ | AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 z) i} :=
    h4c2a.1.1 (ℂ × ℂ) _ _ (hD_open i) (hSec.1 (Q.modPatch i).1 (Q.modPatch i).2 i)
  have hRelSq_an (i : Fin n) : AnalyticOnNhd ℂ (fun pq : MPt × H3ModQ => (ratio i (pq.2 0, pq.2 1)) ^ 2)
      (univ ×ˢ V i) := by
    intro pq hpq
    have hmem : ((pq.2 0, pq.2 1), (1 : ℂ)) ∈ Q.modDom x i := hpq.2
    have hIn : AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 (pq.2 0, pq.2 1)) i :=
      ((hStd.2.1 i _ 1).mp hmem).2
    have hsf := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i _ hmem
    have hproj : AnalyticAt ℂ (fun u : MPt × H3ModQ => (u.2 0, u.2 1)) pq :=
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt pq.2).comp analyticAt_snd).prod
        (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt pq.2).comp analyticAt_snd)
    have hrat_at : AnalyticAt ℂ (ratio i) (pq.2 0, pq.2 1) :=
      (analyticAt_const.mul (hs_an i _ hIn)).div hsf.1 hsf.2
    exact (AnalyticAt.comp (f := fun u : MPt × H3ModQ => (u.2 0, u.2 1)) hrat_at hproj).pow 2
  have hRelSq_ne (i : Fin n) : ∀ pq ∈ (univ : Set MPt) ×ˢ V i,
      (ratio i (pq.2 0, pq.2 1)) ^ 2 ≠ 0 := by
    intro pq hpq
    have hmem : ((pq.2 0, pq.2 1), (1 : ℂ)) ∈ Q.modDom x i := hpq.2
    have hIn : AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 (pq.2 0, pq.2 1)) i :=
      ((hStd.2.1 i _ 1).mp hmem).2
    have hsf := (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i _ hmem).2
    exact pow_ne_zero 2 (div_ne_zero
      (mul_ne_zero (mul_ne_zero (h1m_p1Phase_ne_zero _) (h1m_p1Phase_ne_zero _))
        (hSnz _ _ _ _ hIn)) hsf)
  let L (i : Fin n) : H1SlitProjectiveGermLineV1 (fun _ : MPt => Q) (fun _ => x) i
      univ (V i) (fun _ => id) :=
    { frame :=
        { line := fun _ => LinearEquiv.refl ℂ ℂ
          line_analytic := analyticOnNhd_const
          relativeSquare := fun pq => (ratio i (pq.2 0, pq.2 1)) ^ 2
          relativeSquare_analytic := hRelSq_an i
          relativeSquare_ne := hRelSq_ne i
          baseFrame := fun _ => Q.baseCanonFactor i₀ i x
          baseFrame_analytic := analyticOnNhd_const
          baseFrame_ne := fun _ _ => hBase_ne i₀ i }
      model := fun _ _ p hp => (hGerm i p (hVeq i ▸ hp)).choose
      model_reads := fun _ _ p hp v _ => (hGerm i p (hVeq i ▸ hp)).choose_spec v }
  let A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q)
      (fun _ => x) keep :=
    { index := id
      X := fun _ => univ
      V := V
      open_base := fun _ => isOpen_univ
      open_angle := hV_open
      standard := fun _ _ => id
      line := L
      lift := fun i _ _ => ⟨Q.UOp i, hL i⟩
      cover := fun _ i q hq => ⟨i, rfl, mem_univ _, hq⟩
      flat := fun _ => f_flat
      flat_iso := fun _ _ => hf_iso
      square := by
        intro i j s_pt _ p hp
        dsimp only [id_eq] at hp ⊢
        intro _ _
        let σ := Q.modPatch i
        let τ := Q.modPatch j
        let qj := p1p1Coord σ τ p.1
        obtain ⟨_, _, hsq, htot⟩ := hSquare i j σ.1 σ.2 p.1 hp.2.2.2.1 hp.2.2.2.2.1
        have hJac := h1m_root_square_jac σ τ p.1 hp.2.1 hp.2.2.1
        have hSkyFr := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j p hp
        have hsf_i : Q.skyFrame x i p.1 ≠ 0 :=
          (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i p hp.1).2
        have hsf_j : Q.skyFrame x j qj ≠ 0 :=
          (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (qj, p.2) hp.2.2.2.2.2.2).2
        let y := atlasCoord Q.phiY (Q.Q x σ.1 σ.2 p.1) i
        have ht_ne : p.2 ≠ 0 := ((hStd.2.1 i p.1 p.2).mp hp.1).1
        have hy : y ∈ Q.OY i j := by
          have h := (hQ.2.2.2.2.2.1 i j).1 hp.2.2.2.2.2.1
          change f1PhaseToContact (f1ContactToPhase y p.2) ∈ Q.OY i j at h
          rwa [h1m_phaseToContact_contactToPhase y ht_ne] at h
        have hc_ne : Q.cY i j y ≠ 0 := by
          have h := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
          rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h
          intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
        have htSec_eq : Q.cY i j y * tSec i p.1 = h4P1RootTrans σ τ p.1 * tSec j qj := by
          have h1 := hSec.2.1 σ.1 σ.2 p.1 i j hp.2.2.2.1 hp.2.2.2.2.1
          have h2 := h1m_skyLineSection_p1p1_trans hAt hSky.1 hSec hp.2.1 hp.2.2.1 hp.2.2.2.2.1
          calc Q.cY i j y * tSec i p.1
              = h4P1Phase σ.1 * h4P1Phase σ.2 * (Q.cY i j y * s σ.1 σ.2 p.1 i) := by
                dsimp only [tSec, σ]; ring
            _ = h4P1Phase σ.1 * h4P1Phase σ.2 * s σ.1 σ.2 p.1 j := by rw [← h1]
            _ = h4P1RootTrans σ τ p.1 * tSec j qj := h2
        have hRat_eq : Q.rootTrans i j x σ.1 σ.2 p.1 * ratio i p.1 =
            h4P1RootTrans σ τ p.1 * ratio j qj := by
          dsimp only [ratio]
          field_simp [hsf_i, hsf_j]
          apply mul_left_cancel₀ hc_ne
          calc Q.cY i j y * (Q.rootTrans i j x σ.1 σ.2 p.1 * tSec i p.1 * Q.skyFrame x j qj)
              = (Q.cY i j y * tSec i p.1) * (Q.rootTrans i j x σ.1 σ.2 p.1 * Q.skyFrame x j qj) := by ring
            _ = (h4P1RootTrans σ τ p.1 * tSec j qj) * (Q.cY i j y * Q.skyFrame x i p.1) := by
                rw [htSec_eq, ← hSkyFr]
            _ = Q.cY i j y * (Q.skyFrame x i p.1 * h4P1RootTrans σ τ p.1 * tSec j qj) := by ring
        refine ⟨hsq, ?_, (mul_comm _ _).trans (hBase_coc i₀ i j), htot⟩
        show Q.rootSquareId i j x σ.1 σ.2 p.1 * (ratio i p.1) ^ 2 =
          h1RootRelJacV1 σ τ p.1 * (ratio j qj) ^ 2
        rw [← hsq, ← hJac, ← mul_pow, ← mul_pow, hRat_eq]
      angular := by
        intro i j s_pt hsi hsj Uₐ Uᵦ Wₐ Wᵦ hPair hLa hLb hWa hWb pₐ pᵦ he hpa hpb rₐ rᵦ v hv
        dsimp only [id_eq] at hPair hLa hLb he hv ⊢
        have hr₁ := (L i).model_reads s_pt hsi pₐ rₐ ⟨Uₐ, Wₐ, hLa, hpa, ⟨_, hv⟩⟩ hWa
        have hr₂ := (L j).model_reads s_pt hsj pᵦ rᵦ ⟨Uᵦ, Wᵦ, hLb, hpb, v⟩ hWb
        have hτ := hTau i j Uₐ Uᵦ Wₐ Wᵦ hPair hLa hLb pₐ pᵦ he hpa hpb v
        simpa only [h1GermAngularReadV1, L, LinearEquiv.refl_apply, id_eq] using
          hr₁.trans (hτ.trans (congrArg (fun z => _ * z) hr₂.symm)) }
  refine ⟨⟨keep, A, ?_, ?_, ?_, ?_, ?_, hf_cal⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, hf_cal⟩
  · intro l m z
    obtain ⟨i, h1, h2, hIn⟩ := hStd.2.2.2.1 l m z
    let w := p1p1Coord (l, m) (Q.modPatch i) z
    refine ⟨i, ![w.1, w.2], mem_univ _, ?_, ?_⟩
    · exact (hStd.2.1 i w 1).mpr ⟨one_ne_zero, hIn⟩
    · change P1P1Same l m z (Q.modPatch i).1 (Q.modPatch i).2 (w.1, w.2)
      exact h1m_p1p1_same (l, m) (Q.modPatch i) z h1 h2
  · intro _ _ _ _ _
    exact ⟨fun _ hv => hv, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ h => h⟩
  · intro i j q hq
    have hIn_i : AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 (q 0, q 1)) i := hq.2.2.2.1
    have hIn_j : AtlasInChart Q.OY (Q.Q x (Q.modPatch i).1 (Q.modPatch i).2 (q 0, q 1)) j := hq.2.2.2.2.1
    have hAn := (hSquare i j (Q.modPatch i).1 (Q.modPatch i).2 (q 0, q 1) hIn_i hIn_j).1
    have hMap : AnalyticAt ℂ (fun u : H3ModQ => (x, (u 0, u 1))) q :=
      analyticAt_const.prod
        (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q).prod
          ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q))
    exact AnalyticAt.comp (f := fun u : H3ModQ => (x, (u 0, u 1))) hAn hMap
  · intro i j q hq
    obtain ⟨_, _, hsq, htot⟩ :=
      hSquare i j (Q.modPatch i).1 (Q.modPatch i).2 (q 0, q 1) hq.2.2.2.1 hq.2.2.2.2.1
    exact ⟨hsq, hBase_ne i j, htot⟩
  · intro i j k _ _
    exact hBase_coc i j k

/-! ### 3. Germ-Invariant Canonical Model Assembly -/

private theorem h1m_pullback_eq_of_eq_id {F : Point → Point} {g : MetricField}
    (hF : F =ᶠ[𝓝 (0 : Point)] id) :
    ActualNonlinearMetricPullback.pullback F g =ᶠ[𝓝 (0 : Point)] g := by
  have hEv : ∀ᶠ x in 𝓝 (0 : Point), F =ᶠ[𝓝 x] id := hF.eventually_nhds
  filter_upwards [hF, hEv] with x hFx hFnx
  have hfd : fderiv ℂ F x = ContinuousLinearMap.id ℂ Point := by
    rw [hFnx.fderiv_eq]; exact fderiv_fun_id
  have hJ : ActualNonlinearMetricPullback.jacobian F x = 1 := by
    ext a b
    change fderiv ℂ F x (Pi.single b (1 : ℂ)) a = (1 : Matrix Index Index ℂ) a b
    rw [hfd]; simp [Matrix.one_apply, Pi.single_apply]
  simp [ActualNonlinearMetricPullback.pullback, hJ, hFx]

private theorem h1m_calibratedAffineRecovers_congr {ι : Type} {C : CalibratedAffineTuple ι}
    {g₁ g₂ : MetricField} (hrec : CalibratedAffineRecovers C g₁) (heq : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hrec.1 p q).congr (heq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hrec.2, heq] with x hx hgx
  simpa [hgx] using hx

private abbrev H1MarkedGerm (Λ : ℂ) : Type :=
  {g : MetricField // IsMarkedEinsteinGerm Λ g}

private def h1m_germSetoid (Λ : ℂ) : Setoid (H1MarkedGerm Λ) where
  r a b := a.1 =ᶠ[𝓝 (0 : Point)] b.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private theorem h1m_build_canonical_model_for_rep
    (hh1a : T_j_6e_h1a_moving_germ_and_tau_v1)
    (h42ex : T_4_2_b_ray_object_exists)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (h83 : T_8_3_general_germ_physical_hom_v1)
    (h4c1 : T_h_4c1_direct_rooted_quantizer_v1)
    (h4c2a : T_h_4c2a_local_quant_and_unitary_v1)
    (h4c2b : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (h4c2c : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g) :
    ∃ M : J6eCanonicalModelData Λ, M.g_can = g ∧ IsValidJ6eCanonicalModelData Λ g M := by
  -- 1. Canonical ray geometry S_can and calibrated affine realization C_can with T_5_7 Clause 1a inclusions
  obtain ⟨κ_can, hfin, S_can, hRayObj, hRayRec, hCanRay⟩ := h42ex Λ g hg
  obtain ⟨V_S, Tcal_S, C_can, hDual, hCcan, hRecCan, _, _, hCompat⟩ :=
    h57eq.1.1 Λ κ_can hfin S_can hRayObj g hRayRec
  -- 2. Direct rooted quantization Q_can from T_h_4c1
  obtain ⟨n_can, Q_can, h_can_to, h_can_from, hQcan, hLawCan, hDarbCan, he0Can, hb0Can,
    _, _, _, _, htoBase, hfromBase, htoCmp, hfromCmp, hrt1, hrt2, _⟩ :=
    h4c1 Λ κ_can C_can hCcan
  have hCQ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can) :=
    hQcan.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Recover the exact same metric germ g on Q_can
  have hRecQ : CalibratedAffineRecovers (opToCalibratedAffine Q_can) g := by
    obtain ⟨g', _, _, _, _, _, _, _, _, hRecQ', _⟩ :=
      h57eq.1.2.1 Λ (Fin n_can) (opToCalibratedAffine Q_can) hCQ
    have hIso := (h57rec.2.2.1 Λ κ_can (Fin n_can) C_can (opToCalibratedAffine Q_can)
      hCcan hCQ g g' hRecCan hRecQ').1 h_can_to htoCmp
    have hEq : g =ᶠ[𝓝 (0 : Point)] g' :=
      hIso.2.2.2.symm.trans (h1m_pullback_eq_of_eq_id (by rw [htoBase]))
    exact h1m_calibratedAffineRecovers_congr hRecQ' hEq.symm
  -- 3. Simultaneous output diagram on (Q_can, g) from T_j_6a
  have hOutQ : J6SimultaneousOutputDiagram Λ Q_can g :=
    hj6a.2.2.2.1 Λ (Fin n_can) Q_can g hQcan hRecQ hg
  -- 4. Admissible canonical normal chart (hN_can, ρ_can, E_can, φ_can, ψ_can) on (Q_can, g)
  obtain ⟨⟨hN_can, ρ₀, E_can, φ_can, ψ_can, hNorm0, hRad0, hφAn, hφ0, hφD, hψAn, hψ0, hψD,
    hψφ, hφψ, hBall, _, _⟩, _⟩ := h83.1 Λ g hg
  have hCanNC0 : IsCanonicalNormalChartOf Λ g hN_can ρ₀ E_can φ_can ψ_can :=
    ⟨hNorm0, hRad0, hφAn, hφ0, hφD, hψAn, hψ0, hψD, hψφ, hφψ, hBall⟩
  obtain ⟨ρ_can, _, _, hAdm⟩ :=
    (h4c2c.1 Q_can hQcan).2 g hN_can ρ₀ E_can φ_can ψ_can hRecQ hCanNC0
  -- 5. Open moving neighborhood W_can ∋ 0 with local sky module data, clock, flat, and H1a germ/tau data
  obtain ⟨W_mod, hWmod_nhds, hWmod_o, hModAt, _, hSquare, _, _, _, hBase, _, hBaseCoc,
    _, _, _, hConeNe, f_can, hf_iso, hf_an, hf_cal⟩ :=
    hQcan.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_st, hWst_nhds, hWst_o, hSt_at⟩ := hh1a Λ Q_can hQcan hDarbCan
  obtain ⟨W_law, hWlaw_sub, hWlaw_o, h0_law⟩ := mem_nhds_iff.mp hLawCan
  obtain ⟨W_loc, hWloc_sub, hWloc_o, h0_loc⟩ := mem_nhds_iff.mp (h4c2b.1 Q_can hQcan)
  obtain ⟨W_clk, hWclk_sub, hWclk_o, h0_clk⟩ := mem_nhds_iff.mp
    (hCQ.2.2.2.2.1.mono fun x hx => hx.2.2.2.1)
  let W_can : Set MPt := W_mod ∩ W_st ∩ W_law ∩ W_loc ∩ W_clk
  have hWcan_o : IsOpen W_can :=
    (((hWmod_o.inter hWst_o).inter hWlaw_o).inter hWloc_o).inter hWclk_o
  have h0_Wcan : (0 : MPt) ∈ W_can :=
    ⟨⟨⟨⟨mem_of_mem_nhds hWmod_nhds, mem_of_mem_nhds hWst_nhds⟩, h0_law⟩, h0_loc⟩, h0_clk⟩
  -- 6. Moving endpoint original root atlases oldQ_can x on W_can
  have hOld_ex : ∀ (x : MPt) (hx : x ∈ W_can),
      ∃ (old : H4OriginalRootAtEndpointV1 (α := Fin n_can) Q_can x),
        old.keep = (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom x i) ∧
        (∀ i, old.atlas.index i = i ∧ old.atlas.X i = univ ∧
          old.atlas.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom x i}) ∧
        (∀ i s, old.atlas.standard i s = id) ∧
        old.atlas.flat 0 ((false, false), false) f1CalibratedConePt = Q_can.coneFrame x := by
    intro x hx
    have hx_mod : x ∈ W_mod := hx.1.1.1.1
    have hx_st : x ∈ W_st := hx.1.1.1.2
    have hx_law : h4HasOrder0SymbolLawAt Q_can x := hWlaw_sub hx.1.1.2
    have hx_loc : h4HasLocalSkyModuleDataV1 Q_can x := hWloc_sub hx.1.2
    obtain ⟨Wx, hWx_nhds, _, _, hWx_p⟩ := hx_loc
    have hSky_x : IsSkyAt Q_can.OY Q_can.phiY Q_can.alphaY Q_can.cY Q_can.Q x :=
      (hWx_p x (mem_of_mem_nhds hWx_nhds)).1
    obtain ⟨hGerm_x, hTau_x⟩ := hSt_at x hx_st hSky_x (hModAt x hx_mod) hx_law
    exact h1m_build_moving_original_root Q_can hQcan h4c2a hSky_x (hModAt x hx_mod)
      (fun i j ab1 ab2 p h1 h2 => hSquare i j ab1 ab2 x hx_mod p h1 h2)
      (fun i j => (hBase i j).2 x hx_mod)
      (fun i j k => hBaseCoc i j k x hx_mod)
      (hf_iso x hx_mod) (hf_cal x hx_mod) hGerm_x hTau_x
  let oldQ_can : ∀ x : MPt, x ∈ W_can → H4OriginalRootAtEndpointV1 (α := Fin n_can) Q_can x :=
    fun x hx => (hOld_ex x hx).choose
  have hOld_spec : ∀ x hx,
      (oldQ_can x hx).keep = (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom x i) ∧
      (∀ i, (oldQ_can x hx).atlas.index i = i ∧ (oldQ_can x hx).atlas.X i = univ ∧
        (oldQ_can x hx).atlas.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom x i}) ∧
      (∀ i s, (oldQ_can x hx).atlas.standard i s = id) ∧
      (oldQ_can x hx).atlas.flat 0 ((false, false), false) f1CalibratedConePt = Q_can.coneFrame x :=
    fun x hx => (hOld_ex x hx).choose_spec
  -- J6SkyCoveringRootAtlas at x = 0
  have hSkyAtlas0 : ∀ (h0 : (0 : MPt) ∈ W_can),
      J6SkyCoveringRootAtlas Q_can (fun _ : MPt => (0 : MPt)) (oldQ_can 0 h0).atlas := by
    intro h0
    obtain ⟨_, hidx, hstd, hfl⟩ := hOld_spec 0 h0
    refine ⟨rfl, ?_, ?_, hfl⟩
    · intro a _ W _ _
      exact ⟨fun v hv => by simpa [hstd a 0] using hv,
        fun b v _ => by rw [hstd a 0]; intro _ _ _; rfl⟩
    · intro a b q
      have hAt0 := hModAt 0 (mem_of_mem_nhds hWmod_nhds)
      obtain ⟨i, h1, h2, hIn⟩ := hAt0.2.2.2.1 a b q
      refine ⟨i, by simp [(hidx i).2.1], ?_⟩
      rw [(hidx i).1]
      refine ⟨h1, h2, ?_⟩
      rw [(hidx i).2.2]
      exact (hAt0.2.1 i (p1p1Coord (a, b) (Q_can.modPatch i) q) 1).mpr ⟨one_ne_zero, hIn⟩
  -- Assemble M : J6eCanonicalModelData Λ
  let M : J6eCanonicalModelData Λ :=
    { g_can := g
      κ_can := κ_can
      fintype_can := hfin
      n_can := n_can
      S_can := S_can
      C_can := C_can
      Q_can := Q_can
      h_can_to := h_can_to
      h_can_from := h_can_from
      W_can := W_can
      oldQ_can := oldQ_can
      f_can := f_can
      hN_can := hN_can
      ρ_can := ρ_can
      E_can := E_can
      φ_can := φ_can
      ψ_can := ψ_can }
  have hMatch_and_Incl :
      (match S_can with
       | (_, O, phi, alpha, c, Q, _, _, _, _, _) =>
         C_can.phi = phi ∧ C_can.alpha = alpha ∧ C_can.c = c ∧
         (∀ ab1 ab2 z, C_can.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
         (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C_can.Q x ab1 ab2 z) (Q x ab1 ab2 z))) ∧
      (match S_can with
       | (U_S, O_S, phi_S, _, _, Q_S, _, _, _, _, _) =>
         (∀ j, C_can.U j ⊆ U_S j) ∧
         (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ_can), AtlasInChart O_S (Q_S 0 ab1 ab2 z0) j →
           atlasCoord phi_S (Q_S 0 ab1 ab2 z0) j ∈ C_can.U j) ∧
         C_can.O = (fun i j => O_S i j ∩ C_can.U i ∩ (phi_S i j) ⁻¹' C_can.U j)) := by
    rcases S_can with ⟨U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S⟩
    rcases hCompat with ⟨hUV, hQ0_in, hO_eq, hphi, halpha, hc, hQ0, hQsame, _⟩
    exact ⟨⟨hphi, halpha, hc, hQ0, hQsame⟩,
      ⟨fun j => (hUV j).trans (hDual.1.1 j).2, hQ0_in, hO_eq⟩⟩
  have hA0_cast : ∃ A_can : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can)
      (fun _ : MPt => Q_can) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i),
      J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can := by
    have hCast : ∀ {k₁ k₂ : MPt → Fin n_can → H3ModQ → Prop} (hk : k₁ = k₂)
        (A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can) (fun _ : MPt => Q_can)
          (fun _ => (0 : MPt)) k₁),
        J6SkyCoveringRootAtlas Q_can (fun _ : MPt => (0 : MPt)) A →
        J6SkyCoveringRootAtlas Q_can (fun _ : MPt => (0 : MPt)) (hk ▸ A) := by
      intro k₁ k₂ hk A hA; subst hk; exact hA
    have hk : (oldQ_can 0 h0_Wcan).keep = fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i :=
      (hOld_spec 0 h0_Wcan).1
    exact ⟨hk ▸ (oldQ_can 0 h0_Wcan).atlas, hCast hk _ (hSkyAtlas0 h0_Wcan)⟩
  have hCanModel : J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from :=
    ⟨hRayObj, hRayRec, hCanRay, hCcan, hRecCan, hMatch_and_Incl.1, hQcan, hLawCan, hDarbCan,
     he0Can, hb0Can, htoBase, hfromBase, htoCmp, hfromCmp, hrt1, hrt2, hOutQ, hA0_cast⟩
  refine ⟨M, rfl, EventuallyEq.rfl, hg, hCanModel, hMatch_and_Incl.2, hRecQ, hAdm, hWcan_o, h0_Wcan,
    fun x hx => ?_, fun I z hz => (hf_an I z hz).mono (fun _ hx => hx.1.1.1.1),
    hSkyAtlas0, fun x hx => (hOld_spec x hx).1⟩
  exact ⟨hWloc_sub hx.1.2, Filter.mem_of_superset (hWclk_o.mem_nhds hx.2) hWclk_sub,
    hf_iso x hx.1.1.1.1, hf_cal x hx.1.1.1.1, hConeNe x hx.1.1.1.1⟩

/-- Main theorem of S4 Helper H1 (`T_j_6e_h1_moving_canonical_model_v1`): constructs ONE global
germ-invariant moving canonical model assignment `Can : J6eCanonicalModelAssignment` by lifting
`h1m_build_canonical_model_for_rep` along `Quotient (h1m_germSetoid Λ)`. -/
theorem S_j_6e_h1_moving_canonical_model_v1_v1
    (hh1a : T_j_6e_h1a_moving_germ_and_tau_v1)
    (h42ex : T_4_2_b_ray_object_exists)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (h83 : T_8_3_general_germ_physical_hom_v1)
    (h4c1 : T_h_4c1_direct_rooted_quantizer_v1)
    (h4c2a : T_h_4c2a_local_quant_and_unitary_v1)
    (h4c2b : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (h4c2c : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1) :
    T_j_6e_h1_moving_canonical_model_v1 := by
  let build : ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → J6eCanonicalModelData Λ :=
    fun Λ g hg => (h1m_build_canonical_model_for_rep hh1a h42ex h57rec h57eq h83 h4c1 h4c2a h4c2b
      h4c2c hj6a Λ g hg).choose
  have hbuild_spec : ∀ (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g),
      (build Λ g hg).g_can = g ∧ IsValidJ6eCanonicalModelData Λ g (build Λ g hg) :=
    fun Λ g hg => (h1m_build_canonical_model_for_rep hh1a h42ex h57rec h57eq h83 h4c1 h4c2a h4c2b
      h4c2c hj6a Λ g hg).choose_spec
  let Can : J6eCanonicalModelAssignment := fun Λ gE hgE =>
    let q : Quotient (h1m_germSetoid Λ) := Quotient.mk (h1m_germSetoid Λ) ⟨gE, hgE⟩
    let rep : H1MarkedGerm Λ := (Quotient.exists_rep q).choose
    build Λ rep.1 rep.2
  refine ⟨Can, ?_, ?_⟩
  · intro Λ gE hgE
    let q : Quotient (h1m_germSetoid Λ) := Quotient.mk (h1m_germSetoid Λ) ⟨gE, hgE⟩
    let rep : H1MarkedGerm Λ := (Quotient.exists_rep q).choose
    have hRepEq : rep.1 =ᶠ[𝓝 (0 : Point)] gE :=
      Quotient.exact (s := h1m_germSetoid Λ) (Quotient.exists_rep q).choose_spec
    obtain ⟨hg_eq, hVal⟩ := hbuild_spec Λ rep.1 rep.2
    rcases hVal with ⟨_, hEin_c, hCanModel, hIncl, hRec_rep, hAdm, hW_o, h0_W, hW_prop,
      hf_an, hSky0, hKeep⟩
    refine ⟨hg_eq.symm ▸ hRepEq, hEin_c, hCanModel, hIncl,
      h1m_calibratedAffineRecovers_congr hRec_rep hRepEq,
      hAdm, hW_o, h0_W, hW_prop, hf_an, hSky0, hKeep⟩
  · intro Λ g₁ g₂ hg₁ hg₂ hEq
    have hQ : Quotient.mk (h1m_germSetoid Λ) ⟨g₁, hg₁⟩ =
        Quotient.mk (h1m_germSetoid Λ) ⟨g₂, hg₂⟩ :=
      Quotient.sound hEq
    dsimp only [Can]
    rw [hQ]

end ProjectiveTwistorEinsteinGerms.Cards

end
