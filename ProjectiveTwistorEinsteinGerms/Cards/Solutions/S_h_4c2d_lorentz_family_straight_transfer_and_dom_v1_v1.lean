module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Proof of S3 Helper S3.3b2c2a (`S_h_4c2d_lorentz_family_straight_transfer_and_dom_v1_v1`)
Proves `T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1` directly from definitions and Mathlib. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private abbrev s33c2aSwapConj (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])
private abbrev s33c2aConjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private lemma s33c2a_dite_pos {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α} (hP : P) :
    dite P t e = t hP := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse h => exact absurd hP h

private lemma s33c2a_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33c2a_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  ext i; fin_cases i <;> simp [LorentzWavePair.sigma]
private lemma s33c2a_swapConj_invol (q : F1PhasePt) : s33c2aSwapConj (s33c2aSwapConj q) = q :=
  Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
private lemma s33c2a_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma s33c2a_c2p_snd0 (y : P9Pt) (t : ℂ) : (f1ContactToPhase y t).2 0 = t := rfl
private lemma s33c2a_g5Conj_c2p (y : P9Pt) (t : ℂ) : g5ConjPhasePt (f1ContactToPhase y t) = f1ContactToPhase (conjVec y) (star t) :=
  Prod.ext (by ext i; fin_cases i <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])
    (by ext i; fin_cases i <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])

private lemma s33c2a_locStd {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨W, hW, _, hStd, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hStd 0 (mem_of_mem_nhds hW)

private lemma s33c2a_h1SymbolCone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
private lemma s33c2a_h1SymbolCone_conic (V : Set H3ModQ) :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma s33c2a_h3ConeDom_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h3ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private lemma s33c2a_h3Tube_open {V : Set H3ModQ} (hV : IsOpen V) (rZ rTh : ℝ) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} := isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have h3 : IsOpen {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V} :=
    hV.preimage (continuous_pi fun i => by fin_cases i; exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst)
  have h4' : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh ∧ ‖q.2 2 / q.2 0‖ < rTh} := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have hc1 : ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q :=
      ((continuous_apply 1).comp continuous_snd).continuousAt.div ((continuous_apply 0).comp continuous_snd).continuousAt hq.1
    have hc2 : ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q :=
      ((continuous_apply 2).comp continuous_snd).continuousAt.div ((continuous_apply 0).comp continuous_snd).continuousAt hq.1
    exact Filter.inter_mem (h1.mem_nhds hq.1) (Filter.inter_mem (hc1.norm.eventually (gt_mem_nhds hq.2.1)) (hc2.norm.eventually (gt_mem_nhds hq.2.2)))
  have hEq : h3Tube V rZ rTh = {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh ∧ ‖q.2 2 / q.2 0‖ < rTh} ∩
      ({q : F1PhasePt | ‖q.1 0‖ < rZ} ∩ {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V}) := by
    ext q; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, d, e⟩, c, b⟩, fun ⟨⟨a, d, e⟩, c, b⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact h4'.inter (h2.inter h3)

private lemma s33c2a_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  rintro ⟨y, p⟩ ⟨hp0, hq, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc hp0, hq, hz, ?_, ?_⟩
  · change ‖c * p 1 / (c * p 0)‖ < rTh; rwa [mul_div_mul_left _ _ hc]
  · change ‖c * p 2 / (c * p 0)‖ < rTh; rwa [mul_div_mul_left _ _ hc]

private lemma s33c2a_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hrZ : rZ₁ ≤ rZ₂) (hrTh : rTh₁ ≤ rTh₂) : h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, hV h2, h3.trans_le hrZ, h4.trans_le hrTh, h5.trans_le hrTh⟩

private lemma s33c2a_h3Tube_lam0_mem {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) : (![0, q 0, q 1], ![t, 0, 0]) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have : h3BaseQ (![0, q 0, q 1], ![t, 0, 0]) = q := by ext i; fin_cases i <;> rfl
  rwa [this]

private lemma s33c2a_p9ToH2Pt_dist {x y : P9Pt} {r : ℝ} (h : ‖p9ToH2Pt x - p9ToH2Pt y‖ < r) : x ∈ Metric.ball y r := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (lt_of_le_of_lt (norm_nonneg _) h)]
  have h1 : ‖x 0 - y 0‖ < r := (le_max_left _ _).trans_lt h
  have h2 : ‖(![x 1, x 4] : Fin 2 → ℂ) - ![y 1, y 4]‖ < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h
  have h3 : ‖(![x 2, x 3] : Fin 2 → ℂ) - ![y 2, y 3]‖ < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h
  intro i; fin_cases i
  · exact h1
  · exact (norm_le_pi_norm ((![x 1, x 4] : Fin 2 → ℂ) - ![y 1, y 4]) 0).trans_lt h2
  · exact (norm_le_pi_norm ((![x 2, x 3] : Fin 2 → ℂ) - ![y 2, y 3]) 0).trans_lt h3
  · exact (norm_le_pi_norm ((![x 2, x 3] : Fin 2 → ℂ) - ![y 2, y 3]) 1).trans_lt h3
  · exact (norm_le_pi_norm ((![x 1, x 4] : Fin 2 → ℂ) - ![y 1, y 4]) 1).trans_lt h2

private lemma s33c2a_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33c2a_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33c2a_ref_sky_transfer {ι : Type} {n : ℕ} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple (Fin n)} {ref : Fin n → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsIndependentOperatorObjectV2 Lam R)
    (hRef : IsOpFiniteRefinementV2 O R ref)
    (hOY : ∀ a b : Fin n, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ R.UY a ∧ O.phiY (ref a) (ref b) y ∈ R.UY b} ∧
      R.phiY a b = O.phiY (ref a) (ref b))
    {ab1 ab2 : Bool} {q : ℂ × ℂ} {j : Fin n}
    (hInO : AtlasInChart O.OY (O.Q 0 ab1 ab2 q) (ref j))
    (hUY : atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j) ∈ R.UY j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 q) j ∧
    atlasCoord R.phiY (R.Q 0 ab1 ab2 q) j = atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j) := by
  have hAO := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hAR := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨a, hIna, hSameO⟩ := (hRef.2.2.2.2.1.self_of_nhds ab1 ab2 q).1
  have hUY_a : atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a ∈ R.UY a := (hAR.2.1 a _).2 (hAR.2.2.2.2.1 _ a hIna)
  have hSameO' : AtlasSame O.OY O.phiY (ref a, atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a) (O.Q 0 ab1 ab2 q) := hSameO
  have hTr : AtlasSame O.OY O.phiY (ref a, atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a)
      (ref j, atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j)) :=
    s33c2a_atlasSame_trans hAO hSameO' (⟨hInO, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 ab1 ab2 q) (ref j, atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j)))
  have hInR : atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a ∈ R.OY a j := by
    rw [(hOY a j).1]; exact ⟨hTr.1, hUY_a, by rw [show O.phiY (ref a) (ref j) (atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a) = atlasCoord O.phiY (O.Q 0 ab1 ab2 q) (ref j) from hTr.2]; exact hUY⟩
  have hTrR : AtlasSame R.OY R.phiY (R.Q 0 ab1 ab2 q) (j, R.phiY a j (atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a)) :=
    s33c2a_atlasSame_trans hAR (⟨hIna, rfl⟩ : AtlasSame R.OY R.phiY (R.Q 0 ab1 ab2 q) (a, atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a))
      (⟨hInR, rfl⟩ : AtlasSame R.OY R.phiY (a, atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a) (j, R.phiY a j (atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a)))
  exact ⟨hTrR.1, by rw [show atlasCoord R.phiY (R.Q 0 ab1 ab2 q) j = R.phiY a j (atlasCoord R.phiY (R.Q 0 ab1 ab2 q) a) from hTrR.2, (hOY a j).2]; exact hTr.2⟩

/-- Final solution theorem for S3 Helper S3.3b2c2a. -/
theorem S_h_4c2d_lorentz_family_straight_transfer_and_dom_v1_v1 :
    T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1 := by
  refine ⟨fun hO hR hRef hOY _ _ _ _ hInO hUY => s33c2a_ref_sky_transfer hO hR hRef hOY hInO hUY, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (2a) Transfer `H1ChosenStraighteningV1` from `(O, ref j)` to `(R, j)`
    intro ι n Lam O R ref j hO hR hRef hOY q0 V rZ rTh phi_st straight iso isoInv hStO hMapsR hSkyR
    have hStdO := s33c2a_locStd hO; have hStdR := s33c2a_locStd hR
    have hRefMod := hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
    have hmp : R.modPatch j = O.modPatch (ref j) := (hRef.1 j).1
    have hUOpSub : R.UOp j ⊆ O.UOp (ref j) := (hRef.1 j).2.2
    have hModR : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ R.modDom 0 j := fun q hq t ht => by
      rw [hStdR.2.1 j (q 0, q 1) t, hmp]
      exact ⟨ht, (s33c2a_ref_sky_transfer hO hR hRef hOY (hSkyR q hq).1 (hSkyR q hq).2).1⟩
    have hW_eq : ∀ V' : Set H3ModQ, V' ⊆ V →
        {pt ∈ R.modDom 0 j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = {pt ∈ O.modDom 0 (ref j) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} := by
      intro V' hV'; ext ⟨q, t⟩; constructor
      · rintro ⟨h1, h2⟩; exact ⟨hRefMod.1 j h1, h2⟩
      · rintro ⟨h1, h2⟩
        have ht : t ≠ 0 := (hStdO.2.1 (ref j) q t).mp h1 |>.1
        exact ⟨hModR ![q.1, q.2] (hV' h2) t ht, h2⟩
    refine ⟨hStO.1, hStO.2.1, hStO.2.2.1, hStO.2.2.2.1, hStO.2.2.2.2.1, hModR, hStO.2.2.2.2.2.2.1, hMapsR,
      hStO.2.2.2.2.2.2.2.2.1, hStO.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro pt hpt; obtain ⟨t', ht', hEq⟩ := hStO.2.2.2.2.2.2.2.2.2.2.1 pt hpt
      refine ⟨t', ht', ?_⟩
      rw [hmp, (s33c2a_ref_sky_transfer hO hR hRef hOY (hSkyR _ hpt.1.2.1).1 (hSkyR _ hpt.1.2.1).2).2]; exact hEq
    · intro V_src V_tgt h1 h2 h3 h4 h5 h6 h7
      exact hStO.2.2.2.2.2.2.2.2.2.2.2.1 V_src V_tgt h1 h2 (h3.trans hUOpSub) h4 h5 h6 h7
    · intro V' hV'o hV's
      have hWE := hW_eq V' hV's; dsimp only; rw [hWE]
      have hM := hStO.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o hV's
      refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, ?_⟩
      intro U' rZ' rTh' h1 h2 h3 h4 h5 h6 h7 h8 m d P v hP hv
      have hWE' : {pt ∈ O.modDom 0 (ref j) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = h1SymbolCone V' := by
        ext ⟨q, t⟩; constructor
        · rintro ⟨hmem, hqV'⟩; exact ⟨hqV', (hStdO.2.1 (ref j) q t).mp hmem |>.1⟩
        · rintro ⟨hqV', ht⟩; exact ⟨hStO.2.2.2.2.2.1 ![q.1, q.2] (hV's hqV') t ht, hqV'⟩
      have hLifts : OpModDomLiftsInto R 0 j U' {pt ∈ O.modDom 0 (ref j) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} := by
        refine ⟨h5, h6, h7, hWE' ▸ s33c2a_h1SymbolCone_open hV'o, hWE' ▸ s33c2a_h1SymbolCone_conic V', hWE ▸ fun _ hx => hx.1, ?_⟩
        rintro ⟨q, t⟩ ⟨hmem, hqV'⟩
        have ht : t ≠ 0 := (hStdO.2.1 (ref j) q t).mp hmem |>.1
        have hT := s33c2a_ref_sky_transfer hO hR hRef hOY (hSkyR ![q.1, q.2] (hV's hqV')).1 (hSkyR ![q.1, q.2] (hV's hqV')).2
        change AtlasInChart R.OY (R.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 q) j ∧
            atlasCoord R.phiY (R.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 q) j =
            atlasCoord O.phiY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 q) (ref j) at hT
        refine ⟨by rw [hmp]; exact hT.1, ?_⟩
        have hPt0 : (![0, q.1, q.2], ![1, 0, 0]) ∈ h3Tube V' rZ' rTh' := s33c2a_h3Tube_lam0_mem (q := ![q.1, q.2]) hqV' h1 h3 one_ne_zero
        obtain ⟨t', ht', hEq⟩ := hStO.2.2.2.2.2.2.2.2.2.2.1 _ ⟨s33c2a_h3Tube_mono hV's h2 h4 hPt0, rfl, rfl, rfl, one_ne_zero⟩
        have hBaseQ : (h3BaseQ (![0, q.1, q.2], ![1, 0, 0]) 0, h3BaseQ (![0, q.1, q.2], ![1, 0, 0]) 1) = q := Prod.ext rfl rfl
        rw [hBaseQ] at hEq
        have hScale : f1ContactToPhase (atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 q) j) t =
            ((phi_st (![0, q.1, q.2], ![1, 0, 0])).1, (t * t'⁻¹) • (phi_st (![0, q.1, q.2], ![1, 0, 0])).2) := by
          rw [hmp, hT.2, hEq]
          refine Prod.ext rfl (funext fun l => ?_)
          fin_cases l
          · change t = t * t'⁻¹ * t'; exact (inv_mul_cancel_right₀ ht' t).symm
          · change t * _ = (t * t'⁻¹) * (t' * _); rw [← mul_assoc, inv_mul_cancel_right₀ ht']
          · change t * _ = (t * t'⁻¹) * (t' * _); rw [← mul_assoc, inv_mul_cancel_right₀ ht']
        rw [hScale]; exact h6 _ (h8 hPt0) (t * t'⁻¹) (mul_ne_zero ht (inv_ne_zero ht'))
      have hActEq := hRefMod.2.1 j U' _ m d P v hLifts hP hv
      have hActO := hM.2.2.2.2.2 U' rZ' rTh' h1 h2 h3 h4 h5 h6 (h7.trans hUOpSub) h8 m d P v hP hv
      have hActAn : opModIsAnalytic (m + d) _ (O.modAct 0 (ref j) P v) :=
        hStdO.2.2.2.2.2.1 (ref j) U' _ m d P v
          ⟨hLifts.1, hLifts.2.1, hLifts.2.2.1.trans hUOpSub, hLifts.2.2.2.1, hLifts.2.2.2.2.1, fun _ hx => hx.1, fun pt hpt => by
            have hT := s33c2a_ref_sky_transfer hO hR hRef hOY (hSkyR ![pt.1.1, pt.1.2] (hV's hpt.2)).1 (hSkyR ![pt.1.1, pt.1.2] (hV's hpt.2)).2
            change AtlasInChart R.OY (R.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 pt.1) j ∧
              atlasCoord R.phiY (R.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 pt.1) j =
              atlasCoord O.phiY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2 pt.1) (ref j) at hT
            exact ⟨(hSkyR ![pt.1.1, pt.1.2] (hV's hpt.2)).1, by have h2 := (hLifts.2.2.2.2.2.2 pt hpt).2; rwa [hmp, hT.2] at h2⟩⟩ hP hv
      have hActAnR : opModIsAnalytic (m + d) _ (R.modAct 0 j P v) := hStdR.2.2.2.2.2.1 j U' _ m d P v hLifts hP hv
      have hIsoEq := (hM.1 (m + d) _ _ hActAnR hActAn hActEq).1
      intro k' pt hpt; exact (hIsoEq k' pt hpt).trans (hActO k' pt hpt)
  · -- (2b) Shrink `H1ChosenStraighteningV1`
    intro ι O j q0 q0' V V' rZ rTh rZ' rTh' phi_st straight iso isoInv hSt hV'o hV'p hq0' hV's hrZ' hrZle hrTh' hrThle
    have hSub := s33c2a_h3Tube_mono hV's hrZle hrThle
    refine ⟨hV'o, hV'p, hq0', hrZ', hrTh', fun q hq => hSt.2.2.2.2.2.1 q (hV's hq),
      hSt.2.2.2.2.2.2.1.mono hSub, fun pt hpt => hSt.2.2.2.2.2.2.2.1 (hSub hpt),
      fun pt hpt => hSt.2.2.2.2.2.2.2.2.1 pt (hSub hpt), fun pt hpt => hSt.2.2.2.2.2.2.2.2.2.1 pt (hSub hpt),
      fun pt ⟨h1, h2⟩ => hSt.2.2.2.2.2.2.2.2.2.2.1 pt ⟨hSub h1, h2⟩,
      fun V_src V_tgt h1 h2 h3 h4 h5 h6 => hSt.2.2.2.2.2.2.2.2.2.2.2.1 V_src V_tgt h1 h2 h3 h4 h5 (h6.trans hSub),
      fun V'' hV''o hV''s => by
        have hM := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V'' hV''o (hV''s.trans hV's)
        exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, fun U' rZ1 rTh1 a1 a2 a3 a4 =>
          hM.2.2.2.2.2 U' rZ1 rTh1 a1 (a2.trans hrZle) a3 (a4.trans hrThle)⟩⟩
  · -- (3) Sky-incidence `AtlasMapsTo`, `Φ y_q = conjVec u_q`, & `opCompModDtgtV2`/`opCompModDsrcV2`
    intro n Lam LamB R R_bar J_rev i j hR hRbar hRb hComp hBase0 hVsrcEq hDtgtEq Φ c hPhaseEq hCne
      q0 q0b V_t V_sb rZt rTht rZsb rThsb U_sb phi_st phi_st_bar phiInv_st_bar straight straight_bar iso isoInv iso_bar isoInv_bar
      hSt hStB hPhiInv_stB hMapsUsb q q_s lam hq hqs hlam hStdEq
    let Rbar := conjOpTuple R_bar
    have hStdR := s33c2a_locStd hR; have hStdRb := s33c2a_locStd hRb; have hStdRbar := s33c2a_locStd hRbar
    have hModT : ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 j := hSt.2.2.2.2.2.1 q hq 1 one_ne_zero
    have hInT : AtlasInChart R.OY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j := (hStdR.2.1 j (q 0, q 1) 1).mp hModT |>.2
    have hModSb : ((s33c2aConjAng q_s 0, s33c2aConjAng q_s 1), (1 : ℂ)) ∈ R_bar.modDom 0 i := hStB.2.2.2.2.2.1 _ hqs 1 one_ne_zero
    have hInSb : AtlasInChart R_bar.OY (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2 (s33c2aConjAng q_s 0, s33c2aConjAng q_s 1)) i :=
      (hStdRb.2.1 i _ 1).mp hModSb |>.2
    let y_q := atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j
    let u_q := atlasCoord R_bar.phiY (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2 (s33c2aConjAng q_s 0, s33c2aConjAng q_s 1)) i
    have hPtT : (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube V_t rZt rTht := s33c2a_h3Tube_lam0_mem hq hSt.2.2.2.1 hSt.2.2.2.2.1 one_ne_zero
    obtain ⟨t_q, ht_q, hEqT⟩ := hSt.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hPtT, rfl, rfl, rfl, one_ne_zero⟩
    have hEqT' : phi_st (![0, q 0, q 1], ![1, 0, 0]) = f1ContactToPhase y_q t_q := hEqT
    have hU_y : y_q ∈ R.UY j := (hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.2.1 j _).2 (hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.2.2.2.2.1 _ j hInT)
    have hc_ne : c y_q ≠ 0 := hCne y_q hU_y
    have hSymEq : f1ContactSymplect Φ c (phi_st (![0, q 0, q 1], ![1, 0, 0])) = f1ContactToPhase (Φ y_q) ((c y_q)⁻¹ * t_q) := by
      rw [hEqT']; simp only [f1ContactSymplect, s33c2a_p2c_c2p y_q t_q ht_q, s33c2a_c2p_snd0]
    have hInUsb : g5ConjPhasePt (f1ContactSymplect Φ c (phi_st (![0, q 0, q 1], ![1, 0, 0]))) ∈ U_sb := by
      have hM := hMapsUsb hPtT; simpa [f1ConjPhaseSet, g5ConjPhasePt, s33c2a_conjVec_invol] using hM
    have hInvEq : phiInv_st_bar (g5ConjPhasePt (f1ContactSymplect Φ c (phi_st (![0, q 0, q 1], ![1, 0, 0])))) =
        (![0, (s33c2aConjAng q_s) 0, (s33c2aConjAng q_s) 1], ![star lam, 0, 0]) := by
      have h := congrArg s33c2aSwapConj hStdEq; rw [s33c2a_swapConj_invol] at h; rw [h]
      exact Prod.ext (by ext l; fin_cases l <;> simp [s33c2aConjAng]) (by ext l; fin_cases l <;> simp)
    have hPtSb : (![0, (s33c2aConjAng q_s) 0, (s33c2aConjAng q_s) 1], ![star lam, 0, 0]) ∈ h3Tube V_sb rZsb rThsb :=
      s33c2a_h3Tube_lam0_mem hqs hStB.2.2.2.1 hStB.2.2.2.2.1 (star_ne_zero.mpr hlam)
    obtain ⟨t_u, ht_u, hEqSb⟩ := hStB.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hPtSb, rfl, rfl, rfl, star_ne_zero.mpr hlam⟩
    have hEqSb' : phi_st_bar (![0, (s33c2aConjAng q_s) 0, (s33c2aConjAng q_s) 1], ![star lam, 0, 0]) = f1ContactToPhase u_q t_u := hEqSb
    have hPhaseEq2 : f1ContactToPhase (conjVec (Φ y_q)) (star ((c y_q)⁻¹ * t_q)) = f1ContactToPhase u_q t_u := by
      rw [← s33c2a_g5Conj_c2p, ← hSymEq, ← hPhiInv_stB _ hInUsb, hInvEq, hEqSb']
    have hPhiY : Φ y_q = conjVec u_q := by
      have h := congrArg f1PhaseToContact hPhaseEq2
      rw [s33c2a_p2c_c2p _ _ (star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc_ne) ht_q)), s33c2a_p2c_c2p _ _ ht_u] at h
      rw [← s33c2a_conjVec_invol (Φ y_q), h]
    have hL1 : f1ContactToPhase y_q 1 ∈ opCompDtgt Rbar R J_rev i j := by rw [hDtgtEq]; exact hStdR.2.2.1 j _ hModT
    have hDtgt1 : y_q ∈ J_rev.Vtgt j ∧ AtlasInChart Rbar.OY (J_rev.fInv (j, y_q)) i := by
      have h1 := hL1.2; rw [s33c2a_p2c_c2p y_q 1 one_ne_zero] at h1; exact ⟨h1.1, h1.2.1⟩
    have hPh1 : opCompPhaseMap Rbar J_rev i j (f1ContactToPhase y_q 1) = f1ContactToPhase (Φ y_q) (c y_q)⁻¹ := by
      rw [hPhaseEq _ (hDtgtEq ▸ hL1)]; simp [f1ContactSymplect, s33c2a_p2c_c2p y_q 1 one_ne_zero, s33c2a_c2p_snd0]
    have hCoordInv : atlasCoord Rbar.phiY (J_rev.fInv (j, y_q)) i = Φ y_q := by
      have hUnitNe : J_rev.unit i j (atlasCoord Rbar.phiY (J_rev.fInv (j, y_q)) i) ≠ 0 := by
        have h := congrArg (fun p : F1PhasePt => p.2 0) hPh1
        simp only [opCompPhaseMap, s33c2a_p2c_c2p y_q 1 one_ne_zero, s33c2a_c2p_snd0, mul_one] at h; rw [h]; exact inv_ne_zero hc_ne
      have h := congrArg f1PhaseToContact hPh1
      simp only [opCompPhaseMap, s33c2a_p2c_c2p y_q 1 one_ne_zero, s33c2a_c2p_snd0, mul_one] at h
      rw [s33c2a_p2c_c2p _ _ hUnitNe, s33c2a_p2c_c2p _ _ (inv_ne_zero hc_ne)] at h; exact h
    have hSameInv : AtlasSame Rbar.OY Rbar.phiY (J_rev.fInv (j, y_q)) (i, Φ y_q) := ⟨hDtgt1.2, hCoordInv⟩
    have hARbar := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hAR := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hInRbar : AtlasInChart Rbar.OY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (q_s 0, q_s 1)) i ∧
        atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (q_s 0, q_s 1)) i = conjVec u_q := by
      have hQ : Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (q_s 0, q_s 1) =
          conjAtlasPt (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2 (s33c2aConjAng q_s 0, s33c2aConjAng q_s 1)) := by
        simp [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAngular, s33c2aConjAng, s33c2a_sigma_zero]
      rw [hQ]; refine ⟨by simpa [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, AtlasInChart, s33c2a_conjVec_invol] using hInSb, ?_⟩
      simp [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, atlasCoord, u_q, s33c2a_conjVec_invol]
    have hVsrc_phi : Φ y_q ∈ J_rev.Vsrc i := by
      rw [hVsrcEq, hPhiY, ← hInRbar.2]; exact (hARbar.2.1 i _).2 (hARbar.2.2.2.2.1 _ i hInRbar.1)
    have hMapsInv : AtlasMapsTo R.OY R.phiY Rbar.OY Rbar.phiY J_rev.Vtgt J_rev.fInv (j, y_q) (i, Φ y_q) :=
      ⟨(j, y_q), ⟨by change y_q ∈ (opToCalibratedAffine R).O j j; rw [(hAR.2.2.1 j).1]; exact hU_y, (hAR.2.2.1 j).2 y_q hU_y⟩, hDtgt1.1, hSameInv⟩
    obtain ⟨w, hSw, hVw, hFw⟩ := hComp.2.2.2.2.2.2.2.2.1 (i, Φ y_q) (j, y_q) hMapsInv
    have hF_same : AtlasSame R.OY R.phiY (J_rev.f (i, Φ y_q)) (j, y_q) :=
      s33c2a_atlasSame_trans hAR (hComp.2.2.2.2.2.1.1 (i, Φ y_q) w hVsrc_phi hVw hSw) hFw
    have hMaps : AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f
        (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (q_s 0, q_s 1)) (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) :=
      ⟨(i, Φ y_q), ⟨hInRbar.1, hInRbar.2.trans hPhiY.symm⟩, hVsrc_phi, s33c2a_atlasSame_trans hAR hF_same (s33c2a_atlasSame_symm hAR ⟨hInT, rfl⟩)⟩
    refine ⟨hPhiY, hMaps, fun t ht => ?_⟩
    have hModT_t : ((q 0, q 1), t) ∈ R.modDom 0 j := hSt.2.2.2.2.2.1 q hq t ht
    have hDtgt_t : ((q 0, q 1), t) ∈ opCompModDtgt Rbar R J_rev i j := by
      rw [opCompModDtgt, hBase0]; exact ⟨hModT_t, hInT, hDtgtEq.symm ▸ hStdR.2.2.1 j _ hModT_t⟩
    have hModS_t : ((q_s 0, q_s 1), t) ∈ Rbar.modDom 0 i := (hStdRbar.2.1 i (q_s 0, q_s 1) t).mpr ⟨ht, hInRbar.1⟩
    have hDsrc_t : ((q_s 0, q_s 1), t) ∈ opCompModDsrc Rbar R J_rev i j := by
      refine ⟨hModS_t, hInRbar.1, hInRbar.2.symm ▸ hPhiY ▸ hVsrc_phi, by rw [hInRbar.2, ← hPhiY]; exact hF_same.1, ?_⟩
      have hFcoord : atlasCoord R.phiY (J_rev.f (i, Φ y_q)) j = y_q := hF_same.2
      rw [hInRbar.2, ← hPhiY, hFcoord, hDtgtEq]
      have hUnitNe : J_rev.unit i j (Φ y_q) ≠ 0 := by
        have h := congrArg (fun p : F1PhasePt => p.2 0) hPh1
        simp only [opCompPhaseMap, s33c2a_p2c_c2p y_q 1 one_ne_zero, hCoordInv, s33c2a_c2p_snd0, mul_one] at h; rw [h]; exact inv_ne_zero hc_ne
      exact hStdR.2.2.1 j ((q 0, q 1), (J_rev.unit i j (Φ y_q))⁻¹ * t) (hSt.2.2.2.2.2.1 q hq _ (mul_ne_zero (inv_ne_zero hUnitNe) ht))
    exact ⟨⟨hDtgt_t, (q_s 0, q_s 1), hDsrc_t, by rw [hBase0]; exact hMaps⟩, ⟨hDsrc_t, (q 0, q 1), hDtgt_t, by rw [hBase0]; exact hMaps⟩⟩
  · -- (4a) Biholomorphic open image
    intro V_t V_s U hVt hVs hUo hUV χ χInv hχ_an hχI_an hMap
    refine isOpen_iff_mem_nhds.mpr ?_; rintro _ ⟨q, hqU, rfl⟩
    have hqV : q ∈ V_t := hUV hqU
    have hStrict : HasStrictFDerivAt χ (fderiv ℂ χ q) q := (hχ_an q hqV).hasStrictFDerivAt
    have hInvF : HasFDerivAt χInv (fderiv ℂ χInv (χ q)) (χ q) := (hχI_an (χ q) (hMap q hqV).1).differentiableAt.hasFDerivAt
    have hComp : HasFDerivAt (χInv ∘ χ) ((fderiv ℂ χInv (χ q)).comp (fderiv ℂ χ q)) q := hInvF.comp q hStrict.hasFDerivAt
    have hEv : χInv ∘ χ =ᶠ[𝓝 q] id := Filter.eventuallyEq_iff_exists_mem.mpr ⟨V_t, hVt.mem_nhds hqV, fun x hx => (hMap x hx).2⟩
    have hCompId : (fderiv ℂ χInv (χ q)).comp (fderiv ℂ χ q) = ContinuousLinearMap.id ℂ H3ModQ :=
      hComp.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hEv)
    have hInj : Function.Injective (fderiv ℂ χ q).toLinearMap := fun v₁ v₂ hv => by
      have hL1 : fderiv ℂ χInv (χ q) (fderiv ℂ χ q v₁) = v₁ := congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L v₁) hCompId
      have hL2 : fderiv ℂ χInv (χ q) (fderiv ℂ χ q v₂) = v₂ := congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L v₂) hCompId
      rw [← hL1, ← hL2, show fderiv ℂ χ q v₁ = fderiv ℂ χ q v₂ from hv]
    let e : H3ModQ ≃L[ℂ] H3ModQ := (LinearEquiv.ofInjectiveEndo (fderiv ℂ χ q).toLinearMap hInj).toContinuousLinearEquiv
    have hStrictE : HasStrictFDerivAt χ (e : H3ModQ →L[ℂ] H3ModQ) q := by convert hStrict using 1; ext v; rfl
    rw [← hStrictE.map_nhds_eq_of_equiv]; exact Filter.image_mem_map (hUo.mem_nhds hqU)
  · -- (4b) Compact-ball conic tube mapping
    intro V_t V_s rZ_t rTh_t rZ_s rTh_s hVs hrZt hrTht hrZs hrThs Φ hΦ_cont hΦ_hom q_c r hr hClSub hLam0
    have hTubeO : IsOpen (h3Tube V_s rZ_s rTh_s) := s33c2a_h3Tube_open hVs rZ_s rTh_s
    have hPt : ∀ q ∈ Metric.closedBall q_c r, ∃ δ : ℝ, 0 < δ ∧
        ∀ pt : F1PhasePt, pt ∈ h3Tube V_t rZ_t rTh_t → dist pt (![0, q 0, q 1], ![1, 0, 0]) < δ →
          Φ pt ∈ h3Tube V_s rZ_s rTh_s := fun q hq => by
      have hMem : (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube V_t rZ_t rTh_t := s33c2a_h3Tube_lam0_mem (hClSub hq) hrZt hrTht one_ne_zero
      obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhdsWithin_iff.mp (hΦ_cont _ hMem (hTubeO.mem_nhds (hLam0 q hq)))
      exact ⟨δ, hδ, fun pt hpt hdist => hBall ⟨hdist, hpt⟩⟩
    choose δ hδ hδMap using hPt
    obtain ⟨t, ht_sub, hCov⟩ := (isCompact_closedBall q_c r).elim_nhds_subcover
      (fun q => Metric.ball q (if h : q ∈ Metric.closedBall q_c r then δ q h / 2 else 1))
      (fun q hq => Metric.isOpen_ball.mem_nhds (by rw [s33c2a_dite_pos hq]; exact Metric.mem_ball_self (half_pos (hδ q hq))))
    have hNe : t.Nonempty := by obtain ⟨q₀, hq₀t, _⟩ := Set.mem_iUnion₂.mp (hCov (Metric.mem_closedBall_self hr.le)); exact ⟨q₀, hq₀t⟩
    let δ_min : ℝ := t.inf' hNe (fun q => if h : q ∈ Metric.closedBall q_c r then δ q h / 2 else 1)
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hNe).mpr fun q hqt => by rw [s33c2a_dite_pos (ht_sub q hqt)]; exact half_pos (hδ q (ht_sub q hqt))
    let rZ2 : ℝ := min rZ_t (δ_min / 2); let rTh2 : ℝ := min rTh_t (δ_min / 2)
    refine ⟨rZ2, rTh2, lt_min hrZt (half_pos hδ_min_pos), min_le_left _ _, lt_min hrTht (half_pos hδ_min_pos), min_le_left _ _, fun pt hpt => ?_⟩
    obtain ⟨q₀, hq₀t, hq₀B⟩ := Set.mem_iUnion₂.mp (hCov (Metric.ball_subset_closedBall hpt.2.1))
    have hq₀C : q₀ ∈ Metric.closedBall q_c r := ht_sub q₀ hq₀t
    have hδ_le : δ_min ≤ δ q₀ hq₀C / 2 := by
      have := Finset.inf'_le (f := fun q => if h : q ∈ Metric.closedBall q_c r then δ q h / 2 else 1) hq₀t
      rwa [s33c2a_dite_pos hq₀C] at this
    have hq_dist : dist (h3BaseQ pt) q₀ < δ q₀ hq₀C / 2 := by
      have hB := Metric.mem_ball.mp hq₀B; rwa [s33c2a_dite_pos hq₀C] at hB
    let pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
    have hpt_t : pt ∈ h3Tube V_t rZ_t rTh_t := s33c2a_h3Tube_mono (Metric.ball_subset_closedBall.trans hClSub) (min_le_left _ _) (min_le_left _ _) hpt
    have hpt'_t : pt' ∈ h3Tube V_t rZ_t rTh_t := s33c2a_h3Tube_conic V_t rZ_t rTh_t pt hpt_t (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
    have hDist : dist pt' (![0, q₀ 0, q₀ 1], ![1, 0, 0]) < δ q₀ hq₀C := by
      rw [Prod.dist_eq, max_lt_iff]; constructor
      · rw [dist_pi_lt_iff (hδ q₀ hq₀C)]; intro l; fin_cases l
        · change dist (pt.1 0) 0 < δ q₀ hq₀C; rw [dist_zero_right]
          exact hpt.2.2.1.trans_le ((min_le_right _ _).trans (by linarith [hδ_le, hδ q₀ hq₀C]))
        · exact (dist_le_pi_dist (h3BaseQ pt) q₀ 0).trans_lt (hq_dist.trans (by linarith [hδ q₀ hq₀C]))
        · exact (dist_le_pi_dist (h3BaseQ pt) q₀ 1).trans_lt (hq_dist.trans (by linarith [hδ q₀ hq₀C]))
      · rw [dist_pi_lt_iff (hδ q₀ hq₀C)]; intro l; fin_cases l
        · change dist ((pt.2 0)⁻¹ * pt.2 0) 1 < δ q₀ hq₀C
          rw [inv_mul_cancel₀ hpt.1, dist_self]; exact hδ q₀ hq₀C
        · change dist ((pt.2 0)⁻¹ * pt.2 1) 0 < δ q₀ hq₀C
          rw [dist_zero_right, ← div_eq_inv_mul]
          exact hpt.2.2.2.1.trans_le ((min_le_right _ _).trans (by linarith [hδ_le, hδ q₀ hq₀C]))
        · change dist ((pt.2 0)⁻¹ * pt.2 2) 0 < δ q₀ hq₀C
          rw [dist_zero_right, ← div_eq_inv_mul]
          exact hpt.2.2.2.2.trans_le ((min_le_right _ _).trans (by linarith [hδ_le, hδ q₀ hq₀C]))
    have hScale : Φ pt = ((Φ pt').1, pt.2 0 • (Φ pt').2) := by
      have hEq : pt = (pt'.1, pt.2 0 • pt'.2) := Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
      conv_lhs => rw [hEq]
      exact hΦ_hom pt' hpt'_t (pt.2 0) hpt.1
    rw [hScale]; exact s33c2a_h3Tube_conic V_s rZ_s rTh_s (Φ pt') (hδMap q₀ hq₀C pt' hpt'_t hDist) (pt.2 0) hpt.1
  · -- (5a) `h4JointModuleFamilyV1` congruence
    intro k Ω V d v₁ v₂ hΩo hVo h1 hEq
    have hFormEq : ∀ p ∈ Ω, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V, opModToH3Form d (v₁ p) r qt.1 qt.2 = opModToH3Form d (v₂ p) r qt.1 qt.2 := by
      intro p hp r qt hqt
      exact hEq p hp (d - (r : ℤ)) ((qt.1 0, qt.1 1), qt.2) ⟨by convert hqt.1 using 1; ext i; fin_cases i <;> rfl, hqt.2⟩
    refine ⟨fun p hp => ?_,
      fun r ⟨p, qt⟩ ⟨hp, hqt⟩ => (h1.2.1 r (p, qt) ⟨hp, hqt⟩).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω ×ˢ h3ConeDom V, (hΩo.prod (s33c2a_h3ConeDom_open hVo)).mem_nhds ⟨hp, hqt⟩, fun ⟨p', qt'⟩ ⟨hp', hqt'⟩ => hFormEq p' hp' r qt' hqt'⟩),
      fun K W hKc hKs hWc hWs => ?_⟩
    · have hv1 := h1.1 p hp
      refine ⟨fun k' hk x hx => by rw [← hEq p hp k' x hx]; exact hv1.1 k' hk x hx, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
        fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨opModToH3Set (h1SymbolCone V), hv1.2.1.mem_nhds hqt, fun qt' hqt' => hEq p hp (d - r) _ hqt'⟩),
          fun qt hqt c hc => by
            have hqtC : qt ∈ h3ConeDom V := ⟨by convert hqt.1 using 1; ext i; fin_cases i <;> rfl, hqt.2⟩
            change opModToH3Form d (v₂ p) r qt.1 (c * qt.2) = c ^ (d - (r : ℤ)) * opModToH3Form d (v₂ p) r qt.1 qt.2
            rw [← hFormEq p hp r (qt.1, c * qt.2) ⟨hqtC.1, mul_ne_zero hc hqt.2⟩, ← hFormEq p hp r qt hqtC]; exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
        fun K hKc hKs => by
          obtain ⟨M, A, hM, hA, hB⟩ := hv1.2.2.2.2.2 K hKc hKs
          refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
          have hE := hEq p hp (d - r) ((qt.1 0, qt.1 1), qt.2) (hKs hqt)
          change ‖v₂ p (d - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _; rw [← hE]; exact hB r qt hqt⟩
    · obtain ⟨M, A, hM, hA, hB⟩ := h1.2.2 K W hKc hKs hWc hWs
      refine ⟨M, A, hM, hA, fun p hp => ⟨(hB p hp).1, (hB p hp).2.1, fun r qt hqt => ?_⟩⟩
      change ‖opModToH3Form d (v₂ p) r qt.1 qt.2‖ ≤ _; rw [← hFormEq p (hKs hp) r qt (hWs hqt)]; exact (hB p hp).2.2 r qt hqt
  · -- (5b) `opStdModAct` congruence
    intro V hVo m d P v₁ v₂ hEq
    have hEqOn_fderiv : ∀ (U : Set H3ModPt) (hUo : IsOpen U) {f g : H3ModPt → ℂ},
        (∀ x ∈ U, f x = g x) → ∀ (v : H3ModPt), ∀ x ∈ U, fderiv ℂ f x v = fderiv ℂ g x v := fun U hUo {_ _} hfg v x hx => by
      rw [(Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, hfg⟩).fderiv_eq]
    have hIterDq : ∀ (i : Fin 2) (n : ℕ) (U : Set H3ModPt) (hUo : IsOpen U) {f g : H3ModPt → ℂ},
        (∀ x ∈ U, f x = g x) → ∀ x ∈ U, (h3ModDq i)^[n] f x = (h3ModDq i)^[n] g x := by
      intro i n; induction n with
      | zero => intro _ _ _ _ h x hx; exact h x hx
      | succ n ih => intro U hUo f g hfg x hx; simp only [Function.iterate_succ_apply']; exact hEqOn_fderiv U hUo (ih U hUo hfg) (Pi.single i 1, 0) x hx
    have hIterWeyl : ∀ (n : ℕ) (U : Set H3ModPt) (hUo : IsOpen U) {f g : H3ModPt → ℂ},
        (∀ x ∈ U, f x = g x) → ∀ x ∈ U, h3WeylZ^[n] f x = h3WeylZ^[n] g x := by
      intro n; induction n with
      | zero => intro _ _ _ _ h x hx; exact h x hx
      | succ n ih => intro U hUo f g hfg x hx; simp only [Function.iterate_succ_apply', h3WeylZ, h3ModDt]; rw [hEqOn_fderiv U hUo (ih U hUo hfg) (0, 1) x hx, ih U hUo hfg x hx]
    have hU : IsOpen (h3ConeDom V) := s33c2a_h3ConeDom_open hVo
    intro k x hx; simp only [opStdModAct, opModOfH3Form]; split_ifs with hk
    · simp only [h3Act]; refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
      congr 1; apply hIterWeyl h (h3ConeDom V) hU
      · intro qt hqt; congr 1
        apply hIterDq 1 _ (h3ConeDom V) hU (hIterDq 0 _ (h3ConeDom V) hU (fun qt' hqt' => ?_)) qt hqt
        exact hEq (d - r0) ((qt'.1 0, qt'.1 1), qt'.2) ⟨by convert hqt'.1 using 1; ext i; fin_cases i <;> rfl, hqt'.2⟩
      · exact ⟨hx.1, hx.2⟩
    · rfl
  · -- (5c) Joint `AnalyticOnNhd` of `f1ContactSymplect (Φ p) (c p)`
    intro k Ω y_c r_0 r_tgt U Φ c hΩo hrtgt hUsub hΦan hCform ⟨p, q⟩ ⟨hp, hq⟩
    have hqT : q ∈ h2ConicTube (p9ToH2Pt y_c) r_tgt := hUsub hq
    have hyB : f1PhaseToContact q ∈ Metric.ball y_c r_0 := Metric.ball_subset_ball hrtgt.le (s33c2a_p9ToH2Pt_dist hqT.2)
    let e3 : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := fun l => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l
    let e5 : Fin 5 → P9Pt →L[ℂ] ℂ := fun l => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) l
    have hp0 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => x.2.2 0) (p, q) :=
      ((e3 0).analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
    have hP2C : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => f1PhaseToContact x.2) (p, q) := by
      unfold f1PhaseToContact; refine AnalyticAt.pi fun l => ?_
      fin_cases l
      · exact ((e3 0).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
      · exact ((e3 1).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
      · exact (((e3 1).analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)).div hp0 hqT.1
      · exact (((e3 2).analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)).div hp0 hqT.1
      · exact ((e3 2).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
    have hPairAn : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, f1PhaseToContact x.2)) (p, q) :=
      analyticAt_fst.prod hP2C
    have hΦc : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ x.1 (f1PhaseToContact x.2)) (p, q) :=
      (hΦan (p, f1PhaseToContact q) ⟨hp, hyB⟩).comp_of_eq hPairAn rfl
    have hcc : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => c x.1 (f1PhaseToContact x.2)) (p, q) := by
      have hA1 := (hΦan (p, f1PhaseToContact q) ⟨hp, hyB⟩).fderiv
      have hL : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × P9Pt => fderiv ℂ (fun z : H1PassiveParameterV1 k × P9Pt => Φ z.1 z.2) y (0, ![1, 0, 0, 0, 0])) (p, f1PhaseToContact q) :=
        (ContinuousLinearMap.apply ℂ P9Pt ((0 : H1PassiveParameterV1 k), (![1, 0, 0, 0, 0] : P9Pt))).analyticAt _ |>.comp hA1
      have hA2 : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × P9Pt => p81ContactForm (Φ y.1 y.2) (fderiv ℂ (fun z : H1PassiveParameterV1 k × P9Pt => Φ z.1 z.2) y (0, ![1, 0, 0, 0, 0]))) (p, f1PhaseToContact q) := by
        unfold p81ContactForm
        exact ((((e5 0).analyticAt _).comp hL).add
          ((((e5 2).analyticAt _).comp (hΦan (p, f1PhaseToContact q) ⟨hp, hyB⟩)).mul (((e5 1).analyticAt _).comp hL))).add
          ((((e5 3).analyticAt _).comp (hΦan (p, f1PhaseToContact q) ⟨hp, hyB⟩)).mul (((e5 4).analyticAt _).comp hL))
      have hAnC : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × P9Pt => c y.1 y.2) (p, f1PhaseToContact q) := by
        refine hA2.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ Metric.ball y_c r_0, (hΩo.prod Metric.isOpen_ball).mem_nhds ⟨hp, hyB⟩, fun ⟨p', y'⟩ ⟨hp', hy'⟩ => ?_⟩)
        dsimp only
        have hFd : fderiv ℂ (fun z : H1PassiveParameterV1 k × P9Pt => Φ z.1 z.2) (p', y') (0, ![1, 0, 0, 0, 0]) = fderiv ℂ (Φ p') y' ![1, 0, 0, 0, 0] := by
          have h1 := (hΦan (p', y') ⟨hp', hy'⟩).differentiableAt.hasFDerivAt.comp y' ((hasFDerivAt_const p' y').prodMk (hasFDerivAt_id y'))
          exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L ![1, 0, 0, 0, 0]) h1.fderiv.symm
        rw [hFd]; have h := (hCform p' hp' y' hy').2 ![1, 0, 0, 0, 0]; simp [p81ContactForm] at h; exact h
      exact hAnC.comp_of_eq hPairAn rfl
    unfold f1ContactSymplect f1ContactToPhase
    have ht0 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (c x.1 (f1PhaseToContact x.2))⁻¹ * x.2.2 0) (p, q) :=
      (hcc.inv (hCform p hp _ hyB).1).mul hp0
    exact (AnalyticAt.pi fun l => by
        fin_cases l
        · exact ((e5 0).analyticAt _).comp hΦc
        · exact ((e5 1).analyticAt _).comp hΦc
        · exact ((e5 4).analyticAt _).comp hΦc).prod
      (AnalyticAt.pi fun l => by
        fin_cases l
        · exact ht0
        · exact ht0.mul (((e5 2).analyticAt _).comp hΦc)
        · exact ht0.mul (((e5 3).analyticAt _).comp hΦc))

end ProjectiveTwistorEinsteinGerms.Cards

end
