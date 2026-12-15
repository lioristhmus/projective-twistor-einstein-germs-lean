module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_and_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Atlas, Conjugation, and `idCalibratedAffineHom` Primitives -/

private lemma s34a1a2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma s34a1a2_conjVec_cont {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun k => continuous_star.comp (continuous_apply k)

private lemma s34a1a2_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext k; simp [LorentzWavePair.sigma]

private lemma s34a1a2_atlas_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {y : Fin n → ℂ} (hy : y ∈ U i) :
    AtlasSame O φ (i, y) (i, y) :=
  ⟨(hA.2.2.1 i).1.symm ▸ hy, (hA.2.2.1 i).2 y hy⟩

private lemma s34a1a2_atlas_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34a1a2_atlas_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have htr := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨htr.1, htr.2.symm.trans (by rw [h1.2]; exact h2.2)⟩

private lemma s34a1a2_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (h : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have htr := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hj)
  exact ⟨htr.1, htr.2.symm.trans (by rw [h.2]; rfl)⟩

private lemma s34a1a2_atlasIn_congr {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {V : ι → Set (Fin n → ℂ)} {p q : ι × (Fin n → ℂ)}
    (h : AtlasSame O φ p q) (hp : AtlasIn O φ V p) : AtlasIn O φ V q := by
  rcases hp with ⟨r, hpr, hrV⟩
  exact ⟨r, s34a1a2_atlas_trans hA (s34a1a2_atlas_symm hA h) hpr, hrV⟩

private lemma s34a1a2_atlasMapsTo_congr {ι κ : Type} {n m : ℕ}
    {U1 : ι → Set (Fin n → ℂ)} {O1 : ι → ι → Set (Fin n → ℂ)}
    {φ1 : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U2 : κ → Set (Fin m → ℂ)} {O2 : κ → κ → Set (Fin m → ℂ)}
    {φ2 : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hA1 : IsHoloAtlas n U1 O1 φ1) (hA2 : IsHoloAtlas m U2 O2 φ2)
    {p1 p2 : ι × (Fin n → ℂ)} {q1 q2 : κ × (Fin m → ℂ)}
    (hp : AtlasSame O1 φ1 p1 p2) (hq : AtlasSame O2 φ2 q1 q2)
    (hM : AtlasMapsTo O1 φ1 O2 φ2 V f p1 q1) :
    AtlasMapsTo O1 φ1 O2 φ2 V f p2 q2 := by
  rcases hM with ⟨r, hpr, hrV, hfr⟩
  exact ⟨r, s34a1a2_atlas_trans hA1 (s34a1a2_atlas_symm hA1 hp) hpr, hrV,
    s34a1a2_atlas_trans hA2 hfr hq⟩

private lemma s34a1a2_c_ne_zero {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {c : ι → ι → (Fin n → ℂ) → ℂ}
    (hA : IsHoloAtlas n U O φ) (hL : IsHoloLineBundle U O φ c)
    {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma s34a1a2_atlasIn_open_preimage {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {V : ι → Set (Fin n → ℂ)} (hV : ∀ i, IsOpen (V i))
    {j : ι} {y0 : Fin n → ℂ} (hIn : AtlasIn O φ V (j, y0)) :
    ∀ᶠ y in 𝓝 y0, AtlasIn O φ V (j, y) := by
  rcases hIn with ⟨⟨k, w0⟩, hSame, hw0⟩
  have hCont := (hA.2.2.2.1 j k).continuousOn.continuousAt ((hA.2.1 j k).1.mem_nhds hSame.1)
  have hEv1 := (hA.2.1 j k).1.mem_nhds hSame.1
  have hEv2 := hCont.eventually ((hV k).mem_nhds (hSame.2.symm ▸ hw0))
  filter_upwards [hEv1, hEv2] with y hy1 hy2
  exact ⟨(k, φ j k y), ⟨hy1, rfl⟩, hy2⟩

private lemma s34a1a2_id_comp {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) :
    IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hA := hC.1.1
  have hCont := hC.1.2.1
  have hL := hCont.1
  have hTor := hC.2.2.2.1
  have hLift := hC.2.2.2.2.1
  obtain ⟨W_Q, hW_Q, hHolQ⟩ := hC.1.2.2.1
  have hQ_mem : ∀ x ∈ W_Q, ∀ ab1 ab2 z, (C.Q x ab1 ab2 z).2 ∈ C.U (C.Q x ab1 ab2 z).1 := fun x hx ab1 ab2 z => by
    obtain ⟨j, hj, _⟩ := hHolQ ab1 ab2 (x, z) ⟨hx, Set.mem_univ _⟩
    exact (hA.2.1 _ j).2 hj.self_of_nhds
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, ?_, ?_,
    fun _ _ ⟨r, hpr, hrV, hfr⟩ => ⟨r, s34a1a2_atlas_symm hA hfr, hrV, s34a1a2_atlas_symm hA hpr⟩,
    fun _ _ ⟨r, hpr, hrV, hfr⟩ => ⟨r, s34a1a2_atlas_symm hA hfr, hrV, s34a1a2_atlas_symm hA hpr⟩,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i => ⟨hA.1 i, subset_rfl⟩, fun p hp => by
      rcases hp with ⟨ab1, ab2, z, rfl⟩
      have hm := hQ_mem 0 (mem_of_mem_nhds hW_Q) ab1 ab2 z
      exact ⟨C.Q 0 ab1 ab2 z, s34a1a2_atlas_refl hA hm, hm⟩⟩
  · exact ⟨fun i => ⟨hA.1 i, subset_rfl⟩, fun p hp => by
      rcases hp with ⟨ab1, ab2, z, rfl⟩
      have hm := hQ_mem 0 (mem_of_mem_nhds hW_Q) ab1 ab2 z
      exact ⟨C.Q 0 ab1 ab2 z, s34a1a2_atlas_refl hA hm, hm⟩⟩
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun x hx => by
        change x ∈ C.O p.1 p.1; rw [(hA.2.2.1 p.1).1]; exact hx
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun x hx => (hA.2.2.1 p.1).2 x hx)
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun x hx => by
        change x ∈ C.O p.1 p.1; rw [(hA.2.2.1 p.1).1]; exact hx
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun x hx => (hA.2.2.1 p.1).2 x hx)
  · intro i j
    exact ⟨(hL.1 i j).mono fun _ h => h.2, (hTor.1 i j).mono fun _ h => h.2⟩
  · intro i y j _ hyO
    exact ⟨s34a1a2_c_ne_zero hA hL hyO, fun w => hCont.2.2.2.2 i j y hyO w⟩
  · intro i i2 j j2 y y2 _ _ hSame hyj hy2j2
    dsimp only [idCalibratedAffineHom]
    have htr1 := hA.2.2.2.2.2.2.1 i i2 j2 y hSame.1 (hSame.2.symm ▸ hy2j2)
    have hy' : C.phi i j y ∈ C.O j j2 := by
      have hji := hA.2.2.2.2.1 i j hyj
      have hinv := hA.2.2.2.2.2.1 i j y hyj
      exact (hA.2.2.2.2.2.2.1 j i j2 (C.phi i j y) hji (hinv.symm ▸ htr1.1)).1
    have hc1 := hL.2.2 i i2 j2 y hSame.1 (hSame.2.symm ▸ hy2j2)
    have hc2 := hL.2.2 i j j2 y hyj hy'
    have ha1 := hTor.2.2 i i2 j2 y hSame.1 (hSame.2.symm ▸ hy2j2)
    have ha2 := hTor.2.2 i j j2 y hyj hy'
    rw [hSame.2] at hc1 ha1
    refine ⟨hc1.trans hc2.symm, ?_⟩
    have h1 : (C.c i2 j2 y2)⁻¹ * C.a i i2 y + C.a i2 j2 y2 = C.a i j2 y := by rw [ha1]; ring
    have h2 : (C.c j j2 (C.phi i j y))⁻¹ * C.a i j y + C.a j j2 (C.phi i j y) = C.a i j2 y := by
      rw [ha2]; ring
    exact h1.trans h2.symm
  · filter_upwards [hW_Q, hLift] with x hxW hLx
    refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, ?_⟩⟩
    · have hm := hQ_mem x hxW ab1 ab2 z
      exact ⟨C.Q x ab1 ab2 z, s34a1a2_atlas_refl hA hm, hm, s34a1a2_atlas_refl hA hm⟩
    · intro i j hi _ _ _ hj
      exact hLx.2.2.2.1 ab1 ab2 z i j hi hj

/-! ### Section 2: Clause (1c) — Paired Refinement `J_rev` Matches `J_rev_orig` -/

private lemma s34a1a2_paired_jrev_matches_orig
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hS31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_v1)
    (hRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    {Lam : ℂ} {ι : Type} {n : ℕ}
    {O O_bar_src : IndependentOperatorTuple ι}
    {R R_bar : IndependentOperatorTuple (Fin n)}
    {ref refBar : Fin n → ι}
    {h_from h_from_bar : CalibratedAffineHom (Fin n) ι}
    {J_aff_orig_bar : CalibratedAffineHom ι ι}
    {J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n)}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hObar_src : IsIndependentOperatorObjectV2 (star Lam) O_bar_src)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (hR_bar : IsIndependentOperatorObjectV2 (star Lam) R_bar)
    (href : IsOpFiniteRefinementV2 O R ref)
    (hrefBar : IsOpFiniteRefinementV2 O_bar_src R_bar refBar)
    (hFrom : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from)
    (hFromBar : IsCalibratedAffineComparison (opToCalibratedAffine R_bar) (opToCalibratedAffine O_bar_src) h_from_bar)
    (hJorigBar : IsCalibratedAffineComparison (opToCalibratedAffine O_bar_src)
      (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar)
    (hJaff : IsCalibratedAffineComparison (opToCalibratedAffine R)
      (opToCalibratedAffine (conjOpTuple R_bar)) J_aff)
    (hJaffBar : IsCalibratedAffineComparison (opToCalibratedAffine R_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_bar) :
    let Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
    let Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
    let J_rev_orig : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_orig_bar
    let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
    ∃ W_tgt : Fin n → Set P9Pt,
      (∀ j : Fin n, IsOpen (W_tgt j) ∧ W_tgt j ⊆ R.UY j) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
        AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j →
        atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j ∈ W_tgt j) ∧
      (∀ (i j : Fin n) (y' : P9Pt),
        y' ∈ W_tgt j → y' ∈ J_rev.Vtgt j →
        AtlasInChart Rbar.OY (J_rev.fInv (j, y')) i →
        let y : P9Pt := atlasCoord Rbar.phiY (J_rev.fInv (j, y')) i
        AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev_orig.Vsrc J_rev_orig.f
          (refBar i, y) (ref j, y') ∧
        (y ∈ J_rev.Vsrc i →
          ∀ (k : ι) (u : P9Pt), u ∈ J_rev_orig.Vsrc k →
            AtlasSame Obar.OY Obar.phiY (k, u) (refBar i, y) →
            AtlasInChart O.OY (J_rev_orig.f (k, u)) (ref j) ∧
            atlasCoord O.phiY (J_rev_orig.f (k, u)) (ref j) = y' ∧
            J_rev.unit i j y * Obar.cY k (refBar i) u = J_rev_orig.unit k (ref j) u)) := by
  dsimp only
  set Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
  set Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
  set J_rev_orig : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_orig_bar
  set J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
  have hObar : IsIndependentOperatorObjectV2 Lam Obar := by
    have := hConjOp.1 hObar_src; rwa [star_star] at this
  have hRbar : IsIndependentOperatorObjectV2 Lam Rbar := by
    have := hConjOp.1 hR_bar; rwa [star_star] at this
  have hAO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLO : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hAObar : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLObar : IsHoloLineBundle Obar.UY Obar.OY Obar.phiY Obar.cY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hAR : IsHoloAtlas 5 R.UY R.OY R.phiY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLR : IsHoloLineBundle R.UY R.OY R.phiY R.cY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hARbar : IsHoloAtlas 5 Rbar.UY Rbar.OY Rbar.phiY := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLRbar : IsHoloLineBundle Rbar.UY Rbar.OY Rbar.phiY Rbar.cY := hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hConjComp := h57.2.2.2.2.2.2.1
  have hConjInvol := h57.2.2.1
  have hJrevOrig : IsCalibratedAffineComparison (opToCalibratedAffine Obar) (opToCalibratedAffine O) J_rev_orig := by
    have h1 := hConjComp ι ι (opToCalibratedAffine O_bar_src)
      (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar hJorigBar
    rw [hConjInvol ι (opToCalibratedAffine O)] at h1; exact h1
  have hJrev : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev := by
    have h1 := hConjComp (Fin n) (Fin n) (opToCalibratedAffine R_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_bar hJaffBar
    rw [hConjInvol (Fin n) (opToCalibratedAffine R)] at h1; exact h1
  set h_from_bar_c : CalibratedAffineHom (Fin n) ι := conjCalibratedAffineHom h_from_bar
  have hFromBarC : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine Obar) h_from_bar_c :=
    hConjComp (Fin n) ι (opToCalibratedAffine R_bar) (opToCalibratedAffine O_bar_src) h_from_bar hFromBar
  -- Clause (1b) on `(O, R, h_from)` and conjugated Clause (1b) on `(O_bar_src, R_bar, h_from_bar)`.
  obtain ⟨W_inc, hWinc_open, hWinc_cov, hWinc_eq⟩ := hRig.2 hO hR href hFrom
  obtain ⟨W_ib_src, hWib_s_open, hWib_s_cov, hWib_s_eq⟩ := hRig.2 hObar_src hR_bar hrefBar hFromBar
  let W_ib : Fin n → Set P9Pt := fun i => conjVec ⁻¹' W_ib_src i
  have hWib_open : ∀ i : Fin n, IsOpen (W_ib i) ∧ W_ib i ⊆ Rbar.UY i := fun i =>
    ⟨(hWib_s_open i).1.preimage s34a1a2_conjVec_cont, fun _ hy => (hWib_s_open i).2 hy⟩
  have hWib_cov : ∀ ab1 ab2 z i, AtlasInChart Rbar.OY (Rbar.Q 0 ab1 ab2 z) i →
      atlasCoord Rbar.phiY (Rbar.Q 0 ab1 ab2 z) i ∈ W_ib i := fun ab1 ab2 z i hi => by
    have hi_s : AtlasInChart R_bar.OY (R_bar.Q 0 ab2 ab1 (conjAngular z)) i := by
      have : conjVec (Rbar.Q 0 ab1 ab2 z).2 ∈ R_bar.OY (Rbar.Q 0 ab1 ab2 z).1 i := hi
      dsimp only [Rbar, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt] at this
      rwa [s34a1a2_conjVec_invol, s34a1a2_sigma_zero] at this
    have hmem := hWib_s_cov ab2 ab1 (conjAngular z) i hi_s
    change conjVec (Rbar.phiY (Rbar.Q 0 ab1 ab2 z).1 i (Rbar.Q 0 ab1 ab2 z).2) ∈ W_ib_src i
    dsimp only [Rbar, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt]
    rwa [s34a1a2_conjVec_invol, s34a1a2_conjVec_invol, s34a1a2_sigma_zero]
  have hWib_eq : ∀ (i : Fin n) (y : P9Pt), y ∈ W_ib i → y ∈ h_from_bar_c.Vsrc i →
      AtlasSame Obar.OY Obar.phiY (h_from_bar_c.f (i, y)) (refBar i, y) ∧
      ∀ k : ι, AtlasInChart Obar.OY (refBar i, y) k →
        AtlasInChart Obar.OY (h_from_bar_c.f (i, y)) k ∧
        atlasCoord Obar.phiY (h_from_bar_c.f (i, y)) k = Obar.phiY (refBar i) k y ∧
        h_from_bar_c.unit i k y = Obar.cY (refBar i) k y := fun i y hyW hyS => by
    have hE := hWib_s_eq i (conjVec y) hyW hyS
    refine ⟨⟨?_, ?_⟩, fun k hk => ?_⟩
    · change conjVec (conjVec (h_from_bar.f (i, conjVec y)).2) ∈ O_bar_src.OY _ (refBar i)
      rw [s34a1a2_conjVec_invol]; exact hE.1
    · dsimp only [Obar, h_from_bar_c, conjOpTuple, conjCalibratedAffineTuple,
        conjCalibratedAffineHom, conjAtlasPt]
      rw [s34a1a2_conjVec_invol]
      exact (congrArg conjVec hE.2.1).trans (s34a1a2_conjVec_invol y)
    · have hk_s : AtlasInChart O_bar_src.OY (refBar i, conjVec y) k := hk
      have hEk := hE.2.2.2 k hk_s
      refine ⟨?_, ?_, ?_⟩
      · change conjVec (conjVec (h_from_bar.f (i, conjVec y)).2) ∈ O_bar_src.OY _ k
        rw [s34a1a2_conjVec_invol]; exact hEk.1
      · dsimp only [Obar, h_from_bar_c, conjOpTuple, conjCalibratedAffineTuple,
          conjCalibratedAffineHom, conjAtlasPt, atlasCoord]
        rw [s34a1a2_conjVec_invol]
        exact congrArg conjVec hEk.2.1
      · change star (h_from_bar.unit i k (conjVec y)) = star (O_bar_src.cY (refBar i) k (conjVec y))
        rw [hEk.2.2]
  -- Compare `L := h_from ∘ J_rev` and `M := J_rev_orig ∘ conj(h_from_bar)` via S3.1 Clause (3).
  let L : CalibratedAffineHom (Fin n) ι := h4CompAffHom (opToCalibratedAffine R) J_rev h_from
  let M : CalibratedAffineHom (Fin n) ι := h4CompAffHom (opToCalibratedAffine Obar) h_from_bar_c J_rev_orig
  have hL_ok : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine O) L :=
    hComp Lam (Fin n) (Fin n) ι (opToCalibratedAffine Rbar) (opToCalibratedAffine R)
      (opToCalibratedAffine O) J_rev h_from
      hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.2.2.2.2.2.1
      hJrev hFrom
  have hM_ok : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine O) M :=
    hComp Lam (Fin n) ι ι (opToCalibratedAffine Rbar) (opToCalibratedAffine Obar)
      (opToCalibratedAffine O) h_from_bar_c J_rev_orig
      hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1 hObar.2.2.2.2.2.2.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFromBarC hJrevOrig
  obtain ⟨_, W_eq, hWeq_nbhd, _, hWeq_maps, hWeq_unit⟩ :=
    hS31.2.2 Lam (opToCalibratedAffine Rbar) (opToCalibratedAffine O) L M
      hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hL_ok hM_ok
  -- Also `J_rev ∘ J_aff ≈ id_R` gives `J_rev.fInv(R.Q 0) ⊆ Rbar.Q 0`.
  let J_comp : CalibratedAffineHom (Fin n) (Fin n) := h4CompAffHom (opToCalibratedAffine Rbar) J_aff J_rev
  have hJcomp_ok : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine R) J_comp :=
    hComp Lam (Fin n) (Fin n) (Fin n) (opToCalibratedAffine R) (opToCalibratedAffine Rbar)
      (opToCalibratedAffine R) J_aff J_rev
      hR.2.2.2.2.2.2.2.2.2.2.2.2.1 hRbar.2.2.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.2.1
      hJaff hJrev
  obtain ⟨_, W_id, hWid_nbhd, _, hWid_maps, _⟩ :=
    hS31.2.2 Lam (opToCalibratedAffine R) (opToCalibratedAffine R) J_comp
      (idCalibratedAffineHom (opToCalibratedAffine R))
      hR.2.2.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.2.1
      hJcomp_ok (s34a1a2_id_comp hR.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hJrev_sky : ∀ ab1 ab2 z, ∃ a' b' z',
      AtlasMapsTo R.OY R.phiY Rbar.OY Rbar.phiY J_rev.Vtgt J_rev.fInv
        (R.Q 0 ab1 ab2 z) (Rbar.Q 0 a' b' z') := fun ab1 ab2 z => by
    obtain ⟨r1, r2, hr_sky⟩ := hJaff.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hAff_map := (hr_sky ab1 ab2 z).1
    rw [hJaff.2.1] at hAff_map
    set q0 := Rbar.Q 0 (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    have hWid_in := hWid_nbhd.2 (R.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩
    have hId_map : AtlasMapsTo R.OY R.phiY R.OY R.phiY
        (idCalibratedAffineHom (opToCalibratedAffine R)).Vsrc
        (idCalibratedAffineHom (opToCalibratedAffine R)).f (R.Q 0 ab1 ab2 z) (R.Q 0 ab1 ab2 z) := by
      rcases hWid_in with ⟨r, hrSame, hrW⟩
      exact ⟨r, hrSame, (hWid_nbhd.1 r.1).2 hrW, s34a1a2_atlas_symm hAR hrSame⟩
    have hComp_map := (hWid_maps (R.Q 0 ab1 ab2 z) (R.Q 0 ab1 ab2 z) hWid_in).mpr hId_map
    rcases hComp_map with ⟨p1, hp1_same, ⟨hp1_aff, hp1_ex⟩, hp1_f⟩
    have hp1_ex' : ∃ j : Fin n, AtlasInChart (opToCalibratedAffine Rbar).O (J_aff.f p1) j ∧
        atlasCoord (opToCalibratedAffine Rbar).phi (J_aff.f p1) j ∈ J_rev.Vsrc j := hp1_ex
    have hComp_eq : J_comp.f p1 = J_rev.f (hp1_ex'.choose, atlasCoord Rbar.phiY (J_aff.f p1) hp1_ex'.choose) := by
      simp only [J_comp, h4CompAffHom, hp1_ex', ↓reduceDIte]; rfl
    rw [hComp_eq] at hp1_f
    rcases hAff_map with ⟨p2, hp2_same, hp2_aff, hp2_f⟩
    have hSame_q0 : AtlasSame Rbar.OY Rbar.phiY q0
        (hp1_ex'.choose, atlasCoord Rbar.phiY (J_aff.f p1) hp1_ex'.choose) := by
      have h12 : AtlasSame Rbar.OY Rbar.phiY (J_aff.f p2) (J_aff.f p1) :=
        hJaff.2.2.2.2.2.1.1 p2 p1 hp2_aff hp1_aff
          (s34a1a2_atlas_trans hAR (s34a1a2_atlas_symm hAR hp2_same) hp1_same)
      exact s34a1a2_atlas_trans hARbar (s34a1a2_atlas_symm hARbar hp2_f)
        (s34a1a2_atlas_trans hARbar h12 ⟨hp1_ex'.choose_spec.1, rfl⟩)
    have hRev_fwd : AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f q0 (R.Q 0 ab1 ab2 z) :=
      ⟨(hp1_ex'.choose, atlasCoord Rbar.phiY (J_aff.f p1) hp1_ex'.choose),
        hSame_q0, hp1_ex'.choose_spec.2, hp1_f⟩
    exact ⟨(r1 ab1 z.1).1, (r2 ab2 z.2).1, ((r1 ab1 z.1).2, (r2 ab2 z.2).2),
      hJrev.2.2.2.2.2.2.2.1 q0 (R.Q 0 ab1 ab2 z) hRev_fwd⟩
  -- Define open neighborhood `W_tgt := fun j => interior (A_set j)`.
  let W_hf : Fin n → Set P9Pt := fun a => W_inc a ∩ h_from.Vsrc a
  let W_good : Fin n → Set P9Pt := fun i => W_eq i ∩ W_ib i
  let W_fb : Fin n → Set P9Pt := fun i => W_ib i ∩ h_from_bar_c.Vsrc i
  have hWhf_open : ∀ a, IsOpen (W_hf a) := fun a => (hWinc_open a).1.inter (hFrom.2.2.2.1.1 a).1
  have hWgood_open : ∀ i, IsOpen (W_good i) := fun i => (hWeq_nbhd.1 i).1.inter (hWib_open i).1
  have hWfb_open : ∀ i, IsOpen (W_fb i) := fun i => (hWib_open i).1.inter (hFromBarC.2.2.2.1.1 i).1
  let A_set : Fin n → Set P9Pt := fun j =>
    {y' ∈ W_inc j |
      AtlasIn R.OY R.phiY W_hf (j, y') ∧
      (y' ∈ J_rev.Vtgt j →
        AtlasIn Rbar.OY Rbar.phiY W_good (J_rev.fInv (j, y')) ∧
        AtlasIn Rbar.OY Rbar.phiY W_fb (J_rev.fInv (j, y')))}
  let W_tgt : Fin n → Set P9Pt := fun j => interior (A_set j)
  refine ⟨W_tgt, fun j => ⟨isOpen_interior, interior_subset.trans (fun _ h => (hWinc_open j).2 h.1)⟩,
    ?_, ?_⟩
  · -- Show `W_tgt j` covers `R.Q 0` in every chart `j`.
    intro ab1 ab2 z j hj
    set y0' := atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j
    rw [mem_interior_iff_mem_nhds]
    have hEv_inc : ∀ᶠ y' in 𝓝 y0', y' ∈ W_inc j :=
      (hWinc_open j).1.mem_nhds (hWinc_cov ab1 ab2 z j hj)
    have hEv_hf : ∀ᶠ y' in 𝓝 y0', AtlasIn R.OY R.phiY W_hf (j, y') := by
      rcases hFrom.2.2.2.1.2 (R.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩ with ⟨⟨a0, w0⟩, hSame0, hw0_src⟩
      have hw0_eq : atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a0 = w0 := hSame0.2
      have hw0_inc : w0 ∈ W_inc a0 := by rw [← hw0_eq]; exact hWinc_cov ab1 ab2 z a0 hSame0.1
      have hIn0 : AtlasIn R.OY R.phiY W_hf (j, y0') :=
        ⟨(a0, w0), s34a1a2_atlas_trans hAR (s34a1a2_atlas_symm hAR ⟨hj, rfl⟩) hSame0, hw0_inc, hw0_src⟩
      exact s34a1a2_atlasIn_open_preimage hAR hWhf_open hIn0
    have hEv_inv : ∀ᶠ y' in 𝓝 y0', y' ∈ J_rev.Vtgt j →
        AtlasIn Rbar.OY Rbar.phiY W_good (J_rev.fInv (j, y')) ∧
        AtlasIn Rbar.OY Rbar.phiY W_fb (J_rev.fInv (j, y')) := by
      obtain ⟨a', b', z', hMap0⟩ := hJrev_sky ab1 ab2 z
      set q0 := Rbar.Q 0 a' b' z'
      rcases hMap0 with ⟨⟨j0, y0''⟩, hSame_j0, hy0''_tgt, hfInv0⟩
      have hSame_jj0 : AtlasSame R.OY R.phiY (j, y0') (j0, y0'') :=
        s34a1a2_atlas_trans hAR (s34a1a2_atlas_symm hAR ⟨hj, rfl⟩) hSame_j0
      have hCont_jj0 := (hAR.2.2.2.1 j j0).continuousOn.continuousAt
        ((hAR.2.1 j j0).1.mem_nhds hSame_jj0.1)
      have hEv_O : ∀ᶠ y' in 𝓝 y0', y' ∈ R.OY j j0 := (hAR.2.1 j j0).1.mem_nhds hSame_jj0.1
      have hEv_V : ∀ᶠ y' in 𝓝 y0', R.phiY j j0 y' ∈ J_rev.Vtgt j0 :=
        hCont_jj0.eventually ((hJrev.2.2.2.2.1.1 j0).1.mem_nhds (hSame_jj0.2.symm ▸ hy0''_tgt))
      obtain ⟨i0, hi0_in, hi0_diff⟩ := hJrev.2.2.2.2.2.2.1.2 (j0, y0'') hy0''_tgt
      set u0 := atlasCoord Rbar.phiY (J_rev.fInv (j0, y0'')) i0
      have hSame_u0_q0 : AtlasSame Rbar.OY Rbar.phiY (i0, u0) q0 :=
        s34a1a2_atlas_trans hARbar (s34a1a2_atlas_symm hARbar ⟨hi0_in.self_of_nhds, rfl⟩) hfInv0
      have hIn_good0 : AtlasIn Rbar.OY Rbar.phiY W_good (i0, u0) := by
        rcases hWeq_nbhd.2 q0 ⟨a', b', z', rfl⟩ with ⟨⟨i1, u1⟩, hq1, hu1_eq⟩
        have hu1_eq' : atlasCoord Rbar.phiY q0 i1 = u1 := hq1.2
        have hu1_ib : u1 ∈ W_ib i1 := by rw [← hu1_eq']; exact hWib_cov a' b' z' i1 hq1.1
        exact ⟨(i1, u1), s34a1a2_atlas_trans hARbar hSame_u0_q0 hq1, hu1_eq, hu1_ib⟩
      have hIn_fb0 : AtlasIn Rbar.OY Rbar.phiY W_fb (i0, u0) := by
        rcases hFromBarC.2.2.2.1.2 q0 ⟨a', b', z', rfl⟩ with ⟨⟨i2, u2⟩, hq2, hu2_src⟩
        have hu2_eq' : atlasCoord Rbar.phiY q0 i2 = u2 := hq2.2
        have hu2_ib : u2 ∈ W_ib i2 := by rw [← hu2_eq']; exact hWib_cov a' b' z' i2 hq2.1
        exact ⟨(i2, u2), s34a1a2_atlas_trans hARbar hSame_u0_q0 hq2, hu2_ib, hu2_src⟩
      have hEv_u_good := hi0_diff.continuousAt.eventually
        (s34a1a2_atlasIn_open_preimage hARbar hWgood_open hIn_good0)
      have hEv_u_fb := hi0_diff.continuousAt.eventually
        (s34a1a2_atlasIn_open_preimage hARbar hWfb_open hIn_fb0)
      have hEv_j0 := hCont_jj0.eventually (hSame_jj0.2.symm ▸ (hi0_in.and (hEv_u_good.and hEv_u_fb)))
      filter_upwards [hEv_O, hEv_V, hEv_j0] with y' hy'O hy'V ⟨hi0y', hgy', hfby'⟩ hy'tgt
      have hSame_fInv : AtlasSame Rbar.OY Rbar.phiY (J_rev.fInv (j0, R.phiY j j0 y')) (J_rev.fInv (j, y')) :=
        hJrev.2.2.2.2.2.2.1.1 (j0, R.phiY j j0 y') (j, y') hy'V hy'tgt
          (s34a1a2_atlas_symm hAR ⟨hy'O, rfl⟩)
      have hSame_i0 : AtlasSame Rbar.OY Rbar.phiY
          (i0, atlasCoord Rbar.phiY (J_rev.fInv (j0, R.phiY j j0 y')) i0) (J_rev.fInv (j, y')) :=
        s34a1a2_atlas_trans hARbar (s34a1a2_atlas_symm hARbar ⟨hi0y', rfl⟩) hSame_fInv
      exact ⟨s34a1a2_atlasIn_congr hARbar hSame_i0 hgy', s34a1a2_atlasIn_congr hARbar hSame_i0 hfby'⟩
    filter_upwards [hEv_inc, hEv_hf, hEv_inv] with y' h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · -- Prove `AtlasMapsTo` and exact `unit` relation on `W_tgt j`.
    intro i j y' hy'W hy'tgt hiInv
    have hA_mem : y' ∈ A_set j := interior_subset hy'W
    set y : P9Pt := atlasCoord Rbar.phiY (J_rev.fInv (j, y')) i
    have hSame_y : AtlasSame Rbar.OY Rbar.phiY (i, y) (J_rev.fInv (j, y')) :=
      s34a1a2_atlas_symm hARbar ⟨hiInv, rfl⟩
    have hInv_y : AtlasMapsTo R.OY R.phiY Rbar.OY Rbar.phiY J_rev.Vtgt J_rev.fInv (j, y') (i, y) :=
      ⟨(j, y'), s34a1a2_atlas_refl hAR ((hJrev.2.2.2.2.1.1 j).2 hy'tgt), hy'tgt, ⟨hiInv, rfl⟩⟩
    have hFwd_y : AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f (i, y) (j, y') :=
      hJrev.2.2.2.2.2.2.2.2.1 (i, y) (j, y') hInv_y
    rcases hA_mem.2.1 with ⟨⟨a_h, w_h⟩, hSame_jah, hw_h_inc, hw_h_src⟩
    rcases (hA_mem.2.2 hy'tgt).1 with ⟨⟨i_g, u_g⟩, hSame_g, hu_g_eq, _⟩
    rcases (hA_mem.2.2 hy'tgt).2 with ⟨⟨i_b, u_b⟩, hSame_b, hu_b_ib, hu_b_src⟩
    have hSame_y_g : AtlasSame Rbar.OY Rbar.phiY (i, y) (i_g, u_g) :=
      s34a1a2_atlas_trans hARbar hSame_y hSame_g
    have hSame_y_b : AtlasSame Rbar.OY Rbar.phiY (i, y) (i_b, u_b) :=
      s34a1a2_atlas_trans hARbar hSame_y hSame_b
    have hWeq_y : AtlasIn Rbar.OY Rbar.phiY W_eq (i, y) := ⟨(i_g, u_g), hSame_y_g, hu_g_eq⟩
    have hAh_same_O : AtlasSame O.OY O.phiY (h_from.f (a_h, w_h)) (ref j, y') := by
      have h1 := hWinc_eq a_h w_h hw_h_inc hw_h_src
      have h2 : AtlasSame O.OY O.phiY (ref a_h, w_h) (ref j, y') := by
        have hS := s34a1a2_atlas_symm hAR hSame_jah
        exact ⟨(href.2.1 a_h j).1 hS.1, (href.2.2.2.2.2.2.1 a_h j w_h hS.1).1.symm.trans hS.2⟩
      exact s34a1a2_atlas_trans hAO (q := (ref a_h, w_h)) ⟨h1.1, h1.2.1⟩ h2
    have hIb_same_Obar : AtlasSame Obar.OY Obar.phiY (h_from_bar_c.f (i_b, u_b)) (refBar i, y) := by
      have h1 := (hWib_eq i_b u_b hu_b_ib hu_b_src).1
      have h2 : AtlasSame Obar.OY Obar.phiY (refBar i_b, u_b) (refBar i, y) := by
        have hS := s34a1a2_atlas_symm hARbar hSame_y_b
        have hS_s : conjVec u_b ∈ R_bar.OY i_b i := hS.1
        refine ⟨(hrefBar.2.1 i_b i).1 hS_s, ?_⟩
        change conjVec (O_bar_src.phiY (refBar i_b) (refBar i) (conjVec u_b)) = y
        rw [← (hrefBar.2.2.2.2.2.2.1 i_b i (conjVec u_b) hS_s).1]; exact hS.2
      exact s34a1a2_atlas_trans hAObar h1 h2
    have hL_map : AtlasMapsTo Rbar.OY Rbar.phiY O.OY O.phiY L.Vsrc L.f (i, y) (ref j, y') := by
      rcases hFwd_y with ⟨⟨i_r, u_r⟩, hSame_yr, hu_r_src, hJ_ur⟩
      have hSame_r_ah : AtlasSame R.OY R.phiY (J_rev.f (i_r, u_r)) (a_h, w_h) :=
        s34a1a2_atlas_trans hAR hJ_ur hSame_jah
      have hEx_r : ∃ a : Fin n, AtlasInChart (opToCalibratedAffine R).O (J_rev.f (i_r, u_r)) a ∧
          atlasCoord (opToCalibratedAffine R).phi (J_rev.f (i_r, u_r)) a ∈ h_from.Vsrc a := by
        have hEq : atlasCoord R.phiY (J_rev.f (i_r, u_r)) a_h = w_h := hSame_r_ah.2
        exact ⟨a_h, hSame_r_ah.1, hEq.symm ▸ hw_h_src⟩
      refine ⟨(i_r, u_r), hSame_yr, ⟨hu_r_src, hEx_r⟩, ?_⟩
      have hLf : L.f (i_r, u_r) = h_from.f (hEx_r.choose, atlasCoord R.phiY (J_rev.f (i_r, u_r)) hEx_r.choose) := by
        simp only [L, h4CompAffHom, hEx_r, ↓reduceDIte]; rfl
      rw [hLf]
      have hSame_ch : AtlasSame R.OY R.phiY
          (hEx_r.choose, atlasCoord R.phiY (J_rev.f (i_r, u_r)) hEx_r.choose) (a_h, w_h) :=
        s34a1a2_atlas_trans hAR (s34a1a2_atlas_symm hAR ⟨hEx_r.choose_spec.1, rfl⟩) hSame_r_ah
      exact s34a1a2_atlas_trans hAO
        (hFrom.2.2.2.2.2.1.1 _ _ hEx_r.choose_spec.2 hw_h_src hSame_ch) hAh_same_O
    have hM_map : AtlasMapsTo Rbar.OY Rbar.phiY O.OY O.phiY M.Vsrc M.f (i, y) (ref j, y') :=
      (hWeq_maps (i, y) (ref j, y') hWeq_y).mp hL_map
    have hOrig_map : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev_orig.Vsrc J_rev_orig.f
        (refBar i, y) (ref j, y') := by
      rcases hM_map with ⟨⟨i_m, u_m⟩, hSame_ym, ⟨hu_m_fb, hEx_m⟩, hMf⟩
      have hEx_m' : ∃ j : ι, AtlasInChart (opToCalibratedAffine Obar).O (h_from_bar_c.f (i_m, u_m)) j ∧
          atlasCoord (opToCalibratedAffine Obar).phi (h_from_bar_c.f (i_m, u_m)) j ∈ J_rev_orig.Vsrc j := hEx_m
      have hMf_eq : M.f (i_m, u_m) =
          J_rev_orig.f (hEx_m'.choose, atlasCoord Obar.phiY (h_from_bar_c.f (i_m, u_m)) hEx_m'.choose) := by
        simp only [M, h4CompAffHom, hEx_m', ↓reduceDIte]; rfl
      rw [hMf_eq] at hMf
      have hSame_mb : AtlasSame Rbar.OY Rbar.phiY (i_m, u_m) (i_b, u_b) :=
        s34a1a2_atlas_trans hARbar (s34a1a2_atlas_symm hARbar hSame_ym) hSame_y_b
      have hSame_fb : AtlasSame Obar.OY Obar.phiY (h_from_bar_c.f (i_m, u_m)) (refBar i, y) :=
        s34a1a2_atlas_trans hAObar
          (hFromBarC.2.2.2.2.2.1.1 (i_m, u_m) (i_b, u_b) hu_m_fb hu_b_src hSame_mb) hIb_same_Obar
      have hSame_k : AtlasSame Obar.OY Obar.phiY (refBar i, y)
          (hEx_m'.choose, atlasCoord Obar.phiY (h_from_bar_c.f (i_m, u_m)) hEx_m'.choose) :=
        s34a1a2_atlas_trans hAObar (s34a1a2_atlas_symm hAObar hSame_fb) ⟨hEx_m'.choose_spec.1, rfl⟩
      exact ⟨(hEx_m'.choose, atlasCoord Obar.phiY (h_from_bar_c.f (i_m, u_m)) hEx_m'.choose),
        hSame_k, hEx_m'.choose_spec.2, hMf⟩
    refine ⟨hOrig_map, fun hy_src k u hu_src hku_same => ?_⟩
    rcases hOrig_map with ⟨r_o, hro_same, hro_src, hro_f⟩
    have hSame_ku_f : AtlasSame O.OY O.phiY (J_rev_orig.f (k, u)) (ref j, y') :=
      s34a1a2_atlas_trans hAO
        (hJrevOrig.2.2.2.2.2.1.1 (k, u) r_o hu_src hro_src
          (s34a1a2_atlas_trans hAObar hku_same hro_same)) hro_f
    refine ⟨hSame_ku_f.1, hSame_ku_f.2, ?_⟩
    have hJ_iy_same : AtlasSame R.OY R.phiY (J_rev.f (i, y)) (j, y') := by
      rcases hFwd_y with ⟨r, hr_same, hr_src, hr_f⟩
      exact s34a1a2_atlas_trans hAR (hJrev.2.2.2.2.2.1.1 (i, y) r hy_src hr_src hr_same) hr_f
    have hJ_iy_ah : AtlasSame R.OY R.phiY (J_rev.f (i, y)) (a_h, w_h) :=
      s34a1a2_atlas_trans hAR hJ_iy_same hSame_jah
    have hEx_L : ∃ a : Fin n, AtlasInChart (opToCalibratedAffine R).O (J_rev.f (i, y)) a ∧
        atlasCoord (opToCalibratedAffine R).phi (J_rev.f (i, y)) a ∈ h_from.Vsrc a := by
      have hEq : atlasCoord R.phiY (J_rev.f (i, y)) a_h = w_h := hJ_iy_ah.2
      exact ⟨a_h, hJ_iy_ah.1, hEq.symm ▸ hw_h_src⟩
    have hy_L : y ∈ L.Vsrc i := ⟨hy_src, hEx_L⟩
    have hFb_ku : AtlasSame Obar.OY Obar.phiY (h_from_bar_c.f (i_b, u_b)) (k, u) :=
      s34a1a2_atlas_trans hAObar hIb_same_Obar (s34a1a2_atlas_symm hAObar hku_same)
    have hEx_M : ∃ k' : ι, AtlasInChart (opToCalibratedAffine Obar).O (h_from_bar_c.f (i_b, u_b)) k' ∧
        atlasCoord (opToCalibratedAffine Obar).phi (h_from_bar_c.f (i_b, u_b)) k' ∈ J_rev_orig.Vsrc k' := by
      have hEq : atlasCoord Obar.phiY (h_from_bar_c.f (i_b, u_b)) k = u := hFb_ku.2
      exact ⟨k, hFb_ku.1, hEq.symm ▸ hu_src⟩
    have hub_M : u_b ∈ M.Vsrc i_b := ⟨hu_b_src, hEx_M⟩
    set a' : Fin n := hEx_L.choose
    set w' : P9Pt := atlasCoord R.phiY (J_rev.f (i, y)) a'
    have ha'_in : AtlasInChart R.OY (J_rev.f (i, y)) a' := hEx_L.choose_spec.1
    have ha'_src : w' ∈ h_from.Vsrc a' := hEx_L.choose_spec.2
    have hLf_eq : L.f (i, y) = h_from.f (a', w') := by
      simp only [L, h4CompAffHom, hEx_L, ↓reduceDIte]; rfl
    have hLu_eq : L.unit i (ref j) y = h_from.unit a' (ref j) w' * J_rev.unit i a' y := by
      simp only [L, h4CompAffHom, hEx_L, ↓reduceDIte]; rfl
    set k' : ι := hEx_M.choose
    set v' : P9Pt := atlasCoord Obar.phiY (h_from_bar_c.f (i_b, u_b)) k'
    have hk'_in : AtlasInChart Obar.OY (h_from_bar_c.f (i_b, u_b)) k' := hEx_M.choose_spec.1
    have hk'_src : v' ∈ J_rev_orig.Vsrc k' := hEx_M.choose_spec.2
    have hMf_eq : M.f (i_b, u_b) = J_rev_orig.f (k', v') := by
      simp only [M, h4CompAffHom, hEx_M, ↓reduceDIte]; rfl
    have hMu_eq : M.unit i_b (ref j) u_b = J_rev_orig.unit k' (ref j) v' * h_from_bar_c.unit i_b k' u_b := by
      simp only [M, h4CompAffHom, hEx_M, ↓reduceDIte]; rfl
    have hSame_a'_ah : AtlasSame R.OY R.phiY (a', w') (a_h, w_h) :=
      s34a1a2_atlas_trans hAR (s34a1a2_atlas_symm hAR ⟨ha'_in, rfl⟩) hJ_iy_ah
    have hLf_same : AtlasSame O.OY O.phiY (L.f (i, y)) (ref j, y') := by
      rw [hLf_eq]
      exact s34a1a2_atlas_trans hAO
        (hFrom.2.2.2.2.2.1.1 (a', w') (a_h, w_h) ha'_src hw_h_src hSame_a'_ah) hAh_same_O
    have hSame_k'_k : AtlasSame Obar.OY Obar.phiY (k', v') (k, u) :=
      s34a1a2_atlas_trans hAObar (s34a1a2_atlas_symm hAObar ⟨hk'_in, rfl⟩) hFb_ku
    have hMf_same : AtlasSame O.OY O.phiY (M.f (i_b, u_b)) (ref j, y') := by
      rw [hMf_eq]
      exact s34a1a2_atlas_trans hAO
        (hJrevOrig.2.2.2.2.2.1.1 (k', v') (k, u) hk'_src hu_src hSame_k'_k) hSame_ku_f
    have hGermU := (hWeq_unit i i_b (ref j) y u_b hy_L hub_M hWeq_y hSame_y_b hLf_same.1 hMf_same.1).1
    have hL_val : L.unit i (ref j) y = J_rev.unit i j y := by
      have hAh_in_refj : AtlasInChart O.OY (ref a_h, w_h) (ref j) := by
        have hS := s34a1a2_atlas_symm hAR hSame_jah; exact (href.2.1 a_h j).1 hS.1
      have hCoc_from : h_from.unit a_h (ref j) w_h * R.cY a' a_h w' =
          O.cY (ref j) (ref j) (atlasCoord O.phiY (h_from.f (a', w')) (ref j)) * h_from.unit a' (ref j) w' :=
        (hFrom.2.2.2.2.2.2.2.2.2.2.2.1 a' a_h (ref j) (ref j) w' w_h ha'_src hw_h_src
          hSame_a'_ah (hLf_eq ▸ hLf_same.1) hAh_same_O.1).1
      have hO_self : O.cY (ref j) (ref j) (atlasCoord O.phiY (h_from.f (a', w')) (ref j)) = 1 :=
        hLO.2.1 (ref j) _ ((hAO.2.1 (ref j) _).2 (hAO.2.2.2.2.1 _ _ (hLf_eq ▸ hLf_same.1)))
      rw [hO_self, one_mul] at hCoc_from
      have hAh_u : h_from.unit a_h (ref j) w_h = R.cY a_h j w_h := by
        have h1 := (hWinc_eq a_h w_h hw_h_inc hw_h_src).2.2.2 (ref j) hAh_in_refj
        have hS := s34a1a2_atlas_symm hAR hSame_jah
        exact h1.2.2.trans (href.2.2.2.2.2.2.1 a_h j w_h hS.1).2.1.symm
      have hRc_a'j : R.cY a_h j w_h * R.cY a' a_h w' = R.cY a' j w' := by
        have hEq_wh : R.phiY a' a_h w' = w_h := hSame_a'_ah.2
        rw [← hEq_wh]
        exact hLR.2.2 a' a_h j w' hSame_a'_ah.1 (hEq_wh.symm ▸ (s34a1a2_atlas_symm hAR hSame_jah).1)
      have hFrom_a' : h_from.unit a' (ref j) w' = R.cY a' j w' := by
        rw [← hCoc_from, hAh_u, hRc_a'j]
      have hCoc_Jrev : J_rev.unit i j y * Rbar.cY i i y =
          R.cY a' j (atlasCoord R.phiY (J_rev.f (i, y)) a') * J_rev.unit i a' y :=
        (hJrev.2.2.2.2.2.2.2.2.2.2.2.1 i i a' j y y hy_src hy_src
          (s34a1a2_atlas_refl hARbar ((hJrev.2.2.2.1.1 i).2 hy_src)) ha'_in hJ_iy_same.1).1
      rw [hLRbar.2.1 i y ((hJrev.2.2.2.1.1 i).2 hy_src), mul_one] at hCoc_Jrev
      rw [hLu_eq, hFrom_a', hCoc_Jrev]
    have hObar_fb_in : AtlasInChart Obar.OY (refBar i_b, u_b) k' :=
      (s34a1a2_atlasSame_inChart hAObar (s34a1a2_atlas_symm hAObar (hWib_eq i_b u_b hu_b_ib hu_b_src).1) hk'_in).1
    have hFb_u : h_from_bar_c.unit i_b k' u_b = Obar.cY (refBar i_b) k' u_b :=
      ((hWib_eq i_b u_b hu_b_ib hu_b_src).2 k' hObar_fb_in).2.2
    have hRbar_c : Rbar.cY i i_b y = Obar.cY (refBar i) (refBar i_b) y := by
      have hS_s : conjVec y ∈ R_bar.OY i i_b := hSame_y_b.1
      change star (R_bar.cY i i_b (conjVec y)) = star (O_bar_src.cY (refBar i) (refBar i_b) (conjVec y))
      rw [(hrefBar.2.2.2.2.2.2.1 i i_b (conjVec y) hS_s).2.1]
    have hObar_i_ib : y ∈ Obar.OY (refBar i) (refBar i_b) ∧ Obar.phiY (refBar i) (refBar i_b) y = u_b := by
      have hS_s : conjVec y ∈ R_bar.OY i i_b := hSame_y_b.1
      refine ⟨(hrefBar.2.1 i i_b).1 hS_s, ?_⟩
      change conjVec (O_bar_src.phiY (refBar i) (refBar i_b) (conjVec y)) = u_b
      rw [← (hrefBar.2.2.2.2.2.2.1 i i_b (conjVec y) hS_s).1]; exact hSame_y_b.2
    have hObar_c1 : Obar.cY (refBar i_b) k' u_b * Obar.cY (refBar i) (refBar i_b) y = Obar.cY (refBar i) k' y := by
      rw [← hObar_i_ib.2]
      exact hLObar.2.2 (refBar i) (refBar i_b) k' y hObar_i_ib.1 (hObar_i_ib.2.symm ▸ hObar_fb_in)
    have hObar_i_k' : y ∈ Obar.OY (refBar i) k' :=
      (hAObar.2.2.2.2.2.2.1 (refBar i) (refBar i_b) k' y hObar_i_ib.1 (hObar_i_ib.2.symm ▸ hObar_fb_in)).1
    have hObar_c2 : Obar.cY (refBar i) k' y * Obar.cY k (refBar i) u = Obar.cY k k' u := by
      have hku_eq : Obar.phiY k (refBar i) u = y := hku_same.2
      rw [← hku_eq]
      exact hLObar.2.2 k (refBar i) k' u hku_same.1 (hku_eq.symm ▸ hObar_i_k')
    have hCoc_orig : J_rev_orig.unit k' (ref j) v' * Obar.cY k k' u =
        O.cY (ref j) (ref j) (atlasCoord O.phiY (J_rev_orig.f (k, u)) (ref j)) * J_rev_orig.unit k (ref j) u :=
      (hJrevOrig.2.2.2.2.2.2.2.2.2.2.2.1 k k' (ref j) (ref j) u v' hu_src hk'_src
        (s34a1a2_atlas_symm hAObar hSame_k'_k) hSame_ku_f.1 (hMf_eq ▸ hMf_same.1)).1
    have hO_self2 : O.cY (ref j) (ref j) (atlasCoord O.phiY (J_rev_orig.f (k, u)) (ref j)) = 1 :=
      hLO.2.1 (ref j) _ ((hAO.2.1 (ref j) _).2 (hAO.2.2.2.2.1 _ _ hSame_ku_f.1))
    rw [hO_self2, one_mul] at hCoc_orig
    calc J_rev.unit i j y * Obar.cY k (refBar i) u
        = L.unit i (ref j) y * Obar.cY k (refBar i) u := by rw [hL_val]
      _ = (M.unit i_b (ref j) u_b * Rbar.cY i i_b y) * Obar.cY k (refBar i) u := by rw [← hGermU]; rfl
      _ = J_rev_orig.unit k' (ref j) v' *
            ((Obar.cY (refBar i_b) k' u_b * Obar.cY (refBar i) (refBar i_b) y) * Obar.cY k (refBar i) u) := by
          rw [hMu_eq, hFb_u, hRbar_c]; ring
      _ = J_rev_orig.unit k' (ref j) v' * Obar.cY k k' u := by rw [hObar_c1, hObar_c2]
      _ = J_rev_orig.unit k (ref j) u := hCoc_orig

/-! ### Section 3: Clause (1d) — Cross-Chart Phase-Map & Unit Cocycle -/

private lemma s34a1a2_f1PhaseToContact_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma s34a1a2_cross_chart_cocycle
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hS31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_v1)
    (hRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    {O O_bar_src : IndependentOperatorTuple ι}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {h_from₁ h_from₁_bar : CalibratedAffineHom (Fin n₁) ι}
    {h_from₂ h_from₂_bar : CalibratedAffineHom (Fin n₂) ι}
    {J_aff_orig_bar : CalibratedAffineHom ι ι}
    {J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_aff₂ J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hObar_src : IsIndependentOperatorObjectV2 (star Lam) O_bar_src)
    (hR₁ : IsIndependentOperatorObjectV2 Lam R₁)
    (hR₁_bar : IsIndependentOperatorObjectV2 (star Lam) R₁_bar)
    (hR₂ : IsIndependentOperatorObjectV2 Lam R₂)
    (hR₂_bar : IsIndependentOperatorObjectV2 (star Lam) R₂_bar)
    (href₁ : IsOpFiniteRefinementV2 O R₁ ref₁)
    (href₁_bar : IsOpFiniteRefinementV2 O_bar_src R₁_bar ref₁_bar)
    (href₂ : IsOpFiniteRefinementV2 O R₂ ref₂)
    (href₂_bar : IsOpFiniteRefinementV2 O_bar_src R₂_bar ref₂_bar)
    (hFrom₁ : IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine O) h_from₁)
    (hFrom₁_bar : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar) (opToCalibratedAffine O_bar_src) h_from₁_bar)
    (hFrom₂ : IsCalibratedAffineComparison (opToCalibratedAffine R₂) (opToCalibratedAffine O) h_from₂)
    (hFrom₂_bar : IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar) (opToCalibratedAffine O_bar_src) h_from₂_bar)
    (hJorigBar : IsCalibratedAffineComparison (opToCalibratedAffine O_bar_src)
      (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar)
    (hJaff₁ : IsCalibratedAffineComparison (opToCalibratedAffine R₁)
      (opToCalibratedAffine (conjOpTuple R₁_bar)) J_aff₁)
    (hJaff₁_bar : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar)
    (hJaff₂ : IsCalibratedAffineComparison (opToCalibratedAffine R₂)
      (opToCalibratedAffine (conjOpTuple R₂_bar)) J_aff₂)
    (hJaff₂_bar : IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₂)) J_aff₂_bar) :
    let Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
    let Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
    let Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
    let J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
    let J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
    ∃ (W₁ : Fin n₁ → Set P9Pt) (W₂ : Fin n₂ → Set P9Pt),
      (∀ j₁, IsOpen (W₁ j₁) ∧ W₁ j₁ ⊆ R₁.UY j₁) ∧
      (∀ j₂, IsOpen (W₂ j₂) ∧ W₂ j₂ ⊆ R₂.UY j₂) ∧
      (∀ ab1 ab2 z j₁, AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) j₁ →
        atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁ ∈ W₁ j₁) ∧
      (∀ ab1 ab2 z j₂, AtlasInChart R₂.OY (R₂.Q 0 ab1 ab2 z) j₂ →
        atlasCoord R₂.phiY (R₂.Q 0 ab1 ab2 z) j₂ ∈ W₂ j₂) ∧
      (∀ (i₁ j₁ : Fin n₁) (i₂ j₂ : Fin n₂) (y₁' : P9Pt),
        let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
        let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
        y₁' ∈ W₁ j₁ → y₁' ∈ O.OY b₁ b₂ →
        let y₂' := O.phiY b₁ b₂ y₁'
        y₂' ∈ W₂ j₂ →
        y₁' ∈ J_rev₁.Vtgt j₁ → y₂' ∈ J_rev₂.Vtgt j₂ →
        AtlasInChart Rbar₁.OY (J_rev₁.fInv (j₁, y₁')) i₁ →
        AtlasInChart Rbar₂.OY (J_rev₂.fInv (j₂, y₂')) i₂ →
        let y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, y₁')) i₁
        let y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂, y₂')) i₂
        AtlasSame Obar.OY Obar.phiY (a₁, y₁) (a₂, y₂) ∧
        y₁ ∈ Obar.OY a₁ a₂ ∧ Obar.phiY a₁ a₂ y₁ = y₂ ∧
        (y₁ ∈ J_rev₁.Vsrc i₁ → y₂ ∈ J_rev₂.Vsrc i₂ →
          J_rev₂.unit i₂ j₂ y₂ * Obar.cY a₁ a₂ y₁ = O.cY b₁ b₂ y₁' * J_rev₁.unit i₁ j₁ y₁ ∧
          ∀ t : ℂ, t ≠ 0 →
            f1ContactSymplect (Obar.phiY a₁ a₂) (Obar.cY a₁ a₂)
              (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ (f1ContactToPhase y₁' t)) =
            opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
              (f1ContactSymplect (O.phiY b₁ b₂) (O.cY b₁ b₂) (f1ContactToPhase y₁' t)))) := by
  dsimp only
  set Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
  set Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
  set Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
  set J_rev_orig : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_orig_bar
  set J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
  set J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
  have hObar : IsIndependentOperatorObjectV2 Lam Obar := by
    have := hConjOp.1 hObar_src; rwa [star_star] at this
  have hAO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLO : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hAObar : IsHoloAtlas 5 Obar.UY Obar.OY Obar.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLObar : IsHoloLineBundle Obar.UY Obar.OY Obar.phiY Obar.cY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hJrevOrig : IsCalibratedAffineComparison (opToCalibratedAffine Obar) (opToCalibratedAffine O) J_rev_orig := by
    have h1 := h57.2.2.2.2.2.2.1 ι ι (opToCalibratedAffine O_bar_src)
      (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar hJorigBar
    rw [h57.2.2.1 ι (opToCalibratedAffine O)] at h1; exact h1
  obtain ⟨W₁, hW₁_open, hW₁_cov, hW₁_eq⟩ :=
    s34a1a2_paired_jrev_matches_orig h57 hComp hConjOp hS31 hRig
      hO hObar_src hR₁ hR₁_bar href₁ href₁_bar hFrom₁ hFrom₁_bar hJorigBar hJaff₁ hJaff₁_bar
  obtain ⟨W₂, hW₂_open, hW₂_cov, hW₂_eq⟩ :=
    s34a1a2_paired_jrev_matches_orig h57 hComp hConjOp hS31 hRig
      hO hObar_src hR₂ hR₂_bar href₂ href₂_bar hFrom₂ hFrom₂_bar hJorigBar hJaff₂ hJaff₂_bar
  refine ⟨W₁, W₂, hW₁_open, hW₂_open, hW₁_cov, hW₂_cov, ?_⟩
  intro i₁ j₁ i₂ j₂ y₁' hy₁'W hy₁'O hy₂'W hy₁'tgt hy₂'tgt hi₁ hi₂
  set a₁ := ref₁_bar i₁; set a₂ := ref₂_bar i₂
  set b₁ := ref₁ j₁; set b₂ := ref₂ j₂
  set y₂' := O.phiY b₁ b₂ y₁'
  set y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, y₁')) i₁
  set y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂, y₂')) i₂
  have h1 := hW₁_eq i₁ j₁ y₁' hy₁'W hy₁'tgt hi₁
  have h2 := hW₂_eq i₂ j₂ y₂' hy₂'W hy₂'tgt hi₂
  have hInv1 := hJrevOrig.2.2.2.2.2.2.2.1 (a₁, y₁) (b₁, y₁') h1.1
  have hMap2' : AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev_orig.Vsrc J_rev_orig.f (a₂, y₂) (b₁, y₁') :=
    s34a1a2_atlasMapsTo_congr hAObar hAO (s34a1a2_atlas_refl hAObar
      (by rcases h2.1 with ⟨r, hr, _, _⟩; exact (hAObar.2.1 a₂ r.1).2 hr.1))
      (s34a1a2_atlas_symm hAO ⟨hy₁'O, rfl⟩) h2.1
  have hInv2 := hJrevOrig.2.2.2.2.2.2.2.1 (a₂, y₂) (b₁, y₁') hMap2'
  rcases hInv1 with ⟨r1, hr1_same, hr1_tgt, hr1_f⟩
  rcases hInv2 with ⟨r2, hr2_same, hr2_tgt, hr2_f⟩
  have hSame_y12 : AtlasSame Obar.OY Obar.phiY (a₁, y₁) (a₂, y₂) :=
    s34a1a2_atlas_trans hAObar (s34a1a2_atlas_symm hAObar hr1_f)
      (s34a1a2_atlas_trans hAObar
        (hJrevOrig.2.2.2.2.2.2.1.1 r1 r2 hr1_tgt hr2_tgt
          (s34a1a2_atlas_trans hAO (s34a1a2_atlas_symm hAO hr1_same) hr2_same)) hr2_f)
  refine ⟨hSame_y12, hSame_y12.1, hSame_y12.2, fun hy₁_src hy₂_src => ?_⟩
  rcases h1.1 with ⟨⟨k, u⟩, ha₁k, hu_src, _⟩
  have hku1 : AtlasSame Obar.OY Obar.phiY (k, u) (a₁, y₁) := s34a1a2_atlas_symm hAObar ha₁k
  have hku2 : AtlasSame Obar.OY Obar.phiY (k, u) (a₂, y₂) := s34a1a2_atlas_trans hAObar hku1 hSame_y12
  have hU1 := h1.2 hy₁_src k u hu_src hku1
  have hU2 := h2.2 hy₂_src k u hu_src hku2
  have hCoc_orig : J_rev_orig.unit k b₂ u * Obar.cY k k u =
      O.cY b₁ b₂ (atlasCoord O.phiY (J_rev_orig.f (k, u)) b₁) * J_rev_orig.unit k b₁ u :=
    (hJrevOrig.2.2.2.2.2.2.2.2.2.2.2.1 k k b₁ b₂ u u hu_src hu_src
      (s34a1a2_atlas_refl hAObar ((hJrevOrig.2.2.2.1.1 k).2 hu_src)) hU1.1 hU2.1).1
  rw [hLObar.2.1 k u ((hJrevOrig.2.2.2.1.1 k).2 hu_src), mul_one, hU1.2.1] at hCoc_orig
  have hObar_coc : Obar.cY a₁ a₂ y₁ * Obar.cY k a₁ u = Obar.cY k a₂ u := by
    have hEq_y1 : Obar.phiY k a₁ u = y₁ := hku1.2
    rw [← hEq_y1]; exact hLObar.2.2 k a₁ a₂ u hku1.1 (hEq_y1.symm ▸ hSame_y12.1)
  have hc_ka1_ne : Obar.cY k a₁ u ≠ 0 := s34a1a2_c_ne_zero hAObar hLObar hku1.1
  have hUnitCoc : J_rev₂.unit i₂ j₂ y₂ * Obar.cY a₁ a₂ y₁ = O.cY b₁ b₂ y₁' * J_rev₁.unit i₁ j₁ y₁ := by
    apply mul_right_cancel₀ hc_ka1_ne
    calc (J_rev₂.unit i₂ j₂ y₂ * Obar.cY a₁ a₂ y₁) * Obar.cY k a₁ u
        = J_rev₂.unit i₂ j₂ y₂ * (Obar.cY a₁ a₂ y₁ * Obar.cY k a₁ u) := by ring
      _ = J_rev₂.unit i₂ j₂ y₂ * Obar.cY k a₂ u := by rw [hObar_coc]
      _ = J_rev_orig.unit k b₂ u := hU2.2.2
      _ = O.cY b₁ b₂ y₁' * J_rev_orig.unit k b₁ u := hCoc_orig
      _ = O.cY b₁ b₂ y₁' * (J_rev₁.unit i₁ j₁ y₁ * Obar.cY k a₁ u) := by rw [hU1.2.2]
      _ = (O.cY b₁ b₂ y₁' * J_rev₁.unit i₁ j₁ y₁) * Obar.cY k a₁ u := by ring
  refine ⟨hUnitCoc, fun t ht => ?_⟩
  have hJ1_ne : J_rev₁.unit i₁ j₁ y₁ ≠ 0 := by
    have hJrev1 : IsCalibratedAffineComparison (opToCalibratedAffine Rbar₁)
        (opToCalibratedAffine R₁) J_rev₁ := by
      have h := h57.2.2.2.2.2.2.1 (Fin n₁) (Fin n₁) (opToCalibratedAffine R₁_bar)
        (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar hJaff₁_bar
      rw [h57.2.2.1 (Fin n₁) (opToCalibratedAffine R₁)] at h; exact h
    have hAR1 : IsHoloAtlas 5 R₁.UY R₁.OY R₁.phiY := hR₁.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hFwd1 := hJrev1.2.2.2.2.2.2.2.2.1 (i₁, y₁) (j₁, y₁')
      ⟨(j₁, y₁'), s34a1a2_atlas_refl hAR1 ((hJrev1.2.2.2.2.1.1 j₁).2 hy₁'tgt), hy₁'tgt, ⟨hi₁, rfl⟩⟩
    rcases hFwd1 with ⟨r, hr_s, hr_src, hr_f⟩
    have hIn_j1 : AtlasInChart R₁.OY (J_rev₁.f (i₁, y₁)) j₁ :=
      (s34a1a2_atlas_trans hAR1
        (hJrev1.2.2.2.2.2.1.1 (i₁, y₁) r hy₁_src hr_src hr_s) hr_f).1
    exact (hJrev1.2.2.2.2.2.2.2.2.2.2.1 i₁ y₁ j₁ hy₁_src hIn_j1).1
  have hOb_ne : Obar.cY a₁ a₂ y₁ ≠ 0 := s34a1a2_c_ne_zero hAObar hLObar hSame_y12.1
  have hO_ne : O.cY b₁ b₂ y₁' ≠ 0 := s34a1a2_c_ne_zero hAO hLO hy₁'O
  have hP1 : opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ (f1ContactToPhase y₁' t) =
      f1ContactToPhase y₁ (J_rev₁.unit i₁ j₁ y₁ * t) := by
    dsimp only [opCompPhaseMap]
    rw [s34a1a2_f1PhaseToContact_c2p y₁' ht]; rfl
  have hP2 : f1ContactSymplect (O.phiY b₁ b₂) (O.cY b₁ b₂) (f1ContactToPhase y₁' t) =
      f1ContactToPhase y₂' ((O.cY b₁ b₂ y₁')⁻¹ * t) := by
    dsimp only [f1ContactSymplect]
    rw [s34a1a2_f1PhaseToContact_c2p y₁' ht]; rfl
  rw [hP1, hP2]
  dsimp only [f1ContactSymplect, opCompPhaseMap]
  rw [s34a1a2_f1PhaseToContact_c2p y₁ (mul_ne_zero hJ1_ne ht),
      s34a1a2_f1PhaseToContact_c2p y₂' (mul_ne_zero (inv_ne_zero hO_ne) ht)]
  change f1ContactToPhase (Obar.phiY a₁ a₂ y₁) ((Obar.cY a₁ a₂ y₁)⁻¹ * (J_rev₁.unit i₁ j₁ y₁ * t)) =
    f1ContactToPhase y₂ (J_rev₂.unit i₂ j₂ y₂ * ((O.cY b₁ b₂ y₁')⁻¹ * t))
  rw [hSame_y12.2]
  congr 1
  apply mul_left_cancel₀ hOb_ne
  apply mul_right_cancel₀ hO_ne
  calc Obar.cY a₁ a₂ y₁ * ((Obar.cY a₁ a₂ y₁)⁻¹ * (J_rev₁.unit i₁ j₁ y₁ * t)) * O.cY b₁ b₂ y₁'
      = (O.cY b₁ b₂ y₁' * J_rev₁.unit i₁ j₁ y₁) * t := by rw [mul_inv_cancel_left₀ hOb_ne]; ring
    _ = (J_rev₂.unit i₂ j₂ y₂ * Obar.cY a₁ a₂ y₁) * t := by rw [← hUnitCoc]
    _ = Obar.cY a₁ a₂ y₁ * (J_rev₂.unit i₂ j₂ y₂ * ((O.cY b₁ b₂ y₁')⁻¹ * t)) * O.cY b₁ b₂ y₁' := by
        rw [show Obar.cY a₁ a₂ y₁ * (J_rev₂.unit i₂ j₂ y₂ * ((O.cY b₁ b₂ y₁')⁻¹ * t)) * O.cY b₁ b₂ y₁' =
          Obar.cY a₁ a₂ y₁ * J_rev₂.unit i₂ j₂ y₂ * t * ((O.cY b₁ b₂ y₁')⁻¹ * O.cY b₁ b₂ y₁') by ring,
          inv_mul_cancel₀ hO_ne]; ring

/-! ### Section 4: Top-Level Theorem Assembly -/

theorem S_h_4c2d_lorentz_family_paired_jrev_cocycle_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hS31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_v1)
    (hRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1) :
    T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1 :=
  ⟨fun hO hOb hR hRb href hrefb hF hFb hJo hJa hJab =>
     s34a1a2_paired_jrev_matches_orig h57 hComp hConjOp hS31 hRig
       hO hOb hR hRb href hrefb hF hFb hJo hJa hJab,
   fun hO hOb hR1 hR1b hR2 hR2b hr1 hr1b hr2 hr2b hF1 hF1b hF2 hF2b hJo hJa1 hJa1b hJa2 hJa2b =>
     s34a1a2_cross_chart_cocycle h57 hComp hConjOp hS31 hRig
       hO hOb hR1 hR1b hR2 hR2b hr1 hr1b hr2 hr2b hF1 hF1b hF2 hF2b hJo hJa1 hJa1b hJa2 hJa2b⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
