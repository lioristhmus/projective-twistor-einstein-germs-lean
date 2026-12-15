module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_b3_scalar_one_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_gluing_mod_v1

/-!
# Proof of S3.4a1m2 (`S_h_4c2d_lorentz_family_gluing_mod_v1_v1`)

Thin assembly proving `T_h_4c2d_lorentz_family_gluing_mod_v1` by combining:
- S3.4a1a2 (`T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1`) for the sky-covering `J_rev`
  contact-multiplier and phase-space cocycles;
- S3.4a1m2a (`T_h_4c2d_lorentz_family_mod_unitary_reduction_v1`) for the unitary factorization,
  `End(ℳ_0) = ℂ` reduction to a constant scalar `c : ℂ`, and `c = 1` descent;
- S3.4a1m2b (`T_h_4c2d_lorentz_family_b3_scalar_one_v1`) for `c = 1` from B3 root-atlas anchoring;
- Diagonal specialization (`a₁ = a₂`, `b₁ = b₂`) via `O.tauMod 0 a a v = v`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Minimal Sky & Atlas Helpers -/

private lemma s34a1m2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun l => by fin_cases l <;> rfl

private lemma s34a1m2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34a1m2_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  ext <;> simp [p1p1Coord, p1FactorCoord]

private lemma s34a1m2_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  constructor
  · rcases h.1 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact Or.inl ⟨rfl, hz.symm⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hz, by rw [hinv, inv_inv]⟩
  · rcases h.2 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact Or.inl ⟨rfl, hz.symm⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hz, by rw [hinv, inv_inv]⟩

private lemma s34a1m2_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have h1 : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t := by
    intro x y w u v t hxy hyw
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne1, hu, hv⟩
    · exact hyw
    · rcases hyw with ⟨rfl, rfl⟩ | ⟨hne2, _, ht⟩
      · exact Or.inr ⟨hne1, hu, hv⟩
      · have hxw : x = w := by cases x <;> cases y <;> cases w <;> simp_all
        exact Or.inl ⟨hxw, by rw [ht, hv, inv_inv]⟩
  exact ⟨h1 h12.1 h23.1, h1 h12.2 h23.2⟩

private lemma s34a1m2_p1p1Same_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' := by
  have hf : ∀ {a b : Bool} {u v : ℂ}, P1Same a u b v → (a ≠ b → u ≠ 0) ∧ p1FactorCoord a b u = v := by
    intro a b u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact ⟨fun h => absurd rfl h, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu, by simp only [p1FactorCoord, hne, ↓reduceIte, hinv]⟩
  exact ⟨(hf h.1).1, (hf h.2).1, Prod.ext (hf h.1).2 (hf h.2).2⟩

private lemma s34a1m2_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34a1m2_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34a1m2_parent_cast {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    {J1 J2 : CalibratedAffineHom ι κ} (hJ : J1 = J2)
    (P : H4FinitePhysicalParentV1 O1 O2 J1 kOp) :
    let P' : H4FinitePhysicalParentV1 O1 O2 J2 kOp :=
      Eq.rec (motive := fun J _ => H4FinitePhysicalParentV1 O1 O2 J kOp) P hJ
    P'.i = P.i ∧ P'.j = P.j ∧ P'.source = P.source ∧ P'.target = P.target ∧ P'.angle = P.angle := by
  subst hJ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Section 2: Top-Level Cross-Chart & Diagonal Assembly -/

theorem S_h_4c2d_lorentz_family_gluing_mod_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hRed : T_h_4c2d_lorentz_family_mod_unitary_reduction_v1)
    (hScal1 : T_h_4c2d_lorentz_family_b3_scalar_one_v1) :
    T_h_4c2d_lorentz_family_gluing_mod_v1 := by
  intro k ι α _ Lam O p ret A_orig J_aff_orig_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
    chartSwap₁ chartSwap₂ R₁ R₁_bar R₂ R₂_bar h_from₁ h_from₁_bar h_from₂ h_from₂_bar
    J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar JOp₁ JOp₂ jMod₁ jMod₂ comp₁ comp₂
    K_ep1 K_epBar1 K_ep2 K_epBar2 γ₁ γBar₁ γ₂ γBar₂ _ _ _ _ C₁ Cbar₁ C₂ Cbar₂
    old₁ oldBar₁ old₂ oldBar₂ i₁ i₂ W_gl P
  dsimp only
  intro hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
    hFrom1 hFrom1b hFrom2 hFrom2b hJorigBar hJaff1 hJaff1b hJaff2 hJaff2b
    hKeep1 hKeepBar1 hStd1 hStdBar1 hOld1 hSame1 hLine1 hOldBar1 hReadBar1
    hComp1_aff _hComp1_spin hComp1_kF hComp1_fn
    hKeep2 hKeepBar2 hStd2 hStdBar2 hOld2 hSame2 hLine2 hOldBar2 hReadBar2
    hComp2_aff _hComp2_spin hComp2_kF hComp2_fn
    hWg_o hWg_c hWg_sec hP_u hWg_dtgt hWg_oop hWg_map2 hWg_map1 hP_eq
  let pbar := h4ConjParamV1 p
  let O_p := O p.1 p.2
  let O_pbar := O pbar.1 pbar.2
  let Obar_p := conjOpTuple O_pbar
  let Rbar₁ := conjOpTuple R₁_bar
  let Rbar₂ := conjOpTuple R₂_bar
  let J_rev₁ := conjCalibratedAffineHom J_aff₁_bar
  let J_rev₂ := conjCalibratedAffineHom J_aff₂_bar
  let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
  let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
  let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
  have hObar : IsIndependentOperatorObjectV2 Lam Obar_p := by
    have h := hConjOp.1 hOpb; rwa [star_star] at h
  have hRbar1 : IsIndependentOperatorObjectV2 Lam Rbar₁ := by
    have h := hConjOp.1 hR1b; rwa [star_star] at h
  have hRbar2 : IsIndependentOperatorObjectV2 Lam Rbar₂ := by
    have h := hConjOp.1 hR2b; rwa [star_star] at h
  have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun _ => by simp [LorentzWavePair.sigma]
  have hBase1 : J_rev₁.base 0 = 0 := by
    dsimp only [J_rev₁, conjCalibratedAffineHom, conjBaseMap]; rw [hSig0, hJaff1b.2.1, hSig0]
  have hBase2 : J_rev₂.base 0 = 0 := by
    dsimp only [J_rev₂, conjCalibratedAffineHom, conjBaseMap]; rw [hSig0, hJaff2b.2.1, hSig0]
  have hComp1 := hComp1_fn (congrArg (·.base 0) hComp1_aff)
  have hComp2 := hComp2_fn (congrArg (·.base 0) hComp2_aff)
  obtain ⟨cover₁, hCov1_sky, hCov1_glued⟩ := hComp1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨cover₂, hCov2_sky, hCov2_glued⟩ := hComp2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨W1_aff, W2_aff, _, _, hW1_sky, hW2_sky, hCoc12⟩ :=
    hJrevCoc.2 hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
      hFrom1 hFrom1b hFrom2 hFrom2b hJorigBar hJaff1 hJaff1b hJaff2 hJaff2b
  have hAO : IsHoloAtlas 5 O_p.UY O_p.OY O_p.phiY := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAObar : IsHoloAtlas 5 Obar_p.UY Obar_p.OY Obar_p.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR1 : IsHoloAtlas 5 R₁.UY R₁.OY R₁.phiY := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR2 : IsHoloAtlas 5 R₂.UY R₂.OY R₂.phiY := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARbar1 : IsHoloAtlas 5 Rbar₁.UY Rbar₁.OY Rbar₁.phiY := hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARbar2 : IsHoloAtlas 5 Rbar₂.UY Rbar₂.OY Rbar₂.phiY := hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSkyObar := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyR1 := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyR2 := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hQ1_0 := href1.2.2.2.2.1.self_of_nhds
  have hQ2_0 := href2.2.2.2.2.1.self_of_nhds
  have hQ1b_0 := href1b.2.2.2.2.1.self_of_nhds
  have hQ2b_0 := href2b.2.2.2.2.1.self_of_nhds
  have hJrev1_comp : IsCalibratedAffineComparison (opToCalibratedAffine Rbar₁) (opToCalibratedAffine R₁) J_rev₁ := by
    have h1 := h57.2.2.2.2.2.2.1 (Fin n₁) (Fin n₁) (opToCalibratedAffine R₁_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar hJaff1b
    rw [h57.2.2.1 (Fin n₁) (opToCalibratedAffine R₁)] at h1; exact h1
  have hJrev2_comp : IsCalibratedAffineComparison (opToCalibratedAffine Rbar₂) (opToCalibratedAffine R₂) J_rev₂ := by
    have h1 := h57.2.2.2.2.2.2.1 (Fin n₂) (Fin n₂) (opToCalibratedAffine R₂_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₂)) J_aff₂_bar hJaff2b
    rw [h57.2.2.1 (Fin n₂) (opToCalibratedAffine R₂)] at h1; exact h1
  have hSkyCross : ∀ (a b : Fin n₁) (c e : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) b → AtlasInChart R₂.OY (R₂.Q 0 ab1 ab2 z) e →
      let y₁' := atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) b
      let y₂' := atlasCoord R₂.phiY (R₂.Q 0 ab1 ab2 z) e
      AtlasInChart Rbar₁.OY (J_rev₁.fInv (b, y₁')) a → AtlasInChart Rbar₂.OY (J_rev₂.fInv (e, y₂')) c →
      let y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (b, y₁')) a
      let y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (e, y₂')) c
      AtlasSame Obar_p.OY Obar_p.phiY (ref₁_bar a, y₁) (ref₂_bar c, y₂) ∧
      ∀ t : ℂ, t ≠ 0 →
        f1ContactSymplect (Obar_p.phiY (ref₁_bar a) (ref₂_bar c)) (Obar_p.cY (ref₁_bar a) (ref₂_bar c))
          (opCompPhaseMap Rbar₁ J_rev₁ a b (f1ContactToPhase y₁' t)) =
        opCompPhaseMap Rbar₂ J_rev₂ c e
          (f1ContactSymplect (O_p.phiY (ref₁ b) (ref₂ e)) (O_p.cY (ref₁ b) (ref₂ e)) (f1ContactToPhase y₁' t)) := by
    intro a b c e ab1 ab2 z hb he y₁' y₂' ha hc y₁ y₂
    have hS1 := ((hQ1_0 ab1 ab2 z).2 b hb).1
    have hS2 := ((hQ2_0 ab1 ab2 z).2 e he).1
    have hS12 := s34a1m2_atlas_trans hAO hS1 (s34a1m2_atlas_symm hAO hS2)
    have hVtgt1 : y₁' ∈ J_rev₁.Vtgt b := by
      have h := (hComp1.2.2.2.1 ab1 ab2 z b (by rw [hComp1_aff, hBase1]; exact hb)).1
      rwa [hComp1_aff, hBase1] at h
    have hVtgt2 : y₂' ∈ J_rev₂.Vtgt e := by
      have h := (hComp2.2.2.2.1 ab1 ab2 z e (by rw [hComp2_aff, hBase2]; exact he)).1
      rwa [hComp2_aff, hBase2] at h
    have hC := hCoc12 a b c e y₁' (hW1_sky ab1 ab2 z b hb) hS12.1 (hS12.2.symm ▸ hW2_sky ab1 ab2 z e he)
      hVtgt1 (hS12.2.symm ▸ hVtgt2) ha (hS12.2.symm ▸ hc)
    have hQ_src1 : ∃ ab1' ab2' z', AtlasSame Rbar₁.OY Rbar₁.phiY (a, y₁) (Rbar₁.Q 0 ab1' ab2' z') := by
      obtain ⟨W, _, q_t, hP, hq_W⟩ := hCov1_sky ab1 ab2 z
      have hSpec := W.P.spec.2.2.2.2.2.2.2.1 ![q_t.1, q_t.2] (W.in_parent hq_W)
      have hBase1' : comp₁.affHom.base 0 = 0 := by rw [hComp1_aff, hBase1]
      have hVs1 : comp₁.affHom.Vsrc = J_rev₁.Vsrc := congrArg (·.Vsrc) hComp1_aff
      have hF1 : comp₁.affHom.f = J_rev₁.f := congrArg (·.f) hComp1_aff
      have hMap : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch W.P.i).1 (Rbar₁.modPatch W.P.i).2 (W.P.angle ![q_t.1, q_t.2] 0, W.P.angle ![q_t.1, q_t.2] 1))
          (R₁.Q 0 (R₁.modPatch W.P.j).1 (R₁.modPatch W.P.j).2 (q_t.1, q_t.2)) := by
        have h := hSpec.2.2; rw [hVs1, hF1] at h
        exact (congrArg (fun x => AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f _ (R₁.Q x _ _ _)) hBase1').mp h
      have hM := hJrev1_comp.2.2.2.2.2.2.2.1 _ _ hMap
      rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
      have hQsame := hSkyR1.1 _ _ _ _ _ _ hP
      exact ⟨(Rbar₁.modPatch W.P.i).1, (Rbar₁.modPatch W.P.i).2,
        ((W.P.angle ![q_t.1, q_t.2]) 0, (W.P.angle ![q_t.1, q_t.2]) 1),
        s34a1m2_atlas_trans hARbar1 (s34a1m2_atlas_symm hARbar1 ⟨ha, rfl⟩)
          (s34a1m2_atlas_trans hARbar1
            (hJrev1_comp.2.2.2.2.2.2.1.1 (b, y₁') (k, u) hVtgt1 hu_t
              (s34a1m2_atlas_trans hAR1 (s34a1m2_atlas_symm hAR1 ⟨hb, rfl⟩)
                (s34a1m2_atlas_trans hAR1 hQsame hk_s)))
            hk_f)⟩
    obtain ⟨ab1', ab2', z', hSa1⟩ := hQ_src1
    have hy1_Vsrc : y₁ ∈ J_rev₁.Vsrc a := by
      have hIn := s34a1m2_atlas_symm hARbar1 hSa1
      have hV := hComp1.2.2.1 ab1' ab2' z' a hIn.1
      rw [hComp1_aff] at hV; dsimp only [atlasCoord] at hIn hV ⊢; rwa [hIn.2] at hV
    have hQ_src2 : ∃ ab1'' ab2'' z'', AtlasSame Rbar₂.OY Rbar₂.phiY (c, y₂) (Rbar₂.Q 0 ab1'' ab2'' z'') := by
      obtain ⟨W, _, q_t, hP, hq_W⟩ := hCov2_sky ab1 ab2 z
      have hSpec := W.P.spec.2.2.2.2.2.2.2.1 ![q_t.1, q_t.2] (W.in_parent hq_W)
      have hBase2' : comp₂.affHom.base 0 = 0 := by rw [hComp2_aff, hBase2]
      have hVs2 : comp₂.affHom.Vsrc = J_rev₂.Vsrc := congrArg (·.Vsrc) hComp2_aff
      have hF2 : comp₂.affHom.f = J_rev₂.f := congrArg (·.f) hComp2_aff
      have hMap : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
          (Rbar₂.Q 0 (Rbar₂.modPatch W.P.i).1 (Rbar₂.modPatch W.P.i).2 (W.P.angle ![q_t.1, q_t.2] 0, W.P.angle ![q_t.1, q_t.2] 1))
          (R₂.Q 0 (R₂.modPatch W.P.j).1 (R₂.modPatch W.P.j).2 (q_t.1, q_t.2)) := by
        have h := hSpec.2.2; rw [hVs2, hF2] at h
        exact (congrArg (fun x => AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f _ (R₂.Q x _ _ _)) hBase2').mp h
      have hM := hJrev2_comp.2.2.2.2.2.2.2.1 _ _ hMap
      rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
      have hQsame := hSkyR2.1 _ _ _ _ _ _ hP
      exact ⟨(Rbar₂.modPatch W.P.i).1, (Rbar₂.modPatch W.P.i).2,
        ((W.P.angle ![q_t.1, q_t.2]) 0, (W.P.angle ![q_t.1, q_t.2]) 1),
        s34a1m2_atlas_trans hARbar2 (s34a1m2_atlas_symm hARbar2 ⟨hc, rfl⟩)
          (s34a1m2_atlas_trans hARbar2
            (hJrev2_comp.2.2.2.2.2.2.1.1 (e, y₂') (k, u) hVtgt2 hu_t
              (s34a1m2_atlas_trans hAR2 (s34a1m2_atlas_symm hAR2 ⟨he, rfl⟩)
                (s34a1m2_atlas_trans hAR2 hQsame hk_s)))
            hk_f)⟩
    obtain ⟨ab1'', ab2'', z'', hSa2⟩ := hQ_src2
    have hy2_Vsrc : y₂ ∈ J_rev₂.Vsrc c := by
      have hIn := s34a1m2_atlas_symm hARbar2 hSa2
      have hV := hComp2.2.2.1 ab1'' ab2'' z'' c hIn.1
      rw [hComp2_aff] at hV; dsimp only [atlasCoord] at hIn hV ⊢; rwa [hIn.2] at hV
    have hS12_eq : (O p.1 p.2).phiY (ref₁ b) (ref₂ e) y₁' = y₂' := hS12.2
    exact ⟨by dsimp only [Obar_p, O_pbar, O_p, pbar, Rbar₁, Rbar₂, J_rev₁, J_rev₂, y₁, y₂]; simpa only [hS12_eq] using hC.1,
      (hC.2.2.2 hy1_Vsrc (by dsimp only [Obar_p, O_pbar, O_p, pbar, Rbar₂, J_rev₂, y₂] at hy2_Vsrc; simpa only [hS12_eq] using hy2_Vsrc)).2⟩
  -- Prove Conclusion (1): cross-chart module gluing.
  have hCross : ∀ W_src W_tgt,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∩ opModDomOv Obar_p 0 a₂ a₁ →
      IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      W_tgt ⊆ opCompModDtgtV2 Rbar₁ R₁ J_rev₁ i₁ j₁ ∩ opModDomOv O_p 0 b₁ b₂ →
      (∀ pt' ∈ W_tgt,
        f1ContactToPhase (atlasCoord O_p.phiY
          (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt'.1) b₁) pt'.2 ∈ W_gl ∧
        (p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₂) pt'.1, pt'.2) ∈
          opCompModDtgtV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∧
        ∀ q1 : ℂ × ℂ,
          AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
            (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1)
            (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 pt'.1) →
          (p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v))
          (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))) := by
    intro W_src W_tgt hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps d v hv k pt₀ hpt₀
    obtain ⟨W₁, hW1_mem, q_t1, hP_t1, hq1_W⟩ :=
      hCov1_sky (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1
    obtain ⟨W₂, hW2_mem, q_t2, hP_t2, hq2_W⟩ :=
      hCov2_sky (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1
    let P₁' : H4FinitePhysicalParentV1 Rbar₁ R₁ J_rev₁ comp₁.kOp :=
      Eq.rec (motive := fun J _ => H4FinitePhysicalParentV1 Rbar₁ R₁ J comp₁.kOp) W₁.P hComp1_aff
    let P₂' : H4FinitePhysicalParentV1 Rbar₂ R₂ J_rev₂ comp₂.kOp :=
      Eq.rec (motive := fun J _ => H4FinitePhysicalParentV1 Rbar₂ R₂ J comp₂.kOp) W₂.P hComp2_aff
    have hCast1 := s34a1m2_parent_cast hComp1_aff W₁.P
    have hCast2 := s34a1m2_parent_cast hComp2_aff W₂.P
    -- Call `s3-4a1m2a` (`hRed`) to obtain `(V_t', U_s', U_t', U₁, U₂, c)` + `c = 1` descent!
    obtain ⟨V_t', U_s', U_t', U₁, U₂, c, hVt'_o, hq1_Vt', _, hVs'_o, hVs'_sub, _, _, _,
      hLift_Ut', hU1_an, hU1_fu, hU2_an, hU2_fu, hEq_c, hDesc⟩ :=
      hRed O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
        R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ jMod₁ jMod₂ comp₁ comp₂
        P₁' P₂' i₁ i₂ W_gl P W_src W_tgt pt₀ q_t1 q_t2 d v
        hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
        hComp1_aff hBase1 hComp1_kF hJrev1_comp
        (fun a b z i h => by simpa only [hComp1_aff] using hComp1.2.2.1 a b z i h)
        (fun a b z j h => by
          have h' := hComp1.2.2.2.1 a b z j (by rw [hComp1_aff, hBase1]; exact h)
          rwa [hComp1_aff, hBase1] at h')
        (fun i j => by simpa only [hComp1_aff] using hComp1.2.2.2.2.1 i j)
        (fun i1 i2 j1 j2 => by
          have h := hComp1.2.2.2.2.2.1 i1 i2 j1 j2; rw [hComp1_aff] at h
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun i j => by
          have h := hComp1.2.2.2.2.2.2.2.1 i j; rw [hComp1_aff, hBase1] at h
          exact ⟨h.1, by obtain ⟨inv, hinv⟩ := h.2.1; exact ⟨inv, fun Ws Wt hP =>
            have hi := hinv Ws Wt hP; ⟨hi.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2⟩⟩, h.2.2⟩)
        (fun i1 i2 j1 j2 Ws Wov a b c' d' e => by
          have h := hComp1.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 Ws Wov; rw [hComp1_aff, hBase1] at h
          exact h a b c' d' e)
        hComp2_aff hBase2 hComp2_kF hJrev2_comp
        (fun a b z i h => by simpa only [hComp2_aff] using hComp2.2.2.1 a b z i h)
        (fun a b z j h => by
          have h' := hComp2.2.2.2.1 a b z j (by rw [hComp2_aff, hBase2]; exact h)
          rwa [hComp2_aff, hBase2] at h')
        (fun i j => by simpa only [hComp2_aff] using hComp2.2.2.2.2.1 i j)
        (fun i1 i2 j1 j2 => by
          have h := hComp2.2.2.2.2.2.1 i1 i2 j1 j2; rw [hComp2_aff] at h
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun i j => by
          have h := hComp2.2.2.2.2.2.2.2.1 i j; rw [hComp2_aff, hBase2] at h
          exact ⟨h.1, h.2.2⟩)
        (fun i1 i2 j1 j2 Ws Wov a b c' d' e => by
          have h := hComp2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 Ws Wov; rw [hComp2_aff, hBase2] at h
          exact h a b c' d' e)
        hWg_o hWg_c hWg_sec hP_u hWg_dtgt hWg_oop hWg_map2 hWg_map1 hP_eq
        hSkyCross hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps hpt₀
        (by rw [hCast1.2.1]; exact hP_t1) (by rw [hCast1.2.2.2.1]; exact W₁.in_parent hq1_W)
        (by rw [hCast2.2.1]; exact hP_t2) (by rw [hCast2.2.2.2.1]; exact W₂.in_parent hq2_W) hv
    rw [hCast1.2.2.2.2] at hVs'_o hVs'_sub hEq_c
    rw [hCast1.2.2.1] at hVs'_sub
    rw [hCast1.2.1] at hLift_Ut' hEq_c
    rw [hCast1.1, hCast2.1, hCast2.2.1] at hEq_c
    -- Build `hJrevCoc_pt` at `(q_t1, q_t2)` from `hCoc12` (`s3-4a1a2` Clause 1d) and `W₁.P.spec`, `W₂.P.spec`.
    have hP12 : P1P1Same (R₁.modPatch W₁.P.j).1 (R₁.modPatch W₁.P.j).2 q_t1
        (R₂.modPatch W₂.P.j).1 (R₂.modPatch W₂.P.j).2 q_t2 :=
      s34a1m2_p1p1Same_trans (s34a1m2_p1p1Same_symm hP_t1) hP_t2
    have hJrevCoc_pt :
        (let y₁' := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch (ref₁ W₁.P.j)).1 (O_p.modPatch (ref₁ W₁.P.j)).2 q_t1) (ref₁ W₁.P.j)
         let y₁ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar W₁.P.i)).1 (Obar_p.modPatch (ref₁_bar W₁.P.i)).2
           (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1)) (ref₁_bar W₁.P.i)
         let y₂ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar W₂.P.i)).1 (Obar_p.modPatch (ref₂_bar W₂.P.i)).2
           (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)) (ref₂_bar W₂.P.i)
         y₁' ∈ O_p.OY (ref₁ W₁.P.j) (ref₂ W₂.P.j) ∧
         y₁ ∈ Obar_p.OY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) ∧
         Obar_p.phiY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) y₁ = y₂ ∧
         P1P1Same (Obar_p.modPatch (ref₂_bar W₂.P.i)).1 (Obar_p.modPatch (ref₂_bar W₂.P.i)).2
           (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)
           (Obar_p.modPatch (ref₁_bar W₁.P.i)).1 (Obar_p.modPatch (ref₁_bar W₁.P.i)).2
           (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1) ∧
         J_rev₂.unit W₂.P.i W₂.P.j y₂ * Obar_p.cY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) y₁ =
           O_p.cY (ref₁ W₁.P.j) (ref₂ W₂.P.j) y₁' * J_rev₁.unit W₁.P.i W₁.P.j y₁ ∧
         J_rev₁.unit W₁.P.i W₁.P.j y₁ ≠ 0 ∧
         J_rev₂.unit W₂.P.i W₂.P.j y₂ ≠ 0 ∧
         atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch W₁.P.i).1
           (Rbar₁.modPatch W₁.P.i).2 (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1)) W₁.P.i = y₁ ∧
         atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch W₂.P.i).1
           (Rbar₂.modPatch W₂.P.i).2 (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)) W₂.P.i = y₂) := by
      let i₁' := W₁.P.i; let j₁' := W₁.P.j; let i₂' := W₂.P.i; let j₂' := W₂.P.j
      let q₁ : H3ModQ := ![q_t1.1, q_t1.2]; let q₂ : H3ModQ := ![q_t2.1, q_t2.2]
      let qs₁ := W₁.P.angle q₁; let qs₂ := W₂.P.angle q₂
      have hSpec1 := W₁.P.spec.2.2.2.2.2.2.2.1 q₁ (W₁.in_parent hq1_W)
      have hSpec2 := W₂.P.spec.2.2.2.2.2.2.2.1 q₂ (W₂.in_parent hq2_W)
      have hBase1' : comp₁.affHom.base 0 = 0 := by rw [hComp1_aff, hBase1]
      have hBase2' : comp₂.affHom.base 0 = 0 := by rw [hComp2_aff, hBase2]
      have hVs1 : comp₁.affHom.Vsrc = J_rev₁.Vsrc := congrArg (·.Vsrc) hComp1_aff
      have hF1 : comp₁.affHom.f = J_rev₁.f := congrArg (·.f) hComp1_aff
      have hVs2 : comp₂.affHom.Vsrc = J_rev₂.Vsrc := congrArg (·.Vsrc) hComp2_aff
      have hF2 : comp₂.affHom.f = J_rev₂.f := congrArg (·.f) hComp2_aff
      have hMap1_pt : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1))
          (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) := by
        have h := hSpec1.2.2; rw [hVs1, hF1] at h
        exact (congrArg (fun x => AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f _ (R₁.Q x _ _ _)) hBase1').mp h
      have hMap2_pt : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
          (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1))
          (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2) := by
        have h := hSpec2.2.2; rw [hVs2, hF2] at h
        exact (congrArg (fun x => AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f _ (R₂.Q x _ _ _)) hBase2').mp h
      have hIn1_R1 : AtlasInChart R₁.OY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) j₁' := by
        have hdom : (q_t1, (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar₁ R₁ comp₁.affHom 0 i₁' j₁' :=
          W₁.P.spec.2.2.2.2.1 ⟨W₁.in_parent hq1_W, one_ne_zero⟩
        have h := hdom.1.2.1; rwa [hBase1'] at h
      have hIn2_R2 : AtlasInChart R₂.OY (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2) j₂' := by
        have hdom : (q_t2, (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar₂ R₂ comp₂.affHom 0 i₂' j₂' :=
          W₂.P.spec.2.2.2.2.1 ⟨W₂.in_parent hq2_W, one_ne_zero⟩
        have h := hdom.1.2.1; rwa [hBase2'] at h
      have hIn1_Rb1 : AtlasInChart Rbar₁.OY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁' := by
        have hdom : ((qs₁ 0, qs₁ 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Rbar₁ R₁ comp₁.affHom 0 i₁' j₁' :=
          W₁.P.spec.2.2.2.1 ⟨by rw [s34a1m2_vec2_eta]; exact hSpec1.1, one_ne_zero⟩
        exact hdom.1.2.1
      have hIn2_Rb2 : AtlasInChart Rbar₂.OY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂' := by
        have hdom : ((qs₂ 0, qs₂ 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Rbar₂ R₂ comp₂.affHom 0 i₂' j₂' :=
          W₂.P.spec.2.2.2.1 ⟨by rw [s34a1m2_vec2_eta]; exact hSpec2.1, one_ne_zero⟩
        exact hdom.1.2.1
      have hMP1 : R₁.modPatch j₁' = O_p.modPatch (ref₁ j₁') := (href1.1 j₁').1
      have hMP2 : R₂.modPatch j₂' = O_p.modPatch (ref₂ j₂') := (href2.1 j₂').1
      have hS1_O := ((hQ1_0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1).2 j₁' hIn1_R1).1
      have hS2_O := ((hQ2_0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2).2 j₂' hIn2_R2).1
      have hQ_eq := hSkyO.1 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1
        (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2 hP12
      have hS12_O := s34a1m2_atlas_trans hAO (s34a1m2_atlas_trans hAO hS1_O hQ_eq) (s34a1m2_atlas_symm hAO hS2_O)
      have hy1'_eq : atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch (ref₁ j₁')).1 (O_p.modPatch (ref₁ j₁')).2 q_t1) (ref₁ j₁') =
          atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) j₁' := by
        rw [← hMP1]; exact (s34a1m2_atlas_symm hAO hS1_O).2
      have hy1_eq : atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁' =
          atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar i₁')).1 (Obar_p.modPatch (ref₁_bar i₁')).2 (qs₁ 0, qs₁ 1)) (ref₁_bar i₁') := by
        have hIn_s : AtlasInChart R₁_bar.OY (R₁_bar.Q 0 (R₁_bar.modPatch i₁').1 (R₁_bar.modPatch i₁').2 (conjAngular (qs₁ 0, qs₁ 1))) i₁' := by
          have h := hIn1_Rb1; dsimp only [Rbar₁, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          simp only [Set.mem_preimage] at h
          rwa [s34a1m2_conjVec_invol, hSig0] at h
        have hS := ((hQ1b_0 _ _ _).2 i₁' hIn_s).1
        have hSym := s34a1m2_atlas_symm hOpb.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS
        have hC := congrArg conjVec hSym.2
        have hMPb : R₁_bar.modPatch i₁' = O_pbar.modPatch (ref₁_bar i₁') := (href1b.1 i₁').1
        dsimp only [Rbar₁, Obar_p, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
        rw [hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]
        exact hC.symm
      have hy2_eq : atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂' =
          atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar i₂')).1 (Obar_p.modPatch (ref₂_bar i₂')).2 (qs₂ 0, qs₂ 1)) (ref₂_bar i₂') := by
        have hIn_s : AtlasInChart R₂_bar.OY (R₂_bar.Q 0 (R₂_bar.modPatch i₂').1 (R₂_bar.modPatch i₂').2 (conjAngular (qs₂ 0, qs₂ 1))) i₂' := by
          have h := hIn2_Rb2; dsimp only [Rbar₂, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          simp only [Set.mem_preimage] at h
          rwa [s34a1m2_conjVec_invol, hSig0] at h
        have hS := ((hQ2b_0 _ _ _).2 i₂' hIn_s).1
        have hSym := s34a1m2_atlas_symm hOpb.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS
        have hC := congrArg conjVec hSym.2
        have hMPb : R₂_bar.modPatch i₂' = O_pbar.modPatch (ref₂_bar i₂') := (href2b.1 i₂').1
        dsimp only [Rbar₂, Obar_p, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
        rw [hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]
        exact hC.symm
      have hVtgt1 : atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) j₁' ∈ J_rev₁.Vtgt j₁' := by
        have h := (hComp1.2.2.2.1 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1 j₁' (by rw [hComp1_aff, hBase1]; exact hIn1_R1)).1
        rwa [hComp1_aff, hBase1] at h
      have hVtgt2 : atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2) j₂' ∈ J_rev₂.Vtgt j₂' := by
        have h := (hComp2.2.2.2.1 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2 j₂' (by rw [hComp2_aff, hBase2]; exact hIn2_R2)).1
        rwa [hComp2_aff, hBase2] at h
      have hVsrc1 : atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁' ∈ J_rev₁.Vsrc i₁' := by
        have h := hComp1.2.2.1 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1) i₁' hIn1_Rb1
        rwa [hComp1_aff] at h
      have hVsrc2 : atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂' ∈ J_rev₂.Vsrc i₂' := by
        have h := hComp2.2.2.1 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1) i₂' hIn2_Rb2
        rwa [hComp2_aff] at h
      have hFInv1 : AtlasSame Rbar₁.OY Rbar₁.phiY
          (J_rev₁.fInv (j₁', atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) j₁'))
          (i₁', atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁') := by
        have hM := hJrev1_comp.2.2.2.2.2.2.2.1 _ _ hMap1_pt
        rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
        exact s34a1m2_atlas_trans hARbar1
          (hJrev1_comp.2.2.2.2.2.2.1.1 _ (k, u) hVtgt1 hu_t
            (s34a1m2_atlas_trans hAR1 (s34a1m2_atlas_symm hAR1 ⟨hIn1_R1, rfl⟩) hk_s))
          (s34a1m2_atlas_trans hARbar1 hk_f ⟨hIn1_Rb1, rfl⟩)
      have hFInv2 : AtlasSame Rbar₂.OY Rbar₂.phiY
          (J_rev₂.fInv (j₂', atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2) j₂'))
          (i₂', atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂') := by
        have hM := hJrev2_comp.2.2.2.2.2.2.2.1 _ _ hMap2_pt
        rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
        exact s34a1m2_atlas_trans hARbar2
          (hJrev2_comp.2.2.2.2.2.2.1.1 _ (k, u) hVtgt2 hu_t
            (s34a1m2_atlas_trans hAR2 (s34a1m2_atlas_symm hAR2 ⟨hIn2_R2, rfl⟩) hk_s))
          (s34a1m2_atlas_trans hARbar2 hk_f ⟨hIn2_Rb2, rfl⟩)
      have hC := hCoc12 i₁' j₁' i₂' j₂' _ (hW1_sky _ _ _ j₁' hIn1_R1) hS12_O.1
        (hS12_O.2.symm ▸ hW2_sky _ _ _ j₂' hIn2_R2) hVtgt1 (hS12_O.2.symm ▸ hVtgt2)
        hFInv1.1 (hS12_O.2.symm ▸ hFInv2.1)
      have hCoc_u := (hC.2.2.2 (by rwa [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁' = _ from hFInv1.2])
        (by rw [hS12_O.2, show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) i₂' = _ from hFInv2.2]; exact hVsrc2)).1
      rw [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁' = _ from hFInv1.2,
        hS12_O.2, show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) i₂' = _ from hFInv2.2,
        hy1_eq, hy2_eq, ← hy1'_eq] at hCoc_u
      have hSame_src : AtlasSame Obar_p.OY Obar_p.phiY
          (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar i₂')).1 (Obar_p.modPatch (ref₂_bar i₂')).2 (qs₂ 0, qs₂ 1))
          (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar i₁')).1 (Obar_p.modPatch (ref₁_bar i₁')).2 (qs₁ 0, qs₁ 1)) := by
        have hSame12 := hC.1
        rw [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁' = _ from hFInv1.2,
          hS12_O.2, show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) i₂' = _ from hFInv2.2,
          hy1_eq, hy2_eq] at hSame12
        have hInO1 : AtlasInChart Obar_p.OY (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar i₁')).1 (Obar_p.modPatch (ref₁_bar i₁')).2 (qs₁ 0, qs₁ 1)) (ref₁_bar i₁') := by
          have h := hIn1_Rb1; dsimp only [Rbar₁, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          simp only [Set.mem_preimage] at h
          have h1 := ((hQ1b_0 _ _ _).2 i₁' (by rwa [s34a1m2_conjVec_invol, hSig0] at h)).1
          have h2 := s34a1m2_atlas_symm hOpb.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 h1
          have hMPb : R₁_bar.modPatch i₁' = O_pbar.modPatch (ref₁_bar i₁') := (href1b.1 i₁').1
          dsimp only [Obar_p, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart]
          simp only [Set.mem_preimage]
          rw [hSig0, s34a1m2_conjVec_invol, ← hMPb]; exact h2.1
        have hInO2 : AtlasInChart Obar_p.OY (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar i₂')).1 (Obar_p.modPatch (ref₂_bar i₂')).2 (qs₂ 0, qs₂ 1)) (ref₂_bar i₂') := by
          have h := hIn2_Rb2; dsimp only [Rbar₂, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          simp only [Set.mem_preimage] at h
          have h1 := ((hQ2b_0 _ _ _).2 i₂' (by rwa [s34a1m2_conjVec_invol, hSig0] at h)).1
          have h2 := s34a1m2_atlas_symm hOpb.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 h1
          have hMPb : R₂_bar.modPatch i₂' = O_pbar.modPatch (ref₂_bar i₂') := (href2b.1 i₂').1
          dsimp only [Obar_p, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart]
          simp only [Set.mem_preimage]
          rw [hSig0, s34a1m2_conjVec_invol, ← hMPb]; exact h2.1
        have hO2_same : AtlasSame Obar_p.OY Obar_p.phiY
            (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar i₂')).1 (Obar_p.modPatch (ref₂_bar i₂')).2 (qs₂ 0, qs₂ 1))
            (ref₂_bar i₂', atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar i₂')).1 (Obar_p.modPatch (ref₂_bar i₂')).2 (qs₂ 0, qs₂ 1)) (ref₂_bar i₂')) :=
          ⟨hInO2, rfl⟩
        have hO1_same : AtlasSame Obar_p.OY Obar_p.phiY
            (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar i₁')).1 (Obar_p.modPatch (ref₁_bar i₁')).2 (qs₁ 0, qs₁ 1))
            (ref₁_bar i₁', atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar i₁')).1 (Obar_p.modPatch (ref₁_bar i₁')).2 (qs₁ 0, qs₁ 1)) (ref₁_bar i₁')) :=
          ⟨hInO1, rfl⟩
        exact s34a1m2_atlas_trans hAObar hO2_same
          (s34a1m2_atlas_trans hAObar (s34a1m2_atlas_symm hAObar hSame12)
            (s34a1m2_atlas_symm hAObar hO1_same))
      have hJ1_in : AtlasInChart R₁.OY
          (J_rev₁.f (i₁', atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁')) j₁' := by
        rcases hMap1_pt with ⟨⟨k, u⟩, hk_s, hu_s, hk_f⟩
        have hS_src : AtlasSame Rbar₁.OY Rbar₁.phiY
            (i₁', atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qs₁ 0, qs₁ 1)) i₁') (k, u) :=
          s34a1m2_atlas_trans hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
            (s34a1m2_atlas_symm hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 ⟨hIn1_Rb1, rfl⟩) hk_s
        have hS_tgt : AtlasSame R₁.OY R₁.phiY (J_rev₁.f (k, u))
            (j₁', atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1) j₁') :=
          s34a1m2_atlas_trans hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hk_f ⟨hIn1_R1, rfl⟩
        exact (s34a1m2_atlas_trans hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
          (hJrev1_comp.2.2.2.2.2.1.1 _ (k, u) hVsrc1 hu_s hS_src) hS_tgt).1
      have hJ2_in : AtlasInChart R₂.OY
          (J_rev₂.f (i₂', atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂')) j₂' := by
        rcases hMap2_pt with ⟨⟨k, u⟩, hk_s, hu_s, hk_f⟩
        have hS_src : AtlasSame Rbar₂.OY Rbar₂.phiY
            (i₂', atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qs₂ 0, qs₂ 1)) i₂') (k, u) :=
          s34a1m2_atlas_trans hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
            (s34a1m2_atlas_symm hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 ⟨hIn2_Rb2, rfl⟩) hk_s
        have hS_tgt : AtlasSame R₂.OY R₂.phiY (J_rev₂.f (k, u))
            (j₂', atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2) j₂') :=
          s34a1m2_atlas_trans hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hk_f ⟨hIn2_R2, rfl⟩
        exact (s34a1m2_atlas_trans hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
          (hJrev2_comp.2.2.2.2.2.1.1 _ (k, u) hVsrc2 hu_s hS_src) hS_tgt).1
      refine ⟨hy1'_eq.symm ▸ hS12_O.1,
        by have h := hC.2.1; rwa [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁' = _ from hFInv1.2, hy1_eq] at h,
        by have h := hC.2.2.1; rwa [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁' = _ from hFInv1.2,
          hS12_O.2, show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) i₂' = _ from hFInv2.2, hy1_eq, hy2_eq] at h,
        hSkyObar.2.1.1 _ _ _ _ _ _ hSame_src, hCoc_u,
        hy1_eq ▸ (hJrev1_comp.2.2.2.2.2.2.2.2.2.2.1 i₁' _ j₁' hVsrc1 hJ1_in).1,
        hy2_eq ▸ (hJrev2_comp.2.2.2.2.2.2.2.2.2.2.1 i₂' _ j₂' hVsrc2 hJ2_in).1,
        hy1_eq, hy2_eq⟩
    have hc1 : c = 1 :=
      hScal1 O p ret A_orig ref₁ ref₁_bar ref₂ ref₂_bar R₁ R₁_bar R₂ R₂_bar
        J_aff₁_bar J_aff₂_bar comp₁ comp₂ K_ep1 K_epBar1 K_ep2 K_epBar2
        C₁ Cbar₁ C₂ Cbar₂ old₁ oldBar₁ old₂ oldBar₂ hComp1_aff hComp2_aff
        hBase1 hBase2 hOp hOpb hObar href1 href1b href2 href2b
        hKeep1 hKeepBar1 hStd1 hStdBar1 hOld1 hSame1 hLine1 hOldBar1 hReadBar1
        hKeep2 hKeepBar2 hStd2 hStdBar2 hOld2 hSame2 hLine2 hOldBar2 hReadBar2
        W₁ W₂ (hCov1_glued W₁ hW1_mem) (hCov2_glued W₂ hW2_mem)
        q_t1 q_t2 hq1_W hq2_W hP12 V_t' U_t' U₁ U₂ c hVt'_o hq1_Vt' hVs'_o hVs'_sub
        hLift_Ut' hU1_an hU1_fu hU2_an hU2_fu hEq_c hJrevCoc_pt
    exact hDesc hc1 k
  -- Conclusion (2): Diagonal specialization (`a₁ = a₂`, `b₁ = b₂`).
  refine ⟨hCross, fun ha hb W_src W_tgt hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps d v hv => ?_⟩
  have hModOp : OpIsLocallyStandardModuleAtV2 O_p 0 :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
      (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModObar : OpIsLocallyStandardModuleAtV2 Obar_p 0 :=
    hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
      (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSelfOv : ∀ {O0 : IndependentOperatorTuple ι} (hO0 : IsIndependentOperatorObjectV2 Lam O0)
      (hM0 : OpIsLocallyStandardModuleAtV2 O0 0) (a : ι), O0.modDom 0 a ⊆ opModDomOv O0 0 a a := by
    intro O0 hO0 hM0 a pt hpt
    have hSky := hO0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO0.2.2.2.2.2.2.2.2.1.choose_spec.1)
    have hIn := ((hM0.2.1 a pt.1 pt.2).mp hpt).2
    have ht := ((hM0.2.1 a pt.1 pt.2).mp hpt).1
    exact ⟨hpt, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn,
      (hSky _ _ _ _ ht).2.1 a a hIn hIn, by rwa [s34a1m2_p1p1Coord_self]⟩
  have ha' : a₁ = a₂ := ha
  have hb' : b₁ = b₂ := hb
  have hWs_ov : W_src ⊆ opModDomOv Obar_p 0 a₂ a₁ := fun pt hpt => by
    rw [← ha']
    have h1 := (hWs_sub hpt).1.1.1
    have h2 : pt ∈ Obar_p.modDom 0 a₁ := by
      have hM := href1b.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 i₁
      change (conjAngular pt.1, star pt.2) ∈ O_pbar.modDom (LorentzWavePair.sigma 0) a₁
      rw [hSig0]; exact hM (by
        change (conjAngular pt.1, star pt.2) ∈ R₁_bar.modDom (LorentzWavePair.sigma 0) i₁ at h1
        rwa [hSig0] at h1)
    exact hSelfOv hObar hModObar a₁ h2
  have hWt_ov : W_tgt ⊆ opModDomOv O_p 0 b₁ b₂ := fun pt hpt => by
    rw [← hb']
    have h1 := (hWt_sub hpt).1.1.1
    rw [hBase1] at h1
    exact hSelfOv hOp hModOp b₁ (href1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 j₁ h1)
  have hMain := hCross W_src W_tgt hWs_oc (fun pt hpt => ⟨(hWs_sub hpt).2, hWs_ov hpt⟩)
    hWt_oc (fun pt hpt => ⟨(hWt_sub hpt).1, hWt_ov hpt⟩)
    (fun pt hpt => ⟨(hWt_maps pt hpt).1,
      by rw [← hb', s34a1m2_p1p1Coord_self]; exact (hWt_sub hpt).2,
      fun q1 hq1 => by rw [← ha', s34a1m2_p1p1Coord_self]; exact (hWt_maps pt hpt).2 q1 hq1⟩)
    d v hv
  -- Strip `Obar_p.tauMod 0 a₁ a₂` and `O_p.tauMod 0 b₁ b₂` via `O.tauMod 0 a a v = v`.
  have hTau_src : opModEqOn W_src (Obar_p.tauMod 0 a₁ a₂ v) v := by
    rw [← ha']
    exact hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ W_src d v
      ⟨hWs_oc.1, hWs_oc.2, ha' ▸ hWs_ov, hWs_oc.1, hWs_oc.2, ha' ▸ hWs_ov,
        fun pt hpt => by rwa [s34a1m2_p1p1Coord_self]⟩ hv
  have hPair1 : OpCompModPair Rbar₁ R₁ J_rev₁ i₁ j₁ W_src W_tgt :=
    ⟨hWs_oc.1, hWs_oc.2, fun pt hpt => (hWs_sub hpt).1, hWt_oc.1, hWt_oc.2,
     fun pt hpt => (hWt_sub hpt).1, fun pt hpt => by
      obtain ⟨q1, hq1_s, hMap⟩ := (hWt_sub hpt).1.2
      exact ⟨q1, (hWt_maps pt hpt).2 q1 (by rwa [hBase1] at hMap), hMap⟩⟩
  have hTau_src_an : opModIsAnalytic d W_src (Obar_p.tauMod 0 a₁ a₂ v) :=
    (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ W_src W_src
      ⟨hWs_oc.1, hWs_oc.2, hWs_ov, hWs_oc.1, hWs_oc.2, by rw [← ha']; exact ha' ▸ hWs_ov,
        fun pt hpt => by rw [← ha', s34a1m2_p1p1Coord_self]; exact hpt⟩).2.2.2 d v hv
  have hLHS : opModEqOn W_tgt (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v)) (jMod₁ i₁ v) := by
    rw [← (hComp1_kF i₁).2]
    have h := (hComp1.2.2.2.2.2.2.2.1 i₁ j₁).1 W_src W_tgt (by simpa only [hComp1_aff] using hPair1)
    exact h.1 d _ _ hTau_src_an hv hTau_src
  have hPair2 : OpCompModPair Rbar₂ R₂ J_rev₂ i₂ j₂ W_src W_tgt :=
    ⟨hWs_oc.1, hWs_oc.2, fun pt hpt => (hWs_sub hpt).2, hWt_oc.1, hWt_oc.2,
     fun pt hpt => (hWt_sub hpt).2, fun pt hpt => by
      obtain ⟨q2, hq2_dsrc, hMap2⟩ := (hWt_sub hpt).2.2
      obtain ⟨q1, hq1_dsrc, hMap1⟩ := (hWt_sub hpt).1.2
      have hq1_in := (hWt_maps pt hpt).2 q1 (by rwa [hBase1] at hMap1)
      have hMP1 : R₁.modPatch j₁ = O_p.modPatch b₁ := (href1.1 j₁).1
      have hMP2 : R₂.modPatch j₂ = O_p.modPatch b₂ := (href2.1 j₂).1
      have hIn1_R1 : AtlasInChart R₁.OY (R₁.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₁ := by
        have h := (hWt_sub hpt).1.1.2.1; rwa [hBase1, hMP1] at h
      have hIn2_R2 : AtlasInChart R₂.OY (R₂.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₂ := by
        have h := (hWt_sub hpt).2.1.2.1; rwa [hBase2, hMP2, ← hb'] at h
      have hIn1_Rb1 : AtlasInChart Rbar₁.OY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1) i₁ :=
        hq1_dsrc.2.1
      have hIn2_Rb2 : AtlasInChart Rbar₂.OY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 q2) i₂ :=
        hq2_dsrc.2.1
      have hFInv1 : AtlasSame Rbar₁.OY Rbar₁.phiY
          (J_rev₁.fInv (j₁, atlasCoord R₁.phiY (R₁.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₁))
          (i₁, atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1) i₁) := by
        have hM := hJrev1_comp.2.2.2.2.2.2.2.1 _ _ hMap1
        rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
        have hVt : atlasCoord R₁.phiY (R₁.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₁ ∈ J_rev₁.Vtgt j₁ := by
          have h := (hComp1.2.2.2.1 _ _ _ j₁ (by rw [hComp1_aff, hBase1]; exact hIn1_R1)).1
          rwa [hComp1_aff, hBase1] at h
        exact s34a1m2_atlas_trans hARbar1
          (hJrev1_comp.2.2.2.2.2.2.1.1 _ (k, u) hVt hu_t
            (s34a1m2_atlas_trans hAR1 (s34a1m2_atlas_symm hAR1 ⟨hIn1_R1, rfl⟩) (by rwa [hBase1, hMP1] at hk_s)))
          (s34a1m2_atlas_trans hARbar1 hk_f ⟨hIn1_Rb1, rfl⟩)
      have hFInv2 : AtlasSame Rbar₂.OY Rbar₂.phiY
          (J_rev₂.fInv (j₂, atlasCoord R₂.phiY (R₂.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₂))
          (i₂, atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 q2) i₂) := by
        have hM := hJrev2_comp.2.2.2.2.2.2.2.1 _ _ hMap2
        rcases hM with ⟨⟨k, u⟩, hk_s, hu_t, hk_f⟩
        have hVt : atlasCoord R₂.phiY (R₂.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) j₂ ∈ J_rev₂.Vtgt j₂ := by
          have h := (hComp2.2.2.2.1 _ _ _ j₂ (by rw [hComp2_aff, hBase2]; exact hIn2_R2)).1
          rwa [hComp2_aff, hBase2] at h
        exact s34a1m2_atlas_trans hARbar2
          (hJrev2_comp.2.2.2.2.2.2.1.1 _ (k, u) hVt hu_t
            (s34a1m2_atlas_trans hAR2 (s34a1m2_atlas_symm hAR2 ⟨hIn2_R2, rfl⟩) (by rwa [hBase2, hMP2, ← hb'] at hk_s)))
          (s34a1m2_atlas_trans hARbar2 hk_f ⟨hIn2_Rb2, rfl⟩)
      have hSame_y := (hSkyCross i₁ j₁ i₂ j₂ (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1
        hIn1_R1 hIn2_R2 hFInv1.1 hFInv2.1).1
      rw [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) i₁ = _ from hFInv1.2,
        show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) i₂ = _ from hFInv2.2] at hSame_y
      have hQ1_O : AtlasSame Obar_p.OY Obar_p.phiY
          (a₁, atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1) i₁)
          (Obar_p.Q 0 (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 q1) := by
        have hIn_s : AtlasInChart R₁_bar.OY (R₁_bar.Q 0 (R₁_bar.modPatch i₁).1 (R₁_bar.modPatch i₁).2 (conjAngular q1)) i₁ := by
          have h := hIn1_Rb1; dsimp only [Rbar₁, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          rw [Set.mem_preimage, s34a1m2_conjVec_invol, hSig0] at h; exact h
        have hS := ((hQ1b_0 _ _ _).2 i₁ hIn_s).1
        have hMPb : R₁_bar.modPatch i₁ = O_pbar.modPatch a₁ := (href1b.1 i₁).1
        refine ⟨?_, ?_⟩
        · dsimp only [Obar_p, Rbar₁, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
          rw [Set.mem_preimage, hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]; exact hS.1
        · dsimp only [Obar_p, Rbar₁, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
          rw [hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]; exact congrArg conjVec hS.2
      have hQ2_O : AtlasSame Obar_p.OY Obar_p.phiY
          (a₂, atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 q2) i₂)
          (Obar_p.Q 0 (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 q2) := by
        have hIn_s : AtlasInChart R₂_bar.OY (R₂_bar.Q 0 (R₂_bar.modPatch i₂).1 (R₂_bar.modPatch i₂).2 (conjAngular q2)) i₂ := by
          have h := hIn2_Rb2; dsimp only [Rbar₂, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
          rw [Set.mem_preimage, s34a1m2_conjVec_invol, hSig0] at h; exact h
        have hS := ((hQ2b_0 _ _ _).2 i₂ hIn_s).1
        have hMPb : R₂_bar.modPatch i₂ = O_pbar.modPatch a₂ := (href2b.1 i₂).1
        refine ⟨?_, ?_⟩
        · dsimp only [Obar_p, Rbar₂, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
          rw [Set.mem_preimage, hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]; exact hS.1
        · dsimp only [Obar_p, Rbar₂, conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
          rw [hSig0, s34a1m2_conjVec_invol, s34a1m2_conjVec_invol, ← hMPb]; exact congrArg conjVec hS.2
      have hQ12_same := s34a1m2_atlas_trans hAObar (s34a1m2_atlas_symm hAObar hQ1_O)
        (s34a1m2_atlas_trans hAObar hSame_y hQ2_O)
      have hP12 := hSkyObar.2.1.1 _ _ _ _ _ _ hQ12_same
      rw [← ha'] at hP12
      have hQ12 : q1 = q2 := by
        have h := (s34a1m2_p1p1Same_coord hP12).2.2
        rwa [s34a1m2_p1p1Coord_self] at h
      exact ⟨q2, hQ12 ▸ hq1_in, hMap2⟩⟩
  have hj2_an : opModIsAnalytic d W_tgt (jMod₂ i₂ v) := by
    rw [← (hComp2_kF i₂).2]
    exact ((hComp2.2.2.2.2.2.2.2.1 i₂ j₂).1 W_src W_tgt (by simpa only [hComp2_aff] using hPair2)).2.2.2 d v hv
  have hTau_tgt : opModEqOn W_tgt (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)) (jMod₂ i₂ v) := by
    rw [← hb']
    exact hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ W_tgt d _
      ⟨hWt_oc.1, hWt_oc.2, hb' ▸ hWt_ov, hWt_oc.1, hWt_oc.2, hb' ▸ hWt_ov,
        fun pt hpt => by rwa [s34a1m2_p1p1Coord_self]⟩ hj2_an
  have hTau_tgt_an : opModIsAnalytic d W_tgt (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)) :=
    (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ W_tgt W_tgt
      ⟨hWt_oc.1, hWt_oc.2, by rw [← hb']; exact hb' ▸ hWt_ov, hWt_oc.1, hWt_oc.2, hWt_ov,
        fun pt hpt => by rw [← hb', s34a1m2_p1p1Coord_self]; exact hpt⟩).2.2.2 d _ hj2_an
  have hLift_Wgl : OpModDomLiftsInto O_p 0 b₁ W_gl W_tgt :=
    ⟨hWg_o, hWg_c, fun z hz => (hOp.1.2.1 b₁ b₂).2.2 (hWg_oop hz),
     hWt_oc.1, hWt_oc.2, fun pt hpt => (hWt_ov hpt).1,
     fun pt hpt => ⟨(hWt_ov hpt).2.2.2.1, (hWt_maps pt hpt).1⟩⟩
  have hRHS : opModEqOn W_tgt (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)))
      (O_p.modAct 0 b₁ P (jMod₂ i₂ v)) :=
    hModOp.2.2.2.2.1 b₁ W_gl W_tgt 0 d P P _ _ hLift_Wgl hP_u.1 hP_u.1 hTau_tgt_an hj2_an
      (fun _ _ _ => rfl) hTau_tgt
  exact fun k pt hpt => (hLHS k pt hpt).symm.trans ((hMain k pt hpt).trans (hRHS k pt hpt))

end ProjectiveTwistorEinsteinGerms.Cards

end
