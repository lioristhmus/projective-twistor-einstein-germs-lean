module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4a2b2b (`S_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1_v1`)

Builds the one-sided compact sky & closed-core gluing cover from `s3-4a2b2a` Clause (2):
1. Part A: finite subcover of `Bool × Bool × (closedBall 0 1 ×ˢ closedBall 0 1)` producing
   sky-covering buffered real-square tubes `W_sq` mapping into `f1ConjPhaseSet` of conjugate patches.
2. Part B: finite subcover of each closed core `{z ∈ K_disk | InCore₁ p₀ j₁ ab1 ab2 z ∧ InCore₂ p₀ j₂ ab1 ab2 z}`
   plus Tube Lemma exclusion on `K_disk \ V_cov`.
3. Per-`(i₁, i₂)` and per-`(j₁, j₂)` finite patch indexing via `Fintype.equivFin` and `Fin.addCases`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma s34d_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (Complex.continuous_conj.comp continuous_snd)

private lemma s34d_f1ConjPhaseSet_mono {U V : Set F1PhasePt} (h : U ⊆ V) :
    f1ConjPhaseSet U ⊆ f1ConjPhaseSet V := fun _ hq => h hq

private lemma s34d_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h.1, h.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34d_p1p1_to_unit_disk (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
      z' ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 ∧
      P1P1Same ab1 ab2 z ab1' ab2' z' := by
  have h1 : ∀ (b : Bool) (u : ℂ), ∃ (b' : Bool) (u' : ℂ), u' ∈ Metric.closedBall (0 : ℂ) 1 ∧ P1Same b u b' u' := by
    intro b u
    by_cases hle : ‖u‖ ≤ 1
    · exact ⟨b, u, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, Or.inl ⟨rfl, rfl⟩⟩
    · have hgt : 1 < ‖u‖ := lt_of_not_ge hle
      have hu : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hgt)
      refine ⟨!b, u⁻¹, ?_, Or.inr ⟨by cases b <;> decide, hu, rfl⟩⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt hgt)
  obtain ⟨a', z1', hz1', hP1⟩ := h1 ab1 z.1
  obtain ⟨b', z2', hz2', hP2⟩ := h1 ab2 z.2
  exact ⟨a', b', (z1', z2'), ⟨hz1', hz2'⟩, ⟨hP1, hP2⟩⟩

private lemma s34d_q0_atlasSame_inChart {ι : Type} {Lam : ℂ} (R : IndependentOperatorTuple ι)
    (hR : IsIndependentOperatorObjectV2 Lam R) {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ}
    (hP : P1P1Same ab1 ab2 z ab1' ab2' z') {j : ι}
    (hIn : AtlasInChart R.OY (R.Q 0 ab1' ab2' z') j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j = atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j := by
  have hA : IsHoloAtlas 5 R.UY R.OY R.phiY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hS : AtlasSame R.OY R.phiY (R.Q 0 ab1 ab2 z) (R.Q 0 ab1' ab2' z') :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z ab1' ab2' z' hP
  have hT := s34d_atlas_trans hA hS (show AtlasSame R.OY R.phiY (R.Q 0 ab1' ab2' z') (j, atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j) from ⟨hIn, rfl⟩)
  exact ⟨hT.1, hT.2⟩

private lemma s34d_family_mono {k : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {X₁ X₂ : Set (H1PassiveParameterV1 k)} {P : H1PassiveParameterV1 k → F1ZSym}
    (hX₂ : IsOpen X₂) (hSub : X₂ ⊆ X₁) (hP : f4FamilyIsAnalytic m X₁ U P) :
    f4FamilyIsAnalytic m X₂ U P :=
  ⟨⟨hX₂, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono_left hSub), fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hSub) hKc hKs⟩

set_option maxHeartbeats 1200000 in
/-- Theorem S3.4a2b2b: one-sided compact sky & closed-core gluing cover. -/
theorem S_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1_v1
    (hCellT : T_h_4c2d_lorentz_family_b7_conjugate_cell_v1_projective_v1) :
    T_h_4c2d_lorentz_family_one_side_gluing_cover_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar
    n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
    R₁ R₁_bar R₂ R₂_bar h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
    J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
    U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
    JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
    JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
    V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
    phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
    V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
    phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
    p₀ InCore₁ InCore₂ Ωbar₁ Ωbar₂ p₀bar Rbar₁ Rbar₂ Rbar₁_b Rbar₂_b J_rev₁ J_rev₂ J_rev₁_b J_rev₂_b
    hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀ hB7 hCoreOpen hCoreCov
  let K_disk : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_cpt : IsCompact K_disk := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hMakeCell := fun ab1 ab2 z j₁ j₂ β₁ β₂ =>
    hCellT.2 F f₁ Ω₁ Ω₂ ρ₁ ρ₁_bar ρ₂ ρ₂_bar n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
      chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar R₁ R₁_bar R₂ R₂_bar
      h_to₁ h_to₁_bar h_from₁ h_from₁_bar h_to₂ h_to₂_bar h_from₂ h_from₂_bar
      J_aff_orig₁ J_aff_orig₁_bar J_aff_orig₂ J_aff_orig₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
      U_tgt₁ U_tgt₁_bar U_sq₁ U_sq₁_bar U_ov₁ U_ov₁_bar U_tgt₂ U_tgt₂_bar U_sq₂ U_sq₂_bar U_ov₂ U_ov₂_bar
      JOp₁ JOp₁_bar TOp₁ TOp₁_bar ZOp₁ ZOp₁_bar jMod₁ jMod₁_bar comp₁ comp₁_bar
      JOp₂ JOp₂_bar TOp₂ TOp₂_bar ZOp₂ ZOp₂_bar jMod₂ jMod₂_bar comp₂ comp₂_bar
      V_mod₁ V_mod₁_bar V_mid₁ V_mid₁_bar V_sq₁ V_sq₁_bar q0₁ q0₁_bar rZ₁ rTh₁ rZ₁_bar rTh₁_bar
      phi_st₁ phi_st₁_bar straight₁ straight₁_bar iso₁ isoInv₁ iso₁_bar isoInv₁_bar τ_J₁ τ_J₁_bar
      V_mod₂ V_mod₂_bar V_mid₂ V_mid₂_bar V_sq₂ V_sq₂_bar q0₂ q0₂_bar rZ₂ rTh₂ rZ₂_bar rTh₂_bar
      phi_st₂ phi_st₂_bar straight₂ straight₂_bar iso₂ isoInv₂ iso₂_bar isoInv₂_bar τ_J₂ τ_J₂_bar
      p₀ ab1 ab2 z j₁ j₂ β₁ β₂ hCh1 hCh1b hCh2 hCh2b hB8_1 hB8_1b hB8_2 hB8_2b hp₀
  -- Part A: Finite sky subcover for each `(ab1, ab2) : Bool × Bool` over compact `K_disk`
  have hSkyFin : ∀ (ab : Bool × Bool),
      ∃ (Ω_ab : Set (H1PassiveParameterV1 k)) (M_ab : ℕ)
        (j1_ab : Fin M_ab → Fin n₁) (j2_ab : Fin M_ab → Fin n₂)
        (Uu_ab Usq_ab Ub_ab : Fin M_ab → Set F1PhasePt)
        (Pu_ab Pb_ab : Fin M_ab → H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω_ab ∧ p₀ ∈ Ω_ab ∧ Ω_ab ⊆ Ω₁ ∩ Ω₂ ∧
        (∀ t : Fin M_ab,
          let j₁ := j1_ab t; let j₂ := j2_ab t
          let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
          IsOpen (Uu_ab t) ∧ f1IsConic (Uu_ab t) ∧ Uu_ab t ⊆ U_sq₁ j₁ ∧
          IsOpen (Usq_ab t) ∧ f1IsConic (Usq_ab t) ∧ Usq_ab t ⊆ Uu_ab t ∧
          IsOpen (Ub_ab t) ∧ f1IsConic (Ub_ab t) ∧ Ub_ab t ⊆ U_sq₁_bar i₁ ∧
          f4FamilyIsAnalytic 0 Ω_ab (Uu_ab t) (Pu_ab t) ∧
          f4FamilyIsAnalytic 0 Ω_ab (Uu_ab t) (fun p => f1ZAdjoint 0 (Pu_ab t p)) ∧
          f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_ab) (Ub_ab t) (Pb_ab t) ∧
          f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_ab) (Ub_ab t) (fun pb => f1ZAdjoint 0 (Pb_ab t pb)) ∧
          (∀ p ∈ Ω_ab,
            let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
            Uu_ab t ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
            Uu_ab t ⊆ O_p.OOp (ref₁ j₁) (ref₂ j₂) ∧
            Set.MapsTo (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂))) (Uu_ab t) (U_sq₂ j₂) ∧
            Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (Uu_ab t) (Obar_p.OOp (ref₁_bar i₁) (ref₂_bar i₂)) ∧
            (∀ q ∈ Uu_ab t,
              f1ContactSymplect (Obar_p.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (Obar_p.cY (ref₁_bar i₁) (ref₂_bar i₂))
                (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁ q) =
              opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) ∧
            g5IsNormalizedUnitary (Uu_ab t) (Pu_ab t p) ∧
            (∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Uu_ab t →
              Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp (ref₁_bar i₁) (ref₂_bar i₂) A))
                  (g5Ad (Pu_ab t p) m (O_p.phiOp (ref₁ j₁) (ref₂ j₂) (JOp₂ p i₂ A)))) ∧
            Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (Usq_ab t) (f1ConjPhaseSet (Ub_ab t))) ∧
          (∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_ab,
            let O_pb := O pb.1 pb.2; let Obar_pb := h4ConjParamOpV1 O pb
            Ub_ab t ⊆ opCompDtgt (Rbar₁_b pb) (R₁_bar pb) (J_rev₁_b pb) j₁ i₁ ∧
            Ub_ab t ⊆ O_pb.OOp (ref₁_bar i₁) (ref₂_bar i₂) ∧
            Set.MapsTo (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂))) (Ub_ab t) (U_sq₂_bar i₂) ∧
            Set.MapsTo (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁) (Ub_ab t) (Obar_pb.OOp (ref₁ j₁) (ref₂ j₂)) ∧
            (∀ q ∈ Ub_ab t,
              f1ContactSymplect (Obar_pb.phiY (ref₁ j₁) (ref₂ j₂)) (Obar_pb.cY (ref₁ j₁) (ref₂ j₂))
                (opCompPhaseMap (Rbar₁_b pb) (J_rev₁_b pb) j₁ i₁ q) =
              opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂
                (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂)) q)) ∧
            g5IsNormalizedUnitary (Ub_ab t) (Pb_ab t pb) ∧
            ∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂_b pb).UOp j₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ub_ab t →
              Set.MapsTo (fun q => opCompPhaseMap (Rbar₂_b pb) (J_rev₂_b pb) j₂ i₂
                (f1ContactSymplect (O_pb.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (O_pb.cY (ref₁_bar i₁) (ref₂_bar i₂)) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁_bar pb j₁ (Obar_pb.phiOp (ref₁ j₁) (ref₂ j₂) A))
                  (g5Ad (Pb_ab t pb) m (O_pb.phiOp (ref₁_bar i₁) (ref₂_bar i₂) (JOp₂_bar pb j₂ A))))) ∧
        (∀ p ∈ Ω_ab, ∀ z ∈ K_disk, ∃ t : Fin M_ab,
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab.1 ab.2 z) (j1_ab t) ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab.1 ab.2 z) (j2_ab t) ∧
          ∀ c : ℂ, c ≠ 0 → f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab.1 ab.2 z) (j1_ab t)) c ∈ Usq_ab t) := by
    intro ⟨ab1, ab2⟩
    choose j1_z j2_z β1_z β2_z hB7_z using fun z : ℂ × ℂ => hB7 ab1 ab2 z
    choose Ω_z W_z Uu_z Usq_z Ub_z Pu_z Pb_z hCell_z using fun z : ℂ × ℂ =>
      hMakeCell ab1 ab2 z (j1_z z) (j2_z z) (β1_z z) (β2_z z)
        (hB7_z z).1 (hB7_z z).2.1 (hB7_z z).2.2.1 (hB7_z z).2.2.2.1
        (hB7_z z).2.2.2.2.1 (hB7_z z).2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.1
        (hB7_z z).2.2.2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.2.2.2.1
        (hB7_z z).2.2.2.2.2.2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.2.2.2.2.2.1
        (hB7_z z).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hB7_z z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨S_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover W_z (fun z => (hCell_z z).2.2.2.1)
      (fun z _ => Set.mem_iUnion.mpr ⟨z, (hCell_z z).2.2.2.2.1⟩)
    let e := Fintype.equivFin S_fin
    let Ω_ab := (Ω₁ ∩ Ω₂) ∩ ⋂ t : Fin (Fintype.card ↥S_fin), Ω_z (e.symm t).1
    have hΩab_o : IsOpen Ω_ab := (hCh1.1.inter hCh2.1).inter (isOpen_iInter_of_finite fun t => (hCell_z (e.symm t).1).1)
    have hp₀_ab : p₀ ∈ Ω_ab := ⟨hp₀, Set.mem_iInter.mpr fun t => (hCell_z (e.symm t).1).2.1⟩
    refine ⟨Ω_ab, Fintype.card ↥S_fin, fun t => j1_z (e.symm t).1, fun t => j2_z (e.symm t).1,
      fun t => Uu_z (e.symm t).1, fun t => Usq_z (e.symm t).1, fun t => Ub_z (e.symm t).1,
      fun t => Pu_z (e.symm t).1, fun t => Pb_z (e.symm t).1,
      hΩab_o, hp₀_ab, fun _ h => h.1, fun t => ?_, fun p hp z hz => ?_⟩
    · have hC := hCell_z (e.symm t).1
      have hSub : Ω_ab ⊆ Ω_z (e.symm t).1 := fun _ h => Set.mem_iInter.mp h.2 t
      have hSubB : h4ConjParamV1 ⁻¹' Ω_ab ⊆ h4ConjParamV1 ⁻¹' Ω_z (e.symm t).1 := fun _ h => hSub h
      refine ⟨hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono hΩab_o hSub hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono hΩab_o hSub hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono (hΩab_o.preimage s34d_h4ConjParam_cont) hSubB hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono (hΩab_o.preimage s34d_h4ConjParam_cont) hSubB hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun p hp => hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hSub hp),
        fun pb hpb => hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pb (hSubB hpb)⟩
    · have hMem := hS_cov hz; simp only [Set.mem_iUnion] at hMem
      obtain ⟨z₀, hz₀_S, hz_Wz⟩ := hMem
      refine ⟨e ⟨z₀, hz₀_S⟩, ?_⟩
      have hSub : Ω_ab ⊆ Ω_z z₀ := fun _ h => by simpa only [Equiv.symm_apply_apply] using Set.mem_iInter.mp h.2 (e ⟨z₀, hz₀_S⟩)
      simpa only [Equiv.symm_apply_apply] using (hCell_z z₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (hSub hp) z hz_Wz
  -- Part B: Finite closed-core all-pairs subcover + Tube Lemma exclusion for each `(j₁, j₂, ab)`
  have hCoreFin : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (ab : Bool × Bool),
      ∃ (Ω_cr : Set (H1PassiveParameterV1 k)) (M_cr : ℕ)
        (Uu_cr : Fin M_cr → Set F1PhasePt) (Pu_cr : Fin M_cr → H1PassiveParameterV1 k → F1ZSym),
        let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
        IsOpen Ω_cr ∧ p₀ ∈ Ω_cr ∧ Ω_cr ⊆ Ω₁ ∩ Ω₂ ∧
        (∀ t : Fin M_cr,
          IsOpen (Uu_cr t) ∧ f1IsConic (Uu_cr t) ∧ Uu_cr t ⊆ U_sq₁ j₁ ∧
          f4FamilyIsAnalytic 0 Ω_cr (Uu_cr t) (Pu_cr t) ∧
          f4FamilyIsAnalytic 0 Ω_cr (Uu_cr t) (fun p => f1ZAdjoint 0 (Pu_cr t p)) ∧
          ∀ p ∈ Ω_cr,
            let O_p := O p.1 p.2; let Obar_p := h4ConjParamOpV1 O p
            Uu_cr t ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ ∧
            Uu_cr t ⊆ O_p.OOp (ref₁ j₁) (ref₂ j₂) ∧
            Set.MapsTo (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂))) (Uu_cr t) (U_sq₂ j₂) ∧
            Set.MapsTo (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁) (Uu_cr t) (Obar_p.OOp (ref₁_bar i₁) (ref₂_bar i₂)) ∧
            (∀ q ∈ Uu_cr t,
              f1ContactSymplect (Obar_p.phiY (ref₁_bar i₁) (ref₂_bar i₂)) (Obar_p.cY (ref₁_bar i₁) (ref₂_bar i₂))
                (opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁ q) =
              opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) ∧
            g5IsNormalizedUnitary (Uu_cr t) (Pu_cr t p) ∧
            ∀ (V_src V_tgt : Set F1PhasePt),
              IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Uu_cr t →
              Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
                (f1ContactSymplect (O_p.phiY (ref₁ j₁) (ref₂ j₂)) (O_p.cY (ref₁ j₁) (ref₂ j₂)) q)) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A →
                f1ZEqOn V_tgt (JOp₁ p i₁ (Obar_p.phiOp (ref₁_bar i₁) (ref₂_bar i₂) A))
                  (g5Ad (Pu_cr t p) m (O_p.phiOp (ref₁ j₁) (ref₂ j₂) (JOp₂ p i₂ A)))) ∧
        (∀ p ∈ Ω_cr, ∀ z ∈ K_disk, InCore₁ p j₁ ab.1 ab.2 z → InCore₂ p j₂ ab.1 ab.2 z →
          AtlasInChart (R₁ p).OY ((R₁ p).Q 0 ab.1 ab.2 z) j₁ ∧
          AtlasInChart (R₂ p).OY ((R₂ p).Q 0 ab.1 ab.2 z) j₂ ∧
          ∀ c : ℂ, c ≠ 0 → f1ContactToPhase (atlasCoord (R₁ p).phiY ((R₁ p).Q 0 ab.1 ab.2 z) j₁) c ∈ ⋃ t : Fin M_cr, Uu_cr t) := by
    intro j₁ j₂ ⟨ab1, ab2⟩
    let S_cr : Set (ℂ × ℂ) := {z ∈ K_disk | InCore₁ p₀ j₁ ab1 ab2 z ∧ InCore₂ p₀ j₂ ab1 ab2 z}
    have hS_closed : IsClosed S_cr := by
      have hO : IsOpen {z : ℂ × ℂ | ¬ (InCore₁ p₀ j₁ ab1 ab2 z ∧ InCore₂ p₀ j₂ ab1 ab2 z)} := by
        have h1 := (hCoreOpen j₁ j₂ ab1 ab2).preimage (continuous_const.prodMk continuous_id : Continuous fun z : ℂ × ℂ => (p₀, z))
        convert h1 using 1; ext z; exact ⟨fun h => ⟨hp₀, h⟩, fun h => h.2⟩
      have hCl : IsClosed {z : ℂ × ℂ | InCore₁ p₀ j₁ ab1 ab2 z ∧ InCore₂ p₀ j₂ ab1 ab2 z} := by
        convert hO.isClosed_compl using 1; ext z; simp
      exact hK_cpt.isClosed.inter hCl
    have hS_cpt : IsCompact S_cr := hK_cpt.of_isClosed_subset hS_closed (fun _ h => h.1)
    choose β1_s β2_s hWs using fun z : S_cr =>
      hCoreCov j₁ j₂ ab1 ab2 z.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.1.1)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.1.2) z.2.2.1 z.2.2.2
    choose Ω_z W_z Uu_z Usq_z Ub_z Pu_z Pb_z hCz using fun z : S_cr =>
      hMakeCell ab1 ab2 z.1 j₁ j₂ (β1_s z) (β2_s z)
        (hWs z).1 (hWs z).2.1 (hWs z).2.2.1 (hWs z).2.2.2.1 (hWs z).2.2.2.2.1 (hWs z).2.2.2.2.2.1
        (hWs z).2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.2.2.1
        (hWs z).2.2.2.2.2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hWs z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hWs z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨T_fin, hT_cov⟩ := hS_cpt.elim_finite_subcover W_z (fun z => (hCz z).2.2.2.1)
      (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hCz ⟨z, hz⟩).2.2.2.2.1⟩)
    let V_cov : Set (ℂ × ℂ) := ⋃ z ∈ T_fin, W_z z
    have hVcov_o : IsOpen V_cov := isOpen_biUnion fun z _ => (hCz z).2.2.2.1
    have hRem_cpt : IsCompact (K_disk \ V_cov) := hK_cpt.diff hVcov_o
    have hEx : ∀ z : ↥(K_disk \ V_cov), ∃ (Ω_e : Set (H1PassiveParameterV1 k)) (W_e : Set (ℂ × ℂ)),
        IsOpen Ω_e ∧ p₀ ∈ Ω_e ∧ IsOpen W_e ∧ z.1 ∈ W_e ∧
        ∀ p ∈ Ω_e, ∀ w ∈ W_e, ¬ (InCore₁ p j₁ ab1 ab2 w ∧ InCore₂ p j₂ ab1 ab2 w) := by
      intro ⟨z, hzK, hzV⟩
      have hNot : ¬ (InCore₁ p₀ j₁ ab1 ab2 z ∧ InCore₂ p₀ j₂ ab1 ab2 z) := fun h => hzV (hT_cov ⟨hzK, h⟩)
      have hNhds := (hCoreOpen j₁ j₂ ab1 ab2).mem_nhds (show (p₀, z) ∈ {x : H1PassiveParameterV1 k × ℂ × ℂ |
        x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (InCore₁ x.1 j₁ ab1 ab2 x.2 ∧ InCore₂ x.1 j₂ ab1 ab2 x.2)} from ⟨hp₀, hNot⟩)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hNhds
      rcases hNhds with ⟨A, hA, B, hB, hAB⟩
      obtain ⟨Ω_e, hΩe_sub, hΩe_o, hp₀_e⟩ := _root_.mem_nhds_iff.mp hA
      obtain ⟨W_e, hWe_sub, hWe_o, hz_e⟩ := _root_.mem_nhds_iff.mp hB
      exact ⟨Ω_e, W_e, hΩe_o, hp₀_e, hWe_o, hz_e, fun p hp w hw => (@hAB (p, w) ⟨hΩe_sub hp, hWe_sub hw⟩).2⟩
    choose Ω_e W_e hΩe_o hp₀_e hWe_o hz_e hEx_disj using hEx
    obtain ⟨E_fin, hE_cov⟩ := hRem_cpt.elim_finite_subcover W_e hWe_o (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_e ⟨z, hz⟩⟩)
    let eT := Fintype.equivFin T_fin
    let Ω_cr := (Ω₁ ∩ Ω₂) ∩ (⋂ t : Fin (Fintype.card ↥T_fin), Ω_z (eT.symm t).1) ∩ (⋂ z ∈ E_fin, Ω_e z)
    have hΩcr_o : IsOpen Ω_cr := ((hCh1.1.inter hCh2.1).inter (isOpen_iInter_of_finite fun t => (hCz (eT.symm t).1).1)).inter
      (isOpen_biInter_finset fun z _ => hΩe_o z)
    have hp₀_cr : p₀ ∈ Ω_cr := ⟨⟨hp₀, Set.mem_iInter.mpr fun t => (hCz (eT.symm t).1).2.1⟩,
      Set.mem_iInter₂.mpr fun z _ => hp₀_e z⟩
    refine ⟨Ω_cr, Fintype.card ↥T_fin, fun t => Uu_z (eT.symm t).1, fun t => Pu_z (eT.symm t).1,
      hΩcr_o, hp₀_cr, fun _ h => h.1.1, fun t => ?_, fun p hp z hz hc1 hc2 => ?_⟩
    · have hC := hCz (eT.symm t).1
      have hSub : Ω_cr ⊆ Ω_z (eT.symm t).1 := fun _ h => Set.mem_iInter.mp h.1.2 t
      refine ⟨hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1,
        s34d_family_mono hΩcr_o hSub hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono hΩcr_o hSub hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun p hp => by
          have hpz := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hSub hp)
          exact ⟨hpz.1, hpz.2.1, hpz.2.2.1, hpz.2.2.2.1, hpz.2.2.2.2.1, hpz.2.2.2.2.2.1, hpz.2.2.2.2.2.2.1⟩⟩
    · have hz_in_V : z ∈ V_cov := by
        by_contra hNotV
        have hMem := hE_cov ⟨hz, hNotV⟩; simp only [Set.mem_iUnion] at hMem
        obtain ⟨z_e, hze_E, hz_We⟩ := hMem
        exact hEx_disj z_e p (Set.mem_iInter₂.mp hp.2 z_e hze_E) z hz_We ⟨hc1, hc2⟩
      simp only [V_cov, Set.mem_iUnion] at hz_in_V
      obtain ⟨z₀, hz₀_T, hz_Wz⟩ := hz_in_V
      let t₀ := eT ⟨z₀, hz₀_T⟩
      have hSub : Ω_cr ⊆ Ω_z z₀ := fun _ h => by simpa only [t₀, Equiv.symm_apply_apply] using Set.mem_iInter.mp h.1.2 t₀
      have hR := (hCz z₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (hSub hp) z hz_Wz
      refine ⟨hR.1, hR.2.1, fun c hc => Set.mem_iUnion.mpr ⟨t₀, ?_⟩⟩
      simpa only [t₀, Equiv.symm_apply_apply] using (hCz z₀).2.2.2.2.2.2.2.2.2.2.1 (hR.2.2 c hc)
  -- Combine Part A and Part B into per-`(i₁, i₂)` and per-`(j₁, j₂)` finite lists!
  choose Ω_ab M_ab j1_ab j2_ab Uu_ab Usq_ab Ub_ab Pu_ab Pb_ab hAb using hSkyFin
  choose Ω_cr M_cr Uu_cr Pu_cr hCr using hCoreFin
  let Ω_s := (⋂ ab : Bool × Bool, Ω_ab ab) ∩ ⋂ j₁ : Fin n₁, ⋂ j₂ : Fin n₂, ⋂ ab : Bool × Bool, Ω_cr j₁ j₂ ab
  have hΩs_o : IsOpen Ω_s := (isOpen_iInter_of_finite fun ab => (hAb ab).1).inter
    (isOpen_iInter_of_finite fun j₁ => isOpen_iInter_of_finite fun j₂ => isOpen_iInter_of_finite fun ab => (hCr j₁ j₂ ab).1)
  have hp₀_s : p₀ ∈ Ω_s := ⟨Set.mem_iInter.mpr fun ab => (hAb ab).2.1,
    Set.mem_iInter.mpr fun j₁ => Set.mem_iInter.mpr fun j₂ => Set.mem_iInter.mpr fun ab => (hCr j₁ j₂ ab).2.1⟩
  have hΩs_sub_ab : ∀ ab, Ω_s ⊆ Ω_ab ab := fun ab _ h => Set.mem_iInter.mp h.1 ab
  have hΩs_sub_cr : ∀ j₁ j₂ ab, Ω_s ⊆ Ω_cr j₁ j₂ ab := fun j₁ j₂ ab _ h =>
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.2 j₁) j₂) ab
  have hΩs_sub : Ω_s ⊆ Ω₁ ∩ Ω₂ := (hΩs_sub_ab (false, false)).trans (hAb (false, false)).2.2.1
  let SkyIdx (j₁ : Fin n₁) (j₂ : Fin n₂) := {x : (ab : Bool × Bool) × Fin (M_ab ab) // j1_ab x.1 x.2 = j₁ ∧ j2_ab x.1 x.2 = j₂}
  let CrIdx (j₁ : Fin n₁) (j₂ : Fin n₂) := (ab : Bool × Bool) × Fin (M_cr j₁ j₂ ab)
  let eSky := fun j₁ j₂ => Fintype.equivFin (SkyIdx j₁ j₂)
  let eCr := fun j₁ j₂ => Fintype.equivFin (CrIdx j₁ j₂)
  let N_u := fun i₁ i₂ => Fintype.card (SkyIdx (chartSwap₁ i₁) (chartSwap₂ i₂)) + Fintype.card (CrIdx (chartSwap₁ i₁) (chartSwap₂ i₂))
  let U_u : ∀ i₁ i₂, Fin (N_u i₁ i₂) → Set F1PhasePt := fun i₁ i₂ =>
    Fin.addCases (fun s => Uu_ab ((eSky _ _).symm s).1.1 ((eSky _ _).symm s).1.2)
      (fun s => Uu_cr (chartSwap₁ i₁) (chartSwap₂ i₂) ((eCr _ _).symm s).1 ((eCr _ _).symm s).2)
  let P_u : ∀ i₁ i₂, Fin (N_u i₁ i₂) → H1PassiveParameterV1 k → F1ZSym := fun i₁ i₂ =>
    Fin.addCases (fun s => Pu_ab ((eSky _ _).symm s).1.1 ((eSky _ _).symm s).1.2)
      (fun s => Pu_cr (chartSwap₁ i₁) (chartSwap₂ i₂) ((eCr _ _).symm s).1 ((eCr _ _).symm s).2)
  let N_c := fun j₁ j₂ => Fintype.card (SkyIdx j₁ j₂)
  let U_c : ∀ j₁ j₂, Fin (N_c j₁ j₂) → Set F1PhasePt := fun j₁ j₂ s =>
    Ub_ab ((eSky j₁ j₂).symm s).1.1 ((eSky j₁ j₂).symm s).1.2
  let P_c : ∀ j₁ j₂, Fin (N_c j₁ j₂) → H1PassiveParameterV1 k → F1ZSym := fun j₁ j₂ s =>
    Pb_ab ((eSky j₁ j₂).symm s).1.1 ((eSky j₁ j₂).symm s).1.2
  let W_sq : Fin n₁ → Fin n₂ → Set F1PhasePt := fun j₁ j₂ =>
    ⋃ s : Fin (N_c j₁ j₂), Usq_ab ((eSky j₁ j₂).symm s).1.1 ((eSky j₁ j₂).symm s).1.2
  refine ⟨Ω_s, N_u, U_u, P_u, N_c, U_c, P_c, W_sq, hΩs_o, hp₀_s, hΩs_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ t
    have hSw1 : chartSwap₁_bar (chartSwap₁ i₁) = i₁ := (hCh1.2.2.2.1 i₁).2
    have hSw2 : chartSwap₂_bar (chartSwap₂ i₂) = i₂ := (hCh2.2.2.2.1 i₂).2
    revert t
    refine Fin.addCases (fun s => ?_) (fun s => ?_)
    · dsimp only [U_u, P_u]; rw [Fin.addCases_left, Fin.addCases_left]
      set x := (eSky (chartSwap₁ i₁) (chartSwap₂ i₂)).symm s
      have hH := (hAb x.1.1).2.2.2.1 x.1.2
      dsimp only at hH
      rw [x.2.1, x.2.2, hSw1, hSw2] at hH
      refine ⟨hH.1, hH.2.1, hH.2.2.1.trans (hCh1.2.2.2.2.2.2.2.2.2.1 (chartSwap₁ i₁)).2.2.1,
        s34d_family_mono hΩs_o (hΩs_sub_ab x.1.1) hH.2.2.2.2.2.2.2.2.2.1,
        s34d_family_mono hΩs_o (hΩs_sub_ab x.1.1) hH.2.2.2.2.2.2.2.2.2.2.1, fun p hp => ?_⟩
      have hp' := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hΩs_sub_ab x.1.1 hp)
      exact ⟨hp'.1, hp'.2.1, fun q hq => by have h := (hCh2.2.2.2.2.2.2.2.2.2.1 (chartSwap₂ i₂)).2.2.2.1 (hp'.2.2.1 hq); rwa [hSw2] at h,
        hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1, hp'.2.2.2.2.2.2.1⟩
    · dsimp only [U_u, P_u]; rw [Fin.addCases_right, Fin.addCases_right]
      set x := (eCr (chartSwap₁ i₁) (chartSwap₂ i₂)).symm s
      have hH := (hCr (chartSwap₁ i₁) (chartSwap₂ i₂) x.1).2.2.2.1 x.2
      dsimp only at hH
      rw [hSw1, hSw2] at hH
      refine ⟨hH.1, hH.2.1, hH.2.2.1.trans (hCh1.2.2.2.2.2.2.2.2.2.1 (chartSwap₁ i₁)).2.2.1,
        s34d_family_mono hΩs_o (hΩs_sub_cr _ _ x.1) hH.2.2.2.1,
        s34d_family_mono hΩs_o (hΩs_sub_cr _ _ x.1) hH.2.2.2.2.1, fun p hp => ?_⟩
      have hp' := hH.2.2.2.2.2 p (hΩs_sub_cr _ _ x.1 hp)
      exact ⟨hp'.1, hp'.2.1, fun q hq => by have h := (hCh2.2.2.2.2.2.2.2.2.2.1 (chartSwap₂ i₂)).2.2.2.1 (hp'.2.2.1 hq); rwa [hSw2] at h,
        hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1, hp'.2.2.2.2.2.2⟩
  · intro j₁ j₂ s
    set x := (eSky j₁ j₂).symm s
    have hH := (hAb x.1.1).2.2.2.1 x.1.2
    rw [x.2.1, x.2.2] at hH
    have hSubB : h4ConjParamV1 ⁻¹' Ω_s ⊆ h4ConjParamV1 ⁻¹' Ω_ab x.1.1 := fun _ h => hΩs_sub_ab x.1.1 h
    refine ⟨hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1.trans (hCh1b.2.2.2.2.2.2.2.2.2.1 (chartSwap₁_bar j₁)).2.2.1,
      s34d_family_mono (hΩs_o.preimage s34d_h4ConjParam_cont) hSubB hH.2.2.2.2.2.2.2.2.2.2.2.1,
      s34d_family_mono (hΩs_o.preimage s34d_h4ConjParam_cont) hSubB hH.2.2.2.2.2.2.2.2.2.2.2.2.1, fun pb hpb => ?_⟩
    have hp' := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pb (hSubB hpb)
    have hSw2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
    exact ⟨hp'.1, hp'.2.1, fun q hq => by have h := (hCh2b.2.2.2.2.2.2.2.2.2.1 (chartSwap₂_bar j₂)).2.2.2.1 (hp'.2.2.1 hq); rwa [hSw2] at h,
      hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1, hp'.2.2.2.2.2.2⟩
  · intro j₁ j₂
    have hSw1 : chartSwap₁ (chartSwap₁_bar j₁) = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
    refine ⟨isOpen_iUnion fun s => ((hAb ((eSky j₁ j₂).symm s).1.1).2.2.2.1 _).2.2.2.1,
      fun q hq c hc => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        exact Set.mem_iUnion.mpr ⟨s, ((hAb _).2.2.2.1 _).2.2.2.2.1 q hs c hc⟩,
      fun q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        set x := (eSky j₁ j₂).symm s
        have hH := (hAb x.1.1).2.2.2.1 x.1.2; rw [x.2.1] at hH
        exact (hCh1.2.2.2.2.2.2.2.2.2.1 j₁).2.2.1 (hH.2.2.1 (hH.2.2.2.2.2.1 hs)),
      fun q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        set x := (eSky j₁ j₂).symm s
        have hH := (hAb x.1.1).2.2.2.1 x.1.2
        let s' : Fin (Fintype.card (SkyIdx (chartSwap₁ (chartSwap₁_bar j₁)) (chartSwap₂ (chartSwap₂_bar j₂)))) :=
          eSky _ _ ⟨x.1, ⟨x.2.1.trans hSw1.symm, x.2.2.trans hSw2.symm⟩⟩
        refine Set.mem_iUnion.mpr ⟨Fin.castAdd _ s', ?_⟩
        dsimp only [U_u]; rw [Fin.addCases_left]
        dsimp only [s']; rw [Equiv.symm_apply_apply]
        exact hH.2.2.2.2.2.1 hs,
      fun p hp => ⟨fun q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        set x := (eSky j₁ j₂).symm s
        have hH := (hAb x.1.1).2.2.2.1 x.1.2; rw [x.2.1] at hH
        exact (hCh1.2.2.2.2.2.2.2.2.2.1 j₁).2.2.2.2 p (hΩs_sub hp).1 (hH.2.2.1 (hH.2.2.2.2.2.1 hs)),
      fun q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        set x := (eSky j₁ j₂).symm s
        have hH := (hAb x.1.1).2.2.2.1 x.1.2; rw [x.2.1, x.2.2] at hH
        exact (hCh2.2.2.2.2.2.2.2.2.2.1 j₂).2.2.2.2 p (hΩs_sub hp).2
          ((hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hΩs_sub_ab x.1.1 hp)).2.2.1 (hH.2.2.2.2.2.1 hs)),
      fun q hq => by
        rcases Set.mem_iUnion.mp hq with ⟨s, hs⟩
        set x := (eSky j₁ j₂).symm s
        have hH := (hAb x.1.1).2.2.2.1 x.1.2; rw [x.2.1, x.2.2] at hH
        have hM := (hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hΩs_sub_ab x.1.1 hp)).2.2.2.2.2.2.2 hs
        exact s34d_f1ConjPhaseSet_mono (Set.subset_iUnion (U_c j₁ j₂) s) hM⟩⟩
  · intro p hp ab1 ab2 z c hc
    obtain ⟨ab1', ab2', z', hz', hP⟩ := s34d_p1p1_to_unit_disk ab1 ab2 z
    obtain ⟨t, hIn1', hIn2', hMem⟩ := (hAb (ab1', ab2')).2.2.2.2 p (hΩs_sub_ab (ab1', ab2') hp) z' hz'
    have h1 := s34d_q0_atlasSame_inChart (R₁ p) (hCh1.2.2.2.2.2.2.2.1 p (hΩs_sub hp).1).1 hP hIn1'
    have h2 := s34d_q0_atlasSame_inChart (R₂ p) (hCh2.2.2.2.2.2.2.2.1 p (hΩs_sub hp).2).1 hP hIn2'
    refine ⟨j1_ab (ab1', ab2') t, j2_ab (ab1', ab2') t, h1.1, h2.1, ?_⟩
    rw [h1.2]
    let s := eSky (j1_ab (ab1', ab2') t) (j2_ab (ab1', ab2') t) ⟨⟨(ab1', ab2'), t⟩, ⟨rfl, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    dsimp only [s]; rw [Equiv.symm_apply_apply]; exact hMem c hc
  · intro p hp ab1 ab2 z hz1 hz2 j₁ j₂ hc1 hc2
    have hSw1 : chartSwap₁ (chartSwap₁_bar j₁) = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2 : chartSwap₂ (chartSwap₂_bar j₂) = j₂ := (hCh2.2.2.2.1 j₂).1
    obtain ⟨hIn1, hIn2, hMem⟩ := (hCr j₁ j₂ (ab1, ab2)).2.2.2.2 p (hΩs_sub_cr j₁ j₂ (ab1, ab2) hp) z
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz1,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hz2⟩ hc1 hc2
    refine ⟨hIn1, hIn2, fun c hc => ?_⟩
    rcases Set.mem_iUnion.mp (hMem c hc) with ⟨t, ht⟩
    have hLift : ∀ (j₁' : Fin n₁) (j₂' : Fin n₂), j₁' = j₁ → j₂' = j₂ →
        ∀ q ∈ Uu_cr j₁ j₂ (ab1, ab2) t,
          q ∈ ⋃ s : Fin (Fintype.card (CrIdx j₁' j₂')),
            Uu_cr j₁' j₂' ((eCr j₁' j₂').symm s).1 ((eCr j₁' j₂').symm s).2 := by
      rintro j₁' j₂' rfl rfl q hq
      refine Set.mem_iUnion.mpr ⟨eCr j₁' j₂' ⟨(ab1, ab2), t⟩, ?_⟩
      rw [Equiv.symm_apply_apply]; exact hq
    rcases Set.mem_iUnion.mp (hLift _ _ hSw1 hSw2 _ ht) with ⟨s, hs⟩
    refine Set.mem_iUnion.mpr ⟨Fin.natAdd _ s, ?_⟩
    dsimp only [U_u]; rw [Fin.addCases_right]
    exact hs

end ProjectiveTwistorEinsteinGerms.Cards

end
