module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_designA_square_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_gluing_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4a2b1 (`S_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1_v1`)

1. **Clause (1)**: Glues a finite family `(U_p t, P_p t)` of local jointly holomorphic normalized
   unitary comparison units on `W_gl := ⋃ t, U_p t` via `S3.4a1b1` Clause (2) uniqueness on overlaps
   `U_p t₁ ∩ U_p t₂`, compact-subcover uniform Gevrey-1 bounds, and local differential congruence
   for `f1ZAdjoint 0` (`T_f_1`) and `f1ZProd` (`T_h_4b2a`).
2. **Clause (2)**: Assembles `IsRootedOpRealFamilyOverlapGluingV1` verbatim using `S3.4a1m2`
   Clause (1) for B3-anchored module gluing and `S3.4a1b2` for the B4 Design A real-square cocycle.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Minimal Helpers -/

private lemma s34u_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34u_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34u_conjVec_invol p.1) (star_star p.2)

private lemma s34u_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34u_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, mul_assoc])

private lemma s34u_contactSymplect_hom (φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect φ cF (q.1, c • q.2) = ((f1ContactSymplect φ cF q).1, c • (f1ContactSymplect φ cF q).2) := by
  dsimp only [f1ContactSymplect]
  rw [s34u_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34u_contactToPhase_scale]

private lemma s34u_opCompPhaseMap_hom {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]
  rw [s34u_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34u_contactToPhase_scale]

private lemma s34u_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma s34u_sheafLocal_congr_phase {D_src D_tgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ₁ Φ₂ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ₁) (hEq : ∀ q ∈ D_tgt, Φ₁ q = Φ₂ q) :
    f1IsSheafLocalOpMap D_src D_tgt φ Φ₂ := by
  intro Vs Vt hSo hSc hVs hTo hTc hVt hMap2
  have hL := hS Vs Vt hSo hSc hVs hTo hTc hVt fun q hq => by rw [hEq q (hVt hq)]; exact hMap2 hq
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
    fun q hq => by
      have h1 := (hL.2.2.2.2.1 m P hP).2 q hq
      dsimp only at h1 ⊢
      rw [h1, hEq q (hVt hq)]⟩, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

private lemma s34u_familyIsAnalytic_union {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {N : ℕ} {Ω : Set E} {U_p : Fin N → Set F1PhasePt}
    {P_p : Fin N → E → F1ZSym} {P : E → F1ZSym}
    (hΩo : IsOpen Ω)
    (hUo : ∀ t : Fin N, IsOpen (U_p t)) (hUc : ∀ t : Fin N, f1IsConic (U_p t))
    (hPan : ∀ t : Fin N, f4FamilyIsAnalytic m Ω (U_p t) (P_p t))
    (hEq : ∀ p ∈ Ω, ∀ t : Fin N, f1ZEqOn (U_p t) (P p) (P_p t p)) :
    f4FamilyIsAnalytic m Ω (⋃ t : Fin N, U_p t) P := by
  let W : Set F1PhasePt := ⋃ t : Fin N, U_p t
  have hWo : IsOpen W := isOpen_iUnion hUo
  have hWc : f1IsConic W := fun q hq c hc => by
    rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
    exact Set.mem_iUnion.mpr ⟨t, hUc t q ht c hc⟩
  refine ⟨⟨hΩo, hWo, hWc, fun p hp d hd q hq => ?_, fun r => ⟨fun x hx => ?_, fun p hp q hq c hc => ?_⟩⟩,
    fun S K hSc hSsub hKc hKsub => ?_⟩
  · rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
    exact (hEq p hp t d q ht).trans ((hPan t).1.2.2.2.1 p hp d hd q ht)
  · rcases Set.mem_iUnion.mp hx.2 with ⟨t, ht⟩
    exact ((hPan t).1.2.2.2.2 r).1 x ⟨hx.1, ht⟩ |>.congr
      (Filter.eventuallyEq_of_mem ((hΩo.prod (hUo t)).mem_nhds ⟨hx.1, ht⟩) fun z hz =>
        (hEq z.1 hz.1 t (m - r) z.2 hz.2).symm)
  · rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
    have h1 := ((hPan t).1.2.2.2.2 r).2 p hp q ht c hc
    change P_p t p (m - r) q.1 (c • q.2) = c ^ (m - r) * P_p t p (m - r) q.1 q.2 at h1
    change P p (m - r) q.1 (c • q.2) = c ^ (m - r) * P p (m - r) q.1 q.2
    rw [hEq p hp t _ _ (hUc t q ht c hc), hEq p hp t _ _ ht]; exact h1
  · have hBall : ∀ q : K, ∃ (t : Fin N) (r : ℝ), 0 < r ∧ Metric.closedBall q.1 r ⊆ U_p t := fun q => by
      rcases Set.mem_iUnion.mp (hKsub q.2) with ⟨t, ht⟩
      obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp (hUo t) q.1 ht
      exact ⟨t, ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hSub⟩
    choose tq rq hrq hSubq using hBall
    obtain ⟨F_fin, hFcov⟩ := hKc.elim_finite_subcover
      (fun q : K => Metric.ball q.1 (rq q))
      (fun _ => Metric.isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrq ⟨q, hq⟩)⟩)
    have hG_q : ∀ q : K, ∃ M A : ℝ,
        f1DropHasUniformGevrey S (Metric.closedBall q.1 (rq q))
          (fun p => f1ToDrop m (P_p (tq q) p)) M A := fun q =>
      (hPan (tq q)).2 S (Metric.closedBall q.1 (rq q)) hSc hSsub (isCompact_closedBall q.1 (rq q)) (hSubq q)
    choose Mq Aq hGq using hG_q
    let M : ℝ := ∑ q ∈ F_fin, Mq q
    let A : ℝ := 1 + ∑ q ∈ F_fin, Aq q
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun q _ => (hGq q).1
    have hAsum0 : 0 ≤ ∑ q ∈ F_fin, Aq q :=
      Finset.sum_nonneg fun q _ => le_of_lt (hGq q).2.1
    have hA0 : 0 < A := by linarith
    refine ⟨M, A, hM0, hA0, fun p hp => ⟨hM0, hA0, fun r z hz => ?_⟩⟩
    rcases Set.mem_iUnion₂.mp (hFcov hz) with ⟨q, hqF, hzB⟩
    have hzC : z ∈ Metric.closedBall q.1 (rq q) := Metric.ball_subset_closedBall hzB
    have hSub_z : z ∈ U_p (tq q) := hSubq q hzC
    have hEq_z : P p (m - r) z.1 z.2 = P_p (tq q) p (m - r) z.1 z.2 :=
      hEq p (hSsub hp) (tq q) (m - r) z hSub_z
    have hBnd := ((hGq q).2.2 p hp).2.2 r z hzC
    have hMq_le : Mq q ≤ M :=
      Finset.single_le_sum (fun x _ => (hGq x).1) hqF
    have hAq_le : Aq q ≤ A := by
      have h1 : Aq q ≤ ∑ x ∈ F_fin, Aq x :=
        Finset.single_le_sum (fun x _ => le_of_lt (hGq x).2.1) hqF
      linarith
    change ‖P p (m - r) z.1 z.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [hEq_z]
    calc ‖P_p (tq q) p (m - r) z.1 z.2‖
        ≤ Mq q * (Aq q) ^ r * (r.factorial : ℝ) := hBnd
      _ ≤ M * A ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMq_le (pow_le_pow_left₀ (le_of_lt (hGq q).2.1) hAq_le r)
              (pow_nonneg (le_of_lt (hGq q).2.1) r) hM0)
            (Nat.cast_nonneg _)

private lemma s34u_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKsub => hP.2.2.2.2 K hKc (hKsub.trans hSub)⟩

private lemma s34u_familyIsAnalytic_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {p : E} (hp : p ∈ Ω) : f1ZIsAnalytic m U (P p) :=
  ⟨hP.1.2.2.2.1 p hp, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 p hp⟩,
   fun K hKc hKsub => by
     obtain ⟨M, A, _, _, hG⟩ := hP.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hKsub
     exact ⟨M, A, hG p rfl⟩⟩

/-! ### Section 2: Main Proof (`S_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1_v1`) -/

theorem S_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    (hSqCoc : T_h_4c2d_lorentz_family_designA_square_cocycle_v1)
    (hGlMod : T_h_4c2d_lorentz_family_gluing_mod_v1) :
    T_h_4c2d_lorentz_family_gluing_patch_union_v1_projective_v1 := by
  refine ⟨?_, ?_⟩
  · -- Clause (1): Finite-patch union gluing
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar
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
      i₁ i₂ N U_p P_p
    dsimp only
    intro hCh1 hCh1b hCh2 hCh2b hΩgl_o hΩgl_sub hPatches
    let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
    let Rbar₁ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₁) := fun p => conjOpTuple (R₁_bar (h4ConjParamV1 p))
    let Rbar₂ : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₂) := fun p => conjOpTuple (R₂_bar (h4ConjParamV1 p))
    let J_rev₁ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₁) (Fin n₁) := fun p => conjCalibratedAffineHom (J_aff₁_bar (h4ConjParamV1 p))
    let J_rev₂ : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₂) (Fin n₂) := fun p => conjCalibratedAffineHom (J_aff₂_bar (h4ConjParamV1 p))
    let j₁ : Fin n₁ := chartSwap₁ i₁; let j₂ : Fin n₂ := chartSwap₂ i₂
    let a₁ : ι := ref₁_bar i₁; let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ j₁; let b₂ : ι := ref₂ j₂
    let W_gl : Set F1PhasePt := ⋃ t : Fin N, U_p t
    have hCh1_0 := hCh1.2.2.2.2.2.2.2.1; have hCh2_0 := hCh2.2.2.2.2.2.2.2.1
    have hCh2b_0 := hCh2b.2.2.2.2.2.2.2.1
    have hCh1_3 := hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCh2_3 := hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWgl_o : IsOpen W_gl := isOpen_iUnion fun t => (hPatches t).1
    have hWgl_c : f1IsConic W_gl := fun q hq c hc => by
      rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
      exact Set.mem_iUnion.mpr ⟨t, (hPatches t).2.1 q ht c hc⟩
    have hWgl_sec : W_gl ⊆ f1ConicSector := Set.iUnion_subset fun t => (hPatches t).2.2.1
    -- Helper: fiberwise `O_p`, `Obar_p`, and sheaf-local `(φ_L, φ_R)` on any open conic `D_tgt ⊆ W_gl`.
    have hUniq_on : ∀ p ∈ Ω_gl, ∀ (D_tgt : Set F1PhasePt) (P1 P2 : F1ZSym),
        IsOpen D_tgt → f1IsConic D_tgt → D_tgt ⊆ W_gl →
        g5IsNormalizedUnitary D_tgt P1 → g5IsNormalizedUnitary D_tgt P2 →
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
          Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
            (f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂) q)) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ A))
              (g5Ad P1 m ((O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
          Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
            (f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂) q)) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ A))
              (g5Ad P2 m ((O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A)))) →
        f1ZEqOn D_tgt P1 P2 := fun p hp D_tgt P1 P2 hDo hDc hDsub hP1 hP2 hInt1 hInt2 => by
      have h12 := hΩgl_sub hp
      have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34u_h4ConjParam_invol]; exact h12.2
      have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 h12.1))
      have hOpb_raw := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p h12.1))
      have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
        hRefRig.1 (hCh2b_0 _ hpb2).1 (hCh2_0 p h12.2).2.1
      rw [hLam] at hOpb_raw
      have hObar : IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ConjParamOpV1 O p) := by
        have h := hConjOp.1 hOpb_raw
        rw [star_star] at h
        exact h
      have hRbar2 := (hCh2_0 p h12.2).2.1
      let Φ_J1 : F1PhasePt → F1PhasePt := opCompPhaseMap (Rbar₁ p) (J_rev₁ p) i₁ j₁
      let Φ_J2 : F1PhasePt → F1PhasePt := opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
      let Φ_b : F1PhasePt → F1PhasePt := f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂)
      let Φ_a : F1PhasePt → F1PhasePt := f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂)
      let Φ : F1PhasePt → F1PhasePt := fun q => Φ_J2 (Φ_b q)
      have hD_Dt1 : D_tgt ⊆ opCompDtgt (Rbar₁ p) (R₁ p) (J_rev₁ p) i₁ j₁ := fun q hq => by
        rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).1 ht
      have hD_Ob : D_tgt ⊆ (O p.1 p.2).OOp b₁ b₂ := fun q hq => by
        rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).2.1 ht
      have hD_Mb_tgt : Set.MapsTo Φ_b D_tgt (U_tgt₂ i₂) := fun q hq => by
        rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).2.2.1 ht
      have hUtgt2 := hCh2.2.2.2.2.2.2.2.2.1 i₂
      have hD_Mb : Set.MapsTo Φ_b D_tgt (opCompDtgt (Rbar₂ p) (R₂ p) (J_rev₂ p) i₂ j₂) :=
        fun q hq => hUtgt2.2.2.2 p h12.2 (hD_Mb_tgt hq)
      have hD_MJ1 : Set.MapsTo Φ_J1 D_tgt ((h4ConjParamOpV1 O p).OOp a₁ a₂) := fun q hq => by
        rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).2.2.2.1 ht
      have hD_PhEq : ∀ q ∈ D_tgt, Φ_a (Φ_J1 q) = Φ q := fun q hq => by
        rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.1 q ht
      have hRbar2_sub : (Rbar₂ p).UOp i₂ ⊆ (h4ConjParamOpV1 O p).UOp a₂ :=
        fun _ hq => ((hCh2_0 p h12.2).2.2.2.1.1 i₂).2.2 hq
      have hR2_sub : (R₂ p).UOp j₂ ⊆ (O p.1 p.2).UOp b₂ := ((hCh2_0 p h12.2).2.2.1.1 j₂).2.2
      intro d q hq
      rcases Set.mem_iUnion.mp (hDsub hq) with ⟨t, ht⟩
      let V : Set F1PhasePt := D_tgt ∩ U_p t
      have hVo : IsOpen V := hDo.inter (hPatches t).1
      have hVc : f1IsConic V := fun z ⟨h1, h2⟩ c hc => ⟨hDc z h1 c hc, (hPatches t).2.1 z h2 c hc⟩
      have hV_sec : V ⊆ f1ConicSector := fun _ h => hWgl_sec (hDsub h.1)
      have hRbar2_o := (hRbar2.1.1 i₂).1; have hRbar2_c := (hRbar2.1.1 i₂).2
      have hRbar2_sec : (Rbar₂ p).UOp i₂ ⊆ f1ConicSector := (hRbar2.2.2.2.2.1 i₂).1
      have hObar_Oa_o := (hObar.1.2.1 a₁ a₂).1; have hObar_Oa_c := (hObar.1.2.1 a₁ a₂).2.1
      have hObar_Oa_sec : (h4ConjParamOpV1 O p).OOp a₁ a₂ ⊆ f1ConicSector :=
        fun _ h => (hObar.2.2.2.2.1 a₁).1 ((hObar.1.2.1 a₁ a₂).2.2 h)
      have hObar_Ua2_o := (hObar.1.1 a₂).1; have hObar_Ua2_c := (hObar.1.1 a₂).2
      have hObar_Ua2_sec : (h4ConjParamOpV1 O p).UOp a₂ ⊆ f1ConicSector := (hObar.2.2.2.2.1 a₂).1
      have hΦa_cont : ContinuousOn Φ_a ((h4ConjParamOpV1 O p).OOp a₁ a₂) :=
        (hDarb.1 hObar_Ua2_o hObar_Ua2_c hObar_Ua2_sec hObar_Oa_o hObar_Oa_c hObar_Oa_sec
          (fun _ hz => (hObar.1.2.1 a₂ a₁).2.2 ((hObar.2.2.2.2.2.1 a₁ a₂).2 hz))
          (fun z _ c hc => s34u_contactSymplect_hom _ _ z hc)
          (hObar.2.1 a₁ a₂)).1.continuousOn
      have hSL_L : f1IsSheafLocalOpMap ((Rbar₂ p).UOp i₂) V
          (fun A => JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ A)) Φ := by
        have hOa_inter_o : IsOpen ((Rbar₁ p).UOp i₁ ∩ (h4ConjParamOpV1 O p).OOp a₁ a₂) :=
          ((hCh1_0 p h12.1).2.1.1.1 i₁).1.inter hObar_Oa_o
        have hOa_inter_c : f1IsConic ((Rbar₁ p).UOp i₁ ∩ (h4ConjParamOpV1 O p).OOp a₁ a₂) :=
          fun z ⟨h1, h2⟩ c hc => ⟨((hCh1_0 p h12.1).2.1.1.1 i₁).2 z h1 c hc, hObar_Oa_c z h2 c hc⟩
        have hMap_J1 : Set.MapsTo Φ_J1 V ((Rbar₁ p).UOp i₁ ∩ (h4ConjParamOpV1 O p).OOp a₁ a₂) := fun z hz =>
          ⟨(hD_Dt1 hz.1).2.2.2, hD_MJ1 hz.1⟩
        have hComp := hB2a.2.2.2.2.1 ((Rbar₂ p).UOp i₂) ((Rbar₁ p).UOp i₁ ∩ (h4ConjParamOpV1 O p).OOp a₁ a₂) V
          ((h4ConjParamOpV1 O p).phiOp a₁ a₂) (JOp₁ p i₁) Φ_a Φ_J1
          hOa_inter_o hOa_inter_c (hΦa_cont.mono Set.inter_subset_right)
          (fun z _ c hc => s34u_contactSymplect_hom _ _ z hc) hMap_J1
          (s34u_sheafLocal_mono (hObar.2.1 a₁ a₂) hRbar2_sub Set.inter_subset_right)
          (s34u_sheafLocal_mono ((hCh1_3 p h12.1).1 i₁).1 Set.inter_subset_left (fun _ hz => hD_Dt1 hz.1))
        exact s34u_sheafLocal_congr_phase hComp fun z hz => hD_PhEq z hz.1
      have hUtgt2_sub_U2 : U_tgt₂ i₂ ⊆ (O p.1 p.2).UOp b₂ :=
        fun _ hz => hR2_sub (hUtgt2.2.2.2 p h12.2 hz).1
      have hΦJ2_cont : ContinuousOn Φ_J2 (U_tgt₂ i₂) :=
        (hDarb.1 hRbar2_o hRbar2_c hRbar2_sec hUtgt2.1 hUtgt2.2.1 hUtgt2.2.2.1
          (fun _ hz => (hUtgt2.2.2.2 p h12.2 hz).2.2.2) (fun z _ c hc => s34u_opCompPhaseMap_hom _ _ _ _ z hc)
          (s34u_sheafLocal_mono ((hCh2_3 p h12.2).1 i₂).1 subset_rfl (hUtgt2.2.2.2 p h12.2))).1.continuousOn
      have hSL_R : f1IsSheafLocalOpMap ((Rbar₂ p).UOp i₂) V
          (fun A => (O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A)) Φ :=
        hB2a.2.2.2.2.1 ((Rbar₂ p).UOp i₂) (U_tgt₂ i₂) V
          (JOp₂ p i₂) ((O p.1 p.2).phiOp b₁ b₂) Φ_J2 Φ_b hUtgt2.1 hUtgt2.2.1 hΦJ2_cont
          (fun z _ c hc => s34u_opCompPhaseMap_hom _ _ _ _ z hc) (fun _ hz => hD_Mb_tgt hz.1)
          (s34u_sheafLocal_mono ((hCh2_3 p h12.2).1 i₂).1 subset_rfl (hUtgt2.2.2.2 p h12.2))
          (s34u_sheafLocal_mono (hOp.2.1 b₁ b₂) hUtgt2_sub_U2 (fun _ hz => hD_Ob hz.1))
      have hMap_Φ : Set.MapsTo Φ V ((Rbar₂ p).UOp i₂) := fun z hz => (hD_Mb hz.1).2.2.2
      obtain ⟨P_can, _, _, hCan_uniq⟩ := hDarb.2.1 hRbar2_o hRbar2_c hRbar2_sec hVo hVc hV_sec hMap_Φ
        (fun z _ c hc => by dsimp only [Φ, Φ_b, Φ_J2]; rw [s34u_contactSymplect_hom _ _ z hc, s34u_opCompPhaseMap_hom _ _ _ _ _ hc])
        hSL_R hSL_L
      have h1 := hCan_uniq P1
        (s34u_f1ZIsAnalytic_mono hVo hVc Set.inter_subset_left hP1.1)
        ⟨fun d' hd' z hz => hP1.2.1.1 d' hd' z hz.1, fun z hz => hP1.2.1.2 z hz.1⟩
        (fun d' z hz => hP1.2.2.1 d' z hz.1)
        (fun Vs Vt hSo hSc hVs hTo hTc hVt hM m A hA =>
          hInt1 Vs Vt hSo hSc hVs hTo hTc (hVt.trans Set.inter_subset_left) hM m A hA)
      have h2 := hCan_uniq P2
        (s34u_f1ZIsAnalytic_mono hVo hVc Set.inter_subset_left hP2.1)
        ⟨fun d' hd' z hz => hP2.2.1.1 d' hd' z hz.1, fun z hz => hP2.2.1.2 z hz.1⟩
        (fun d' z hz => hP2.2.2.1 d' z hz.1)
        (fun Vs Vt hSo hSc hVs hTo hTc hVt hM m A hA =>
          hInt2 Vs Vt hSo hSc hVs hTo hTc (hVt.trans Set.inter_subset_left) hM m A hA)
      exact (h1 d q ⟨hq, ht⟩).trans (h2 d q ⟨hq, ht⟩).symm
    -- Define the canonical glued symbol `P` pointwise on `W_gl`.
    classical
    let P : H1PassiveParameterV1 k → F1ZSym := fun p d y q =>
      if h : ∃ t : Fin N, (y, q) ∈ U_p t then P_p h.choose p d y q else 0
    have hP_eq_patch : ∀ p ∈ Ω_gl, ∀ t : Fin N, f1ZEqOn (U_p t) (P p) (P_p t p) := fun p hp t d q hq => by
      have hEx : ∃ t' : Fin N, (q.1, q.2) ∈ U_p t' := ⟨t, hq⟩
      change (if h : ∃ t' : Fin N, (q.1, q.2) ∈ U_p t' then P_p h.choose p d q.1 q.2 else 0) = P_p t p d q.1 q.2
      simp only [hEx, ↓reduceDIte]
      let t' := hEx.choose
      have ht' : q ∈ U_p t' := hEx.choose_spec
      let D := U_p t' ∩ U_p t
      have hDo : IsOpen D := (hPatches t').1.inter (hPatches t).1
      have hDc : f1IsConic D := fun z ⟨h1, h2⟩ c hc => ⟨(hPatches t').2.1 z h1 c hc, (hPatches t).2.1 z h2 c hc⟩
      have hDsub : D ⊆ W_gl := fun _ h => Set.mem_iUnion.mpr ⟨t, h.2⟩
      have hUt'_mono : g5IsNormalizedUnitary D (P_p t' p) :=
        ⟨s34u_f1ZIsAnalytic_mono hDo hDc Set.inter_subset_left ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.1.1,
         ⟨fun d' hd' z hz => ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.1 d' hd' z hz.1,
          fun z hz => ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.2 z hz.1⟩,
         fun d' z hz => ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.1 d' z hz.1,
         fun d' z hz => ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.2 d' z hz.1⟩
      have hUt_mono : g5IsNormalizedUnitary D (P_p t p) :=
        ⟨s34u_f1ZIsAnalytic_mono hDo hDc Set.inter_subset_right ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.1,
         ⟨fun d' hd' z hz => ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.1 d' hd' z hz.2,
          fun z hz => ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.2 z hz.2⟩,
         fun d' z hz => ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.1 d' z hz.2,
         fun d' z hz => ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.2 d' z hz.2⟩
      exact hUniq_on p hp D (P_p t' p) (P_p t p) hDo hDc hDsub hUt'_mono hUt_mono
        (fun Vs Vt hSo hSc hVs hTo hTc hVt hM m A hA =>
          ((hPatches t').2.2.2.2.2 p hp).2.2.2.2.2.2 Vs Vt hSo hSc hVs hTo hTc (hVt.trans Set.inter_subset_left) hM m A hA)
        (fun Vs Vt hSo hSc hVs hTo hTc hVt hM m A hA =>
          ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.2 Vs Vt hSo hSc hVs hTo hTc (hVt.trans Set.inter_subset_right) hM m A hA)
        d q ⟨ht', hq⟩
    have hP_an : f4FamilyIsAnalytic 0 Ω_gl W_gl P :=
      s34u_familyIsAnalytic_union hΩgl_o (fun t => (hPatches t).1) (fun t => (hPatches t).2.1)
        (fun t => (hPatches t).2.2.2.1) hP_eq_patch
    have hPadj_eq : ∀ p ∈ Ω_gl, ∀ t : Fin N, f1ZEqOn (U_p t) (f1ZAdjoint 0 (P p)) (f1ZAdjoint 0 (P_p t p)) :=
      fun p hp t => hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 (U_p t) (hPatches t).1 (hPatches t).2.1 0 (P p) (P_p t p) (hP_eq_patch p hp t)
    have hPadj_an : f4FamilyIsAnalytic 0 Ω_gl W_gl (fun p => f1ZAdjoint 0 (P p)) :=
      s34u_familyIsAnalytic_union hΩgl_o (fun t => (hPatches t).1) (fun t => (hPatches t).2.1)
        (fun t => (hPatches t).2.2.2.2.1) hPadj_eq
    refine ⟨P, hWgl_o, hWgl_c, hWgl_sec, hP_an, hPadj_an, hP_eq_patch, fun p hp => ?_⟩
    have hP_unit : g5IsNormalizedUnitary W_gl (P p) := by
      refine ⟨s34u_familyIsAnalytic_at hP_an hp, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro d hd q hq; rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        rw [hP_eq_patch p hp t d q ht]; exact ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.1 d hd q ht
      · intro q hq; rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        rw [hP_eq_patch p hp t 0 q ht]; exact ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.1.2 q ht
      · intro d q hq; rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        have hProd := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (U_p t) 0 0
          (f1ZAdjoint 0 (P p)) (f1ZAdjoint 0 (P_p t p)) (P p) (P_p t p) (hPatches t).1 (hPadj_eq p hp t) (hP_eq_patch p hp t)
        exact (hProd d q ht).trans (((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.1 d q ht)
      · intro d q hq; rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩
        have hProd := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (U_p t) 0 0
          (P p) (P_p t p) (f1ZAdjoint 0 (P p)) (f1ZAdjoint 0 (P_p t p)) (hPatches t).1 (hP_eq_patch p hp t) (hPadj_eq p hp t)
        exact (hProd d q ht).trans (((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.1.2.2.2 d q ht)
    have hP_int : ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar₂ p).UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
        Set.MapsTo (fun q => opCompPhaseMap (Rbar₂ p) (J_rev₂ p) i₂ j₂
          (f1ContactSymplect ((O p.1 p.2).phiY b₁ b₂) ((O p.1 p.2).cY b₁ b₂) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₁ p i₁ ((h4ConjParamOpV1 O p).phiOp a₁ a₂ A))
            (g5Ad (P p) m ((O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A))) := by
      intro Vs Vt hSo hSc hVs hTo hTc hVt hMap m A hA d q hq
      rcases Set.mem_iUnion.mp (hVt hq) with ⟨t, ht⟩
      let V' : Set F1PhasePt := Vt ∩ U_p t
      have hV'o : IsOpen V' := hTo.inter (hPatches t).1
      have hV'c : f1IsConic V' := fun z ⟨h1, h2⟩ c hc => ⟨hTc z h1 c hc, (hPatches t).2.1 z h2 c hc⟩
      have hInt_t := ((hPatches t).2.2.2.2.2 p hp).2.2.2.2.2.2 Vs V' hSo hSc hVs hV'o hV'c Set.inter_subset_right
        (fun _ hz => hMap hz.1) m A hA d q ⟨hq, ht⟩
      have hAd_eq : f1ZEqOn (U_p t)
          (g5Ad (P_p t p) m ((O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A)))
          (g5Ad (P p) m ((O p.1 p.2).phiOp b₁ b₂ (JOp₂ p i₂ A))) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (U_p t) m 0 _ _ _ _ (hPatches t).1
          (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (U_p t) 0 m _ _ _ _ (hPatches t).1
            (fun d' z hz => (hP_eq_patch p hp t d' z hz).symm) (fun _ _ _ => rfl))
          (fun d' z hz => (hPadj_eq p hp t d' z hz).symm)
      exact hInt_t.trans (hAd_eq d q ht)
    refine ⟨hP_unit,
      Set.iUnion_subset fun t => ((hPatches t).2.2.2.2.2 p hp).1,
      Set.iUnion_subset fun t => ((hPatches t).2.2.2.2.2 p hp).2.1,
      fun q hq => by rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩; exact hCh2.2.2.2.2.2.2.2.2.1 i₂ |>.2.2.2 p (hΩgl_sub hp).2 (((hPatches t).2.2.2.2.2 p hp).2.2.1 ht),
      fun q hq => by rcases Set.mem_iUnion.mp hq with ⟨t, ht⟩; exact ((hPatches t).2.2.2.2.2 p hp).2.2.2.1 ht,
      hP_int,
      fun P' hP'u hP'int => hUniq_on p hp W_gl P' (P p) hWgl_o hWgl_c subset_rfl hP'u hP_unit hP'int hP_int⟩
  · -- Clause (2): Full `IsRootedOpRealFamilyOverlapGluingV1` assembly
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω₁ Ω₂ Ω_gl ρ₁ ρ₁_bar ρ₂ ρ₂_bar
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
      W_gl W_gl_bar W_sq_gl P P_bar
    dsimp only
    intro hCh1 hCh1b hCh2 hCh2b hΩgl_o hΩgl_sub hGl_un hGl_bar hSky_gl hWsq hSky_sq
    let Ωbar₁ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₁
    let Ωbar₂ : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω₂
    have hCh1_0 := hCh1.2.2.2.2.2.2.2.1; have hCh1b_0 := hCh1b.2.2.2.2.2.2.2.1
    have hCh2_0 := hCh2.2.2.2.2.2.2.2.1; have hCh2b_0 := hCh2b.2.2.2.2.2.2.2.1
    have hCh1_3 := hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCh1b_3 := hCh1b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCh2_3 := hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCh2b_3 := hCh2b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCh1_5 := hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hCh2_5 := hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hInter : Ω_gl ∩ Ω_gl = Ω_gl := Set.inter_self Ω_gl
    rw [IsRootedOpRealFamilyOverlapGluingV1, hInter]
    refine ⟨hGl_un, hSky_gl, ?_, ⟨W_sq_gl, ?_, hSky_sq⟩⟩
    · -- Module gluing via `hGlMod` (`S3.4a1m2` Clause 1)
      intro p hp i₁ i₂ W_src W_tgt
      dsimp only
      intro hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps d v hv
      have h12 := hΩgl_sub hp
      have hpb1 : h4ConjParamV1 p ∈ Ωbar₁ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁; rw [s34u_h4ConjParam_invol]; exact h12.1
      have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34u_h4ConjParam_invol]; exact h12.2
      have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 h12.1))
      have hOpb_raw := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p h12.1))
      have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
        hRefRig.1 (hCh2b_0 _ hpb2).1 (hCh2_0 p h12.2).2.1
      rw [hLam] at hOpb_raw
      have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₁_bar (h4ConjParamV1 p)) := by
        have h := (hCh1b_0 _ hpb1).1; rwa [hLam] at h
      have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₂_bar (h4ConjParamV1 p)) := by
        have h := (hCh2b_0 _ hpb2).1; rwa [hLam] at h
      have hJorig : IsCalibratedAffineComparison (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
          (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (J_aff_orig₁_bar (h4ConjParamV1 p)) := by
        have h := (hCh1b.2.2.2.2.1.2.2.2.1 (h4ConjParamV1 p) hpb1).1; simpa only [s34u_h4ConjParam_invol] using h
      have hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine (R₁_bar (h4ConjParamV1 p)))
          (conjCalibratedAffineTuple (opToCalibratedAffine (R₁ p))) (J_aff₁_bar (h4ConjParamV1 p)) := by
        have h := (hCh1b_0 _ hpb1).2.2.2.2.2.2.2.2.2.2.1
        dsimp only at h
        rw [s34u_h4ConjParam_invol] at h
        exact h
      have hJ2b : IsCalibratedAffineComparison (opToCalibratedAffine (R₂_bar (h4ConjParamV1 p)))
          (conjCalibratedAffineTuple (opToCalibratedAffine (R₂ p))) (J_aff₂_bar (h4ConjParamV1 p)) := by
        have h := (hCh2b_0 _ hpb2).2.2.2.2.2.2.2.2.2.2.1
        dsimp only at h
        rw [s34u_h4ConjParam_invol] at h
        exact h
      rcases hCh1_5 p h12.1 with ⟨K_ep1, K_epBar1, γ₁, γBar₁, fγ1, fγB1, C₁, Cbar₁, old₁, oldBar₁, h5_1⟩
      rcases hCh2_5 p h12.2 with ⟨K_ep2, K_epBar2, γ₂, γBar₂, fγ2, fγB2, C₂, Cbar₂, old₂, oldBar₂, h5_2⟩
      let _ := fγ1; let _ := fγB1; let _ := fγ2; let _ := fγB2
      have hGl_p := (hGl_un i₁ i₂).2.2.2.2.2 p hp
      exact (hGlMod (L p.1 p.2) O p (fun s i q => (s, q) ∈ F.base.labelledCore i) F.base.rootAtlas (J_aff_orig₁_bar (h4ConjParamV1 p))
        n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂ (R₁ p) (R₁_bar (h4ConjParamV1 p)) (R₂ p) (R₂_bar (h4ConjParamV1 p))
        (h_from₁ p) (h_from₁_bar (h4ConjParamV1 p)) (h_from₂ p) (h_from₂_bar (h4ConjParamV1 p))
        (J_aff₁ p) (J_aff₁_bar (h4ConjParamV1 p)) (J_aff₂ p) (J_aff₂_bar (h4ConjParamV1 p))
        (JOp₁ p) (JOp₂ p) (jMod₁ p) (jMod₂ p) (comp₁ p) (comp₂ p)
        K_ep1 K_epBar1 K_ep2 K_epBar2 C₁ Cbar₁ C₂ Cbar₂ old₁ oldBar₁ old₂ oldBar₂
        i₁ i₂ (W_gl i₁ i₂) (P p i₁ i₂)
        hOp hOpb_raw (hCh1_0 p h12.1).1 hR1b (hCh2_0 p h12.2).1 hR2b
        (hCh1_0 p h12.1).2.2.1 (hCh1_0 p h12.1).2.2.2.1 (hCh2_0 p h12.2).2.2.1 (hCh2_0 p h12.2).2.2.2.1
        (hCh1_0 p h12.1).2.2.2.2.2.2.2.1 (hCh1b_0 _ hpb1).2.2.2.2.2.2.2.1
        (hCh2_0 p h12.2).2.2.2.2.2.2.2.1 (hCh2b_0 _ hpb2).2.2.2.2.2.2.2.1
        hJorig (hCh1_0 p h12.1).2.2.2.2.2.2.2.2.2.2.1 hJ1b (hCh2_0 p h12.2).2.2.2.2.2.2.2.2.2.2.1 hJ2b
        h5_1.1 h5_1.2.1 h5_1.2.2.1 h5_1.2.2.2.1 h5_1.2.2.2.2.1 h5_1.2.2.2.2.2.1 h5_1.2.2.2.2.2.2.1
        h5_1.2.2.2.2.2.2.2.1 h5_1.2.2.2.2.2.2.2.2.2.2.1
        h5_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h5_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        h5_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h5_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        h5_2.1 h5_2.2.1 h5_2.2.2.1 h5_2.2.2.2.1 h5_2.2.2.2.2.1 h5_2.2.2.2.2.2.1 h5_2.2.2.2.2.2.2.1
        h5_2.2.2.2.2.2.2.2.1 h5_2.2.2.2.2.2.2.2.2.2.2.1
        h5_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h5_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        h5_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h5_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hGl_un i₁ i₂).1 (hGl_un i₁ i₂).2.1 (hGl_un i₁ i₂).2.2.1
        hGl_p.1 hGl_p.2.1 hGl_p.2.2.1 hGl_p.2.2.2.1 hGl_p.2.2.2.2.1 hGl_p.2.2.2.2.2.1).1
        W_src W_tgt hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps d v hv
    · -- B4 Design A paired complex real-square gluing cocycle via `hSqCoc` (`S3.4a1b2`)
      intro j₁ j₂
      have hSq := hWsq j₁ j₂
      refine ⟨hSq.1, hSq.2.1, hSq.2.2.1, hSq.2.2.2.1, fun p hp => ?_⟩
      have hSq_p := hSq.2.2.2.2 p hp
      refine ⟨hSq_p.1, hSq_p.2.1, hSq_p.2.2, ?_⟩
      have h12 := hΩgl_sub hp
      have hpb : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_gl := by
        change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_gl; rw [s34u_h4ConjParam_invol]; exact hp
      have hpb1 : h4ConjParamV1 p ∈ Ωbar₁ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁; rw [s34u_h4ConjParam_invol]; exact h12.1
      have hpb2 : h4ConjParamV1 p ∈ Ωbar₂ := by change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₂; rw [s34u_h4ConjParam_invol]; exact h12.2
      have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 h12.1))
      have hOpb_raw := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p h12.1))
      have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
        hRefRig.1 (hCh2b_0 _ hpb2).1 (hCh2_0 p h12.2).2.1
      rw [hLam] at hOpb_raw
      have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₁_bar (h4ConjParamV1 p)) := by
        have h := (hCh1b_0 _ hpb1).1; rwa [hLam] at h
      have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (R₂_bar (h4ConjParamV1 p)) := by
        have h := (hCh2b_0 _ hpb2).1; rwa [hLam] at h
      let i₁ := chartSwap₁_bar j₁; let i₂ := chartSwap₂_bar j₂
      have hSw1 : chartSwap₁ i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
      have hSw2 : chartSwap₂ i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
      have hGl_p := (hGl_un i₁ i₂).2.2.2.2.2 p hp
      have hGlb_p := (hGl_bar j₁ j₂).2.2.2 (h4ConjParamV1 p) hpb
      have hJOp1_sl := ((hCh1_3 p h12.1).1 i₁).1; rw [hSw1] at hJOp1_sl
      have hJOp2_sl := ((hCh2_3 p h12.2).1 i₂).1; rw [hSw2] at hJOp2_sl
      have hJOp1b_sl : f1IsSheafLocalOpMap ((conjOpTuple (R₁ p)).UOp j₁)
          (opCompDtgt (conjOpTuple (R₁ p)) (R₁_bar (h4ConjParamV1 p)) (conjCalibratedAffineHom (J_aff₁ p)) j₁ i₁)
          (JOp₁_bar (h4ConjParamV1 p) j₁)
          (opCompPhaseMap (conjOpTuple (R₁ p)) (conjCalibratedAffineHom (J_aff₁ p)) j₁ i₁) := by
        have h := ((hCh1b_3 _ hpb1).1 j₁).1; simpa only [s34u_h4ConjParam_invol] using h
      have hJOp2b_sl : f1IsSheafLocalOpMap ((conjOpTuple (R₂ p)).UOp j₂)
          (opCompDtgt (conjOpTuple (R₂ p)) (R₂_bar (h4ConjParamV1 p)) (conjCalibratedAffineHom (J_aff₂ p)) j₂ i₂)
          (JOp₂_bar (h4ConjParamV1 p) j₂)
          (opCompPhaseMap (conjOpTuple (R₂ p)) (conjCalibratedAffineHom (J_aff₂ p)) j₂ i₂) := by
        have h := ((hCh2b_3 _ hpb2).1 j₂).1; simpa only [s34u_h4ConjParam_invol] using h
      rw [hSw1, hSw2] at hGl_p
      exact hSqCoc hOp hOpb_raw (hCh1_0 p h12.1).1 hR1b (hCh2_0 p h12.2).1 hR2b
        (hCh1_0 p h12.1).2.2.1 (hCh1_0 p h12.1).2.2.2.1 (hCh2_0 p h12.2).2.2.1 (hCh2_0 p h12.2).2.2.2.1
        hSw1 hSw2 hJOp1_sl hJOp1b_sl hJOp2_sl hJOp2b_sl
        ((hCh1_3 p h12.1).2.1 j₁).1 ((hCh1_3 p h12.1).2.1 j₁).2
        ((hCh2_3 p h12.2).2.1 j₂).1 ((hCh2_3 p h12.2).2.1 j₂).2
        (hGl_un i₁ i₂).1 (hGl_un i₁ i₂).2.1 (hGl_un i₁ i₂).2.2.1
        hGl_p.1 hGl_p.2.1 hGl_p.2.2.1 hGl_p.2.2.2.1 hGl_p.2.2.2.2.1 hGl_p.2.2.2.2.2.1
        (hGl_bar j₁ j₂).1 (hGl_bar j₁ j₂).2.1 (hGl_bar j₁ j₂).2.2.1
        hGlb_p.1
        (by simpa only [s34u_h4ConjParam_invol] using hGlb_p.2.1)
        hGlb_p.2.2.1
        (by simpa only [s34u_h4ConjParam_invol] using hGlb_p.2.2.2.1)
        (by simpa only [h4ConjParamOpV1, s34u_h4ConjParam_invol] using hGlb_p.2.2.2.2.1)
        (by simpa only [h4ConjParamOpV1, s34u_h4ConjParam_invol] using hGlb_p.2.2.2.2.2)
        hSq.1 hSq.2.1 hSq.2.2.1 hSq.2.2.2.1 hSq_p.1 hSq_p.2.1 hSq_p.2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
