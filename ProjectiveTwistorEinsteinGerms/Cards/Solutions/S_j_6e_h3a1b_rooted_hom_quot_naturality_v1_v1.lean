module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a_rooted_op_quot_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1b_rooted_hom_quot_naturality_v1

/-!
# Solution of `T_j_6e_h3a1b_rooted_hom_quot_naturality_v1`

Strategy: the three rooted-operator bijections come from `T_j_6e_h3a1a` (applied to `(O₁, O₂)`,
`(O₁, Q_can₂)`, `(Q_can₁, Q_can₂)`); the calibrated-affine bijections `postBeta₂`, `preBeta₁`, `canR`
are transported through the given Proposition 5.7 source-arrow bijections; the operator-level ones
are conjugates, so the square commutes, and the central spin separates by the source spin.
The existentials are eliminated one level at a time (`Exists.elim`) and the six-fold existential of the
auxiliary lemma is passed in continuation form, so the large goal is not copied per level.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3a1b_moving_comp_left
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι₁ ι₁' ι₂ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₁' : CalibratedAffineTuple ι₁'}
    {C₂ : CalibratedAffineTuple ι₂}
    {g₂ hN₂ : MetricField} {ρ₂ ρ' : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h₁ : CalibratedAffineHom ι₁ ι₁'} {h : CalibratedAffineHom ι₁' ι₂}
    {s : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₁' : IsCalibratedAffineObject Λ C₁')
    (hh₁ : IsCalibratedAffineComparison C₁ C₁' h₁) (hh₁b : h₁.base = id)
    (hAdm₂ : j6eCalPullbackAdm Λ C₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hρ' : ρ' ≤ ρ₂)
    (hArr : IsCalibratedAffinePhysicalArrow C₁' C₂ ρ' E₂ φ₂ ψ₂ h s) :
    (h4CompAffHom C₁' h₁ h).base = h.base ∧
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂
      (h4CompAffHom C₁' h₁ h) s := by
  have hBase : (h4CompAffHom C₁' h₁ h).base = h.base := by
    funext x; change h.base (h₁.base x) = h.base x; simp [hh₁b]
  refine ⟨hBase, ?_⟩
  have hParts := (h57.2.1.1 _ _ C₁' C₂ _ E₂ φ₂ ψ₂ h s).1 hArr
  have hBall : ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ₂ :=
    Metric.ball_subset_ball hρ' hParts.1.2.1
  have hPb2 := (hAdm₂.2 h.base s hParts.1.1 hBall hParts.1.2.2.1 hParts.1.2.2.2).1
  rw [h57.2.1.1]
  refine ⟨by simpa [hBase] using hParts.1, ?_⟩
  rw [hBase]
  have hHomEq :
      { h4CompAffHom C₁' h₁ h with base := id } =
      h4CompAffHom C₁' h₁ { h with base := id } := by
    have hb : (id : MPt → MPt) = fun x => h₁.base x := by funext x; simp [hh₁b]
    exact congrArg (fun b => ({ h4CompAffHom C₁' h₁ h with base := b } : CalibratedAffineHom _ _)) hb
  rw [hHomEq]
  exact hAffComp Λ _ _ _ C₁ C₁' (calibratedAffineBasePullback h.base C₂) h₁ { h with base := id }
    hC₁ hC₁' hPb2 hh₁ hParts.2

private lemma h3a1b_central_ne_one :
    FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) := by
  intro h
  have h00 := congrArg (fun g : FullSpinGroup.Spin => g.1.val 0 0) h
  norm_num [FullSpinGroup.central, FullSpinGroup.minusIdentity] at h00

private lemma h3a1b_hom_bij_diag
    {A B C A' B' C' : Type}
    (e_O : A ≃ A') (e_mix : B ≃ B') (e_can : C ≃ C')
    (postBeta₂_cal : A' ≃ B') (preBeta₁_cal : C' ≃ B') (canR_cal : A' ≃ C')
    (hTri : ∀ x, postBeta₂_cal x = preBeta₁_cal (canR_cal x)) :
    let postBeta₂_op := (e_O.trans postBeta₂_cal).trans e_mix.symm
    let preBeta₁_op := (e_can.trans preBeta₁_cal).trans e_mix.symm
    let canR_op := (e_O.trans canR_cal).trans e_can.symm
    ∀ z : A,
      postBeta₂_op z = preBeta₁_op (canR_op z) ∧
      e_mix (postBeta₂_op z) = postBeta₂_cal (e_O z) ∧
      e_can (canR_op z) = canR_cal (e_O z) ∧
      e_mix (preBeta₁_op (canR_op z)) = preBeta₁_cal (e_can (canR_op z)) := by
  intro postBeta₂_op preBeta₁_op canR_op z
  refine ⟨?_, by simp [postBeta₂_op], by simp [canR_op], by simp [preBeta₁_op, canR_op]⟩
  simp [postBeta₂_op, preBeta₁_op, canR_op, hTri]

private lemma h3a1b_clause2b_hom_one
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι₂ ι₁ : Type} {n₁ n₂ : ℕ}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {Q₁ : IndependentOperatorTuple (Fin n₁)} {Q₂ : IndependentOperatorTuple (Fin n₂)}
    {W_beta₂ W_pb₂ W_Q₂ : Set MPt}
    {g₂ hN₂ : MetricField} {ρ_O₂ δ ρ_hom : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h_beta₁ : CalibratedAffineHom ι₁ (Fin n₁)} {h_beta₁Inv : CalibratedAffineHom (Fin n₁) ι₁}
    {h_beta₂ : CalibratedAffineHom ι₂ (Fin n₂)}
    {P_src : Point × FullSpinGroup.Spin → Prop}
    {QOp_O QOp_mix QOp_can : Type}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hQ₁ : IsIndependentOperatorObjectV2 Λ Q₁)
    (hBeta₁_cmp : IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine Q₁) h_beta₁)
    (hBeta₁_b : h_beta₁.base = id)
    (hBeta₁i_cmp : IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine O₁) h_beta₁Inv)
    (hBeta₁i_b : h_beta₁Inv.base = id)
    (hAdm_Qcan₂ : j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂) g₂ hN₂ ρ_O₂ E₂ φ₂ ψ₂)
    (hCompR₂ : ∀ {ι₁' : Type} {C₁ : CalibratedAffineTuple ι₁'} {ρ' : ℝ}
      {h : CalibratedAffineHom ι₁' ι₂} {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₁ → ρ' ≤ ρ_O₂ →
      IsCalibratedAffinePhysicalArrow C₁ (opToCalibratedAffine O₂) ρ' E₂ φ₂ ψ₂ h s →
      h.base 0 ∈ W_pb₂ →
      (h4CompAffHom (opToCalibratedAffine O₂) h h_beta₂).base = h.base ∧
      IsCalibratedAffinePhysicalArrow C₁ (opToCalibratedAffine Q₂) ρ' E₂ φ₂ ψ₂
        (h4CompAffHom (opToCalibratedAffine O₂) h h_beta₂) s)
    (e_O : QOp_O ≃ J6eQCalAff O₁ O₂ ρ_hom E₂ φ₂ ψ₂)
    (e_mix : QOp_mix ≃ J6eQCalAff O₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
    (e_can : QOp_can ≃ J6eQCalAff Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
    (eSrc_O : {p : Point × FullSpinGroup.Spin // P_src p} ≃ J6eQCalAff O₁ O₂ ρ_hom E₂ φ₂ ψ₂)
    (hInv_O : ∀ q, (eSrc_O.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2))
    (eSrc_mix : {p : Point × FullSpinGroup.Spin // P_src p} ≃ J6eQCalAff O₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
    (hInv_mix : ∀ q, (eSrc_mix.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2))
    (eSrc_can : {p : Point × FullSpinGroup.Spin // P_src p} ≃ J6eQCalAff Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
    (hInv_can : ∀ q, (eSrc_can.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2))
    (hρhom_le_δ : ρ_hom ≤ δ) (hδ_le_ρO : δ ≤ ρ_O₂)
    (hδ_in_W : ∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ → φ₂ (ψ₂ x) = x → x ∈ W_pb₂ ∧ x ∈ W_beta₂ ∧ x ∈ W_Q₂)
    {G : Prop}
    (k : ∀ (postBeta₂_cal : J6eQCalAff O₁ O₂ ρ_hom E₂ φ₂ ψ₂ ≃ J6eQCalAff O₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
      (preBeta₁_cal : J6eQCalAff Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂ ≃ J6eQCalAff O₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
      (canR_cal : J6eQCalAff O₁ O₂ ρ_hom E₂ φ₂ ψ₂ ≃ J6eQCalAff Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂)
      (postBeta₂_op : QOp_O ≃ QOp_mix)
      (preBeta₁_op : QOp_can ≃ QOp_mix)
      (canR_op : QOp_O ≃ QOp_can),
      (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom E₂ φ₂ ψ₂,
        ∃ hArrR : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂)
            ρ_hom E₂ φ₂ ψ₂ (h4CompAffHom (opToCalibratedAffine O₂) q.1.1 h_beta₂) q.1.2,
          postBeta₂_cal (Quot.mk _ q) =
            Quot.mk _ ⟨(h4CompAffHom (opToCalibratedAffine O₂) q.1.1 h_beta₂, q.1.2), hArrR⟩) →

      (∀ q : J6eCalAffArrow Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂,
        ∃ hArrL : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂)
            ρ_hom E₂ φ₂ ψ₂ (h4CompAffHom (opToCalibratedAffine Q₁) h_beta₁ q.1.1) q.1.2,
          preBeta₁_cal (Quot.mk _ q) =
            Quot.mk _ ⟨(h4CompAffHom (opToCalibratedAffine Q₁) h_beta₁ q.1.1, q.1.2), hArrL⟩) →

      (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom E₂ φ₂ ψ₂,
        ∃ q' : J6eCalAffArrow Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂,
          canR_cal (Quot.mk _ q) = Quot.mk _ q' ∧
          q'.1.1.base =ᶠ[𝓝 0] q.1.1.base ∧ q'.1.2 = q.1.2) →

      (∀ z : QOp_O,
        postBeta₂_op z = preBeta₁_op (canR_op z) ∧
        e_mix (postBeta₂_op z) = postBeta₂_cal (e_O z) ∧
        e_can (canR_op z) = canR_cal (e_O z) ∧
        e_mix (preBeta₁_op (canR_op z)) = preBeta₁_cal (e_can (canR_op z))) →
      (∀ (h : CalibratedAffineHom ι₁ ι₂)
        (h1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ_hom E₂ φ₂ ψ₂ h 1)
        (hC : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ_hom E₂ φ₂ ψ₂ h FullSpinGroup.central),
        let z1 : QOp_O := e_O.symm (Quot.mk _ ⟨(h, 1), h1⟩)
        let zC : QOp_O := e_O.symm (Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩)
        z1 ≠ zC ∧ postBeta₂_op z1 ≠ postBeta₂_op zC ∧ canR_op z1 ≠ canR_op zC) →
      G) :
    G := by
  have hC_O₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine O₁) := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_Q₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q₁) := hQ₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  let postBeta₂_cal := eSrc_O.symm.trans eSrc_mix
  let preBeta₁_cal := eSrc_can.symm.trans eSrc_mix
  let canR_cal := eSrc_O.symm.trans eSrc_can
  let postBeta₂_op := (e_O.trans postBeta₂_cal).trans e_mix.symm
  let preBeta₁_op := (e_can.trans preBeta₁_cal).trans e_mix.symm
  let canR_op := (e_O.trans canR_cal).trans e_can.symm
  refine k postBeta₂_cal preBeta₁_cal canR_cal postBeta₂_op preBeta₁_op canR_op ?_ ?_ ?_
    (h3a1b_hom_bij_diag e_O e_mix e_can postBeta₂_cal preBeta₁_cal canR_cal (fun x => by
      simp [postBeta₂_cal, preBeta₁_cal, canR_cal])) ?_
  · intro q
    have h0Wpb : q.1.1.base 0 ∈ W_pb₂ :=
      (hδ_in_W (q.1.1.base 0) (Metric.ball_subset_ball hρhom_le_δ q.2.2.1) q.2.2.2.1).1
    have hR := hCompR₂ hC_O₁ (hρhom_le_δ.trans hδ_le_ρO) q.2 h0Wpb
    refine ⟨hR.2, ?_⟩
    apply eSrc_mix.symm.injective
    apply Subtype.ext
    simp only [postBeta₂_cal, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hInv_O q, hInv_mix]; dsimp only; rw [hR.1]
  · intro q
    have hL := h3a1b_moving_comp_left h57 hAffComp hC_O₁ hC_Q₁ hBeta₁_cmp hBeta₁_b
      hAdm_Qcan₂ (hρhom_le_δ.trans hδ_le_ρO) q.2
    refine ⟨hL.2, ?_⟩
    apply eSrc_mix.symm.injective
    apply Subtype.ext
    simp only [preBeta₁_cal, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hInv_can q, hInv_mix]; dsimp only; rw [hL.1]
  · intro q
    have h0Wpb : q.1.1.base 0 ∈ W_pb₂ :=
      (hδ_in_W (q.1.1.base 0) (Metric.ball_subset_ball hρhom_le_δ q.2.2.1) q.2.2.2.1).1
    have hR := hCompR₂ hC_O₁ (hρhom_le_δ.trans hδ_le_ρO) q.2 h0Wpb
    have hL := h3a1b_moving_comp_left h57 hAffComp hC_Q₁ hC_O₁ hBeta₁i_cmp hBeta₁i_b
      hAdm_Qcan₂ (hρhom_le_δ.trans hδ_le_ρO) hR.2
    let q' : J6eCalAffArrow Q₁ Q₂ ρ_hom E₂ φ₂ ψ₂ :=
      ⟨(h4CompAffHom (opToCalibratedAffine O₁) h_beta₁Inv
        (h4CompAffHom (opToCalibratedAffine O₂) q.1.1 h_beta₂), q.1.2), hL.2⟩
    refine ⟨q', ?_, by show q'.1.1.base =ᶠ[𝓝 0] q.1.1.base; rw [hL.1.trans hR.1], rfl⟩
    apply eSrc_can.symm.injective
    apply Subtype.ext
    simp only [canR_cal, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hInv_O q, hInv_can q']
    change (ψ₂ (q.1.1.base 0), q.1.2) = (ψ₂ (q'.1.1.base 0), q.1.2)
    rw [hL.1.trans hR.1]
  · intro h h1 hC
    have hNeQ : (Quot.mk (J6eCalAffGermRel O₁ O₂ ρ_hom E₂ φ₂ ψ₂) ⟨(h, 1), h1⟩ :
        J6eQCalAff O₁ O₂ ρ_hom E₂ φ₂ ψ₂) ≠
        Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩ := by
      intro hEq
      have hS := congrArg (fun x => (eSrc_O.symm x).1.2) hEq
      rw [hInv_O, hInv_O] at hS
      exact h3a1b_central_ne_one hS.symm
    have hNeZ : e_O.symm (Quot.mk _ ⟨(h, 1), h1⟩) ≠ e_O.symm (Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩) :=
      fun hEq => hNeQ (e_O.symm.injective hEq)
    exact ⟨hNeZ, fun hEq => hNeZ (postBeta₂_op.injective hEq), fun hEq => hNeZ (canR_op.injective hEq)⟩

set_option maxHeartbeats 400000 in
theorem S_j_6e_h3a1b_rooted_hom_quot_naturality_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh3a1a : T_j_6e_h3a1a_rooted_op_quot_equiv_v1) :
    T_j_6e_h3a1b_rooted_hom_quot_naturality_v1 := by
  intro Λ _ _ _ _ _ _ _ _ _ _ _ root₁ _ _ M₂ M₁ D₂ _ hO₂ hO₁ hM₂ hM₁ hWbeta₂_o hFlat₂ hMov₂
    hBeta₁_cmp hBeta₁_b hBeta₁i_cmp hBeta₁i_b W₂ _ oldT₂ _ ρ_hom _ hW₂o hρhom_le_δ hδ_le_ρO
    hAdm_Qcan₂ hCompR₂ hδ_in_W hρhom_in eSrc_O hInv_O eSrc_mix hInv_mix eSrc_can hInv_can
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
  have h0₁ : (0 : MPt) ∈ M₁.W_can := hM₁.2.2.2.2.2.2.2.1
  have hM₂_mov := hM₂.2.2.2.2.2.2.2.2.1
  have hMovQ₂ : ∀ x ∈ M₂.W_can, h4HasLocalSkyModuleDataV1 M₂.Q_can x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 M₂.Q_can u) :=
    fun x hx => ⟨(hM₂_mov x hx).1, (hM₂_mov x hx).2.1⟩
  have hFlatQ₂ : ∃ f_Q : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ M₂.W_can,
        f1IsConeLocalSystemIso (M₂.Q_can.coneLocSys x) f1TrivialConeLocalSystem (f_Q x) ∧
        f_Q x ((false, false), false) f1CalibratedConePt = M₂.Q_can.coneFrame x ∧
        M₂.Q_can.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_Q x I z) M₂.W_can) :=
    ⟨M₂.f_can, fun x hx => ⟨(hM₂_mov x hx).2.2.1, (hM₂_mov x hx).2.2.2.1, (hM₂_mov x hx).2.2.2.2⟩,
      hM₂.2.2.2.2.2.2.2.2.2.1⟩
  have hT1 := hh3a1a (Λ := Λ) (ρ := ρ_hom) (E := M₂.E_can) (φ := M₂.φ_can) (ψ := M₂.ψ_can) (W₂ := W₂) (W_beta := D₂.W_beta) (root₁ := root₁) (oldT₂ := oldT₂) hO₁ hO₂ hW₂o hWbeta₂_o hMov₂ hFlat₂
    (fun x hb hφψ => ⟨(hρhom_in x hb hφψ).1, (hρhom_in x hb hφψ).2.1⟩)
  refine Exists.elim hT1 (fun e_O he_O => ?_)
  have hT2 := hh3a1a (Λ := Λ) (ρ := ρ_hom) (E := M₂.E_can) (φ := M₂.φ_can) (ψ := M₂.ψ_can) (W₂ := M₂.W_can) (W_beta := M₂.W_can) (root₁ := root₁) (oldT₂ := M₂.oldQ_can)
    hO₁ hQcan₂ hM₂.2.2.2.2.2.2.1 hM₂.2.2.2.2.2.2.1 hMovQ₂ hFlatQ₂
    (fun x hb hφψ => ⟨(hρhom_in x hb hφψ).2.2, (hρhom_in x hb hφψ).2.2⟩)
  refine Exists.elim hT2 (fun e_mix he_mix => ?_)
  have hT3 := hh3a1a (Λ := Λ) (ρ := ρ_hom) (E := M₂.E_can) (φ := M₂.φ_can) (ψ := M₂.ψ_can) (W₂ := M₂.W_can) (W_beta := M₂.W_can) (root₁ := M₁.oldQ_can 0 h0₁) (oldT₂ := M₂.oldQ_can)
    hQcan₁ hQcan₂ hM₂.2.2.2.2.2.2.1 hM₂.2.2.2.2.2.2.1 hMovQ₂ hFlatQ₂
    (fun x hb hφψ => ⟨(hρhom_in x hb hφψ).2.2, (hρhom_in x hb hφψ).2.2⟩)
  refine Exists.elim hT3 (fun e_can he_can => ?_)
  refine h3a1b_clause2b_hom_one h57 hAffComp hO₁ hQcan₁
      hBeta₁_cmp hBeta₁_b hBeta₁i_cmp hBeta₁i_b hAdm_Qcan₂ hCompR₂
      e_O e_mix e_can eSrc_O hInv_O eSrc_mix hInv_mix eSrc_can hInv_can
      hρhom_le_δ hδ_le_ρO hδ_in_W
      (fun postBeta₂_cal preBeta₁_cal canR_cal postBeta₂_op preBeta₁_op canR_op
        hPost hPre hCanR hDiag hSep => ?_)
  exact ⟨h0₁, e_O, e_mix, e_can, postBeta₂_cal, preBeta₁_cal, canR_cal,
    postBeta₂_op, preBeta₁_op, canR_op, he_O, he_mix, he_can,
    hPost, hPre, hCanR, hDiag, hSep⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
