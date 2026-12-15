module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1b_rooted_hom_quot_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Fixed-Mark Pullback Comparison & Moving Left/Right Composition -/

private lemma h3a1_fixed_comp_pullback {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} {hInv : CalibratedAffineHom κ ι}
    (hh : IsCalibratedAffineComparison C₁ C₂ h) (hhBase : h.base = id)
    (hhInv : IsCalibratedAffineComparison C₂ C₁ hInv) (_hhInvBase : hInv.base = id)
    (hVeq : hInv.Vsrc = h.Vtgt) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ F : MPt → MPt, AnalyticAt ℂ F 0 → F 0 ∈ W →
        IsCalibratedAffineComparison
          (calibratedAffineBasePullback F C₁) (calibratedAffineBasePullback F C₂) h := by
  rcases hh with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hEv1⟩
  have hEv2 := hhInv.2.2.2.2.2.2.2.2.2.2.2.2
  rcases _root_.mem_nhds_iff.mp (hEv1.and hEv2) with ⟨W, hWsub, hWopen, h0W⟩
  refine ⟨W, hWopen, h0W, fun F hF hF0 => ?_⟩
  have hF0_pair := hWsub hF0
  refine ⟨h1, h2, h3, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  · refine ⟨h4.1, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.1 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨p₀, hp1, hp2, _⟩
    exact ⟨p₀, hp1, hp2⟩
  · refine ⟨h5.1, ?_⟩
    rintro q ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.2 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨q₀, hq1, hq2, _⟩
    rw [hVeq] at hq2
    exact ⟨q₀, hq1, hq2⟩
  · have hFW : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W :=
      hF.continuousAt.eventually (hWopen.mem_nhds hF0)
    filter_upwards [hFW] with x hx
    simpa [calibratedAffineBasePullback, hhBase] using (hWsub hx).1

private lemma h3a1_moving_comp_right
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι₂ κ₂ : Type}
    {C₂ : CalibratedAffineTuple ι₂} {C₂' : CalibratedAffineTuple κ₂}
    {g₂ hN₂ : MetricField} {ρ₂ : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h₂ : CalibratedAffineHom ι₂ κ₂} {h₂Inv : CalibratedAffineHom κ₂ ι₂}
    (hh₂ : IsCalibratedAffineComparison C₂ C₂' h₂) (hh₂b : h₂.base = id)
    (hh₂i : IsCalibratedAffineComparison C₂' C₂ h₂Inv) (hh₂ib : h₂Inv.base = id)
    (hVeq : h₂Inv.Vsrc = h₂.Vtgt)
    (hAdm₂ : j6eCalPullbackAdm Λ C₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdm₂' : j6eCalPullbackAdm Λ C₂' g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    {G : Prop}
    (k : ∀ W : Set MPt, IsOpen W → (0 : MPt) ∈ W →
      (∀ {ι₁ : Type} {C₁ : CalibratedAffineTuple ι₁} {ρ' : ℝ}
        {h : CalibratedAffineHom ι₁ ι₂} {s : FullSpinGroup.Spin},
        IsCalibratedAffineObject Λ C₁ →
        ρ' ≤ ρ₂ →
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h s →
        h.base 0 ∈ W →
        (h4CompAffHom C₂ h h₂).base = h.base ∧
        IsCalibratedAffinePhysicalArrow C₁ C₂' ρ' E₂ φ₂ ψ₂
          (h4CompAffHom C₂ h h₂) s) → G) :
    G := by
  rcases h3a1_fixed_comp_pullback hh₂ hh₂b hh₂i hh₂ib hVeq with ⟨W, hWo, h0W, hPb⟩
  refine k W hWo h0W ?_
  intro ι₁ C₁ ρ' h s hC₁ hρ' hArr h0in
  have hBase : (h4CompAffHom C₂ h h₂).base = h.base := by
    funext x; change h₂.base (h.base x) = h.base x; simp [hh₂b]
  refine ⟨hBase, ?_⟩
  have hParts := (h57.2.1.1 _ _ C₁ C₂ _ E₂ φ₂ ψ₂ h s).1 hArr
  have hBall : ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ₂ :=
    Metric.ball_subset_ball hρ' hParts.1.2.1
  have hPb2 := (hAdm₂.2 h.base s hParts.1.1 hBall hParts.1.2.2.1 hParts.1.2.2.2).1
  have hPb2' := (hAdm₂'.2 h.base s hParts.1.1 hBall hParts.1.2.2.1 hParts.1.2.2.2).1
  rw [h57.2.1.1]
  refine ⟨by simpa [hBase] using hParts.1, ?_⟩
  rw [hBase]
  have hHomEq :
      { h4CompAffHom C₂ h h₂ with base := id } =
      h4CompAffHom (calibratedAffineBasePullback h.base C₂) { h with base := id } h₂ := by
    have hb : (id : MPt → MPt) = fun x => h₂.base x := by funext x; simp [hh₂b]
    exact congrArg (fun b => ({ h4CompAffHom C₂ h h₂ with base := b } : CalibratedAffineHom _ _)) hb
  rw [hHomEq]
  exact hAffComp Λ _ _ _ C₁ (calibratedAffineBasePullback h.base C₂)
    (calibratedAffineBasePullback h.base C₂') { h with base := id } h₂
    hC₁ hPb2 hPb2' hParts.2 (hPb h.base hParts.1.1 h0in)

private lemma h3a1_moving_comp_left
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

private lemma h3a1_arrow_radius_mono {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ₁ ρ₂ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hle : ρ₁ ≤ ρ₂)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h s :=
  ⟨hArr.1, Metric.ball_subset_ball hle hArr.2.1, hArr.2.2⟩

private lemma h3a1_arrow_radius_shrink {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ₁ ρ₂ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hball : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₁)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h s :=
  ⟨hArr.1, hball, hArr.2.2⟩

private lemma h3a1_iso_radius_mono {g₁ g₂ : MetricField} {ρ₁ ρ₂ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ F : Point → Point} {s : FullSpinGroup.Spin}
    (hle : ρ₁ ≤ ρ₂)
    (hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₁ E φ ψ F s) :
    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E φ ψ F s :=
  ⟨hIso.1, Metric.ball_subset_ball hle hIso.2.1, hIso.2.2⟩

private lemma h3a1_ray_model (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) g)
    (hg : IsMarkedEinsteinGerm Λ g) {G : Prop}
    (k : ∀ (κ : Type) (_ : Fintype κ) (S : RayTuple κ),
      IsRayObjectT Λ S → RayRecoversT S g → G) : G := by
  have hT := hj6a.2.2.2.2.2 Λ ι O g hO hRec hg
  rcases hT with ⟨κ, hfin, _, S, _, _, _, _, _, _, hspec⟩
  exact k κ hfin S hspec.1.1 hspec.1.2.1

private lemma h3a1_equiv57 (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {κ κ' : Type} (hfin : Fintype κ')
    {C₂ : CalibratedAffineTuple κ} {S₂ : RayTuple κ'} {g₂ : MetricField}
    (hC₂ : IsCalibratedAffineObject Λ C₂) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (hS₂ : IsRayObjectT Λ S₂) (hSR₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) {G : Prop}
    (k : ∀ ρ₂' : ℝ, 0 < ρ₂' →
      (∀ (ι ι' : Type) (_ : Fintype ι') (C₁ : CalibratedAffineTuple ι) (S₁ : RayTuple ι')
          (g₁ : MetricField),
        IsCalibratedAffineObject Λ C₁ → CalibratedAffineRecovers C₁ g₁ →
        IsRayObjectT Λ S₁ → RayRecoversT S₁ g₁ →
        ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ₂' →
        (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A →
          IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.base A) ∧
        (∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
          h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
          CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂)) ∧
        ∃ eSrc : {p : Point × FullSpinGroup.Spin //
              p.1 ∈ Metric.ball (0 : Point) ρ' ∧
              IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)} ≃
            Quot (fun q₁ q₂ : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
                IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2} =>
              CalibratedAffinePhysicalArrowGermEq C₁ C₂ q₁.1 q₂.1),
          ∀ q : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2},
            (eSrc.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2)) → G) : G := by
  have hT := h57.2.1.2 Λ κ κ' hfin C₂ S₂ g₂ hC₂ hRec₂ hS₂ hSR₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  rcases hT with ⟨ρ₂', hpos, _, _, hEq, _⟩
  refine k ρ₂' hpos (fun ι ι' hfin₁ C₁ S₁ g₁ hC₁ hR₁ hS₁ hSR₁ ρ' hp hl => ?_)
  have H := hEq ι ι' hfin₁ C₁ S₁ g₁ hC₁ hR₁ hS₁ hSR₁ ρ' hp hl
  refine ⟨fun h A hA => (H.1 h A hA).1, H.2.1, ?_⟩
  have H3 := H.2.2
  rcases H3 with ⟨_, _, _, e, _, _, _, _, _, _, hInv, _, _, _⟩
  exact ⟨e, hInv⟩

/-! ### Section 2: Split Sub-Lemmas and Main Theorem Assembly (`T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1`) -/

private lemma h3a1_unpack_beta_entry {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    CalibratedAffineRecovers (opToCalibratedAffine O) E.gE ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O)
      (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.data.h_beta ∧
    E.data.h_beta.base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can)
      (opToCalibratedAffine O) E.data.h_betaInv ∧
    E.data.h_betaInv.base = id ∧
    E.data.h_betaInv.Vsrc = E.data.h_beta.Vtgt :=
  ⟨hB.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma h3a1_unpack_beta_tail {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    IsOpen E.data.W_beta ∧ (0 : MPt) ∈ E.data.W_beta ∧ E.data.W_beta ⊆ (Can Λ E.gE E.hgE).W_can ∧
    (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ E.data.W_beta,
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O.coneFrame x ∧
        O.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) E.data.W_beta)) ∧
    (∀ x ∈ E.data.W_beta, h4HasLocalSkyModuleDataV1 O x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u)) ∧
    0 < E.data.ρ_O ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine O) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
    fun x hx => ⟨(hT.2.2.2.2.1 x hx).1, (hT.2.2.2.2.1 x hx).2.1⟩,
    hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1⟩

set_option maxHeartbeats 800000 in
theorem S_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3a1b : T_j_6e_h3a1b_rooted_hom_quot_naturality_v1) :
    T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1 := by
  refine ⟨⟨fun hh₂ hh₂b hh₂i hh₂ib hVeq hAdm₂ hAdm₂' =>
      h3a1_moving_comp_right h57 hAffComp hh₂ hh₂b hh₂i hh₂ib hVeq hAdm₂ hAdm₂'
        (fun W hWo h0W hW => ⟨W, hWo, h0W, hW⟩),
    fun hC₁ hC₁' hh₁ hh₁b hAdm₂ hρ' hArr =>
      h3a1_moving_comp_left h57 hAffComp hC₁ hC₁' hh₁ hh₁b hAdm₂ hρ' hArr⟩, ?_⟩
  intro Can β hCan hβ Λ ι₂ α₂ _ _ O₂ root₂ hO₂ B₂ M₂ C_O₂ C_Qcan₂
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  have hC_O₂ : IsCalibratedAffineObject Λ C_O₂ := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_Qcan₂ : IsCalibratedAffineObject Λ C_Qcan₂ := hQcan₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRec_Qcan₂ : CalibratedAffineRecovers C_Qcan₂ B₂.gE := hM₂.2.2.2.2.1
  have hT5 := h3a1_unpack_beta_entry hB₂
  have hRec_O₂ := hT5.1
  have hBeta₂_cmp := hT5.2.1
  have hBeta₂_b := hT5.2.2.1
  have hBeta₂i_cmp := hT5.2.2.2.1
  have hBeta₂i_b := hT5.2.2.2.2.1
  have hBeta₂_Veq := hT5.2.2.2.2.2
  have hT5b := h3a1_unpack_beta_tail hB₂
  have hWbeta₂_o := hT5b.1
  have h0_Wbeta₂ := hT5b.2.1
  have hWbeta₂_sub := hT5b.2.2.1
  have hFlat₂ := hT5b.2.2.2.1
  have hMov₂ := hT5b.2.2.2.2.1
  have hρO₂_pos := hT5b.2.2.2.2.2.1
  have hAdm_O₂ := hT5b.2.2.2.2.2.2.1
  have hAdm_Qcan₂ := hT5b.2.2.2.2.2.2.2
  -- Pullback neighborhood for right-composition by B₂.data.h_beta
  refine h3a1_moving_comp_right h57 hAffComp hBeta₂_cmp hBeta₂_b hBeta₂i_cmp hBeta₂i_b hBeta₂_Veq
      hAdm_O₂ hAdm_Qcan₂ (fun W_pb₂ hWpb₂_o h0_Wpb₂ hCompR₂ => ?_)
  -- Ray model S₂ recovering B₂.gE + IsRayPullbackAdmissible + T_5_7 5-way bijections on C_O₂ and C_Qcan₂
  refine h3a1_ray_model hj6a hO₂ hRec_O₂ B₂.hgE (fun κ_ray₂ hfin_ray₂ S_ray₂ hSray₂ hSray₂_rec => ?_)
  have hT8 := h83pb.1 Λ κ_ray₂ hfin_ray₂ S_ray₂ hSray₂ B₂.gE hSray₂_rec
      M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can hAdm_O₂.1
  refine Exists.elim hT8 (fun ρ_adm hT8' => ?_)
  have hRayAdm := hT8'.2.2
  refine h3a1_equiv57 h57 hfin_ray₂ hC_O₂ hRec_O₂ hSray₂ hSray₂_rec hRayAdm
    (fun ρ_O2 hρO2_pos hEquiv_O2 => ?_)
  refine h3a1_equiv57 h57 hfin_ray₂ hC_Qcan₂ hRec_Qcan₂ hSray₂ hSray₂_rec hRayAdm
    (fun ρ_Q2 hρQ2_pos hEquiv_Q2 => ?_)
  have hφ₂_an : AnalyticAt ℂ M₂.φ_can 0 := hAdm_O₂.1.2.2.1
  have hφ₂_0 : M₂.φ_can 0 = 0 := hAdm_O₂.1.2.2.2.1
  have hW_pre : M₂.φ_can ⁻¹' (W_pb₂ ∩ B₂.data.W_beta) ∈ 𝓝 (0 : Point) :=
    hφ₂_an.continuousAt.preimage_mem_nhds
      (by rw [hφ₂_0]; exact (hWpb₂_o.inter hWbeta₂_o).mem_nhds ⟨h0_Wpb₂, h0_Wbeta₂⟩)
  refine Exists.elim (Metric.mem_nhds_iff.mp hW_pre) (fun ρ_W hT11 => ?_)
  have hρW_pos := hT11.1
  have hρW_sub := hT11.2
  let δ : ℝ := min B₂.data.ρ_O (min ρ_O2 (min ρ_Q2 ρ_W))
  have hδ_pos : 0 < δ := lt_min hρO₂_pos (lt_min hρO2_pos (lt_min hρQ2_pos hρW_pos))
  have hδ_le_ρO : δ ≤ B₂.data.ρ_O := min_le_left _ _
  have hδ_le_O2 : δ ≤ ρ_O2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_Q2 : δ ≤ ρ_Q2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_W : δ ≤ ρ_W := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_in_W : ∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ →
      M₂.φ_can (M₂.ψ_can x) = x → x ∈ W_pb₂ ∧ x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can := fun x hball hφψ => by
    have hmem : M₂.φ_can (M₂.ψ_can x) ∈ W_pb₂ ∩ B₂.data.W_beta :=
      hρW_sub (Metric.ball_subset_ball hδ_le_W hball)
    rw [hφψ] at hmem
    exact ⟨hmem.1, hmem.2, hWbeta₂_sub hmem.2⟩
  refine ⟨δ, hδ_pos, hδ_le_ρO, fun x hb hφψ => ⟨(hδ_in_W x hb hφψ).2.1, (hδ_in_W x hb hφψ).2.2⟩, ?_, ?_⟩
  · -- (2a-aff) Pinned calibrated-affine naturality square + IsGeneralPhysicalSpinIsometry
    intro ι₁ α₁ _ O₁ root₁ hO₁ ρ' h s B₁ M₁ C_O₁ C_Qcan₁ h_CanRf hρ'_pos hρ'_le hArr hball
    have hM₁ := hCan Λ B₁.gE B₁.hgE
    have hB₁ := hβ Λ O₁ root₁ hO₁
    have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
    have hC_O₁ : IsCalibratedAffineObject Λ C_O₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hC_Qcan₁ : IsCalibratedAffineObject Λ C_Qcan₁ := hQcan₁.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT12 := h3a1_unpack_beta_entry hB₁
    have hRec_O₁ := hT12.1
    have hBeta₁_cmp := hT12.2.1
    have hBeta₁_b := hT12.2.2.1
    have hBeta₁i_cmp := hT12.2.2.2.1
    have hBeta₁i_b := hT12.2.2.2.2.1
    have h0_Wpb : h.base 0 ∈ W_pb₂ := (hδ_in_W (h.base 0) hball hArr.2.2.1).1
    have hSide1 := hCompR₂ hC_O₁ hρ'_le hArr h0_Wpb
    have hCanRf := h3a1_moving_comp_left h57 hAffComp hC_Qcan₁ hC_O₁ hBeta₁i_cmp hBeta₁i_b
      hAdm_Qcan₂ hρ'_le hSide1.2
    have hSide2 := h3a1_moving_comp_left h57 hAffComp hC_O₁ hC_Qcan₁ hBeta₁_cmp hBeta₁_b
      hAdm_Qcan₂ hρ'_le hCanRf.2
    refine h3a1_ray_model hj6a hO₁ hRec_O₁ B₁.hgE (fun κ_ray₁ hfin_ray₁ S_ray₁ hSray₁ hSray₁_rec => ?_)
    have hArr_δ := h3a1_arrow_radius_shrink hball hArr
    have hIso_δ : IsGeneralPhysicalSpinIsometry B₁.gE B₂.gE δ M₂.E_can M₂.φ_can M₂.ψ_can h.base s :=
      ((hEquiv_O2 ι₁ κ_ray₁ hfin_ray₁ C_O₁ S_ray₁ B₁.gE hC_O₁ hRec_O₁ hSray₁ hSray₁_rec
        δ hδ_pos hδ_le_O2).1 h s hArr_δ)
    have hIso_ρ' : IsGeneralPhysicalSpinIsometry B₁.gE B₂.gE ρ' M₂.E_can M₂.φ_can M₂.ψ_can h.base s :=
      ⟨hIso_δ.1, hArr.2.1, hIso_δ.2.2⟩
    have hSide1_δ := h3a1_arrow_radius_shrink (by rw [hSide1.1]; exact hball) hSide1.2
    have hSide2_δ := h3a1_arrow_radius_shrink (by rw [hSide2.1, hCanRf.1, hSide1.1]; exact hball) hSide2.2
    have hNatSq : CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
        (h4CompAffHom C_O₂ h B₂.data.h_beta, s)
        (h4CompAffHom C_Qcan₁ B₁.data.h_beta
          (h4CompAffHom C_O₁ B₁.data.h_betaInv (h4CompAffHom C_O₂ h B₂.data.h_beta)), s) :=
      (hEquiv_Q2 ι₁ κ_ray₁ hfin_ray₁ C_O₁ S_ray₁ B₁.gE hC_O₁ hRec_O₁ hSray₁ hSray₁_rec
        δ hδ_pos hδ_le_Q2).2.1 _ _ s s hSide1_δ hSide2_δ
        (by rw [hSide1.1, hSide2.1, hCanRf.1, hSide1.1]) rfl
    exact ⟨hCanRf.1.trans hSide1.1, hIso_ρ', hCanRf.2, hSide1.2, hSide2.2, hNatSq⟩
  · -- (2b) Exact physical Hom-class naturality on QRootedOpRef ≃ QCalAff
    intro β₂ _ W₂ oldT₂ hW₂o h0W₂
    have hW2_pre : M₂.φ_can ⁻¹' W₂ ∈ 𝓝 (0 : Point) :=
      hφ₂_an.continuousAt.preimage_mem_nhds (by rw [hφ₂_0]; exact hW₂o.mem_nhds h0W₂)
    refine Exists.elim (Metric.mem_nhds_iff.mp hW2_pre) (fun ρ_W2 hT14 => ?_)
    have hρW2_pos := hT14.1
    have hρW2_sub := hT14.2
    let ρ_hom : ℝ := min δ ρ_W2
    have hρhom_pos : 0 < ρ_hom := lt_min hδ_pos hρW2_pos
    have hρhom_le_δ : ρ_hom ≤ δ := min_le_left _ _
    have hρhom_le_W2 : ρ_hom ≤ ρ_W2 := min_le_right _ _
    have hρhom_in : ∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) ρ_hom →
        M₂.φ_can (M₂.ψ_can x) = x → x ∈ W₂ ∧ x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can := fun x hb hφψ => by
      have h1 := hδ_in_W x (Metric.ball_subset_ball hρhom_le_δ hb) hφψ
      have h2 : x ∈ W₂ := by rw [← hφψ]; exact hρW2_sub (Metric.ball_subset_ball hρhom_le_W2 hb)
      exact ⟨h2, h1.2.1, h1.2.2⟩
    refine ⟨ρ_hom, hρhom_pos, hρhom_le_δ, hρhom_in, ?_⟩
    intro ι₁ α₁ _ O₁ root₁ hO₁ B₁ M₁ C_O₁ C_Qcan₁
    have hM₁ := hCan Λ B₁.gE B₁.hgE
    have hB₁ := hβ Λ O₁ root₁ hO₁
    have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
    have hC_O₁ : IsCalibratedAffineObject Λ C_O₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hC_Qcan₁ : IsCalibratedAffineObject Λ C_Qcan₁ := hQcan₁.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine h3a1_ray_model hj6a hO₁ hB₁.1 B₁.hgE (fun κ_ray₁ hfin_ray₁ S_ray₁ hSray₁ hSray₁_rec => ?_)
    refine Exists.elim (hEquiv_O2 ι₁ κ_ray₁ hfin_ray₁ C_O₁ S_ray₁ B₁.gE hC_O₁ hB₁.1
        hSray₁ hSray₁_rec ρ_hom hρhom_pos (hρhom_le_δ.trans hδ_le_O2)).2.2 (fun eSrc_O hInv_O => ?_)
    refine Exists.elim (hEquiv_Q2 ι₁ κ_ray₁ hfin_ray₁ C_O₁ S_ray₁ B₁.gE hC_O₁ hB₁.1
        hSray₁ hSray₁_rec ρ_hom hρhom_pos (hρhom_le_δ.trans hδ_le_Q2)).2.2 (fun eSrc_mix hInv_mix => ?_)
    refine Exists.elim (hEquiv_Q2 (Fin M₁.n_can) κ_ray₁ hfin_ray₁ C_Qcan₁ S_ray₁ B₁.gE
        hC_Qcan₁ hM₁.2.2.2.2.1 hSray₁ hSray₁_rec ρ_hom hρhom_pos (hρhom_le_δ.trans hδ_le_Q2)).2.2
        (fun eSrc_can hInv_can => ?_)
    have hT19 := h3a1_unpack_beta_entry hB₁
    exact hh3a1b M₂ M₁ B₂.data B₁.data
      hO₂ hO₁ hM₂ hM₁ hWbeta₂_o hFlat₂ hMov₂ hT19.2.1 hT19.2.2.1 hT19.2.2.2.1 hT19.2.2.2.2.1
      hW₂o hρhom_le_δ hδ_le_ρO hAdm_Qcan₂ hCompR₂
      hδ_in_W hρhom_in eSrc_O hInv_O eSrc_mix hInv_mix eSrc_can hInv_can

end ProjectiveTwistorEinsteinGerms.Cards

end
