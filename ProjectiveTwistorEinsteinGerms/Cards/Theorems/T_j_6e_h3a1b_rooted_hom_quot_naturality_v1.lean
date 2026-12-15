module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a1b: Clause (2b) Hom-Class Naturality on One Source Object
(`T_j_6e_h3a1b_rooted_hom_quot_naturality_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`; single public proposition;
`set_option autoImplicit false`). For a fixed target object `O₂` with canonical model `M₂` and
objectwise comparison data `D₂`, and a source object `O₁` with `(M₁, D₁)`, given the three
source-arrow bijections `Src ≃ QCalAff` of Proposition 5.7 on `(O₁, O₂)`, `(O₁, Q_can₂)` and
`(Q_can₁, Q_can₂)`, it produces the three rooted-operator/calibrated-affine bijections, the
post- and pre-composition and `Can(ℛ(f))` bijections on both levels, the commuting square
`postBeta₂ = preBeta₁ ∘ canR`, and the central-spin separation. Split out of
`S_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1_v1` to keep the compiled proof small.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a1b: exact Clause (2b) Hom-class naturality on `QRootedOpRef ≃ QCalAff` for one
source object, given the Proposition 5.7 source-arrow bijections. -/
def T_j_6e_h3a1b_rooted_hom_quot_naturality_v1 : Prop :=
    ∀ {Λ : ℂ},
    ∀ {ι₂ α₂ β₂ ι₁ α₁ : Type},
    ∀ [Fintype α₂],
    ∀ [Fintype β₂],
    ∀ [Fintype α₁],
    ∀ {O₂ : IndependentOperatorTuple ι₂},
    ∀ {root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0},
    ∀ {O₁ : IndependentOperatorTuple ι₁},
    ∀ {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0},
    ∀ {gE₂ gE₁ : MetricField},
    ∀ (M₂ : J6eCanonicalModelData Λ),
    ∀ (M₁ : J6eCanonicalModelData Λ),
    ∀ (D₂ : J6eObjectBetaData Λ O₂ root₂ M₂),
    ∀ (D₁ : J6eObjectBetaData Λ O₁ root₁ M₁),
    (IsIndependentOperatorObjectV2 Λ O₂) →
    (IsIndependentOperatorObjectV2 Λ O₁) →
    (IsValidJ6eCanonicalModelData Λ gE₂ M₂) →
    (IsValidJ6eCanonicalModelData Λ gE₁ M₁) →
    (IsOpen D₂.W_beta) →
    (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, (∀ x ∈ D₂.W_beta, f1IsConeLocalSystemIso (O₂.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧ f_O x ((false, false), false) f1CalibratedConePt = O₂.coneFrame x ∧ O₂.coneFrame x ≠ 0) ∧ (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) D₂.W_beta)) →
    (∀ x ∈ D₂.W_beta, h4HasLocalSkyModuleDataV1 O₂ x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u) →
    (IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine M₁.Q_can) D₁.h_beta) →
    (D₁.h_beta.base = id) →
    (IsCalibratedAffineComparison (opToCalibratedAffine M₁.Q_can) (opToCalibratedAffine O₁) D₁.h_betaInv) →
    (D₁.h_betaInv.base = id) →
    ∀ {W₂ W_pb₂ : Set MPt},
    ∀ {oldT₂ : ∀ x ∈ W₂, H4OriginalRootAtEndpointV1 (α := β₂) O₂ x},
    ∀ {δ ρ_hom : ℝ},
    ∀ {P_src : Point × FullSpinGroup.Spin → Prop},
    (IsOpen W₂) →
    (ρ_hom ≤ δ) →
    (δ ≤ D₂.ρ_O) →
    (j6eCalPullbackAdm Λ (opToCalibratedAffine M₂.Q_can) gE₂ M₂.hN_can D₂.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can) →
    (∀ {ι : Type} {C₁ : CalibratedAffineTuple ι} {ρ' : ℝ} {h : CalibratedAffineHom ι ι₂} {s : FullSpinGroup.Spin}, IsCalibratedAffineObject Λ C₁ → ρ' ≤ D₂.ρ_O → IsCalibratedAffinePhysicalArrow C₁ (opToCalibratedAffine O₂) ρ' M₂.E_can M₂.φ_can M₂.ψ_can h s → h.base 0 ∈ W_pb₂ → (h4CompAffHom (opToCalibratedAffine O₂) h D₂.h_beta).base = h.base ∧ IsCalibratedAffinePhysicalArrow C₁ (opToCalibratedAffine M₂.Q_can) ρ' M₂.E_can M₂.φ_can M₂.ψ_can (h4CompAffHom (opToCalibratedAffine O₂) h D₂.h_beta) s) →
    (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ → M₂.φ_can (M₂.ψ_can x) = x → x ∈ W_pb₂ ∧ x ∈ D₂.W_beta ∧ x ∈ M₂.W_can) →
    (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) ρ_hom → M₂.φ_can (M₂.ψ_can x) = x → x ∈ W₂ ∧ x ∈ D₂.W_beta ∧ x ∈ M₂.W_can) →
    ∀ (eSrc_O : {q : Point × FullSpinGroup.Spin // P_src q} ≃ J6eQCalAff O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
    (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can, (eSrc_O.symm (Quot.mk _ q)).1 = (M₂.ψ_can (q.1.1.base 0), q.1.2)) →
    ∀ (eSrc_mix : {q : Point × FullSpinGroup.Spin // P_src q} ≃ J6eQCalAff O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
    (∀ q : J6eCalAffArrow O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can, (eSrc_mix.symm (Quot.mk _ q)).1 = (M₂.ψ_can (q.1.1.base 0), q.1.2)) →
    ∀ (eSrc_can : {q : Point × FullSpinGroup.Spin // P_src q} ≃ J6eQCalAff M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
    (∀ q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can, (eSrc_can.symm (Quot.mk _ q)).1 = (M₂.ψ_can (q.1.1.base 0), q.1.2)) →

    let C_O₂ := opToCalibratedAffine O₂
    let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
    let C_O₁ := opToCalibratedAffine O₁
    let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
    ∃ h0₁ : (0 : MPt) ∈ M₁.W_can,
      let QCal_O := J6eQCalAff O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
      let QCal_mix := J6eQCalAff O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
      let QCal_can := J6eQCalAff M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
      let QOp_O := J6eQRootedOpRef Λ O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can root₁ W₂ oldT₂
      let QOp_mix := J6eQRootedOpRef Λ O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can root₁ M₂.W_can M₂.oldQ_can
      let QOp_can := J6eQRootedOpRef Λ M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can (M₁.oldQ_can 0 h0₁) M₂.W_can M₂.oldQ_can
      ∃ (e_O : QOp_O ≃ QCal_O)
        (e_mix : QOp_mix ≃ QCal_mix)
        (e_can : QOp_can ≃ QCal_can)
        (postBeta₂_cal : QCal_O ≃ QCal_mix)
        (preBeta₁_cal : QCal_can ≃ QCal_mix)
        (canR_cal : QCal_O ≃ QCal_can)
        (postBeta₂_op : QOp_O ≃ QOp_mix)
        (preBeta₁_op : QOp_can ≃ QOp_mix)
        (canR_op : QOp_O ≃ QOp_can),
        (∀ (d : J6eRootedOpRef Λ O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can root₁ W₂ oldT₂)
           (q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
          e_O (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
              (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C_O₂ (h4CompAffHom C_O₁ d.1.2.2.2.2.2.2.1 q.1.1)
                d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
        (∀ (d : J6eRootedOpRef Λ O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
              root₁ M₂.W_can M₂.oldQ_can)
           (q : J6eCalAffArrow O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
          e_mix (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
              (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C_Qcan₂ (h4CompAffHom C_O₁ d.1.2.2.2.2.2.2.1 q.1.1)
                d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
        (∀ (d : J6eRootedOpRef Λ M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
              (M₁.oldQ_can 0 h0₁) M₂.W_can M₂.oldQ_can)
           (q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can),
          e_can (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
              (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C_Qcan₂ (h4CompAffHom C_Qcan₁ d.1.2.2.2.2.2.2.1 q.1.1)
                d.1.2.2.2.2.2.2.2.1, q.1.2)) ∧
        (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
          ∃ hR : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_O₂ q.1.1 D₂.h_beta) q.1.2,
            postBeta₂_cal (Quot.mk _ q) =
              Quot.mk _ ⟨(h4CompAffHom C_O₂ q.1.1 D₂.h_beta, q.1.2), hR⟩) ∧
        (∀ q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
          ∃ hL : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_Qcan₁ D₁.h_beta q.1.1) q.1.2,
            preBeta₁_cal (Quot.mk _ q) =
              Quot.mk _ ⟨(h4CompAffHom C_Qcan₁ D₁.h_beta q.1.1, q.1.2), hL⟩) ∧
        (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
          ∃ q' : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
            canR_cal (Quot.mk _ q) = Quot.mk _ q' ∧
            q'.1.1.base =ᶠ[𝓝 (0 : MPt)] q.1.1.base ∧ q'.1.2 = q.1.2) ∧
        (∀ z : QOp_O,
          postBeta₂_op z = preBeta₁_op (canR_op z) ∧
          e_mix (postBeta₂_op z) = postBeta₂_cal (e_O z) ∧
          e_can (canR_op z) = canR_cal (e_O z) ∧
          e_mix (preBeta₁_op (canR_op z)) = preBeta₁_cal (e_can (canR_op z))) ∧
        (∀ (h : CalibratedAffineHom ι₁ ι₂)
            (h1 : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can h 1)
            (hC : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can h
              FullSpinGroup.central),
          let z1 := e_O.symm (Quot.mk _ ⟨(h, 1), h1⟩)
          let zC := e_O.symm (Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩)
          z1 ≠ zC ∧ postBeta₂_op z1 ≠ postBeta₂_op zC ∧ canR_op z1 ≠ canR_op zC) 

end ProjectiveTwistorEinsteinGerms.Cards

end
