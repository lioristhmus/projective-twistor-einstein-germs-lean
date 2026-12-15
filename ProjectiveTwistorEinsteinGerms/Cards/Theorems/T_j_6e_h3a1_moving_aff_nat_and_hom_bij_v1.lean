module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3a1: Moving Calibrated-Affine Naturality,
Reusable Fixed-Mark Pullback Composition, and Exact Physical Hom-Class Bijections
(`T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing:

1. **Reusable moving composition with fixed-mark comparisons**:
   - Right-composition of any moving `IsCalibratedAffinePhysicalArrow` with a fixed-mark
     `IsCalibratedAffineComparison` (`base = id`) on an open pullback neighborhood `W ∋ 0`;
   - Left-composition of any moving `IsCalibratedAffinePhysicalArrow` with a fixed-mark
     `IsCalibratedAffineComparison` (`base = id`);
2. **Moving calibrated-affine naturality for any valid `(Can, β)`**:
   - Uniform `δ > 0` (`δ ≤ B₂.data.ρ_O`) chosen from `(O₂, root₂, B₂)` BEFORE `O₁, root₁, h`;
   - Reusable `h_CanRf := h4CompAffHom C_O₁ B₁.data.h_betaInv (h4CompAffHom C_O₂ h B₂.data.h_beta)`
     with **literal** `h_CanRf.base = h.base`, `IsGeneralPhysicalSpinIsometry`, and pinned
     `CalibratedAffinePhysicalArrowGermEq` naturality square;
   - Exact Clause **(2b)** physical Hom-class naturality `postBeta₂_op z = preBeta₁_op (canR_op z)`
     on the H.4 common-refinement quotient bijections `J6eQRootedOpRef ≃ J6eQCalAff` (including
     central Spin `(-1, -1)` separation across all three quotients).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3a1: reusable moving fixed-mark composition, pinned moving calibrated-affine
naturality square with literal `h_CanRf.base = h.base`, and exact Clause (2b) physical Hom-class
naturality across `J6eQRootedOpRef ≃ J6eQCalAff` for any valid `(Can, β)`. -/
def T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1 : Prop :=
  -- (1) Reusable moving right- and left-composition of physical arrows with fixed-mark comparisons.
  ((∀ {Λ : ℂ} {ι₂ κ₂ : Type}
      {C₂ : CalibratedAffineTuple ι₂} {C₂' : CalibratedAffineTuple κ₂}
      {g₂ hN₂ : MetricField} {ρ₂ : ℝ}
      {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
      {h₂ : CalibratedAffineHom ι₂ κ₂} {h₂Inv : CalibratedAffineHom κ₂ ι₂},
      IsCalibratedAffineComparison C₂ C₂' h₂ → h₂.base = id →
      IsCalibratedAffineComparison C₂' C₂ h₂Inv → h₂Inv.base = id →
      h₂Inv.Vsrc = h₂.Vtgt →
      j6eCalPullbackAdm Λ C₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      j6eCalPullbackAdm Λ C₂' g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
        ∀ {ι₁ : Type} {C₁ : CalibratedAffineTuple ι₁} {ρ' : ℝ}
          {h : CalibratedAffineHom ι₁ ι₂} {s : FullSpinGroup.Spin},
          IsCalibratedAffineObject Λ C₁ →
          ρ' ≤ ρ₂ →
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h s →
          h.base 0 ∈ W →
          (h4CompAffHom C₂ h h₂).base = h.base ∧
          IsCalibratedAffinePhysicalArrow C₁ C₂' ρ' E₂ φ₂ ψ₂
            (h4CompAffHom C₂ h h₂) s) ∧
   (∀ {Λ : ℂ} {ι₁ ι₁' ι₂ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₁' : CalibratedAffineTuple ι₁'}
      {C₂ : CalibratedAffineTuple ι₂}
      {g₂ hN₂ : MetricField} {ρ₂ ρ' : ℝ}
      {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
      {h₁ : CalibratedAffineHom ι₁ ι₁'} {h : CalibratedAffineHom ι₁' ι₂}
      {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₁' →
      IsCalibratedAffineComparison C₁ C₁' h₁ → h₁.base = id →
      j6eCalPullbackAdm Λ C₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      ρ' ≤ ρ₂ →
      IsCalibratedAffinePhysicalArrow C₁' C₂ ρ' E₂ φ₂ ψ₂ h s →
      (h4CompAffHom C₁' h₁ h).base = h.base ∧
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂
        (h4CompAffHom C₁' h₁ h) s)) ∧
  -- (2) Pinned moving calibrated-affine naturality + exact Clause (2b) Hom-class naturality.
  (∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
      (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
      (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
      ∀ (Λ : ℂ) {ι₂ α₂ : Type} [Fintype ι₂] [Fintype α₂]
        (O₂ : IndependentOperatorTuple ι₂)
        (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
        (hO₂ : IsIndependentOperatorObjectV2 Λ O₂),
        let B₂ := β Λ O₂ root₂ hO₂
        let M₂ := Can Λ B₂.gE B₂.hgE
        let C_O₂ := opToCalibratedAffine O₂
        let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
        ∃ δ > 0, δ ≤ B₂.data.ρ_O ∧
          (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ →
            M₂.φ_can (M₂.ψ_can x) = x → x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
          -- (2a-aff) Pinned calibrated-affine square with literal h_CanRf.base = h.base + spin isometry
          (∀ {ι₁ α₁ : Type} [Fintype α₁]
              (O₁ : IndependentOperatorTuple ι₁)
              (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
              (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
              (ρ' : ℝ) (h : CalibratedAffineHom ι₁ ι₂) (s : FullSpinGroup.Spin),
            let B₁ := β Λ O₁ root₁ hO₁
            let M₁ := Can Λ B₁.gE B₁.hgE
            let C_O₁ := opToCalibratedAffine O₁
            let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
            let h_CanRf := h4CompAffHom C_O₁ B₁.data.h_betaInv
              (h4CompAffHom C_O₂ h B₂.data.h_beta)
            0 < ρ' → ρ' ≤ B₂.data.ρ_O →
            IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ' M₂.E_can M₂.φ_can M₂.ψ_can h s →
            M₂.ψ_can (h.base 0) ∈ Metric.ball (0 : Point) δ →
            h_CanRf.base = h.base ∧
            IsGeneralPhysicalSpinIsometry B₁.gE B₂.gE ρ' M₂.E_can M₂.φ_can M₂.ψ_can h.base s ∧
            IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' M₂.E_can M₂.φ_can M₂.ψ_can
              h_CanRf s ∧
            IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_O₂ h B₂.data.h_beta) s ∧
            IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' M₂.E_can M₂.φ_can M₂.ψ_can
              (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf) s ∧
            CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
              (h4CompAffHom C_O₂ h B₂.data.h_beta, s)
              (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf, s)) ∧
          -- (2b) Exact physical Hom-class naturality on QRootedOpRef ≃ QCalAff
          (∀ {β₂ : Type} [Fintype β₂]
              (W₂ : Set MPt)
              (oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x),
            IsOpen W₂ → (0 : MPt) ∈ W₂ →
            ∃ ρ_hom > 0, ρ_hom ≤ δ ∧
              (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) ρ_hom →
                M₂.φ_can (M₂.ψ_can x) = x → x ∈ W₂ ∧ x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
              ∀ {ι₁ α₁ : Type} [Fintype α₁]
                (O₁ : IndependentOperatorTuple ι₁)
                (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
                (hO₁ : IsIndependentOperatorObjectV2 Λ O₁),
                let B₁ := β Λ O₁ root₁ hO₁
                let M₁ := Can Λ B₁.gE B₁.hgE
                let C_O₁ := opToCalibratedAffine O₁
                let C_Qcan₁ := opToCalibratedAffine M₁.Q_can
                ∃ h0₁ : (0 : MPt) ∈ M₁.W_can,
                  let QCal_O := J6eQCalAff O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  let QCal_mix := J6eQCalAff O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  let QCal_can := J6eQCalAff M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                  let QOp_O := J6eQRootedOpRef Λ O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                    root₁ W₂ oldT₂
                  let QOp_mix := J6eQRootedOpRef Λ O₁ M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                    root₁ M₂.W_can M₂.oldQ_can
                  let QOp_can := J6eQRootedOpRef Λ M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                    (M₁.oldQ_can 0 h0₁) M₂.W_can M₂.oldQ_can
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
                      ∃ hq : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
                          ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                          (h4CompAffHom C_O₂ q.1.1 B₂.data.h_beta) q.1.2,
                        postBeta₂_cal (Quot.mk _ q) =
                          Quot.mk _ ⟨(h4CompAffHom C_O₂ q.1.1 B₂.data.h_beta, q.1.2), hq⟩) ∧
                    (∀ q : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                      ∃ hq : IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂
                          ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                          (h4CompAffHom C_Qcan₁ B₁.data.h_beta q.1.1) q.1.2,
                        preBeta₁_cal (Quot.mk _ q) =
                          Quot.mk _ ⟨(h4CompAffHom C_Qcan₁ B₁.data.h_beta q.1.1, q.1.2), hq⟩) ∧
                    (∀ q : J6eCalAffArrow O₁ O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                      ∃ q' : J6eCalAffArrow M₁.Q_can M₂.Q_can ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can,
                        canR_cal (Quot.mk _ q) = Quot.mk _ q' ∧
                        q'.1.1.base =ᶠ[𝓝 (0 : MPt)] q.1.1.base ∧
                        q'.1.2 = q.1.2) ∧
                    (∀ z : QOp_O,
                      postBeta₂_op z = preBeta₁_op (canR_op z) ∧
                      e_mix (postBeta₂_op z) = postBeta₂_cal (e_O z) ∧
                      e_can (canR_op z) = canR_cal (e_O z) ∧
                      e_mix (preBeta₁_op (canR_op z)) = preBeta₁_cal (e_can (canR_op z))) ∧
                    (∀ (h : CalibratedAffineHom ι₁ ι₂)
                       (h1 : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can h 1)
                       (hC : IsCalibratedAffinePhysicalArrow C_O₁ C_O₂ ρ_hom M₂.E_can M₂.φ_can M₂.ψ_can
                         h FullSpinGroup.central),
                      let z1 : QOp_O := e_O.symm (Quot.mk _ ⟨(h, 1), h1⟩)
                      let zC : QOp_O := e_O.symm (Quot.mk _ ⟨(h, FullSpinGroup.central), hC⟩)
                      z1 ≠ zC ∧ postBeta₂_op z1 ≠ postBeta₂_op zC ∧ canR_op z1 ≠ canR_op zC)))

end ProjectiveTwistorEinsteinGerms.Cards

end
