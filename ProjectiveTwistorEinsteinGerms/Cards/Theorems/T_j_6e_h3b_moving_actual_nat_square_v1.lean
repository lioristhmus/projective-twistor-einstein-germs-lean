module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3b: General Moving `J6eActualNaturalitySquare`
Builder and Exact Clause (2c) (`T_j_6e_h3b_moving_actual_nat_square_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing:

1. **General moving `J6eActualNaturalitySquare` builder**: for any fixed target pair `(O₂, Q₂)`
   carrying a valid fixed-mark comparison leg `L₂`, moving sky/refinement neighborhood `W_L₂`,
   analytic cone flat `f_Q₂` on `Q₂`, and shared admissible canonical normal chart
   `(g₂, hN₂, ρ₂, E₂, φ₂, ψ₂)` on `(O₂, L₂.srcObj, Q₂, L₂.tgtObj)`, chooses uniform `δ > 0`
   (`δ ≤ ρ₂`) BEFORE `(O₁, Q₁, L₁, f, h_can)` and builds the full `J6eActualNaturalitySquare`
   (top path via S2 Clause 2a, bottom path via unconditional moving lift + S2 Clause 2b, common
   refinement via `h3m3`, `j6eUniqueCompIsoWithShadow`, and central-spin separation).
2. **Clause (2c) verbatim** of `T_j_6e_shared_beta_naturality_v1`: for any valid `(Can, β)` and
   any target `(O₂, root₂, hO₂)`, chooses uniform `δ > 0` (`δ ≤ B₂.data.ρ_O`) BEFORE `(O₁, root₁, f)`
   and produces `h_CanRf` (with literal `h_CanRf.base = f.affHom.base`) and full
   `J6eActualNaturalitySquare` for `B₁.data.betaLeg`, `B₂.data.betaLeg`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3b: general moving `J6eActualNaturalitySquare` builder and exact Clause (2c)
for any valid pre-chosen `(Can, β)` across all `Λ : ℂ`. -/
def T_j_6e_h3b_moving_actual_nat_square_v1 : Prop :=
  -- (1) General moving J6eActualNaturalitySquare builder (reused by Clauses 1b, 2c, 3a, 3b).
  (∀ (Λ : ℂ) {ι₂ κ₂ α₂₀ β₂₀ : Type} [Fintype ι₂] [Fintype κ₂] [Fintype α₂₀] [Fintype β₂₀]
      (O₂ : IndependentOperatorTuple ι₂) (Q₂ : IndependentOperatorTuple κ₂)
      (oldO₂_0 : H4OriginalRootAtEndpointV1 (α := α₂₀) O₂ 0)
      (oldQ₂_0 : H4OriginalRootAtEndpointV1 (α := β₂₀) Q₂ 0)
      (g₂ hN₂ : MetricField) (ρ₂ : ℝ)
      (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (h_leg₂ : CalibratedAffineHom ι₂ κ₂) (h_leg₂Inv : CalibratedAffineHom κ₂ ι₂)
      (L₂ : J6eFixedMarkLegData Λ O₂ Q₂)
      (W_L₂ : Set MPt)
      (f_Q₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      let C_O₂ := opToCalibratedAffine O₂
      let C_Q₂ := opToCalibratedAffine Q₂
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ Q₂ →
      IsMarkedEinsteinGerm Λ g₂ →
      CalibratedAffineRecovers C_O₂ g₂ →
      CalibratedAffineRecovers C_Q₂ g₂ →
      IsCalibratedAffineComparison C_O₂ C_Q₂ h_leg₂ → h_leg₂.base = id →
      IsCalibratedAffineComparison C_Q₂ C_O₂ h_leg₂Inv → h_leg₂Inv.base = id →
      h_leg₂Inv.Vsrc = h_leg₂.Vtgt →
      IsValidJ6eFixedMarkLegData Λ O₂ Q₂ h_leg₂ h_leg₂Inv oldO₂_0 oldQ₂_0 L₂ →
      IsOpen W_L₂ → (0 : MPt) ∈ W_L₂ →
      (∀ x ∈ W_L₂,
        h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u) ∧
        h4HasLocalSkyModuleDataV1 Q₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 Q₂ u) ∧
        h4HasLocalSkyModuleDataV1 L₂.srcObj x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 L₂.srcObj u) ∧
        h4IsOpRefinementNear O₂ L₂.srcObj L₂.srcRef x ∧
        h4HasLocalSkyModuleDataV1 L₂.tgtObj x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 L₂.tgtObj u) ∧
        h4IsOpRefinementNear Q₂ L₂.tgtObj L₂.tgtRef x ∧
        (∀ a b z i, AtlasInChart O₂.OY (O₂.Q x a b z) i →
          atlasCoord O₂.phiY (O₂.Q x a b z) i ∈ L₂.h_to_src.Vsrc i) ∧
        (∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q x a b z) j →
          atlasCoord Q₂.phiY (Q₂.Q x a b z) j ∈ L₂.h_to_tgt.Vsrc j) ∧
        f1IsConeLocalSystemIso (Q₂.coneLocSys x) f1TrivialConeLocalSystem (f_Q₂ x) ∧
        f_Q₂ x ((false, false), false) f1CalibratedConePt = Q₂.coneFrame x ∧
        Q₂.coneFrame x ≠ 0) →
      (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f_Q₂ x I z) W_L₂) →
      0 < ρ₂ →
      j6eCalPullbackAdm Λ C_O₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.srcObj) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      j6eCalPullbackAdm Λ C_Q₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.tgtObj) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
      ∃ δ > 0, δ ≤ ρ₂ ∧
        (∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ → φ₂ (ψ₂ x) = x → x ∈ W_L₂) ∧
        ∀ {ι₁ κ₁ α₁ β₁ γ₁ γ₂ α₂' β₂' : Type}
          [Fintype ι₁] [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype γ₂]
          [Fintype α₂'] [Fintype β₂']
          (O₁ : IndependentOperatorTuple ι₁) (Q₁ : IndependentOperatorTuple κ₁)
          (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
          (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
          (h_leg₁ : CalibratedAffineHom ι₁ κ₁) (h_leg₁Inv : CalibratedAffineHom κ₁ ι₁)
          (L₁ : J6eFixedMarkLegData Λ O₁ Q₁)
          (f : OpPhysicalComparison ι₁ ι₂)
          (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
          (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂') Q₂ (h_leg₂.base (f.affHom.base 0)))
          {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
          (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁)
            (fun _ => (0 : MPt)) r1)
          (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
            (fun _ => f.affHom.base 0) r2)
          (h_can : CalibratedAffineHom κ₁ κ₂),
          let C_O₁ := opToCalibratedAffine O₁
          let C_Q₁ := opToCalibratedAffine Q₁
          IsIndependentOperatorObjectV2 Λ O₁ →
          IsIndependentOperatorObjectV2 Λ Q₁ →
          (∃ g₁ : MetricField, IsMarkedEinsteinGerm Λ g₁ ∧ CalibratedAffineRecovers C_O₁ g₁) →
          IsCalibratedAffineComparison C_O₁ C_Q₁ h_leg₁ → h_leg₁.base = id →
          IsCalibratedAffineComparison C_Q₁ C_O₁ h_leg₁Inv → h_leg₁Inv.base = id →
          IsValidJ6eFixedMarkLegData Λ O₁ Q₁ h_leg₁ h_leg₁Inv root₁ oldQ₁ L₁ →
          ψ₂ (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ →
          j6eRootSliceAnchoredTo root₁ C1_f →
          j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
          IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ₂ E₂ φ₂ ψ₂ f C1_f C2_f →
          h_can.base 0 = f.affHom.base 0 →
          IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂ h_can f.spin →
          IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
            (h4CompAffHom C_O₂ f.affHom h_leg₂) f.spin →
          IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
            (h4CompAffHom C_Q₁ h_leg₁ h_can) f.spin →
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₂
            (h4CompAffHom C_O₂ f.affHom h_leg₂, f.spin)
            (h4CompAffHom C_Q₁ h_leg₁ h_can, f.spin) →
          J6eActualNaturalitySquare Λ O₁ O₂ Q₁ Q₂
            f root₁ oldO₂_x2 oldQ₁ ρ₂ E₂ φ₂ ψ₂ h_leg₁ h_leg₂ oldQ₂_y2 L₁ L₂ h_can) ∧
  -- (2) Clause (2c) verbatim for any valid pre-chosen (Can, β).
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
        ∃ δ > 0, δ ≤ B₂.data.ρ_O ∧
          (∀ x : MPt, M₂.ψ_can x ∈ Metric.ball (0 : Point) δ →
            M₂.φ_can (M₂.ψ_can x) = x → x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can) ∧
          ∀ {ι₁ α₁ γ₁ γ₂ α₂' : Type} [Fintype ι₁] [Fintype α₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂']
            (O₁ : IndependentOperatorTuple ι₁)
            (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
            (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
            (f : OpPhysicalComparison ι₁ ι₂)
            (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
            {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
            (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁)
              (fun _ => (0 : MPt)) r1)
            (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
              (fun _ => f.affHom.base 0) r2),
            let B₁ := β Λ O₁ root₁ hO₁
            let M₁ := Can Λ B₁.gE B₁.hgE
            let x₂ : MPt := f.affHom.base 0
            M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ →
            j6eRootSliceAnchoredTo root₁ C1_f →
            j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
            IsRootedOpPhysicalComparisonV1 O₁ O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can f C1_f C2_f →
            ∃ (h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
              (h0₁ : (0 : MPt) ∈ M₁.W_can)
              (hx₂ : B₂.data.h_beta.base x₂ ∈ M₂.W_can),
              h_CanRf.base = f.affHom.base ∧
              J6eActualNaturalitySquare Λ O₁ O₂ M₁.Q_can M₂.Q_can
                f root₁ oldO₂_x2 (M₁.oldQ_can 0 h0₁)
                B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
                B₁.data.h_beta B₂.data.h_beta
                (M₂.oldQ_can (B₂.data.h_beta.base x₂) hx₂)
                B₁.data.betaLeg B₂.data.betaLeg h_CanRf)

end ProjectiveTwistorEinsteinGerms.Cards

end
