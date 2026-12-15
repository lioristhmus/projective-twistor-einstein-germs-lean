module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2: Reusable Fixed-Mark Leg Builders,
Global Objectwise Simultaneous Comparison `β_O = Q(θ_O) ∘ ρ_O`, and Clause (1a) Transport `τ_O`
(`T_j_6e_h2_objectwise_beta_and_transport_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing:

1. **Reusable fixed-mark leg builder (`IsValidJ6eFixedMarkLegData`) & symmetric reversal
   (`J6eFixedMarkLegData.symm`)** with explicit `h_to_src.Vsrc` / `h_to_tgt.Vsrc` formulas.
2. **Reusable fixed-mark S2 leg-composition builder (`J6eFixedMarkLegComp`)**.
3. **Reusable fixed-mark S2 commuting-square builder (`J6eFixedMarkLegSquare`)**.
4. **Clause (0c) of `T_j_6e_shared_beta_naturality_v1`**: given ANY valid germ-invariant
   canonical model assignment `Can : J6eCanonicalModelAssignment`, constructs ONE global
   objectwise simultaneous comparison assignment `β : J6eObjectBetaAssignment Can` satisfying
   `IsValidJ6eObjectBetaEntry` (identifying `β_O = Q(θ_O) ∘ ρ_O` at BOTH calibrated-affine and
   S2-composed rooted operator/module levels `J6eFixedMarkLegComp`, with shared moving
   neighborhood `W_beta` and ONE shared normal-chart radius `ρ_O` across all four presentations,
   with ZERO `[Fintype ι]` assumption on `O`).
5. **Clause (1a) of `T_j_6e_shared_beta_naturality_v1`**: for ANY two valid choices
   `(Can₁, β₁)` and `(Can₂, β₂)`, constructs the objectwise fixed-mark comparison
   `τ_O : Can₁(ℛ(O)) ≃ Can₂(ℛ(O))`, its unpacked leg `tauLeg`, and the S2 composition
   `J6eFixedMarkLegComp` equating `tauLeg ∘ β₁(O) ≃ β₂(O)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2: reusable fixed-mark leg / `J6eFixedMarkLegComp` / `J6eFixedMarkLegSquare`
builders, global objectwise comparison assignment `β` (Clause 0c of `T_j_6e`), and objectwise
fixed-mark transport `τ_O` between any two valid `(Can₁, β₁)`, `(Can₂, β₂)` (Clause 1a). -/
def T_j_6e_h2_objectwise_beta_and_transport_v1 : Prop :=
  -- =========================================================================
  -- (1) Reusable Fixed-Mark Leg Builder & Symmetric Reversal
  -- =========================================================================
  ((∀ (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) g →
      (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
      (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id →
      ∃ L : J6eFixedMarkLegData Lam O1 O2,
        IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L ∧
        (∀ i, L.h_to_src.Vsrc i =
          {y ∈ O1.UY i | ∃ a : Fin L.m, y ∈ O1.OY i (L.srcRef a) ∧
            O1.phiY i (L.srcRef a) y ∈ L.srcObj.UY a}) ∧
        (∀ j, L.h_to_tgt.Vsrc j =
          {y ∈ O2.UY j | ∃ b : Fin L.n, y ∈ O2.OY j (L.tgtRef b) ∧
            O2.phiY j (L.tgtRef b) y ∈ L.tgtObj.UY b})) ∧
   (∀ (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
      (L : J6eFixedMarkLegData Lam O1 O2),
      IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L →
      IsValidJ6eFixedMarkLegData Lam O2 O1 g h oldT oldS L.symm)) ∧
  -- =========================================================================
  -- (2) Reusable Fixed-Mark S2 Leg-Composition Builder (`J6eFixedMarkLegComp`)
  -- =========================================================================
  (∀ (Λ : ℂ) {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
      (O₁ : IndependentOperatorTuple ι₁)
      (O₂ : IndependentOperatorTuple ι₂)
      (O₃ : IndependentOperatorTuple ι₃)
      (h₁ : CalibratedAffineHom ι₁ ι₂) (g₁ : CalibratedAffineHom ι₂ ι₁)
      (h₂ : CalibratedAffineHom ι₂ ι₃) (g₂ : CalibratedAffineHom ι₃ ι₂)
      (h₃ : CalibratedAffineHom ι₁ ι₃) (g₃ : CalibratedAffineHom ι₃ ι₁)
      (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
      (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
      (L₁ : J6eFixedMarkLegData Λ O₁ O₂)
      (L₂ : J6eFixedMarkLegData Λ O₂ O₃)
      (L₃ : J6eFixedMarkLegData Λ O₁ O₃),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ O₃ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₂) g₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₃) h₃ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₁) g₃ →
      (fun u => h₂.base (h₁.base u)) =ᶠ[𝓝 (0 : MPt)] h₃.base →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h₁ g₁ old₁ old₂ L₁ →
      IsValidJ6eFixedMarkLegData Λ O₂ O₃ h₂ g₂ old₂ old₃ L₂ →
      IsValidJ6eFixedMarkLegData Λ O₁ O₃ h₃ g₃ old₁ old₃ L₃ →
      J6eFixedMarkLegComp Λ O₁ O₂ O₃ old₁ old₃ L₁ L₂ L₃) ∧
  -- =========================================================================
  -- (3) Reusable Fixed-Mark S2 Commuting-Square Builder (`J6eFixedMarkLegSquare`)
  -- =========================================================================
  (∀ (Λ : ℂ) {ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ : Type}
      [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
      (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
      (h_top : CalibratedAffineHom ι₁ ι₂) (g_top : CalibratedAffineHom ι₂ ι₁)
      (h_bot : CalibratedAffineHom κ₁ κ₂) (g_bot : CalibratedAffineHom κ₂ κ₁)
      (h_left : CalibratedAffineHom ι₁ κ₁) (g_left : CalibratedAffineHom κ₁ ι₁)
      (h_right : CalibratedAffineHom ι₂ κ₂) (g_right : CalibratedAffineHom κ₂ ι₂)
      (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
      (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
      (oldQ₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ 0)
      (L_top : J6eFixedMarkLegData Λ O₁ O₂)
      (L_bot : J6eFixedMarkLegData Λ Q₁ Q₂)
      (L_left : J6eFixedMarkLegData Λ O₁ Q₁)
      (L_right : J6eFixedMarkLegData Λ O₂ Q₂),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ Q₁ →
      IsIndependentOperatorObjectV2 Λ Q₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h_top →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g_top →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₂) h_bot →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine Q₁) g_bot →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine Q₁) h_left →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine O₁) g_left →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine Q₂) h_right →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine O₂) g_right →
      (fun u => h_right.base (h_top.base u)) =ᶠ[𝓝 (0 : MPt)] (fun u => h_bot.base (h_left.base u)) →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h_top g_top old₁ old₂ L_top →
      IsValidJ6eFixedMarkLegData Λ Q₁ Q₂ h_bot g_bot oldQ₁ oldQ₂ L_bot →
      IsValidJ6eFixedMarkLegData Λ O₁ Q₁ h_left g_left old₁ oldQ₁ L_left →
      IsValidJ6eFixedMarkLegData Λ O₂ Q₂ h_right g_right old₂ oldQ₂ L_right →
      J6eFixedMarkLegSquare Λ O₁ O₂ Q₁ Q₂ old₁ oldQ₂ L_top L_bot L_left L_right) ∧
  -- =========================================================================
  -- (4) Clause (0c): Global Objectwise Comparison Assignment `β` for ANY Valid Germ-Invariant `Can`
  -- =========================================================================
  (∀ (Can : J6eCanonicalModelAssignment),
      (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
      (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
      ∃ β : J6eObjectBetaAssignment Can,
        ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
          (O : IndependentOperatorTuple ι)
          (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
          (hO : IsIndependentOperatorObjectV2 Λ O),
          IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) ∧
  -- =========================================================================
  -- (5) Clause (1a): Objectwise Fixed-Mark Transport `τ_O` Between ANY Two Valid `(Can₁, β₁)`, `(Can₂, β₂)`
  -- =========================================================================
  (∀ (Can₁ Can₂ : J6eCanonicalModelAssignment)
      (β₁ : J6eObjectBetaAssignment Can₁) (β₂ : J6eObjectBetaAssignment Can₂),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₁ Λ gE hgE)) →
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can₂ Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can₁ (β₁ Λ O root hO)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can₂ (β₂ Λ O root hO)) →
    ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
      (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O),
      let B₁ := β₁ Λ O root hO
      let B₂ := β₂ Λ O root hO
      let M₁ := Can₁ Λ B₁.gE B₁.hgE
      let M₂ := Can₂ Λ B₂.gE B₂.hgE
      let C_O := opToCalibratedAffine O
      let C_Q₁ := opToCalibratedAffine M₁.Q_can
      let C_Q₂ := opToCalibratedAffine M₂.Q_can
      ∃ (h_tau : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
        (h_tauInv : CalibratedAffineHom (Fin M₂.n_can) (Fin M₁.n_can))
        (tauLeg : J6eFixedMarkLegData Λ M₁.Q_can M₂.Q_can)
        (h0₁ : (0 : MPt) ∈ M₁.W_can) (h0₂ : (0 : MPt) ∈ M₂.W_can),
        IsCalibratedAffineComparison C_Q₁ C_Q₂ h_tau ∧ h_tau.base = id ∧
        IsCalibratedAffineComparison C_Q₂ C_Q₁ h_tauInv ∧ h_tauInv.base = id ∧
        CalibratedAffineComparisonGermEq C_Q₁ C_Q₁
          (h4CompAffHom C_Q₂ h_tau h_tauInv) (idCalibratedAffineHom C_Q₁) ∧
        CalibratedAffineComparisonGermEq C_Q₂ C_Q₂
          (h4CompAffHom C_Q₁ h_tauInv h_tau) (idCalibratedAffineHom C_Q₂) ∧
        CalibratedAffineComparisonGermEq C_O C_Q₂
          (h4CompAffHom C_Q₁ B₁.data.h_beta h_tau) B₂.data.h_beta ∧
        IsValidJ6eFixedMarkLegData Λ M₁.Q_can M₂.Q_can h_tau h_tauInv
          (M₁.oldQ_can 0 h0₁) (M₂.oldQ_can 0 h0₂) tauLeg ∧
        J6eFixedMarkLegComp Λ O M₁.Q_can M₂.Q_can root (M₂.oldQ_can 0 h0₂)
          B₁.data.betaLeg tauLeg B₂.data.betaLeg)

end ProjectiveTwistorEinsteinGerms.Cards

end
