module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3b4: Moving Bottom Path (`c_can ∘ L₁.cTo`)
(`T_j_6e_h3b4_moving_bottom_path_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`). Encapsulates the unconditional lift of `h_can ∘ L₁.h_from_tgt`
followed by source-root swap and S2 moving composition `c_can ∘ L₁.cTo` with full anchored
roots, slit-read compatibility, and canonical germ equivalence to `h_to_botQ ∘ (h_can ∘ h_leg₁) ∘ h_from_botO`.
Shared verbatim by `S_j_6e_h3b` (Clause 2c) and `S_j_6e_h3c` (Clause 1b `J6eTransportSquare`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3b4: moving bottom path `c_bot = c_can ∘ L₁.cTo` with anchored `Fin`-indexed
roots, domain guard, slit-read compatibility, and canonical germ equivalence. -/
def T_j_6e_h3b4_moving_bottom_path_v1 : Prop :=
  ∀ (Λ : ℂ) {ι₁ κ₁ κ₂ α₁ β₁ β₂' : Type}
    [Fintype α₁] [Fintype β₁] [Fintype β₂']
    (O₁ : IndependentOperatorTuple ι₁) (Q₁ : IndependentOperatorTuple κ₁)
    (Q₂ : IndependentOperatorTuple κ₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (h_leg₁ : CalibratedAffineHom ι₁ κ₁) (h_leg₁Inv : CalibratedAffineHom κ₁ ι₁)
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁)
    (g₂ hN₂ : MetricField) (ρ₂ : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_can : CalibratedAffineHom κ₁ κ₂) (s : FullSpinGroup.Spin) (y₂ : MPt)
    (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂') Q₂ y₂)
    (W_Q₂ : Set MPt) (f_Q₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
    IsIndependentOperatorObjectV2 Λ O₁ →
    IsIndependentOperatorObjectV2 Λ Q₁ →
    IsIndependentOperatorObjectV2 Λ Q₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine Q₁) h_leg₁ →
    h_leg₁.base = id →
    IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine O₁) h_leg₁Inv →
    h_leg₁Inv.base = id →
    IsValidJ6eFixedMarkLegData Λ O₁ Q₁ h_leg₁ h_leg₁Inv root₁ oldQ₁ L₁ →
    0 < ρ₂ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
    IsOpen W_Q₂ → y₂ ∈ W_Q₂ →
    h4HasLocalSkyModuleDataV1 Q₂ y₂ →
    (∀ᶠ u in 𝓝 y₂, h4MovingAffineClockAtV1 Q₂ u) →
    (∀ x ∈ W_Q₂,
      f1IsConeLocalSystemIso (Q₂.coneLocSys x) f1TrivialConeLocalSystem (f_Q₂ x) ∧
      f_Q₂ x ((false, false), false) f1CalibratedConePt = Q₂.coneFrame x ∧
      Q₂.coneFrame x ≠ 0) →
    (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f_Q₂ x I z) W_Q₂) →
    h_can.base 0 = y₂ →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₂)
      ρ₂ E₂ φ₂ ψ₂ h_can s →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂)
      ρ₂ E₂ φ₂ ψ₂ (h4CompAffHom (opToCalibratedAffine Q₁) h_leg₁ h_can) s →
    (∀ {m : ℕ} (O_b : IndependentOperatorTuple (Fin m)) (h_from : CalibratedAffineHom (Fin m) ι₁)
      (h1 h2 : CalibratedAffineHom (Fin m) κ₂),
      IsIndependentOperatorObjectV2 Λ O_b →
      IsCalibratedAffineComparison (opToCalibratedAffine O_b) (opToCalibratedAffine O₁) h_from →
      h_from.base = id →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine Q₂)
        ρ₂ E₂ φ₂ ψ₂ h1 s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine Q₂)
        ρ₂ E₂ φ₂ ψ₂ h2 s →
      h1.base = h_can.base → h2.base = h_can.base →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O_b) (opToCalibratedAffine Q₂) h1 h2) →
    ∃ (m_c n_c : ℕ)
      (Q₁_c : IndependentOperatorTuple (Fin m_c))
      (Q₂_c : IndependentOperatorTuple (Fin n_c))
      (r1_c : Fin m_c → Fin L₁.n) (r2_c : Fin n_c → κ₂)
      (c_can : OpPhysicalComparison (Fin m_c) (Fin n_c))
      (m_bot n_bot : ℕ)
      (O₁_bot : IndependentOperatorTuple (Fin m_bot))
      (Q₂_bot : IndependentOperatorTuple (Fin n_bot))
      (p1_bot : Fin m_bot → Fin L₁.m) (p2_bot : Fin n_bot → Fin n_c)
      (mid_bot : Fin n_bot → Fin m_c)
      (h_from_botO : CalibratedAffineHom (Fin m_bot) ι₁)
      (h_to_botQ : CalibratedAffineHom κ₂ (Fin n_bot))
      (c_bot : OpPhysicalComparison (Fin m_bot) (Fin n_bot))
      (k_bot1 k_bot2 : ℕ)
      (Cs_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot1) (fun _ : MPt => O₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
      (Ct_bot_y2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot2) (fun _ : MPt => Q₂_bot)
        (fun _ => y₂) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_bot.modDom y₂ b))
      (hBot0 : c_bot.affHom.base 0 = y₂),
      IsIndependentOperatorObjectV2 Λ Q₁_c ∧ IsIndependentOperatorObjectV2 Λ Q₂_c ∧
      IsOpFiniteRefinementV2 L₁.tgtObj Q₁_c r1_c ∧
      IsOpFiniteRefinementV2 Q₁ Q₁_c (L₁.tgtRef ∘ r1_c) ∧
      IsOpFiniteRefinementV2 Q₂ Q₂_c r2_c ∧
      j6eIsAnchoredRefLift Q₁ Q₂ Q₁_c Q₂_c (L₁.tgtRef ∘ r1_c) r2_c
        ρ₂ E₂ φ₂ ψ₂ h_can s y₂ oldQ₁ oldQ₂_y2 c_can ∧
      IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂_bot ∧
      IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_bot ∧
      IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_bot) ∧
      IsOpFiniteRefinementV2 Q₂_c Q₂_bot p2_bot ∧
      IsOpFiniteRefinementV2 Q₂ Q₂_bot (r2_c ∘ p2_bot) ∧
      h4HasLocalSkyModuleDataV1 Q₂_bot y₂ ∧
      h4IsOpRefinementNear Q₂ Q₂_bot (r2_c ∘ p2_bot) y₂ ∧
      h_from_botO.base = id ∧ h_from_botO.Vsrc = O₁_bot.UY ∧
      h_from_botO.f = (fun p => ((L₁.srcRef ∘ p1_bot) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_bot) (opToCalibratedAffine O₁) h_from_botO ∧
      h_to_botQ.base = id ∧ h_to_botQ.Vtgt = Q₂_bot.UY ∧
      h_to_botQ.fInv = (fun p => ((r2_c ∘ p2_bot) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine Q₂_bot) h_to_botQ ∧
      (∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q y₂ a b z) j →
        atlasCoord Q₂.phiY (Q₂.Q y₂ a b z) j ∈ h_to_botQ.Vsrc j) ∧
      c_bot.affHom.base = (fun u => c_can.affHom.base (L₁.cTo.affHom.base u)) ∧
      c_bot.spin = s ∧
      j6eCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom Q₁_c Q₂_c c_can.affHom
        O₁_bot Q₂_bot c_bot.affHom p1_bot (r1_c ∘ mid_bot) mid_bot p2_bot ∧
      (∀ a b, c_bot.kOp a b =
        c_can.kOp (mid_bot b) (p2_bot b) ∘ L₁.cTo.kOp (p1_bot a) (r1_c (mid_bot b))) ∧
      (∀ a1 a2 b1 b2, c_bot.TOp a1 a2 b1 b2 =
        j6CompUnit (c_can.kOp (mid_bot b1) (p2_bot b1))
          (L₁.cTo.TOp (p1_bot a1) (p1_bot a2) (r1_c (mid_bot b1)) (r1_c (mid_bot b2)))
          (c_can.TOp (mid_bot b1) (mid_bot b2) (p2_bot b1) (p2_bot b2))) ∧
      (∀ a b, c_bot.FMod a b =
        c_can.FMod (mid_bot b) (p2_bot b) ∘ L₁.cTo.FMod (p1_bot a) (r1_c (mid_bot b))) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_bot) (opToCalibratedAffine Q₂_bot)
        (c_bot.affHom, c_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from_botO
            (h4CompAffHom (opToCalibratedAffine Q₁) h_leg₁ h_can))
          h_to_botQ, s) ∧
      j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p1_bot) root₁ Cs_bot ∧
      j6eRefRootSliceAnchoredTo (r2_c ∘ p2_bot) oldQ₂_y2 Ct_bot_y2 ∧
      IsRootedOpPhysicalComparisonV1 O₁_bot Q₂_bot ρ₂ E₂ φ₂ ψ₂ c_bot Cs_bot (hBot0.symm ▸ Ct_bot_y2) ∧
      (∀ R : H4RootedPhysicalSliceWindowV1 (h := c_bot.affHom) (k := c_bot.kOp) Cs_bot (hBot0.symm ▸ Ct_bot_y2),
        h4GluedSliceWindowSlitMarkComparisonV1 R c_bot.FMod)

end ProjectiveTwistorEinsteinGerms.Cards

end
