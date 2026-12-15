module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Construct the exact lower S2 half of the two-choice transport square.
The target and the original normal chart determine a radius before Q₁₁,
Q₂₁, the actual lower fixed-mark leg τ₁, or the moving arrow are specified.
The supplied h_CanRf₂ is the actual arrow to be lifted, not a new representative. -/
def T_j_6e_h3c3_bottom_half_v1 : Prop :=
  ∀ {Λ : ℂ} {n₂₂ : ℕ} {κT : Type} [Fintype κT]
    (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (ST : RayTuple κT) (gT hN : MetricField) (ρ_tr ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (W₂₂ : Set MPt) (f₂₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
    IsIndependentOperatorObjectV2 Λ Q₂₂ → 0 < ρ_tr →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂₂) gT hN ρ_tr E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    IsOpen W₂₂ → (0 : MPt) ∈ W₂₂ →
    (∀ x ∈ W₂₂, h4HasLocalSkyModuleDataV1 Q₂₂ x ∧
      (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 Q₂₂ u) ∧
      f1IsConeLocalSystemIso (Q₂₂.coneLocSys x) f1TrivialConeLocalSystem (f₂₂ x) ∧
      f₂₂ x ((false, false), false) f1CalibratedConePt = Q₂₂.coneFrame x ∧ Q₂₂.coneFrame x ≠ 0) →
    (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂₂ x I z) W₂₂) →
    ∃ δ > 0, δ ≤ ρ_tr ∧
      ∀ {n₁₁ n₂₁ : ℕ} {α₁ β₁ β₂ κS : Type} [Fintype α₁] [Fintype β₁] [Fintype β₂] [Fintype κS]
        (Q₁₁ : IndependentOperatorTuple (Fin n₁₁)) (Q₂₁ : IndependentOperatorTuple (Fin n₂₁))
        (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
        (old₂₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₂₁ 0)
        (h_tau₁ : CalibratedAffineHom (Fin n₁₁) (Fin n₂₁))
        (h_tauInv₁ : CalibratedAffineHom (Fin n₂₁) (Fin n₁₁))
        (tauLeg₁ : J6eFixedMarkLegData Λ Q₁₁ Q₂₁),
        IsIndependentOperatorObjectV2 Λ Q₁₁ → IsIndependentOperatorObjectV2 Λ Q₂₁ →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₁) h_tau₁ →
        h_tau₁.base = id →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₁₁) h_tauInv₁ →
        h_tauInv₁.base = id →
        IsValidJ6eFixedMarkLegData Λ Q₁₁ Q₂₁ h_tau₁ h_tauInv₁ old₁₁ old₂₁ tauLeg₁ →
        ∀ (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂))
          (SS : RayTuple κS) (gS : MetricField) (s : FullSpinGroup.Spin),
          let x₂ := h_CanRf₂.base 0
          let h_bot := h4CompAffHom (opToCalibratedAffine Q₂₁) h_tau₁ h_CanRf₂
          ∀ (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂),
          CalibratedAffineRecovers (opToCalibratedAffine Q₁₁) gS →
          IsRayObjectT Λ SS → RayRecoversT SS gS →
          ψ x₂ ∈ Metric.ball (0 : Point) δ →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₂₂)
            ρ_tr E φ ψ h_CanRf₂ s →
          h_bot.base = h_CanRf₂.base ∧
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
            ρ_tr E φ ψ h_bot s ∧
    ∃ (m₂ n₂ : ℕ)
      (Q₂₁' : IndependentOperatorTuple (Fin m₂))
      (Q₂₂' : IndependentOperatorTuple (Fin n₂))
      (r1₂ : Fin m₂ → Fin tauLeg₁.n) (r2₂ : Fin n₂ → Fin n₂₂)
      (c_CanRf₂ : OpPhysicalComparison (Fin m₂) (Fin n₂))
      (m_tr2 n_tr2 : ℕ)
      (Q₁₁_bot : IndependentOperatorTuple (Fin m_tr2))
      (Q₂₂_bot : IndependentOperatorTuple (Fin n_tr2))
      (p1_tb : Fin m_tr2 → Fin tauLeg₁.m) (p2_tb : Fin n_tr2 → Fin n₂)
      (mid_tb : Fin n_tr2 → Fin m₂)
      (c_tr_bot : OpPhysicalComparison (Fin m_tr2) (Fin n_tr2))
      (k_tr_b1 k_tr_b2 : ℕ)
      (Cs_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b1) (fun _ : MPt => Q₁₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_bot.modDom 0 a))
      (Ct_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b2) (fun _ : MPt => Q₂₂_bot)
        (fun _ => c_tr_bot.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_bot.modDom (c_tr_bot.affHom.base 0) b))
      (h_from_bot : CalibratedAffineHom (Fin m_tr2) (Fin n₁₁))
      (h_to_bot : CalibratedAffineHom (Fin n₂₂) (Fin n_tr2)),
      (IsIndependentOperatorObjectV2 Λ Q₂₁' ∧ IsIndependentOperatorObjectV2 Λ Q₂₂' ∧
       IsOpFiniteRefinementV2 tauLeg₁.tgtObj Q₂₁' r1₂ ∧
       IsOpFiniteRefinementV2 Q₂₁ Q₂₁' (tauLeg₁.tgtRef ∘ r1₂) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂' r2₂ ∧
       j6eIsAnchoredRefLift Q₂₁ Q₂₂ Q₂₁' Q₂₂' (tauLeg₁.tgtRef ∘ r1₂) r2₂
         ρ_tr E φ ψ h_CanRf₂ s x₂ old₂₁ old₂₂ c_CanRf₂ ∧
       IsIndependentOperatorObjectV2 Λ Q₁₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_bot ∧
       IsOpFiniteRefinementV2 tauLeg₁.srcObj Q₁₁_bot p1_tb ∧
       IsOpFiniteRefinementV2 Q₂₂' Q₂₂_bot p2_tb ∧
       IsOpFiniteRefinementV2 Q₁₁ Q₁₁_bot (tauLeg₁.srcRef ∘ p1_tb) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) ∧
       h4HasLocalSkyModuleDataV1 Q₂₂_bot x₂ ∧
       h4IsOpRefinementNear Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) x₂ ∧
       c_tr_bot.spin = s ∧
       c_tr_bot.affHom.base = (fun u => c_CanRf₂.affHom.base (tauLeg₁.cTo.affHom.base u)) ∧
       j6eCompDomainGuard tauLeg₁.srcObj tauLeg₁.tgtObj tauLeg₁.cTo.affHom
         Q₂₁' Q₂₂' c_CanRf₂.affHom Q₁₁_bot Q₂₂_bot c_tr_bot.affHom
         p1_tb (r1₂ ∘ mid_tb) mid_tb p2_tb ∧
       (∀ a b, c_tr_bot.kOp a b =
         c_CanRf₂.kOp (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.kOp (p1_tb a) (r1₂ (mid_tb b))) ∧
       (∀ a1 a2 b1 b2, c_tr_bot.TOp a1 a2 b1 b2 =
         j6CompUnit (c_CanRf₂.kOp (mid_tb b1) (p2_tb b1))
           (tauLeg₁.cTo.TOp (p1_tb a1) (p1_tb a2) (r1₂ (mid_tb b1)) (r1₂ (mid_tb b2)))
           (c_CanRf₂.TOp (mid_tb b1) (mid_tb b2) (p2_tb b1) (p2_tb b2))) ∧
       (∀ a b, c_tr_bot.FMod a b =
         c_CanRf₂.FMod (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.FMod (p1_tb a) (r1₂ (mid_tb b))) ∧
       j6eRefRootSliceAnchoredTo (tauLeg₁.srcRef ∘ p1_tb) old₁₁ Cs_tr_bot ∧
       (∃ htrb0 : c_tr_bot.affHom.base 0 = x₂,
         j6eRefRootSliceAnchoredTo (r2₂ ∘ p2_tb) old₂₂ (htrb0 ▸ Ct_tr_bot)) ∧
       IsRootedOpPhysicalComparisonV1 Q₁₁_bot Q₂₂_bot ρ_tr E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) ∧
      h_from_bot.base = id ∧ h_from_bot.Vsrc = Q₁₁_bot.UY ∧
      h_from_bot.f = (fun p => ((tauLeg₁.srcRef ∘ p1_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₁₁) h_from_bot ∧
      h_to_bot.base = id ∧ h_to_bot.Vtgt = Q₂₂_bot.UY ∧
      h_to_bot.fInv = (fun p => ((r2₂ ∘ p2_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂₂) (opToCalibratedAffine Q₂₂_bot) h_to_bot ∧
      (∀ a b z j, AtlasInChart Q₂₂.OY (Q₂₂.Q x₂ a b z) j →
        atlasCoord Q₂₂.phiY (Q₂₂.Q x₂ a b z) j ∈ h_to_bot.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₂₂_bot)
        (c_tr_bot.affHom, c_tr_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂₂)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from_bot h_bot) h_to_bot, s)

end ProjectiveTwistorEinsteinGerms.Cards
end
