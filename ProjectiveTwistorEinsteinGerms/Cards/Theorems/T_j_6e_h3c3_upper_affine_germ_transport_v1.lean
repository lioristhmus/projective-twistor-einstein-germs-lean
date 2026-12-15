module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Move the actual H3c1b(3) upper S2 germ to the ambient Q₁₁–Q₂₂ coordinates
used by H3m3. The auxiliary middle target inclusion is a chart map; it does not
replace either actual comparison of the fixed-mark leg. The neighborhood and
rigidity radius depend on the targets, not on Q₁₁ or the moving comparison. -/
def T_j_6e_h3c3_upper_affine_germ_transport_v1 : Prop :=
  ∀ {Λ : ℂ} {n12 n22 nM : ℕ} {κT : Type} [Fintype κT]
    (Q12 : IndependentOperatorTuple (Fin n12))
    (Q22 : IndependentOperatorTuple (Fin n22))
    (M : IndependentOperatorTuple (Fin nM))
    (rM : Fin nM → Fin n22)
    (hToM : CalibratedAffineHom (Fin n22) (Fin nM))
    (hFromM : CalibratedAffineHom (Fin nM) (Fin n22))
    (ST : RayTuple κT) (gT hN : MetricField) (ρ ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
    IsIndependentOperatorObjectV2 Λ Q22 →
    IsIndependentOperatorObjectV2 Λ M →
    IsOpFiniteRefinementV2 Q22 M rM →
    hToM.base = id → hToM.Vtgt = M.UY →
    hToM.fInv = (fun p => (rM p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine Q22) (opToCalibratedAffine M) hToM →
    hFromM.base = id → hFromM.Vsrc = M.UY →
    IsCalibratedAffineComparison (opToCalibratedAffine M) (opToCalibratedAffine Q22) hFromM →
    0 < ρ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q22) gT hN ρ E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine M) gT hN ρ E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    ∃ (W : Set MPt) (δ : ℝ),
      IsOpen W ∧ (0 : MPt) ∈ W ∧ 0 < δ ∧ δ ≤ ρ ∧
      ∀ {n11 m1 n1 mF nF : ℕ} {κS : Type} [Fintype κS]
        (Q11 : IndependentOperatorTuple (Fin n11))
        (A : IndependentOperatorTuple (Fin m1))
        (B : IndependentOperatorTuple (Fin n1))
        (AF : IndependentOperatorTuple (Fin mF))
        (BF : IndependentOperatorTuple (Fin nF))
        (rA : Fin m1 → Fin n11) (pA : Fin mF → Fin m1) (pB : Fin nF → Fin nM)
        (hFromA : CalibratedAffineHom (Fin m1) (Fin n11))
        (hFromFA : CalibratedAffineHom (Fin mF) (Fin m1))
        (hToFB : CalibratedAffineHom (Fin nM) (Fin nF))
        (hCan : CalibratedAffineHom (Fin n11) (Fin n12))
        (hTau : CalibratedAffineHom (Fin n12) (Fin n22))
        (hTauR : CalibratedAffineHom (Fin n1) (Fin nM))
        (c1 : OpPhysicalComparison (Fin m1) (Fin n1))
        (cTop : OpPhysicalComparison (Fin mF) (Fin nF))
        (SS : RayTuple κS) (gS : MetricField) (s : FullSpinGroup.Spin),
        let hMid := h4CompAffHom (opToCalibratedAffine B) c1.affHom hTauR
        let hTop := h4CompAffHom (opToCalibratedAffine Q12) hCan hTau
        let x2 := hTop.base 0
        IsIndependentOperatorObjectV2 Λ Q11 →
        IsIndependentOperatorObjectV2 Λ A →
        IsIndependentOperatorObjectV2 Λ AF →
        IsIndependentOperatorObjectV2 Λ BF →
        IsOpFiniteRefinementV2 Q11 A rA →
        IsOpFiniteRefinementV2 A AF pA →
        IsOpFiniteRefinementV2 M BF pB →
        IsOpFiniteRefinementV2 Q22 BF (rM ∘ pB) →
        h4HasLocalSkyModuleDataV1 Q22 x2 →
        h4HasLocalSkyModuleDataV1 M x2 →
        h4HasLocalSkyModuleDataV1 BF x2 →
        h4IsOpRefinementNear Q22 M rM x2 →
        h4IsOpRefinementNear M BF pB x2 →
        h4IsOpRefinementNear Q22 BF (rM ∘ pB) x2 →
        (∀ a b z j, AtlasInChart Q22.OY (Q22.Q x2 a b z) j →
          atlasCoord Q22.phiY (Q22.Q x2 a b z) j ∈ hToM.Vsrc j) →
        (∀ a b z j, AtlasInChart M.OY (M.Q x2 a b z) j →
          atlasCoord M.phiY (M.Q x2 a b z) j ∈ hToFB.Vsrc j) →
        hFromA.base = id → hFromA.Vsrc = A.UY →
        hFromA.f = (fun p => (rA p.1, p.2)) →
        IsCalibratedAffineComparison (opToCalibratedAffine A) (opToCalibratedAffine Q11) hFromA →
        hFromFA.base = id → hFromFA.Vsrc = AF.UY →
        hFromFA.f = (fun p => (pA p.1, p.2)) →
        IsCalibratedAffineComparison (opToCalibratedAffine AF) (opToCalibratedAffine A) hFromFA →
        hToFB.base = id → hToFB.Vtgt = BF.UY →
        hToFB.fInv = (fun p => (pB p.1, p.2)) →
        IsCalibratedAffineComparison (opToCalibratedAffine M) (opToCalibratedAffine BF) hToFB →
        CalibratedAffineRecovers (opToCalibratedAffine Q11) gS →
        IsRayObjectT Λ SS → RayRecoversT SS gS →
        c1.affHom.base = hCan.base →
        hTauR.base = hTau.base →
        c1.spin = s →
        x2 ∈ W → ψ x2 ∈ Metric.ball (0 : Point) δ →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine A) (opToCalibratedAffine M)
          ρ E φ ψ hMid c1.spin →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q11) (opToCalibratedAffine Q22)
          ρ E φ ψ hTop s →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine AF) (opToCalibratedAffine BF)
          (cTop.affHom, cTop.spin)
          (h4CompAffHom (opToCalibratedAffine M)
            (h4CompAffHom (opToCalibratedAffine A) hFromFA hMid) hToFB, c1.spin) →
        ∃ (hFromF : CalibratedAffineHom (Fin mF) (Fin n11))
          (hToF : CalibratedAffineHom (Fin n22) (Fin nF)),
          hFromF.base = id ∧ hFromF.Vsrc = AF.UY ∧
          hFromF.f = (fun p => ((rA ∘ pA) p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine AF) (opToCalibratedAffine Q11) hFromF ∧
          hToF.base = id ∧ hToF.Vtgt = BF.UY ∧
          hToF.fInv = (fun p => ((rM ∘ pB) p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine Q22) (opToCalibratedAffine BF) hToF ∧
          (∀ a b z j, AtlasInChart Q22.OY (Q22.Q x2 a b z) j →
            atlasCoord Q22.phiY (Q22.Q x2 a b z) j ∈ hToF.Vsrc j) ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine AF) (opToCalibratedAffine BF)
            (cTop.affHom, cTop.spin)
            (h4CompAffHom (opToCalibratedAffine Q22)
              (h4CompAffHom (opToCalibratedAffine Q11) hFromF hTop) hToF, s)

end ProjectiveTwistorEinsteinGerms.Cards
end
