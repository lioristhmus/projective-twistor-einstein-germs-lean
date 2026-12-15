module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

set_option maxRecDepth 5000

/-- H.4 and J.6 at the marked return. Evaluate the given beta assignment at
Z and at its actual reindexing Y, transporting the endpoint root before the
old chart refinements are supplied. The horizontal affine maps pass through
both prescribed origin restrictions and their given comparisons. They give
the old arrows back on germs. Their canonical squares commute on the old
charts, on the refined charts and, for Y and Z, by normalized comparisons
of rooted lifts on common refinements. The initial object O only needs
calibrated affine data. No moving module on O is presumed. -/
def T_j_6e_origin_return_square_v6 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (r : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O r Can (β Λ O r hO)) →
    ∀ (Λ : ℂ) {κ γ : Type} [Fintype γ] (Z : IndependentOperatorTuple κ)
      (R : H4OriginalRootAtEndpointV1 (α := γ) Z 0) (hZ : IsIndependentOperatorObjectV2 Λ Z)
      (F : MPt → MPt), F 0 = 0 →
    let Y := h4ReindexPointV1 Z F
    ∀ hY : IsIndependentOperatorObjectV2 Λ Y,
    ∃ S : H4OriginalRootAtEndpointV1 (α := γ) Y 0,
      S.keep = R.keep ∧ j6eTransportedRootAt R.atlas S.atlas ∧
      let B := β Λ Y S hY
      let D := β Λ Z R hZ
      let M := Can Λ B.gE B.hgE
      let N := Can Λ D.gE D.hgE
      let A := opToCalibratedAffine Y
      let E := opToCalibratedAffine Z
      let P := opToCalibratedAffine M.Q_can
      let Q := opToCalibratedAffine N.Q_can
      ∀ {ι : Type} (O : IndependentOperatorTuple ι)
        (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
        let C := opToCalibratedAffine O
        let i := {h with base := id}
        let j := {g with base := id}
        IsCalibratedAffineObject Λ C →
        IsCalibratedAffineComparison C E h → IsCalibratedAffineComparison E C g →
        IsCalibratedAffineComparison C A i → IsCalibratedAffineComparison A C j →
        (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
        (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id →
        (∀ a, CalibratedAffineRecovers C a → a =ᶠ[𝓝 (0 : MPt)] B.gE) ∧
        ∀ {m n : ℕ} {r : Fin m → ι} {s : Fin n → κ}
          {U : Fin m → Set P9Pt} {V : Fin n → Set P9Pt}
          (R₁ : H3OriginRefinementV4 Λ O r U) (R₂ : H3OriginRefinementV4 Λ Z s V)
          (p : CalibratedAffineHom (Fin m) (Fin n)) (q : CalibratedAffineHom (Fin n) (Fin m)),
          let C₁ := opToCalibratedAffine R₁.object
          let C₂ := opToCalibratedAffine R₂.object
          p.base = h.base → q.base = g.base →
          IsCalibratedAffineComparison C₁ C₂ p → IsCalibratedAffineComparison C₂ C₁ q →
          let f := h4CompAffHom C₂ (h4CompAffHom C₁ (h4CompAffHom C j R₁.toHom) p) R₂.fromHom
          let u := h4CompAffHom C (h4CompAffHom C₁ (h4CompAffHom C₂ R₂.toHom q) R₁.fromHom) i
          let v := h4CompAffHom E (h4CompAffHom A B.data.h_betaInv f) D.data.h_beta
          let w := h4CompAffHom A (h4CompAffHom E D.data.h_betaInv u) B.data.h_beta
          let a := h4CompAffHom A i B.data.h_beta
          let a₁ := h4CompAffHom C R₁.fromHom a
          let a₂ := h4CompAffHom E R₂.fromHom D.data.h_beta
          IsCalibratedAffineComparison A E f ∧ IsCalibratedAffineComparison E A u ∧
          f.base = h.base ∧ u.base = g.base ∧
          CalibratedAffineComparisonGermEq A E f (h4CompAffHom C j h) ∧
          CalibratedAffineComparisonGermEq E A u (h4CompAffHom C g i) ∧
          IsFixedMarkIsometryVia f.base B.gE D.gE ∧ IsFixedMarkIsometryVia u.base D.gE B.gE ∧
          IsCalibratedAffineComparison P Q v ∧ IsCalibratedAffineComparison Q P w ∧
          v.base = h.base ∧ w.base = g.base ∧
          CalibratedAffineComparisonGermEq P P (h4CompAffHom Q v w) (idCalibratedAffineHom P) ∧
          CalibratedAffineComparisonGermEq Q Q (h4CompAffHom P w v) (idCalibratedAffineHom Q) ∧
          CalibratedAffineComparisonGermEq C Q (h4CompAffHom E h D.data.h_beta) (h4CompAffHom P a v) ∧
          CalibratedAffineComparisonGermEq E P (h4CompAffHom C g a) (h4CompAffHom Q D.data.h_beta w) ∧
          CalibratedAffineComparisonGermEq C₁ Q (h4CompAffHom C₂ p a₂) (h4CompAffHom P a₁ v) ∧
          CalibratedAffineComparisonGermEq C₂ P (h4CompAffHom C₁ q a₁) (h4CompAffHom Q a₂ w) ∧
          CalibratedAffineComparisonGermEq A Q
            (h4CompAffHom E f D.data.h_beta) (h4CompAffHom P B.data.h_beta v) ∧
          CalibratedAffineComparisonGermEq E P
            (h4CompAffHom A u B.data.h_beta) (h4CompAffHom Q D.data.h_beta w) ∧
          ∃ (hM : (0 : MPt) ∈ M.W_can) (hN : (0 : MPt) ∈ N.W_can)
            (L : J6eFixedMarkLegData Λ Y Z) (K : J6eFixedMarkLegData Λ M.Q_can N.Q_can),
            let S' := M.oldQ_can 0 hM
            let R' := N.oldQ_can 0 hN
            IsValidJ6eFixedMarkLegData Λ Y Z f u S R L ∧
            IsValidJ6eFixedMarkLegData Λ M.Q_can N.Q_can v w S' R' K ∧
            IsValidJ6eFixedMarkLegData Λ Y M.Q_can B.data.h_beta B.data.h_betaInv S S' B.data.betaLeg ∧
            IsValidJ6eFixedMarkLegData Λ Z N.Q_can D.data.h_beta D.data.h_betaInv R R' D.data.betaLeg ∧
            J6eFixedMarkLegSquare Λ Y Z M.Q_can N.Q_can S R' L K B.data.betaLeg D.data.betaLeg ∧
            J6eFixedMarkLegSquare Λ Z Y N.Q_can M.Q_can R S' L.symm K.symm D.data.betaLeg B.data.betaLeg

end ProjectiveTwistorEinsteinGerms.Cards
end
