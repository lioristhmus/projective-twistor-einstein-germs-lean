module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conjugate_original_root_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Fixed-mark comparison at a paired parameter, in the direction from the
conjugated partner to the original object. The right leg is the chosen beta
leg itself. The left leg lifts the conjugates of the partner's chosen affine
maps on the supplied endpoint roots. The lower maps are the two displayed
composites. Both squares use the same rooted representatives, reversing only
the horizontal legs. This does not identify a newly lifted leg with a
particular presentation of a family of operators. -/
def Thm912RealBetaFixedSquareAtV1 {Λ Λbar : ℂ} {ι κ α γ : Type}
    [Fintype α] [Fintype γ] {Can : J6eCanonicalModelAssignment}
    {O : IndependentOperatorTuple ι} {Obar : IndependentOperatorTuple κ}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {rootbar : H4OriginalRootAtEndpointV1 (α := γ) Obar 0}
    (B : J6eObjectBetaEntry Λ O root Can)
    (Bbar : J6eObjectBetaEntry Λbar Obar rootbar Can)
    (rc : H4OriginalRootAtEndpointV1 (α := γ) (conjOpTuple Obar) 0)
    (rcQ : H4OriginalRootAtEndpointV1 (α := Fin (Can Λbar Bbar.gE Bbar.hgE).n_can)
      (conjOpTuple (Can Λbar Bbar.gE Bbar.hgE).Q_can) 0)
    (J_orig : CalibratedAffineHom ι κ) (J_orig_bar : CalibratedAffineHom κ ι) : Prop :=
  let M := Can Λ B.gE B.hgE
  let Mbar := Can Λbar Bbar.gE Bbar.hgE
  let O₁ := conjOpTuple Obar
  let Q₁ := conjOpTuple Mbar.Q_can
  let Q₂ := M.Q_can
  let C₁ := opToCalibratedAffine O₁
  let C₂ := opToCalibratedAffine O
  let D₁ := opToCalibratedAffine Q₁
  let D₂ := opToCalibratedAffine Q₂
  let J_rev := conjCalibratedAffineHom J_orig_bar
  let left := conjCalibratedAffineHom Bbar.data.h_beta
  let leftInv := conjCalibratedAffineHom Bbar.data.h_betaInv
  let bot := h4CompAffHom C₂ (h4CompAffHom C₁ leftInv J_rev) B.data.h_beta
  let botInv := h4CompAffHom C₁ (h4CompAffHom C₂ B.data.h_betaInv J_orig) left
  IsCalibratedAffineComparison C₁ D₁ left ∧ left.base = id ∧
  IsCalibratedAffineComparison D₁ C₁ leftInv ∧ leftInv.base = id ∧
  IsCalibratedAffineComparison D₁ D₂ bot ∧ bot.base = J_rev.base ∧
  IsCalibratedAffineComparison D₂ D₁ botInv ∧ botInv.base = J_orig.base ∧
  CalibratedAffineComparisonGermEq D₁ D₁
    (h4CompAffHom D₂ bot botInv) (idCalibratedAffineHom D₁) ∧
  CalibratedAffineComparisonGermEq D₂ D₂
    (h4CompAffHom D₁ botInv bot) (idCalibratedAffineHom D₂) ∧
  CalibratedAffineComparisonGermEq C₁ D₂
    (h4CompAffHom C₂ J_rev B.data.h_beta) (h4CompAffHom D₁ left bot) ∧
  CalibratedAffineComparisonGermEq C₂ D₁
    (h4CompAffHom C₁ J_orig left) (h4CompAffHom D₂ B.data.h_beta botInv) ∧
  ∃ (h0 : (0 : MPt) ∈ M.W_can)
    (L_top : J6eFixedMarkLegData Λ O₁ O)
    (L_bot : J6eFixedMarkLegData Λ Q₁ Q₂)
    (L_left : J6eFixedMarkLegData Λ O₁ Q₁),
    let oldQ := M.oldQ_can 0 h0
    IsValidJ6eFixedMarkLegData Λ O₁ O J_rev J_orig rc root L_top ∧
    IsValidJ6eFixedMarkLegData Λ Q₁ Q₂ bot botInv rcQ oldQ L_bot ∧
    IsValidJ6eFixedMarkLegData Λ O₁ Q₁ left leftInv rc rcQ L_left ∧
    IsValidJ6eFixedMarkLegData Λ O Q₂ B.data.h_beta B.data.h_betaInv
      root oldQ B.data.betaLeg ∧
    J6eFixedMarkLegSquare Λ O₁ O Q₁ Q₂ rc oldQ L_top L_bot L_left B.data.betaLeg ∧
    J6eFixedMarkLegSquare Λ O O₁ Q₂ Q₁ root rcQ L_top.symm L_bot.symm B.data.betaLeg L_left

/-- The two roots can be fixed before any paired comparisons are supplied.
In particular one can take conjugates of the original partner root and of
the partner's canonical root, with their frame and angular readings. -/
def Thm912RealBetaFixedSquaresV1 {Λ Λbar : ℂ} {ι κ α γ : Type}
    [Fintype α] [Fintype γ] {Can : J6eCanonicalModelAssignment}
    {O : IndependentOperatorTuple ι} {Obar : IndependentOperatorTuple κ}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {rootbar : H4OriginalRootAtEndpointV1 (α := γ) Obar 0}
    (B : J6eObjectBetaEntry Λ O root Can)
    (Bbar : J6eObjectBetaEntry Λbar Obar rootbar Can) : Prop :=
  let Mbar := Can Λbar Bbar.gE Bbar.hgE
  let C := opToCalibratedAffine O
  let Cbar := conjCalibratedAffineTuple (opToCalibratedAffine Obar)
  let squares := fun (rc : H4OriginalRootAtEndpointV1 (α := γ) (conjOpTuple Obar) 0)
      (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0) =>
    ∀ (J_orig : CalibratedAffineHom ι κ) (J_orig_bar : CalibratedAffineHom κ ι),
      let J_rev := conjCalibratedAffineHom J_orig_bar
      IsCalibratedAffineComparison C Cbar J_orig →
      IsCalibratedAffineComparison Cbar C J_rev →
      (fun x : MPt => J_rev.base (J_orig.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (fun x : MPt => J_orig.base (J_rev.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      Thm912RealBetaFixedSquareAtV1 B Bbar rc rcQ J_orig J_orig_bar
  (∀ rc rcQ, squares rc rcQ) ∧
  ∃ (h0bar : (0 : MPt) ∈ Mbar.W_can)
    (rc : H4OriginalRootAtEndpointV1 (α := γ) (conjOpTuple Obar) 0)
    (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0),
    IsConjugateOriginalRootV1 rootbar rc ∧
    IsConjugateOriginalRootV1 (Mbar.oldQ_can 0 h0bar) rcQ ∧
    squares rc rcQ

end ProjectiveTwistorEinsteinGerms.Cards

end
