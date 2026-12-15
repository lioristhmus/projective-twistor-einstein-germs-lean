module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4b1b1: Operator-Tuple and Calibrated-Affine Index-Padding Toolkit
(`T_h_4c2d_lorentz_family_pad_op_aff_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public `Prop`; `set_option autoImplicit false`): given any chart-index
retraction pair `(π : α → α₀, ι₀ : α₀ → α)` with `∀ a, π (ι₀ a) = a`, establishes functorial
pullback of:
1. `IsIndependentOperatorObjectV2` and fiberwise `OpIsLocallyStandardModuleAtV2`;
2. `IsOpFiniteRefinementV2`;
3. `IsCalibratedAffineComparison`, `IsCalibratedAffinePhysicalArrow`, and
   `IsCalibratedAffineRealityInvolution`;
4. `CalibratedAffineComparisonGermEq` preservation, compatibility with `h4CompAffHom` and
   `idCalibratedAffineHom`, and transitivity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4b1b1: functorial pullback of independent operator objects, refinements, calibrated affine
comparisons/physical arrows/reality involutions, and germ equivalences along any chart-index
retraction `(π, ι₀)` (`∀ a, π (ι₀ a) = a`). -/
def T_h_4c2d_lorentz_family_pad_op_aff_v1 : Prop :=
  let padTuple : ∀ {α₀ α : Type}, (α → α₀) → (α₀ → α) →
      IndependentOperatorTuple α₀ → IndependentOperatorTuple α :=
    fun π ι₀ O =>
      { UOp := fun i => O.UOp (π i)
        OOp := fun i j => O.OOp (π i) (π j)
        O3Op := fun i j k => O.O3Op (π i) (π j) (π k)
        O4Op := fun i j k l => O.O4Op (π i) (π j) (π k) (π l)
        phiOp := fun i j => O.phiOp (π i) (π j)
        COp := fun i j k => O.COp (π i) (π j) (π k)
        UY := fun i => O.UY (π i)
        OY := fun i j => O.OY (π i) (π j)
        phiY := fun i j => O.phiY (π i) (π j)
        alphaY := fun i => O.alphaY (π i)
        cY := fun i j => O.cY (π i) (π j)
        u1Torsor := fun i j => O.u1Torsor (π i) (π j)
        u1Shift := fun i j => O.u1Shift (π i) (π j)
        Q := fun x a b z => (ι₀ (O.Q x a b z).1, (O.Q x a b z).2)
        tau := fun x a b z i => O.tau x a b z (π i)
        e0 := O.e0
        beta0 := O.beta0
        modPatch := fun i => O.modPatch (π i)
        modDom := fun x i => O.modDom x (π i)
        modAct := fun x i => O.modAct x (π i)
        tauMod := fun x i j => O.tauMod x (π i) (π j)
        rootTrans := fun i j => O.rootTrans (π i) (π j)
        rootSquareId := fun i j => O.rootSquareId (π i) (π j)
        baseCanonFactor := fun i j => O.baseCanonFactor (π i) (π j)
        totalCanonCocycle := fun i j => O.totalCanonCocycle (π i) (π j)
        coneLocSys := O.coneLocSys
        coneFrame := O.coneFrame
        skyFrame := fun x i => O.skyFrame x (π i) }
  let padAff : ∀ {α₀ α β₀ β : Type}, (α → α₀) → (α₀ → α) → (β → β₀) → (β₀ → β) →
      CalibratedAffineHom α₀ β₀ → CalibratedAffineHom α β :=
    fun πα ι₀α πβ ι₀β h =>
      { base := h.base
        Vsrc := fun i => h.Vsrc (πα i)
        Vtgt := fun j => h.Vtgt (πβ j)
        f := fun p => (ι₀β (h.f (πα p.1, p.2)).1, (h.f (πα p.1, p.2)).2)
        fInv := fun q => (ι₀α (h.fInv (πβ q.1, q.2)).1, (h.fInv (πβ q.1, q.2)).2)
        unit := fun i j => h.unit (πα i) (πβ j)
        shift := fun i j => h.shift (πα i) (πβ j) }
  -- (1) `IsIndependentOperatorObjectV2`
  (∀ {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α), (∀ a, π (ι₀ a) = a) →
    ∀ (Lam : ℂ) (O : IndependentOperatorTuple α₀),
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam (padTuple π ι₀ O)) ∧
  -- (2) `OpIsLocallyStandardModuleAtV2`
  (∀ {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α), (∀ a, π (ι₀ a) = a) →
    ∀ (O : IndependentOperatorTuple α₀) (x : MPt),
      OpIsLocallyStandardModuleAtV2 O x →
      OpIsLocallyStandardModuleAtV2 (padTuple π ι₀ O) x) ∧
  -- (3) `IsOpFiniteRefinementV2`
  (∀ {ι κ₀ κ : Type} [Fintype κ₀] [Fintype κ] (π : κ → κ₀) (ι₀ : κ₀ → κ), (∀ a, π (ι₀ a) = a) →
    ∀ (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ₀) (ref : κ₀ → ι),
      IsOpFiniteRefinementV2 O R ref →
      IsOpFiniteRefinementV2 O (padTuple π ι₀ R) (fun i => ref (π i))) ∧
  -- (4) `IsCalibratedAffineComparison`
  (∀ {α₀ α β₀ β : Type} (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β),
    (∀ a, πα (ι₀α a) = a) → (∀ b, πβ (ι₀β b) = b) →
    ∀ (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
      (h : CalibratedAffineHom α₀ β₀),
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
      IsCalibratedAffineComparison
        (opToCalibratedAffine (padTuple πα ι₀α O1))
        (opToCalibratedAffine (padTuple πβ ι₀β O2))
        (padAff πα ι₀α πβ ι₀β h)) ∧
  -- (5) `IsCalibratedAffinePhysicalArrow`
  (∀ {α₀ α β₀ β : Type} (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β),
    (∀ a, πα (ι₀α a) = a) → (∀ b, πβ (ι₀β b) = b) →
    ∀ (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
      (h : CalibratedAffineHom α₀ β₀) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 h A →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine (padTuple πα ι₀α O1))
        (opToCalibratedAffine (padTuple πβ ι₀β O2))
        rho2 E2 phi2 psi2 (padAff πα ι₀α πβ ι₀β h) A) ∧
  -- (6) `IsCalibratedAffineRealityInvolution`
  (∀ {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α), (∀ a, π (ι₀ a) = a) →
    ∀ (O : IndependentOperatorTuple α₀) (J : CalibratedAffineHom α₀ α₀),
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J →
      IsCalibratedAffineRealityInvolution
        (opToCalibratedAffine (padTuple π ι₀ O)) (padAff π ι₀ π ι₀ J)) ∧
  -- (7) `CalibratedAffineComparisonGermEq` preservation
  (∀ {α₀ α β₀ β : Type} (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β),
    (∀ a, πα (ι₀α a) = a) → (∀ b, πβ (ι₀β b) = b) →
    ∀ (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
      (h1 h2 : CalibratedAffineHom α₀ β₀),
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
      CalibratedAffineComparisonGermEq
        (opToCalibratedAffine (padTuple πα ι₀α O1))
        (opToCalibratedAffine (padTuple πβ ι₀β O2))
        (padAff πα ι₀α πβ ι₀β h1) (padAff πα ι₀α πβ ι₀β h2)) ∧
  -- (8) `h4CompAffHom` padding germ equivalence
  (∀ {α₀ α β₀ β γ₀ γ : Type}
    (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β) (πγ : γ → γ₀) (ι₀γ : γ₀ → γ),
    (∀ a, πα (ι₀α a) = a) → (∀ b, πβ (ι₀β b) = b) → (∀ c, πγ (ι₀γ c) = c) →
    ∀ (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
      (O3 : IndependentOperatorTuple γ₀)
      (h12 : CalibratedAffineHom α₀ β₀) (h23 : CalibratedAffineHom β₀ γ₀),
      IsHoloAtlas 5 O2.UY O2.OY O2.phiY →
      IsHoloAtlas 5 O3.UY O3.OY O3.phiY →
      IsHoloContact O3.UY O3.OY O3.phiY O3.alphaY O3.cY →
      IsCalibratedAffineTorsor O3.UY O3.OY O3.phiY O3.cY O3.u1Shift →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h12 →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O3) h23 →
      CalibratedAffineComparisonGermEq
        (opToCalibratedAffine (padTuple πα ι₀α O1))
        (opToCalibratedAffine (padTuple πγ ι₀γ O3))
        (h4CompAffHom (opToCalibratedAffine (padTuple πβ ι₀β O2))
          (padAff πα ι₀α πβ ι₀β h12) (padAff πβ ι₀β πγ ι₀γ h23))
        (padAff πα ι₀α πγ ι₀γ (h4CompAffHom (opToCalibratedAffine O2) h12 h23))) ∧
  -- (9) `idCalibratedAffineHom` padding germ equivalence
  (∀ {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α), (∀ a, π (ι₀ a) = a) →
    ∀ (O : IndependentOperatorTuple α₀),
      IsHoloAtlas 5 O.UY O.OY O.phiY →
      IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY →
      IsCalibratedAffineTorsor O.UY O.OY O.phiY O.cY O.u1Shift →
      (∃ W ∈ 𝓝 (0 : MPt), ∀ a b,
        IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => O.Q y.1 a b y.2)) →
      CalibratedAffineComparisonGermEq
        (opToCalibratedAffine (padTuple π ι₀ O))
        (opToCalibratedAffine (padTuple π ι₀ O))
        (padAff π ι₀ π ι₀ (idCalibratedAffineHom (opToCalibratedAffine O)))
        (idCalibratedAffineHom (opToCalibratedAffine (padTuple π ι₀ O)))) ∧
  -- (10) `CalibratedAffineComparisonGermEq` transitivity
  (∀ {α β : Type} (C1 : CalibratedAffineTuple α) (C2 : CalibratedAffineTuple β)
    (h1 h2 h3 : CalibratedAffineHom α β),
      IsHoloAtlas 5 C1.U C1.O C1.phi →
      IsHoloContact C1.U C1.O C1.phi C1.alpha C1.c →
      IsCalibratedAffineTorsor C1.U C1.O C1.phi C1.c C1.a →
      CalibratedAffineComparisonGermEq C1 C2 h1 h2 →
      CalibratedAffineComparisonGermEq C1 C2 h2 h3 →
      CalibratedAffineComparisonGermEq C1 C2 h1 h3)

end ProjectiveTwistorEinsteinGerms.Cards

end
