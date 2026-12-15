module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-a1: Affine Germ Congruence, Refinement Cancellation,
and Finite-Refinement Affine Arrow Restriction (`T_h_4c2c_aff_germ_cancellation_and_restriction_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
calibrated-affine germ calculus and finite-refinement restriction building blocks for Theorem H.4
(for ALL `Lam : ℂ`, including `Lam = 0`, zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`):

1. Transitivity of finite operator refinements `IsOpFiniteRefinementV2`.
2. Equivalence relation (`refl`, `symm`, `trans`), composition congruence, associativity, left
   identity, fixed-mark physical composition, and moving right-composition congruence for
   `CalibratedAffineComparisonGermEq` / `CalibratedAffinePhysicalArrowGermEq` (including exact
   physical arrow composition naturality).
3. Refinement-map cancellation on `CalibratedAffineComparisonGermEq`.
4. Refinement comparison unit/shift identities (`h_from.unit = 1`, `h_to.unit = O.cY`, vanishing
   of `h_to.shift - O.u1Shift` near a sky `x0`), local sky submersion image neighborhood, and
   full finite-refinement restriction of any `IsCalibratedAffinePhysicalArrow` preserving sky
   coverage, contact unit, and germ equivalence with `h_from1 ∘ h ∘ h_to2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-a1: refinement transitivity, calibrated-affine germ
equivalence/composition/cancellation calculus, refinement unit/shift identities, sky submersion,
and finite-refinement restriction of `IsCalibratedAffinePhysicalArrow`. -/
def T_h_4c2c_aff_germ_cancellation_and_restriction_v1 : Prop :=
  -- (1) Transitivity of IsOpFiniteRefinementV2.
  (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
      {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α}
      {O2 : IndependentOperatorTuple β} {r1 : α → ι} {r2 : β → α},
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsOpFiniteRefinementV2 O O1 r1 →
      IsOpFiniteRefinementV2 O1 O2 r2 →
      IsOpFiniteRefinementV2 O O2 (r1 ∘ r2)) ∧
  -- (2) Equivalence relation on CalibratedAffineComparisonGermEq (refl, symm, trans).
  ((∀ {Lam : ℂ} {ι κ : Type}
      {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
      {h : CalibratedAffineHom ι κ},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} →
      (∀ i i' j j' y y', y ∈ h.Vsrc i → y' ∈ h.Vsrc i' →
        AtlasSame C1.O C1.phi (i, y) (i', y') →
        AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i', y')) j' →
        h.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧
        (h.unit i' j' y')⁻¹ * C1.a i i' y + h.shift i' j' y' =
          (C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y +
            C2.a j j' (atlasCoord C2.phi (h.f (i, y)) j)) →
      CalibratedAffineComparisonGermEq C1 C2 h h) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
      {h1 h2 : CalibratedAffineHom ι κ},
      IsCalibratedAffineObject Lam C1 →
      (∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0) →
      CalibratedAffineComparisonGermEq C1 C2 h1 h2 →
      CalibratedAffineComparisonGermEq C1 C2 h2 h1) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
      {h1 h2 h3 : CalibratedAffineHom ι κ},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      (∀ p q : ι × P9Pt, p.2 ∈ h2.Vsrc p.1 → q.2 ∈ h2.Vsrc q.1 →
        AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h2.f p) (h2.f q)) →
      (∀ i y j, y ∈ h3.Vsrc i → AtlasInChart C2.O (h3.f (i, y)) j → h3.unit i j y ≠ 0) →
      CalibratedAffineComparisonGermEq C1 C2 h1 h2 →
      CalibratedAffineComparisonGermEq C1 C2 h2 h3 →
      CalibratedAffineComparisonGermEq C1 C2 h1 h3)) ∧
  -- (3) Composition congruence for CalibratedAffineComparisonGermEq (fixed basepoint h12.base 0 = 0).
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
      {h12 h12' : CalibratedAffineHom ι₁ ι₂} {h23 h23' : CalibratedAffineHom ι₂ ι₃},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffineObject Lam C3 →
      ContinuousAt h12.base 0 → h12.base 0 = 0 →
      IsAtlasNbhd C1.U C1.O C1.phi h12.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} →
      IsAtlasNbhd C1.U C1.O C1.phi h12'.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} →
      IsAtlasNbhd C2.U C2.O C2.phi h23.Vsrc {p | ∃ a b z, p = C2.Q 0 a b z} →
      IsAtlasNbhd C2.U C2.O C2.phi h23'.Vsrc {p | ∃ a b z, p = C2.Q 0 a b z} →
      IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f →
      IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12'.Vsrc h12'.f →
      IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f →
      IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23'.Vsrc h23'.f →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f
        (C1.Q 0 a b z) (C2.Q 0 a' b' z')) →
      (∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0) →
      (∀ i y j, y ∈ h12'.Vsrc i → AtlasInChart C2.O (h12'.f (i, y)) j → h12'.unit i j y ≠ 0) →
      (∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) →
      (∀ j w k, w ∈ h23'.Vsrc j → AtlasInChart C3.O (h23'.f (j, w)) k → h23'.unit j k w ≠ 0) →
      (∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
        AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
        AtlasInChart C2.O (h12.f (i', y')) j' →
        h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
        (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
          (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
            C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j)) →
      (∀ i i' j j' y y', y ∈ h12'.Vsrc i → y' ∈ h12'.Vsrc i' →
        AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12'.f (i, y)) j →
        AtlasInChart C2.O (h12'.f (i', y')) j' →
        h12'.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j) * h12'.unit i j y ∧
        (h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y' =
          (C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j))⁻¹ * h12'.shift i j y +
            C2.a j j' (atlasCoord C2.phi (h12'.f (i, y)) j)) →
      (∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
        AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
        AtlasInChart C3.O (h23.f (j', w')) k' →
        h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
        (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
          (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
            C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k)) →
      (∀ j j' k k' w w', w ∈ h23'.Vsrc j → w' ∈ h23'.Vsrc j' →
        AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23'.f (j, w)) k →
        AtlasInChart C3.O (h23'.f (j', w')) k' →
        h23'.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23'.f (j, w)) k) * h23'.unit j k w ∧
        (h23'.unit j' k' w')⁻¹ * C2.a j j' w + h23'.shift j' k' w' =
          (C3.c k k' (atlasCoord C3.phi (h23'.f (j, w)) k))⁻¹ * h23'.shift j k w +
            C3.a k k' (atlasCoord C3.phi (h23'.f (j, w)) k)) →
      CalibratedAffineComparisonGermEq C1 C2 h12 h12' →
      CalibratedAffineComparisonGermEq C2 C3 h23 h23' →
      CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h12 h23) (h4CompAffHom C2 h12' h23')) ∧
  -- (4) Associativity, left identity, fixed-mark physical composition, and moving right congruence.
  ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type}
      {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂}
      {C3 : CalibratedAffineTuple ι₃} {C4 : CalibratedAffineTuple ι₄}
      {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
      {h34 : CalibratedAffineHom ι₃ ι₄} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
      {phi psi : Point → Point} {A : FullSpinGroup.Spin},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffineObject Lam C3 → IsCalibratedAffineObject Lam C4 →
      IsCalibratedAffineComparison C1 C2 h12 →
      IsCalibratedAffineComparison C2 C3 h23 →
      IsCalibratedAffinePhysicalArrow C3 C4 rho E phi psi h34 A →
      CalibratedAffineComparisonGermEq C1 C4
        (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34)
        (h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34))) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
      {h : CalibratedAffineHom ι κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
      {phi psi : Point → Point} {A : FullSpinGroup.Spin},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
      CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C1 (idCalibratedAffineHom C1) h) h) ∧
   (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂}
      {C3 : CalibratedAffineTuple ι₃}
      {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {A : FullSpinGroup.Spin},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffineObject Lam C3 →
      h12.base = id →
      IsCalibratedAffineComparison C1 C2 h12 →
      IsCalibratedAffinePhysicalArrow C2 C3 rho E phi psi h23 A →
      (∀ a b z, ∃ a' b' z',
        AtlasMapsTo C2.O C2.phi C1.O C1.phi h12.Vtgt h12.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z')) →
      (∀ a b z, ∃ a' b' z',
        AtlasMapsTo C3.O C3.phi C2.O C2.phi h23.Vtgt h23.fInv (C3.Q (h23.base 0) a b z) (C2.Q 0 a' b' z')) →
      IsCalibratedAffinePhysicalArrow C1 C3 rho E phi psi (h4CompAffHom C2 h12 h23) A ∧
      (∀ a b z, ∃ a' b' z',
        AtlasMapsTo C3.O C3.phi C1.O C1.phi (h4CompAffHom C2 h12 h23).Vtgt (h4CompAffHom C2 h12 h23).fInv
          (C3.Q ((h4CompAffHom C2 h12 h23).base 0) a b z) (C1.Q 0 a' b' z'))) ∧
   (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
      {h12 h12' : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃},
      IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffineObject Lam C3 →
      h23.base = id →
      IsAtlasNbhd C1.U C1.O C1.phi h12.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} →
      IsAtlasNbhd C1.U C1.O C1.phi h12'.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} →
      IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f →
      IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12'.Vsrc h12'.f →
      IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f →
      (∀ j, IsOpen (h23.Vsrc j) ∧ h23.Vsrc j ⊆ C2.U j) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f
        (C1.Q 0 a b z) (C2.Q (h12.base 0) a' b' z')) →
      (∀ a b z j, AtlasInChart C2.O (C2.Q (h12.base 0) a b z) j →
        atlasCoord C2.phi (C2.Q (h12.base 0) a b z) j ∈ h23.Vsrc j) →
      (∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0) →
      (∀ i y j, y ∈ h12'.Vsrc i → AtlasInChart C2.O (h12'.f (i, y)) j → h12'.unit i j y ≠ 0) →
      (∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) →
      (∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
        AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
        AtlasInChart C2.O (h12.f (i', y')) j' →
        h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
        (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
          (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
            C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j)) →
      (∀ i i' j j' y y', y ∈ h12'.Vsrc i → y' ∈ h12'.Vsrc i' →
        AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12'.f (i, y)) j →
        AtlasInChart C2.O (h12'.f (i', y')) j' →
        h12'.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j) * h12'.unit i j y ∧
        (h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y' =
          (C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j))⁻¹ * h12'.shift i j y +
            C2.a j j' (atlasCoord C2.phi (h12'.f (i, y)) j)) →
      (∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
        AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
        AtlasInChart C3.O (h23.f (j', w')) k' →
        h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
        (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
          (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
            C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k)) →
      CalibratedAffineComparisonGermEq C1 C2 h12 h12' →
      CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h12 h23) (h4CompAffHom C2 h12' h23)) ∧
   -- Physical arrow composition naturality (exact Clause (3b) of hom-bijection).
   (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
      (O3 : IndependentOperatorTuple ι₃)
      (rho2 rho3 : ℝ)
      (E2 E3 : Point → Matrix Index Index ℂ) (phi2 psi2 phi3 psi3 : Point → Point),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let C3 := opToCalibratedAffine O3
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 h23' : CalibratedAffineHom ι₂ ι₃)
        (s12 s12' s23 s23' : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
        IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23 s23 →
        IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23' s23' →
        h12.base 0 = 0 →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
        CalibratedAffinePhysicalArrowGermEq C2 C3 (h23, s23) (h23', s23') →
        CalibratedAffinePhysicalArrowGermEq C1 C3
          (h4CompAffHom C2 h12 h23, s23 * s12)
          (h4CompAffHom C2 h12' h23', s23' * s12'))) ∧
  -- (5) Refinement-map cancellation on CalibratedAffineComparisonGermEq.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1 h2 : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s1 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s2 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2)
        (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2) ∧
  -- (6) Refinement comparison unit & shift identities + sky submersion neighborhood.
  ((∀ {Lam : ℂ} {ι α : Type} [Fintype α]
      {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
      {ref : α → ι} {h_from : CalibratedAffineHom α ι},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      h_from.Vsrc = O'.UY → h_from.f = (fun p => (ref p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from →
      ∀ {a : α} {y : P9Pt}, y ∈ O'.UY a → h_from.unit a (ref a) y = 1) ∧
   (∀ {Lam : ℂ} {κ β : Type} [Fintype β]
      {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
      {ref : β → κ} {h_to : CalibratedAffineHom κ β},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      h_to.Vtgt = O'.UY → h_to.fInv = (fun p => (ref p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to →
      ∀ {b : β} {w : P9Pt}, w ∈ O'.UY b → w ∈ h_to.Vsrc (ref b) →
        AtlasSame O'.OY O'.phiY (h_to.f (ref b, w)) (b, w) ∧ h_to.unit (ref b) b w = 1) ∧
   (∀ {Lam : ℂ} {κ β : Type} [Fintype β]
      {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
      {ref : β → κ} {h_to : CalibratedAffineHom κ β},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      h_to.Vtgt = O'.UY → h_to.fInv = (fun p => (ref p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to →
      ∀ {b : β} {i : κ} {y : P9Pt}, y ∈ O'.UY b → AtlasInChart O.OY (ref b, y) i →
        O.phiY (ref b) i y ∈ h_to.Vsrc i →
        let yi := O.phiY (ref b) i y
        AtlasSame O'.OY O'.phiY (h_to.f (i, yi)) (b, y) ∧ h_to.unit i b yi = O.cY i (ref b) yi) ∧
   (∀ {Lam : ℂ} {κ β : Type} [Fintype β]
      {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
      {ref : β → κ} {h_to : CalibratedAffineHom κ β} {x0 : MPt},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      h4HasLocalSkyModuleDataV1 O x0 → h4HasLocalSkyModuleDataV1 O' x0 →
      h4IsOpRefinementNear O O' ref x0 →
      h_to.Vtgt = O'.UY → h_to.fInv = (fun p => (ref p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to →
      ∃ Φ : β → P9Pt → ℂ,
        (∀ b y i, y ∈ O'.UY b → AtlasInChart O.OY (ref b, y) i → O.phiY (ref b) i y ∈ h_to.Vsrc i →
          Φ b y = h_to.shift i b (O.phiY (ref b) i y) - O.u1Shift i (ref b) (O.phiY (ref b) i y)) ∧
        (∀ b, DifferentiableOn ℂ (Φ b) (O'.UY b)) ∧
        ∀ᶠ u in 𝓝 x0, ∀ (a b : Bool) (z : ℂ × ℂ) (k : β),
          AtlasInChart O'.OY (O'.Q u a b z) k →
          Φ k (atlasCoord O'.phiY (O'.Q u a b z) k) = 0) ∧
   (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x0 : MPt},
      IsIndependentOperatorObjectV2 Lam O → h4HasLocalSkyModuleDataV1 O x0 →
      ∀ {a b : Bool} {z0 : ℂ × ℂ} {i : ι}, AtlasInChart O.OY (O.Q x0 a b z0) i →
      ∀ {U : Set MPt}, U ∈ 𝓝 x0 →
        ∀ᶠ y in 𝓝 (atlasCoord O.phiY (O.Q x0 a b z0) i),
          ∃ x ∈ U, ∃ z : ℂ × ℂ, AtlasInChart O.OY (O.Q x a b z) i ∧
            atlasCoord O.phiY (O.Q x a b z) i = y)) ∧
  -- (7) Finite-refinement restriction of any IsCalibratedAffinePhysicalArrow.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
      h4HasLocalSkyModuleDataV1 O1' 0 → h4HasLocalSkyModuleDataV1 O2' (h.base 0) →
      h4IsOpRefinementNear O1 O1' ref1 0 → h4IsOpRefinementNear O2 O2' ref2 (h.base 0) →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h_to2.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv
        (O2.Q (h.base 0) a b z) (O1.Q 0 a' b' z')) →
      ∃ h' : CalibratedAffineHom α β,
        h'.base = h.base ∧
        (∀ a, h'.Vsrc a ⊆ O1'.UY a ∩ h.Vsrc (ref1 a)) ∧
        (∀ b, h'.Vtgt b ⊆ O2'.UY b ∩ h.Vtgt (ref2 b)) ∧
        (∀ a y, y ∈ h'.Vsrc a → AtlasSame O2.OY O2.phiY (h.f (ref1 a, y)) (ref2 (h'.f (a, y)).1, (h'.f (a, y)).2)) ∧
        (∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (h.fInv (ref2 b, w)) (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2)) ∧
        (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f p q →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2)) ∧
        (∀ a b, h'.unit a b = h.unit (ref1 a) (ref2 b)) ∧
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' A ∧
        (∀ a b z i, AtlasInChart O1'.OY (O1'.Q 0 a b z) i → atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ h'.Vsrc i) ∧
        (∀ a b z j, AtlasInChart O2'.OY (O2'.Q (h.base 0) a b z) j →
          atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ h'.Vtgt j) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
          h' (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h) h_to2))

end ProjectiveTwistorEinsteinGerms.Cards

end
