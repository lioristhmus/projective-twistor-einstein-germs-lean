module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3b2: Moving Refinement Germ Calculus & Recovery
Helpers (`T_j_6e_h3b2_moving_ref_germ_helpers_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing six reusable moving-refinement building blocks for
`h3b`, `h3c`, and `h3d`:

1. **Fixed-mark uniqueness**: any two fixed-mark `IsCalibratedAffineComparison C₁ C₂`
   with `base = id` satisfy `CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂`.
2. **Metric recovery transfer along fixed-mark comparisons**: `CalibratedAffineRecovers C₂ g`
   transfers backward along any fixed-mark `IsCalibratedAffineComparison C₁ C₂ h` (`h.base = id`).
3. **Metric recovery from pullback admissibility**: `j6eCalPullbackAdm` with `0 < ρ` implies
   `CalibratedAffineRecovers C g`.
4. **Transitivity of `h4IsOpRefinementNear`** at any moving basepoint `x0 : MPt`.
5. **Moving 2-step target-refinement germ composition**: `h_toFM ∘ (h_toM ∘ h) ~ h_toF ∘ h`
   for any moving `IsCalibratedAffinePhysicalArrow` `h : O₁ → O₂`.
6. **Moving 2-step source-refinement germ composition**: `(h ∘ h_fromM) ∘ h_fromFM ~ h ∘ h_fromF`
   for any moving `IsCalibratedAffinePhysicalArrow` `h : O₁ → O₂`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3b2: fixed-mark uniqueness, metric recovery transfer, `h4IsOpRefinementNear`
transitivity, and moving 2-step source/target refinement germ composition across all `Λ : ℂ`. -/
def T_j_6e_h3b2_moving_ref_germ_helpers_v1 : Prop :=
  -- (1) Fixed-mark uniqueness on IsCalibratedAffineComparison with base = id.
  (∀ {Λ : ℂ} {ι κ : Type}
      {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
      {h₁ h₂ : CalibratedAffineHom ι κ},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineComparison C₁ C₂ h₁ → h₁.base = id →
      IsCalibratedAffineComparison C₁ C₂ h₂ → h₂.base = id →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂) ∧
  -- (2) Metric recovery transfer backward along fixed-mark comparison.
  (∀ {Λ : ℂ} {ι κ : Type}
      {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
      {g : MetricField} {h : CalibratedAffineHom ι κ},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      CalibratedAffineRecovers C₂ g →
      IsCalibratedAffineComparison C₁ C₂ h → h.base = id →
      CalibratedAffineRecovers C₁ g) ∧
  -- (3) Metric recovery from j6eCalPullbackAdm.
  (∀ {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
      {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point},
      0 < ρ →
      j6eCalPullbackAdm Λ C g hN ρ E φ ψ →
      CalibratedAffineRecovers C g) ∧
  -- (4) Transitivity of h4IsOpRefinementNear at any moving basepoint x0.
  (∀ {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
      {O : IndependentOperatorTuple ι} {O₁ : IndependentOperatorTuple α}
      {O₂ : IndependentOperatorTuple β} {r1 : α → ι} {r2 : β → α} {x0 : MPt},
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsOpFiniteRefinementV2 O₁ O₂ r2 →
      h4IsOpRefinementNear O O₁ r1 x0 →
      h4IsOpRefinementNear O₁ O₂ r2 x0 →
      h4IsOpRefinementNear O O₂ (r1 ∘ r2) x0) ∧
  -- (5) Moving 2-step target-refinement germ composition: h_toFM ∘ (h_toM ∘ h) ~ h_toF ∘ h.
  (∀ {Λ : ℂ} {ι κ βM βF : Type} [Fintype βM] [Fintype βF]
      {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
      {O₂M : IndependentOperatorTuple βM} {O₂F : IndependentOperatorTuple βF}
      {r2M : βM → κ} {p2 : βF → βM}
      {h_toM : CalibratedAffineHom κ βM} {h_toFM : CalibratedAffineHom βM βF}
      {h_toF : CalibratedAffineHom κ βF}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin},
      let x₂ : MPt := h.base 0
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ O₂M → IsIndependentOperatorObjectV2 Λ O₂F →
      IsOpFiniteRefinementV2 O₂ O₂M r2M → IsOpFiniteRefinementV2 O₂M O₂F p2 →
      IsOpFiniteRefinementV2 O₂ O₂F (r2M ∘ p2) →
      h4HasLocalSkyModuleDataV1 O₂ x₂ → h4HasLocalSkyModuleDataV1 O₂M x₂ →
      h4HasLocalSkyModuleDataV1 O₂F x₂ →
      h4IsOpRefinementNear O₂ O₂M r2M x₂ → h4IsOpRefinementNear O₂M O₂F p2 x₂ →
      h4IsOpRefinementNear O₂ O₂F (r2M ∘ p2) x₂ →
      h_toM.base = id → h_toM.Vtgt = O₂M.UY → h_toM.fInv = (fun p => (r2M p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂M) h_toM →
      (∀ a b z j, AtlasInChart O₂.OY (O₂.Q x₂ a b z) j →
        atlasCoord O₂.phiY (O₂.Q x₂ a b z) j ∈ h_toM.Vsrc j) →
      h_toFM.base = id → h_toFM.Vtgt = O₂F.UY → h_toFM.fInv = (fun p => (p2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂M) (opToCalibratedAffine O₂F) h_toFM →
      (∀ a b z j, AtlasInChart O₂M.OY (O₂M.Q x₂ a b z) j →
        atlasCoord O₂M.phiY (O₂M.Q x₂ a b z) j ∈ h_toFM.Vsrc j) →
      h_toF.base = id → h_toF.Vtgt = O₂F.UY → h_toF.fInv = (fun p => ((r2M ∘ p2) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂F) h_toF →
      (∀ a b z j, AtlasInChart O₂.OY (O₂.Q x₂ a b z) j →
        atlasCoord O₂.phiY (O₂.Q x₂ a b z) j ∈ h_toF.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ E φ ψ h s →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂F)
        (h4CompAffHom (opToCalibratedAffine O₂M)
          (h4CompAffHom (opToCalibratedAffine O₂) h h_toM) h_toFM)
        (h4CompAffHom (opToCalibratedAffine O₂) h h_toF)) ∧
  -- (6) Moving 2-step source-refinement germ composition: (h ∘ h_fromM) ∘ h_fromFM ~ h ∘ h_fromF.
  (∀ {Λ : ℂ} {ι αM αF κ : Type} [Fintype αM] [Fintype αF]
      {O₁ : IndependentOperatorTuple ι} {O₁M : IndependentOperatorTuple αM}
      {O₁F : IndependentOperatorTuple αF} {C₂ : CalibratedAffineTuple κ}
      {r1M : αM → ι} {p1 : αF → αM}
      {h_fromM : CalibratedAffineHom αM ι} {h_fromFM : CalibratedAffineHom αF αM}
      {h_fromF : CalibratedAffineHom αF ι}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₁M →
      IsIndependentOperatorObjectV2 Λ O₁F → IsCalibratedAffineObject Λ C₂ →
      IsOpFiniteRefinementV2 O₁ O₁M r1M → IsOpFiniteRefinementV2 O₁M O₁F p1 →
      h_fromM.base = id → h_fromM.Vsrc = O₁M.UY → h_fromM.f = (fun p => (r1M p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁M) (opToCalibratedAffine O₁) h_fromM →
      h_fromFM.base = id → h_fromFM.Vsrc = O₁F.UY → h_fromFM.f = (fun p => (p1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁F) (opToCalibratedAffine O₁M) h_fromFM →
      h_fromF.base = id →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁F) (opToCalibratedAffine O₁) h_fromF →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C₂ ρ E φ ψ h s →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁F) C₂
        (h4CompAffHom (opToCalibratedAffine O₁M) h_fromFM
          (h4CompAffHom (opToCalibratedAffine O₁) h_fromM h))
        (h4CompAffHom (opToCalibratedAffine O₁) h_fromF h))

end ProjectiveTwistorEinsteinGerms.Cards

end
