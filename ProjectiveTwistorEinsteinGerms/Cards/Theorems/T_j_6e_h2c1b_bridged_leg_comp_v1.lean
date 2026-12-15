module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c1b: Bridged Fixed-Mark Leg Composite Builder
(`T_j_6e_h2c1b_bridged_leg_comp_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) implementing Step 2 of bridged fixed-mark leg composition:

Given two composable valid fixed-mark rooted comparison legs `L₁ : O₁ ↔ O₂` (lifting `h₁, g₁`,
anchored to `old₁, old₂`) and `L₂ : O₂ ↔ O₃` (lifting `h₂, g₂`, anchored to `old₂, old₃`),
builds the bridged S2 composite `(O₁_comp, O₃_comp, p_s, mid₁, mid₂, p_t, c_comp, Cs_comp, Ct_comp)`
satisfying ALL left-side conjuncts of `J6eFixedMarkLegComp` (literal `c_comp.kOp`, literal
`j6eBridgedCompTOp`, literal `c_comp.FMod`, full `j6eBridgedCompDomainGuard`, `Fin`-indexed
`j6eRefRootSliceAnchoredTo`, full `IsRootedOpPhysicalComparisonV1`) together with direct
single-step refinement maps `(h_from_comp, h_to_comp)` and `CalibratedAffinePhysicalArrowGermEq`
with `h_from_comp ∘ (h₂ ∘ h₁) ∘ h_to_comp`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c1b: bridged S2 composite builder for two valid fixed-mark rooted legs `L₁, L₂`,
producing all left-side fields of `J6eFixedMarkLegComp` plus direct refinement germ identification. -/
def T_j_6e_h2c1b_bridged_leg_comp_v1 : Prop :=
  ∀ (Λ : ℂ) {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (O₁ : IndependentOperatorTuple ι₁)
    (O₂ : IndependentOperatorTuple ι₂)
    (O₃ : IndependentOperatorTuple ι₃)
    (h₁ : CalibratedAffineHom ι₁ ι₂) (g₁ : CalibratedAffineHom ι₂ ι₁)
    (h₂ : CalibratedAffineHom ι₂ ι₃) (g₂ : CalibratedAffineHom ι₃ ι₂)
    (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
    (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
    (L₁ : J6eFixedMarkLegData Λ O₁ O₂)
    (L₂ : J6eFixedMarkLegData Λ O₂ O₃),
    IsIndependentOperatorObjectV2 Λ O₁ →
    IsIndependentOperatorObjectV2 Λ O₂ →
    IsIndependentOperatorObjectV2 Λ O₃ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₂) g₂ →
    IsValidJ6eFixedMarkLegData Λ O₁ O₂ h₁ g₁ old₁ old₂ L₁ →
    IsValidJ6eFixedMarkLegData Λ O₂ O₃ h₂ g₂ old₂ old₃ L₂ →
    ∃ (m_comp n_comp : ℕ)
      (O₁_comp : IndependentOperatorTuple (Fin m_comp))
      (O₃_comp : IndependentOperatorTuple (Fin n_comp))
      (p_s : Fin m_comp → Fin L₁.m)
      (mid₁ : Fin n_comp → Fin L₁.n)
      (mid₂ : Fin n_comp → Fin L₂.m)
      (p_t : Fin n_comp → Fin L₂.n)
      (h_from_comp : CalibratedAffineHom (Fin m_comp) ι₁)
      (h_to_comp : CalibratedAffineHom ι₃ (Fin n_comp))
      (c_comp : OpPhysicalComparison (Fin m_comp) (Fin n_comp))
      (kS_comp kT_comp : ℕ)
      (Cs_comp : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS_comp) (fun _ : MPt => O₁_comp)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_comp.modDom 0 a))
      (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT_comp) (fun _ : MPt => O₃_comp)
        (fun _ => c_comp.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₃_comp.modDom (c_comp.affHom.base 0) b))
      (hComp0 : c_comp.affHom.base 0 = 0),
      IsIndependentOperatorObjectV2 Λ O₁_comp ∧ IsIndependentOperatorObjectV2 Λ O₃_comp ∧
      IsOpFiniteRefinementV2 L₁.srcObj O₁_comp p_s ∧
      IsOpFiniteRefinementV2 L₂.tgtObj O₃_comp p_t ∧
      IsOpFiniteRefinementV2 O₁ O₁_comp (L₁.srcRef ∘ p_s) ∧
      IsOpFiniteRefinementV2 O₃ O₃_comp (L₂.tgtRef ∘ p_t) ∧
      h_from_comp.base = id ∧ h_from_comp.Vsrc = O₁_comp.UY ∧
      h_from_comp.f = (fun p => ((L₁.srcRef ∘ p_s) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_comp) (opToCalibratedAffine O₁) h_from_comp ∧
      h_to_comp.base = id ∧ h_to_comp.Vtgt = O₃_comp.UY ∧
      h_to_comp.fInv = (fun p => ((L₂.tgtRef ∘ p_t) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₃_comp) h_to_comp ∧
      c_comp.spin = 1 ∧
      c_comp.affHom.base = (fun u => L₂.cTo.affHom.base (L₁.cTo.affHom.base u)) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_comp) (opToCalibratedAffine O₃_comp)
        (c_comp.affHom, 1)
        (h4CompAffHom (opToCalibratedAffine O₃)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from_comp
            (h4CompAffHom (opToCalibratedAffine O₂) h₁ h₂)) h_to_comp, 1) ∧
      j6eBridgedCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom O₂
        L₂.srcObj L₂.tgtObj L₂.cTo.affHom O₁_comp O₃_comp c_comp.affHom
        p_s mid₁ (L₁.tgtRef ∘ mid₁) (L₂.srcRef ∘ mid₂) mid₂ p_t ∧
      (∀ a b, c_comp.kOp a b =
        L₂.cTo.kOp (mid₂ b) (p_t b) ∘
          O₂.phiOp (L₂.srcRef (mid₂ b)) (L₁.tgtRef (mid₁ b)) ∘
          L₁.cTo.kOp (p_s a) (mid₁ b)) ∧
      (∀ a1 a2 b1 b2, c_comp.TOp a1 a2 b1 b2 =
        j6eBridgedCompTOp O₂ L₁.cTo L₂.cTo
          (p_s a1) (p_s a2) (mid₁ b1) (mid₁ b2) (mid₂ b1) (mid₂ b2) (p_t b1) (p_t b2)
          (L₁.tgtRef (mid₁ b1)) (L₁.tgtRef (mid₁ b2))
          (L₂.srcRef (mid₂ b1)) (L₂.srcRef (mid₂ b2))) ∧
      (∀ a b, c_comp.FMod a b =
        L₂.cTo.FMod (mid₂ b) (p_t b) ∘
          O₂.tauMod 0 (L₂.srcRef (mid₂ b)) (L₁.tgtRef (mid₁ b)) ∘
          L₁.cTo.FMod (p_s a) (mid₁ b)) ∧
      j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p_s) old₁ Cs_comp ∧
      j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p_t) old₃ (hComp0 ▸ Ct_comp) ∧
      IsRootedOpPhysicalComparisonV1 O₁_comp O₃_comp 1 (fun _ => 1) id id
        c_comp Cs_comp Ct_comp

end ProjectiveTwistorEinsteinGerms.Cards

end
