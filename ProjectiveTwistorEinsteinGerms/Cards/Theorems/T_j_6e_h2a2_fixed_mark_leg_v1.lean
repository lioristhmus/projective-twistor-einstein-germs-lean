module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2a2: Unpacked Fixed-Mark Rooted Comparison Leg Builder
& Symmetric Reversal (`T_j_6e_h2a2_fixed_mark_leg_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing:

1. **Fixed-mark leg builder (`IsValidJ6eFixedMarkLegData`)**: builds an unpacked
   `J6eFixedMarkLegData Λ O₁ O₂` with `Fin`-indexed anchored root atlases `(N1, N2)`
   (`j6eRefRootSliceAnchoredTo`), direct refinement maps `(h_from_src, h_to_src,
   h_from_tgt, h_to_tgt)` with literal `.f`/`.fInv` and explicit `Vsrc` sky-pullback
   formulas, universal slit-mark compatibility, and literal roundtrip 2-isos `(UR, US)`.
2. **Symmetric reversal (`J6eFixedMarkLegData.symm`)**: preserves `IsValidJ6eFixedMarkLegData`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2a2: unpacked fixed-mark leg builder (`IsValidJ6eFixedMarkLegData`) with explicit
`h_to_src.Vsrc`/`h_to_tgt.Vsrc` formulas, and `J6eFixedMarkLegData.symm` validity. -/
def T_j_6e_h2a2_fixed_mark_leg_v1 : Prop :=
  -- (1) Fixed-mark leg builder with direct refinement maps & Fin-indexed anchored roots.
  (∀ (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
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
  -- (2) Symmetric reversal preserves `IsValidJ6eFixedMarkLegData`.
  (∀ (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
      (L : J6eFixedMarkLegData Lam O1 O2),
      IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L →
      IsValidJ6eFixedMarkLegData Lam O2 O1 g h oldT oldS L.symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
