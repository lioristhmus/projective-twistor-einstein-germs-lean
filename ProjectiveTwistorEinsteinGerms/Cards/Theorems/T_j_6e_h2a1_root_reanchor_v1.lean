module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2a1: Direct Refinement Maps & Anchored `Fin`-Indexed
Root Re-Anchoring (`T_j_6e_h2a1_root_reanchor_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing:

1. **Direct refinement maps (`h_from`, `h_to`)**: from any `Fin`-indexed finite refinement
   `IsOpFiniteRefinementV2 O O' ref` with full overlap equality `O.OY (ref a) (ref b) ∩ O'.UY a ∩
   (O.phiY (ref a) (ref b))⁻¹' O'.UY b ⊆ O'.OY a b`, constructs direct base-`id` comparisons
   `h_from : O' → O` and `h_to : O → O'` with literal `.f = (ref ·, ·)` / `.fInv = (ref ·, ·)` and
   the explicit sky-pullback formula for `h_to.Vsrc`.
2. **Anchored `Fin`-indexed root re-anchoring**: transfers any fixed-mark
   `IsRootedOpPhysicalComparisonV1` with coarsely anchored root atlases onto direct
   `Fin`-indexed `j6eRefRootSliceAnchoredTo` root atlases `(Cs, Ct)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2a1: direct refinement comparison builder (from full overlap `OY`) and anchored
`Fin`-indexed root re-anchoring for fixed-mark rooted physical comparisons. -/
def T_j_6e_h2a1_root_reanchor_v1 : Prop :=
  -- (1) Direct refinement maps from full overlap `OY`.
  (∀ (Lam : ℂ) {ι : Type} {m : ℕ}
      (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m)) (ref : Fin m → ι),
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' ref →
      (∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b) →
      ∃ (h_from : CalibratedAffineHom (Fin m) ι) (h_to : CalibratedAffineHom ι (Fin m)),
        h_from.base = id ∧ h_from.Vsrc = O'.UY ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
        h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
        (∀ i, h_to.Vsrc i =
          {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a})) ∧
  -- (2) Anchored Fin-indexed root re-anchoring for fixed-mark rooted comparisons.
  (∀ (Lam : ℂ) {ι κ α₀ β₀ ν₁ ν₂ γ₁ γ₂ : Type}
      [Fintype α₀] [Fintype β₀] [Fintype ν₁] [Fintype ν₂] [Fintype γ₁] [Fintype γ₂]
      {m n : ℕ}
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
      (r1 : Fin m → ι) (r2 : Fin n → κ)
      (r1A : ν₁ → ι) (r2A : ν₂ → κ)
      (c : OpPhysicalComparison (Fin m) (Fin n))
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
      (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
        (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₂ × β₀) (fun _ => O2) (fun _ => (0 : MPt))
        (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j))
      {r_s : MPt → Fin m → H3ModQ → Prop} {r_t : MPt → Fin n → H3ModQ → Prop}
      (Cs_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) r_s)
      (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2') (fun _ => (0 : MPt)) r_t)
      (old1 : γ₁ → ν₁ × α₀) (old2 : γ₂ → ν₂ × β₀)
      (hc0 : c.affHom.base 0 = 0),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' r1 → IsOpFiniteRefinementV2 O2 O2' r2 →
      h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
      h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
      (∀ a, CsA.index (old1 a) = r1 (Cs_raw.index a)) →
      (∀ b, CtA.index (old2 b) = r2 (Ct_raw.index b)) →
      (∀ s, Cs_raw.flat s = CsA.flat 0) →
      (∀ s, Ct_raw.flat s = CtA.flat 0) →
      (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → r_s 0 a q) →
      (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 b → r_t 0 b q) →
      h4SameOriginalRootSliceV1 CsA Cs_raw old1 →
      h4SameOriginalRootSliceV1 CtA Ct_raw old2 →
      IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id
        c Cs_raw (hc0.symm ▸ Ct_raw) →
      ∃ (k1 k2 : ℕ)
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O1') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O2') (fun _ => (0 : MPt))
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 b)),
        j6eRefRootSliceAnchoredTo r1 oldS Cs ∧
        j6eRefRootSliceAnchoredTo r2 oldT Ct ∧
        h4RootSliceStandardAtV1 Cs ∧ h4RootSliceStandardAtV1 Ct ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id c Cs (hc0.symm ▸ Ct))

end ProjectiveTwistorEinsteinGerms.Cards

end
