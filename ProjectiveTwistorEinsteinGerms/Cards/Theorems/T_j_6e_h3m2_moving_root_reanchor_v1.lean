module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m2: Moving `Fin`-Indexed Anchored Root Slice Builder
and Moving Root Re-Anchoring (`T_j_6e_h3m2_moving_root_reanchor_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) generalizing `T_j_6e_h2a1_root_reanchor_v1` to arbitrary moving
basepoints `x, x2 : MPt` and arbitrary moving normal-chart data `(rho, E, phi, psi)`:

1. **Moving direct `Fin`-indexed anchored root slice builder**: builds a `Fin`-indexed
   `j6eRefRootSliceAnchoredTo r old N` at any moving point `x` with local sky data.
2. **Moving `Fin`-indexed anchored root re-anchoring**: transfers any moving
   `IsRootedOpPhysicalComparisonV1` onto direct `Fin`-indexed `j6eRefRootSliceAnchoredTo`
   root atlases `(Cs, Ct)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m2: moving direct `Fin`-indexed anchored root slice builder and moving
`Fin`-indexed anchored root re-anchoring across all `Lam : ℂ`. -/
def T_j_6e_h3m2_moving_root_reanchor_v1 : Prop :=
  -- (1) Moving direct Fin-indexed anchored root slice builder at arbitrary x.
  (∀ {Lam : ℂ} {ι α₀ : Type} [Fintype α₀] {m : ℕ}
      (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m))
      (r : Fin m → ι) (x : MPt)
      (old : H4OriginalRootAtEndpointV1 (α := α₀) O x),
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam O' →
      IsOpFiniteRefinementV2 O O' r →
      h4HasLocalSkyModuleDataV1 O x →
      h4HasLocalSkyModuleDataV1 O' x →
      h4IsOpRefinementNear O O' r x →
      ∃ (k : ℕ)
        (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => x)
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a)),
        j6eRefRootSliceAnchoredTo r old N ∧
        h4RootSliceStandardAtV1 N ∧
        N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x) ∧
  -- (2) Moving Fin-indexed anchored root re-anchoring at arbitrary (rho, E, phi, psi, x2).
  (∀ (Lam : ℂ) {ι κ α₀ β₀ ν₁ ν₂ γ₁ γ₂ : Type}
      [Fintype α₀] [Fintype β₀] [Fintype ν₁] [Fintype ν₂] [Fintype γ₁] [Fintype γ₂]
      {m n : ℕ}
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
      (r1 : Fin m → ι) (r2 : Fin n → κ)
      (r1A : ν₁ → ι) (r2A : ν₂ → κ)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (x2 : MPt)
      (c : OpPhysicalComparison (Fin m) (Fin n))
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 x2)
      (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
        (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₂ × β₀) (fun _ => O2) (fun _ => x2)
        (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
      {r_s : MPt → Fin m → H3ModQ → Prop} {r_t : MPt → Fin n → H3ModQ → Prop}
      (Cs_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) r_s)
      (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2') (fun _ => x2) r_t)
      (old1 : γ₁ → ν₁ × α₀) (old2 : γ₂ → ν₂ × β₀)
      (hc0 : c.affHom.base 0 = x2),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' r1 → IsOpFiniteRefinementV2 O2 O2' r2 →
      h4HasLocalSkyModuleDataV1 O2 x2 → h4HasLocalSkyModuleDataV1 O2' x2 →
      h4IsOpRefinementNear O2 O2' r2 x2 →
      h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
      h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
      (∀ a, CsA.index (old1 a) = r1 (Cs_raw.index a)) →
      (∀ b, CtA.index (old2 b) = r2 (Ct_raw.index b)) →
      (∀ s, Cs_raw.flat s = CsA.flat 0) →
      (∀ s, Ct_raw.flat s = CtA.flat 0) →
      (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → r_s 0 a q) →
      (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b → r_t x2 b q) →
      h4SameOriginalRootSliceV1 CsA Cs_raw old1 →
      h4SameOriginalRootSliceV1 CtA Ct_raw old2 →
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi
        c Cs_raw (hc0.symm ▸ Ct_raw) →
      ∃ (k1 k2 : ℕ)
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O1') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O2') (fun _ => x2)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b)),
        j6eRefRootSliceAnchoredTo r1 oldS Cs ∧
        j6eRefRootSliceAnchoredTo r2 oldT Ct ∧
        h4RootSliceStandardAtV1 Cs ∧ h4RootSliceStandardAtV1 Ct ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c Cs (hc0.symm ▸ Ct))

end ProjectiveTwistorEinsteinGerms.Cards

end
