module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3b3: Moving Composition Properties & Anchored Source-Root
Swap (`T_j_6e_h3b3_moving_comp_props_and_root_swap_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing five reusable moving-composition & root-swap primitives for
`h3b`, `h3c`, and `h3d`:

1. **`h4CompAffHom` `AtlasSame` & `unit ≠ 0`** preservation.
2. **Right-composition properties** (`IsAtlasNbhd`, `IsAtlasMapOn`, `unit ≠ 0`, cocycle) for
   `h4CompAffHom C₂ h h_to` (moving `h` followed by fixed-mark `h_to` covering `C₂.Q (h.base 0)`).
3. **Left-composition properties** (`IsAtlasNbhd`, `IsAtlasMapOn`, `unit ≠ 0`, cocycle, central-sky
   mapping) for `h4CompAffHom C₂ h₁₂ h₂₃` (fixed-mark `h₁₂` followed by moving `h₂₃`).
4. **Moving right-composition germ congruence**: `h₁₂ ~ h₁₂' → h_to ∘ h₁₂ ~ h_to ∘ h₁₂'`.
5. **Anchored source-root swap**: replaces `Cs1 ↦ Cs2` on any `IsRootedOpPhysicalComparisonV1`
   when both `Cs1` and `Cs2` are `j6eRefRootSliceAnchoredTo r1 oldS`, keeping `Ct` fixed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3b3: moving `h4CompAffHom` germ-calculus properties (left & right), right-composition
germ congruence, and anchored source-root swap across all `Λ : ℂ`. -/
def T_j_6e_h3b3_moving_comp_props_and_root_swap_v1 : Prop :=
  -- (1) AtlasSame preservation and unit ≠ 0 for h4CompAffHom.
  (∀ {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
      {h₁₂ : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃},
      IsCalibratedAffineObject Λ C₂ →
      (∀ p q, p.2 ∈ h₁₂.Vsrc p.1 → q.2 ∈ h₁₂.Vsrc q.1 →
        AtlasSame C₁.O C₁.phi p q → AtlasSame C₂.O C₂.phi (h₁₂.f p) (h₁₂.f q)) →
      (∀ p q, p.2 ∈ h₂₃.Vsrc p.1 → q.2 ∈ h₂₃.Vsrc q.1 →
        AtlasSame C₂.O C₂.phi p q → AtlasSame C₃.O C₃.phi (h₂₃.f p) (h₂₃.f q)) →
      (∀ i y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j → h₁₂.unit i j y ≠ 0) →
      (∀ j w k, w ∈ h₂₃.Vsrc j → AtlasInChart C₃.O (h₂₃.f (j, w)) k → h₂₃.unit j k w ≠ 0) →
      let hC := h4CompAffHom C₂ h₁₂ h₂₃
      (∀ p q, p.2 ∈ hC.Vsrc p.1 → q.2 ∈ hC.Vsrc q.1 →
        AtlasSame C₁.O C₁.phi p q → AtlasSame C₃.O C₃.phi (hC.f p) (hC.f q)) ∧
      (∀ i y k, y ∈ hC.Vsrc i → AtlasInChart C₃.O (hC.f (i, y)) k → hC.unit i k y ≠ 0)) ∧
  -- (2) Right-composition properties for moving h followed by fixed-mark h_to covering C₂.Q (h.base 0).
  (∀ {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
      {h : CalibratedAffineHom ι₁ ι₂} {h_to : CalibratedAffineHom ι₂ ι₃}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineObject Λ C₃ →
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h s →
      IsCalibratedAffineComparison C₂ C₃ h_to →
      (∀ a b z j, AtlasInChart C₂.O (C₂.Q (h.base 0) a b z) j →
        atlasCoord C₂.phi (C₂.Q (h.base 0) a b z) j ∈ h_to.Vsrc j) →
      let hC := h4CompAffHom C₂ h h_to
      IsAtlasNbhd C₁.U C₁.O C₁.phi hC.Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} ∧
      IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi hC.Vsrc hC.f ∧
      (∀ i y k, y ∈ hC.Vsrc i → AtlasInChart C₃.O (hC.f (i, y)) k → hC.unit i k y ≠ 0) ∧
      (∀ i i' k k' y y', y ∈ hC.Vsrc i → y' ∈ hC.Vsrc i' →
        AtlasSame C₁.O C₁.phi (i, y) (i', y') → AtlasInChart C₃.O (hC.f (i, y)) k →
        AtlasInChart C₃.O (hC.f (i', y')) k' →
        hC.unit i' k' y' * C₁.c i i' y = C₃.c k k' (atlasCoord C₃.phi (hC.f (i, y)) k) * hC.unit i k y ∧
        (hC.unit i' k' y')⁻¹ * C₁.a i i' y + hC.shift i' k' y' =
          (C₃.c k k' (atlasCoord C₃.phi (hC.f (i, y)) k))⁻¹ * hC.shift i k y +
            C₃.a k k' (atlasCoord C₃.phi (hC.f (i, y)) k))) ∧
  -- (3) Left-composition properties for fixed-mark h₁₂ (base = id) followed by moving h₂₃.
  (∀ {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
      {h₁₂ : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₂ → IsCalibratedAffineObject Λ C₃ →
      IsCalibratedAffineComparison C₁ C₂ h₁₂ → h₁₂.base = id →
      IsCalibratedAffinePhysicalArrow C₂ C₃ ρ E φ ψ h₂₃ s →
      let hL := h4CompAffHom C₂ h₁₂ h₂₃
      IsAtlasNbhd C₁.U C₁.O C₁.phi hL.Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} ∧
      IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi hL.Vsrc hL.f ∧
      (∀ i y k, y ∈ hL.Vsrc i → AtlasInChart C₃.O (hL.f (i, y)) k → hL.unit i k y ≠ 0) ∧
      (∀ i i' k k' y y', y ∈ hL.Vsrc i → y' ∈ hL.Vsrc i' →
        AtlasSame C₁.O C₁.phi (i, y) (i', y') → AtlasInChart C₃.O (hL.f (i, y)) k →
        AtlasInChart C₃.O (hL.f (i', y')) k' →
        hL.unit i' k' y' * C₁.c i i' y = C₃.c k k' (atlasCoord C₃.phi (hL.f (i, y)) k) * hL.unit i k y ∧
        (hL.unit i' k' y')⁻¹ * C₁.a i i' y + hL.shift i' k' y' =
          (C₃.c k k' (atlasCoord C₃.phi (hL.f (i, y)) k))⁻¹ * hL.shift i k y +
            C₃.a k k' (atlasCoord C₃.phi (hL.f (i, y)) k)) ∧
      (∀ a b z, ∃ a' b' z', AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi hL.Vsrc hL.f
        (C₁.Q 0 a b z) (C₃.Q (hL.base 0) a' b' z'))) ∧
  -- (4) Moving right-composition germ congruence.
  (∀ {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
      {h₁₂ h₁₂' : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineObject Λ C₃ →
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h₁₂ s →
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h₁₂' s →
      IsCalibratedAffineComparison C₂ C₃ h₂₃ → h₂₃.base = id →
      (∀ a b z j, AtlasInChart C₂.O (C₂.Q (h₁₂.base 0) a b z) j →
        atlasCoord C₂.phi (C₂.Q (h₁₂.base 0) a b z) j ∈ h₂₃.Vsrc j) →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁₂ h₁₂' →
      CalibratedAffineComparisonGermEq C₁ C₃ (h4CompAffHom C₂ h₁₂ h₂₃) (h4CompAffHom C₂ h₁₂' h₂₃)) ∧
  -- (5) Anchored source-root swap keeping target root Ct fixed.
  (∀ {Λ : ℂ} {ι α₀ : Type} [Fintype α₀] {m n k1 k2 kt : ℕ}
      {O₁ : IndependentOperatorTuple ι}
      {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
      {r1 : Fin m → ι} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {c : OpPhysicalComparison (Fin m) (Fin n)}
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
      (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O₁') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
      (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₁') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kt) (fun _ => O₂') (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₁' →
      IsIndependentOperatorObjectV2 Λ O₂' →
      IsOpFiniteRefinementV2 O₁ O₁' r1 →
      h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0) →
      j6eRefRootSliceAnchoredTo r1 oldS Cs1 → j6eRefRootSliceAnchoredTo r1 oldS Cs2 →
      h4RootSliceStandardAtV1 Cs2 → h4RootSliceStandardAtV1 Ct →
      Cs2.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0 →
      Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs1 Ct →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct) ∧
  -- (6) Promote an anchored standard root slice on a finite refinement at 0 to `H4OriginalRootAtEndpointV1`.
  (∀ {Λ : ℂ} {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
      {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
      {r : MPt → κ → H3ModQ → Prop}
      (old : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) r),
      IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ O' →
      IsOpFiniteRefinementV2 O O' ref →
      h4RootSliceStandardAtV1 N → j6eRefRootSliceAnchoredTo ref old N →
      ∃ old' : H4OriginalRootAtEndpointV1 (α := γ) O' 0,
        old'.keep = r ∧ HEq old'.atlas N) ∧
  -- (7) Nested anchored source-root swap: `Cs1` anchored to `old_mid` (whose atlas is `N_mid`, anchored to `oldS`
  -- via `b_mid`) swapped to `Cs2` anchored directly to `oldS` via `b_mid ∘ r1`, keeping `Ct` fixed.
  (∀ {Λ : ℂ} {ι μ α₀ γm α₁ β₂ : Type} [Fintype μ] [Fintype α₀] [Fintype γm] [Fintype α₁] [Fintype β₂]
      {m n k2 : ℕ}
      {O₁ : IndependentOperatorTuple ι} {O_mid : IndependentOperatorTuple μ}
      {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
      {b_mid : μ → ι} {r1 : Fin m → μ}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {c : OpPhysicalComparison (Fin m) (Fin n)}
      {rm : MPt → μ → H3ModQ → Prop}
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
      (N_mid : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ => O_mid) (fun _ => (0 : MPt)) rm)
      (old_mid : H4OriginalRootAtEndpointV1 (α := γm) O_mid 0)
      (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
      (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₁') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O₂') (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O_mid →
      IsIndependentOperatorObjectV2 Λ O₁' → IsIndependentOperatorObjectV2 Λ O₂' →
      IsOpFiniteRefinementV2 O₁ O_mid b_mid → IsOpFiniteRefinementV2 O_mid O₁' r1 →
      h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0) →
      old_mid.keep = rm → HEq old_mid.atlas N_mid →
      j6eRefRootSliceAnchoredTo b_mid oldS N_mid →
      j6eRefRootSliceAnchoredTo r1 old_mid Cs1 →
      j6eRefRootSliceAnchoredTo (b_mid ∘ r1) oldS Cs2 →
      h4RootSliceStandardAtV1 Cs2 → h4RootSliceStandardAtV1 Ct →
      Cs2.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0 →
      Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs1 Ct →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct)

end ProjectiveTwistorEinsteinGerms.Cards

end
