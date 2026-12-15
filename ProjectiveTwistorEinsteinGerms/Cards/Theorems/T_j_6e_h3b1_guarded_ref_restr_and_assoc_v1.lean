module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3b1: Guarded Moving Refinement Restriction,
Moving Right-Associativity, and Universal Slit-Mark Transfer
(`T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing five reusable moving-basepoint building blocks for
`h3b` (`J6eActualNaturalitySquare` / Clause 2c), `h3c` (`J6eTransportSquare` / Clause 1b),
and `h3d` (`J6ePastedCompositeSquare` / Clause 3a):

1. **Fixed-mark leg admission in any canonical normal chart**: upgrades any fixed-mark
   `IsCalibratedAffineComparison` (`base = id`) / `IsRootedOpPhysicalComparisonV1` at `(1, 1, id, id)`
   to any canonical normal chart `(hN, ρ, E, φ, ψ)` with `0 < ρ`.
2. **Moving right-associativity**: `h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34) ~`
   `h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34` when `h12.base = id`, `h23` is a moving
   physical arrow, and `h34.base = id` covers `C3.Q (h23.base 0)`.
3. **Canonical `(h_from, h_to)` pair for any finite operator refinement**: builds `(h_from, h_to)`
   with `base = id`, `h_from.Vsrc = O'.UY`, `h_to.Vtgt = O'.UY`, `h_from.f = (r ·, ·)`,
   `h_to.fInv = (r ·, ·)`, and `h_to.Vsrc` covering `O.Q x2`.
4. **Guarded moving refinement restriction (`opCompDtgt ⊆`)**: restricts any moving
   `IsRootedOpPhysicalComparisonV1 O1 O2` to a target refinement `(O2', r2, h_to2)` and a finite
   source refinement `(O1_E, r1, h_from1)` with literal `(kOp, TOp, FMod, base, spin)`,
   `opCompDtgt O1_E O2' c_E.affHom a b ⊆ opCompDtgt O1 O2 c.affHom (r1 a) (r2 b)`,
   `CalibratedAffinePhysicalArrowGermEq`, and `Fin`-indexed anchored root atlases `(Cs_E, Ct_E)`.
5. **Universal slit-mark comparison**: extracts `∀ R, h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod`
   from any `IsRootedOpPhysicalComparisonV1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3b1: fixed-mark canonical normal-chart admission, moving right-associativity,
refinement `(h_from, h_to)` builder, guarded moving refinement restriction (`opCompDtgt ⊆`),
and universal slit-mark comparison extraction across all `Λ : ℂ`. -/
def T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1 : Prop :=
  -- (1) Fixed-mark comparison / rooted comparison admission in any canonical normal chart (ρ > 0).
  ((∀ {Λ : ℂ} {ι κ : Type}
      {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
      {g hN : MetricField} {ρ : ℝ}
      {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {h : CalibratedAffineHom ι κ},
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ →
      0 < ρ →
      h.base = id →
      IsCalibratedAffineComparison C₁ C₂ h →
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h 1) ∧
   (∀ {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
      {g hN : MetricField} {ρ : ℝ}
      {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
        (fun _ => c.affHom.base 0) rt),
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ →
      0 < ρ →
      c.affHom.base = id → c.spin = 1 →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) c.affHom →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ 1 (fun _ => 1) id id c Cs Ct →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct)) ∧
  -- (2) Moving right-associativity: h34 ∘ (h23 ∘ h12) ~ (h34 ∘ h23) ∘ h12.
  (∀ {Λ : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type}
      {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂}
      {C₃ : CalibratedAffineTuple ι₃} {C₄ : CalibratedAffineTuple ι₄}
      {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
      {h34 : CalibratedAffineHom ι₃ ι₄}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin},
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineObject Λ C₃ → IsCalibratedAffineObject Λ C₄ →
      h12.base = id →
      IsCalibratedAffineComparison C₁ C₂ h12 →
      IsCalibratedAffinePhysicalArrow C₂ C₃ ρ E φ ψ h23 s →
      h34.base = id →
      IsCalibratedAffineComparison C₃ C₄ h34 →
      (∀ a b z j, AtlasInChart C₃.O (C₃.Q (h23.base 0) a b z) j →
        atlasCoord C₃.phi (C₃.Q (h23.base 0) a b z) j ∈ h34.Vsrc j) →
      CalibratedAffineComparisonGermEq C₁ C₄
        (h4CompAffHom C₂ h12 (h4CompAffHom C₃ h23 h34))
        (h4CompAffHom C₃ (h4CompAffHom C₂ h12 h23) h34)) ∧
  -- (3) Composing canonical source (`h_from`) and target (`h_to`) refinement comparisons.
  ((∀ {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
      (O : IndependentOperatorTuple ι) (O_M : IndependentOperatorTuple α)
      (O_F : IndependentOperatorTuple β)
      (r1 : α → ι) (p1 : β → α)
      (h_from1 : CalibratedAffineHom α ι) (h_from2 : CalibratedAffineHom β α),
      IsIndependentOperatorObjectV2 Λ O →
      IsIndependentOperatorObjectV2 Λ O_M →
      IsIndependentOperatorObjectV2 Λ O_F →
      IsOpFiniteRefinementV2 O O_M r1 →
      IsOpFiniteRefinementV2 O_M O_F p1 →
      h_from1.base = id → h_from1.Vsrc = O_M.UY →
      h_from1.f = (fun p => (r1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O_M) (opToCalibratedAffine O) h_from1 →
      h_from2.base = id → h_from2.Vsrc = O_F.UY →
      h_from2.f = (fun p => (p1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O_F) (opToCalibratedAffine O_M) h_from2 →
      ∃ h_fromF : CalibratedAffineHom β ι,
        h_fromF.base = id ∧ h_fromF.Vsrc = O_F.UY ∧
        h_fromF.f = (fun p => (r1 (p1 p.1), p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O_F) (opToCalibratedAffine O) h_fromF) ∧
   (∀ {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
      (O : IndependentOperatorTuple ι) (O_M : IndependentOperatorTuple α)
      (O_F : IndependentOperatorTuple β)
      (r1 : α → ι) (p2 : β → α) (x2 : MPt)
      (h_to1 : CalibratedAffineHom ι α) (h_to2 : CalibratedAffineHom α β),
      IsIndependentOperatorObjectV2 Λ O →
      IsIndependentOperatorObjectV2 Λ O_M →
      IsIndependentOperatorObjectV2 Λ O_F →
      IsOpFiniteRefinementV2 O O_M r1 →
      IsOpFiniteRefinementV2 O_M O_F p2 →
      h4IsOpRefinementNear O O_M r1 x2 →
      h_to1.base = id → h_to1.Vtgt = O_M.UY →
      h_to1.fInv = (fun p => (r1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_M) h_to1 →
      (∀ a b z j, AtlasInChart O.OY (O.Q x2 a b z) j →
        atlasCoord O.phiY (O.Q x2 a b z) j ∈ h_to1.Vsrc j) →
      h_to2.base = id → h_to2.Vtgt = O_F.UY →
      h_to2.fInv = (fun p => (p2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O_M) (opToCalibratedAffine O_F) h_to2 →
      (∀ a b z j, AtlasInChart O_M.OY (O_M.Q x2 a b z) j →
        atlasCoord O_M.phiY (O_M.Q x2 a b z) j ∈ h_to2.Vsrc j) →
      ∃ h_toF : CalibratedAffineHom ι β,
        h_toF.base = id ∧ h_toF.Vtgt = O_F.UY ∧
        h_toF.fInv = (fun p => (r1 (p2 p.1), p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_F) h_toF ∧
        (∀ a b z j, AtlasInChart O.OY (O.Q x2 a b z) j →
          atlasCoord O.phiY (O.Q x2 a b z) j ∈ h_toF.Vsrc j)) ∧
   (∀ {Λ : ℂ} {ι α : Type} [Fintype α]
      (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple α)
      (r : α → ι) (h_from : CalibratedAffineHom α ι),
      IsIndependentOperatorObjectV2 Λ O →
      IsIndependentOperatorObjectV2 Λ O' →
      IsOpFiniteRefinementV2 O O' r →
      h_from.base = id → h_from.Vsrc = O'.UY →
      h_from.f = (fun p => (r p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from →
      ∃ h_to : CalibratedAffineHom ι α,
        h_to.base = id ∧ h_to.Vtgt = O'.UY ∧
        h_to.fInv = (fun p => (r p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
        (∀ a b z j, AtlasInChart O.OY (O.Q 0 a b z) j →
          atlasCoord O.phiY (O.Q 0 a b z) j ∈ h_to.Vsrc j))) ∧
  -- (4) Guarded moving refinement restriction over base objects `(O₁₀, O₂₀)` (with opCompDtgt ⊆ and Fin-indexed anchored roots).
  (∀ {Λ : ℂ} {ι₀ κ₀ ι κ α₀ β₀ γ₁ δ₁ : Type}
      [Fintype ι] [Fintype κ] [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] {n₂ : ℕ}
      (O₁₀ : IndependentOperatorTuple ι₀) (O₂₀ : IndependentOperatorTuple κ₀)
      (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (O₂' : IndependentOperatorTuple (Fin n₂)) (b1 : ι → ι₀) (b2 : κ → κ₀) (r2 : Fin n₂ → κ)
      (h_to2 : CalibratedAffineHom κ (Fin n₂))
      (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (c : OpPhysicalComparison ι κ)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁₀ 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂₀ (c.affHom.base 0))
      {r1c : MPt → ι → H3ModQ → Prop} {r2c : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O₁) (fun _ => (0 : MPt)) r1c)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O₂)
        (fun _ => c.affHom.base 0) r2c),
      let C₁ := opToCalibratedAffine O₁
      let C₂ := opToCalibratedAffine O₂
      let x2 := c.affHom.base 0
      IsIndependentOperatorObjectV2 Λ O₁₀ → IsIndependentOperatorObjectV2 Λ O₂₀ →
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ O₂' →
      IsOpFiniteRefinementV2 O₁₀ O₁ b1 → IsOpFiniteRefinementV2 O₂₀ O₂ b2 →
      IsOpFiniteRefinementV2 O₂ O₂' r2 →
      h4HasLocalSkyModuleDataV1 O₂₀ x2 →
      h4HasLocalSkyModuleDataV1 O₂ x2 →
      h4HasLocalSkyModuleDataV1 O₂' x2 →
      h4IsOpRefinementNear O₂₀ O₂ b2 x2 →
      h4IsOpRefinementNear O₂ O₂' r2 x2 →
      h_to2.base = id → h_to2.Vtgt = O₂'.UY →
      h_to2.fInv = (fun p => (r2 p.1, p.2)) →
      IsCalibratedAffineComparison C₂ (opToCalibratedAffine O₂') h_to2 →
      (∀ a b z j, AtlasInChart O₂.OY (O₂.Q x2 a b z) j →
        atlasCoord O₂.phiY (O₂.Q x2 a b z) j ∈ h_to2.Vsrc j) →
      j6eRefRootSliceAnchoredTo b1 oldS Cs →
      j6eRefRootSliceAnchoredTo b2 oldT Ct →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct →
      ∃ (mE : ℕ)
        (O₁_E : IndependentOperatorTuple (Fin mE))
        (r1 : Fin mE → ι)
        (h_from1 : CalibratedAffineHom (Fin mE) ι)
        (c_E : OpPhysicalComparison (Fin mE) (Fin n₂))
        (kE1 kE2 : ℕ)
        (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1) (fun _ => O₁_E)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_E.modDom 0 a))
        (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂')
          (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom x2 b))
        (hcE0 : c_E.affHom.base 0 = x2),
        IsIndependentOperatorObjectV2 Λ O₁_E ∧
        IsOpFiniteRefinementV2 O₁ O₁_E r1 ∧
        h_from1.base = id ∧ h_from1.Vsrc = O₁_E.UY ∧
        h_from1.f = (fun p => (r1 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O₁_E) C₁ h_from1 ∧
        c_E.affHom.base = c.affHom.base ∧
        c_E.spin = c.spin ∧
        (∀ a b, c_E.kOp a b = c.kOp (r1 a) (r2 b)) ∧
        (∀ a1 a2 b1 b2, c_E.TOp a1 a2 b1 b2 = c.TOp (r1 a1) (r1 a2) (r2 b1) (r2 b2)) ∧
        (∀ a b, c_E.FMod a b = c.FMod (r1 a) (r2 b)) ∧
        (∀ a b, opCompDtgt O₁_E O₂' c_E.affHom a b ⊆ opCompDtgt O₁ O₂ c.affHom (r1 a) (r2 b)) ∧
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
          (c_E.affHom, c_E.spin)
          (h4CompAffHom C₂ (h4CompAffHom C₁ h_from1 c.affHom) h_to2, c.spin) ∧
        j6eRefRootSliceAnchoredTo (b1 ∘ r1) oldS Cs_E ∧
        j6eRefRootSliceAnchoredTo (b2 ∘ r2) oldT Ct_E ∧
        h4RootSliceStandardAtV1 Cs_E ∧ h4RootSliceStandardAtV1 Ct_E ∧
        Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O₁_E.coneFrame 0 ∧
        Ct_E.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 ∧
        IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E (hcE0.symm ▸ Ct_E)) ∧
  -- (5) Universal slit-mark comparison from any IsRootedOpPhysicalComparisonV1.
  (∀ {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
      {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
        (fun _ => c.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      h4HasLocalSkyModuleDataV1 O₂ (c.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct →
      ∀ R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct,
        h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod)

end ProjectiveTwistorEinsteinGerms.Cards

end
