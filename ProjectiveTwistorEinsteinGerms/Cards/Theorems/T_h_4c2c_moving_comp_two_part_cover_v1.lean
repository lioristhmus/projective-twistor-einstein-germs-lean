module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H3a): Moving Zero-Sky Saturation Neighborhood and
Two-Part `U₃_tgt ⊔ U₃_zero` Closed-Star Cover (`T_h_4c2c_moving_comp_two_part_cover_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 3 registered `D_*`
cards from `stmt-v002`; single public proposition) constructing:
1. The moving zero-sky saturation neighborhood `W_sat ∈ 𝓝 y3` for any open chart family `Vtgt`
   saturated on `O3.Q y3`.
2. The finite source refinement `Q1` on `O1` and the two-part `U₃_tgt ⊔ U₃_zero` target refinement
   `Q3` on `O3` (with `U₃_tgt` pulled back from a fixed-sky closed-star cover on `O2_pb` at `0`
   and `U₃_zero` disjoint from `O3.Q x3`), retaining `h4ChosenMovingSkyClockV1 Q3`, moving-sky
   coverage by `U₃_tgt` near `x3`, and the `O2_pb.OOp`/`O2_pb.O3Op` closed-star property on
   `U₃_tgt`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H3a): moving zero-sky saturation neighborhood `W_sat` and
two-part `U₃_tgt ⊔ U₃_zero` closed-star cover `(Q1, Q3)` across all `Lam : ℂ`. -/
def T_h_4c2c_moving_comp_two_part_cover_v1 : Prop :=
  -- (1) Moving zero-sky saturation neighborhood `W_sat ∈ 𝓝 y3`.
  (∀ {Lam : ℂ} {ι₃ : Type} {O3 : IndependentOperatorTuple ι₃} {y3 : MPt}
      {Vtgt : ι₃ → Set P9Pt},
      IsIndependentOperatorObjectV2 Lam O3 →
      h4HasLocalSkyModuleDataV1 O3 y3 →
      (∀ k, IsOpen (Vtgt k)) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (k : ι₃),
        AtlasInChart O3.OY (O3.Q y3 ab1 ab2 z) k →
        atlasCoord O3.phiY (O3.Q y3 ab1 ab2 z) k ∈ Vtgt k) →
      ∃ W_sat ∈ 𝓝 y3, ∀ x3 ∈ W_sat, ∀ (s t : Bool) (z : ℂ × ℂ),
        ∃ k : ι₃,
          let τ := O3.modPatch k
          let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
          (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O3.OY p k ∧
          ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
            atlasCoord O3.phiY p k ∈ Vtgt k)) ∧
  -- (2) Two-part `U₃_tgt ⊔ U₃_zero` finite refinements `(Q1, Q3)` with closed-star geometry.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃}
      {rho2 rho3 : ℝ}
      {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
      {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
      {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin},
      let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 h1.base
      let h1_pb : CalibratedAffineHom ι₁ ι₂ := { h1 with base := id }
      let h_comp : CalibratedAffineHom ι₁ ι₃ :=
        h4CompAffHom (opToCalibratedAffine O2_pb) h1_pb h2
      let x3 : MPt := h2.base 0
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2_pb →
      IsIndependentOperatorObjectV2 Lam O3 →
      h4HasLocalSkyModuleDataV1 O3 x3 →
      (∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u) →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1 →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι₁),
        AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
        atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h1.Vsrc i) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : ι₂),
        AtlasInChart O2.OY (O2.Q (h1.base 0) ab1 ab2 z) j →
        atlasCoord O2.phiY (O2.Q (h1.base 0) ab1 ab2 z) j ∈ h1.Vtgt j) →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h2 s2 →
      h4c2c_chartsCoverSky O2_pb 0 id h2.Vsrc →
      h4c2c_chartsCoverSky O3 x3 id h2.Vtgt →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a2 b2 z2,
        AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
          (O2_pb.Q 0 a2 b2 z2) (O3.Q x3 ab1 ab2 z)) →
      (∀ (s t : Bool) (z : ℂ × ℂ), ∃ k : ι₃,
        let τ := O3.modPatch k
        let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
        (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O3.OY p k ∧
        ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
          atlasCoord O3.phiY p k ∈ h2.Vtgt k)) →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h_comp s2 →
      ∃ (m n n_tgt : ℕ)
        (p1 : Fin m → ι₁) (U1 : Fin m → Set P9Pt)
        (p3 : Fin n → ι₃) (mid : Fin n → ι₂) (U3 : Fin n → Set P9Pt)
        (Vp2 : ι₂ → Set P9Pt)
        (Q1 : H4C2cChosenRefinement Lam O1 p1 U1)
        (Q3 : H4C2cChosenRefinement Lam O3 p3 U3),
        h4ChosenMovingSkyClockV1 Q1 ∧
        h4ChosenMovingSkyClockV1 Q3 ∧
        h4c2c_chartsCoverSky O3 x3 p3 U3 ∧
        (∀ a, U1 a ⊆ h_comp.Vsrc (p1 a)) ∧
        (∀ b, b.val < n_tgt → U3 b ⊆ h_comp.Vtgt (p3 b)) ∧
        (∀ j s t z, AtlasInChart O2_pb.OY (O2_pb.Q 0 s t z) j →
          (atlasCoord O2_pb.phiY (O2_pb.Q 0 s t z) j ∈ Vp2 j ↔
            ((s ≠ (O2_pb.modPatch j).1 → z.1 ≠ 0) ∧
              (t ≠ (O2_pb.modPatch j).2 → z.2 ≠ 0)))) ∧
        (∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
          w ∈ O3.UY (p3 b) ∧ w ∈ h2.Vtgt (p3 b) ∧ w ∈ h_comp.Vtgt (p3 b) ∧
          AtlasInChart O2_pb.OY (h2.fInv (p3 b, w)) (mid b) ∧
          atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b) ∈
            h2.Vsrc (mid b) ∩ h1.Vtgt (mid b) ∧
          atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
          f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b)) 1 ∈
            O2_pb.UOp (mid b)) ∧
        (∀ b1 b2 b3, b1.val < n_tgt → b2.val < n_tgt → b3.val < n_tgt →
          (Q3.object.OY b1 b2).Nonempty → (Q3.object.OY b1 b3).Nonempty →
          ∀ w ∈ U3 b1,
            f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
              O2_pb.OOp (mid b1) (mid b2) ∧
            f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
              O2_pb.O3Op (mid b1) (mid b2) (mid b3)) ∧
        (∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
          h2.unit (mid b) (p3 b) (atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b)) ≠ 0) ∧
        (∀ b, ¬ b.val < n_tgt → ∀ s t z,
          ¬ AtlasInChart Q3.object.OY (Q3.object.Q x3 s t z) b) ∧
        (∀ᶠ u in 𝓝 x3, ∀ s t z, ∃ b : Fin n, b.val < n_tgt ∧
          AtlasInChart Q3.object.OY (Q3.object.Q u s t z) b))

end ProjectiveTwistorEinsteinGerms.Cards

end
