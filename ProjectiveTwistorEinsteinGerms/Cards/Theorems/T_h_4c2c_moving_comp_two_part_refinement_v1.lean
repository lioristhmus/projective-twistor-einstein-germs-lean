module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H3a): Moving-Target Two-Part Finite Refinement, Direct
Calibrated-Affine Restriction, and Phase/Module/Unit Factorization
(`T_h_4c2c_moving_comp_two_part_refinement_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 3 registered `D_*`
cards from `stmt-v002`; single public proposition) providing the geometric refinement core for S2
Helper H3 across all `Lam : ℂ` (including `Lam = 0`, arbitrary moving `x2 = h1.base 0`,
`x3 = h2.base 0`, and non-saturated moving second arrow `h2`):

1. **Moving zero-sky saturation neighborhood (`W_sat`)**: For any open chart family `Vtgt`
   saturated on `O3.Q y3`, produces `W_sat ∈ 𝓝 y3` such that for every `x3 ∈ W_sat`, every point of
   `O3.Q 0` is covered in a module patch `O3.modPatch k` whose chart belongs to `Vtgt k` whenever
   that point also meets `O3.Q x3`.
2. **Two-part finite refinement `(O1', O3')` and direct calibrated-affine restriction `g`**:
   Constructs finite refinements `O1'` (covering `O1.Q 0`) and `O3'` (built from a two-part
   `U₃_tgt ⊔ U₃_zero` cover with `U₃_tgt` pulled back from a fixed-sky closed-star cover on `O2_pb`
   and `U₃_zero` disjoint from `O3.Q x3`, covering BOTH `O3.Q 0` and `O3.Q x3` with
   `h4HasLocalSkyModuleDataV1 O3' x3` and `h4IsOpRefinementNear O3 O3' p3 x3`), directly restricts
   `h_comp := h4CompAffHom (opToCalibratedAffine O2_pb) h1_pb h2` onto `U₃_tgt ⊔ U₃_zero` with
   `g.Vtgt b = ∅` on `U₃_zero`, proves `IsCalibratedAffinePhysicalArrow` and germ equivalence with
   `h_from1 ∘ h_comp ∘ h_to3`, and establishes all phase-domain (`opCompDtgt`, `opCompDov`,
   `opCompD3`), moving module-domain (`opCompModDtgtV2`), and contact-unit factorizations required
   by `T_h_4c2c_moving_comp_mod_slit_helper_v1` (H2) and S4's `j6eCompDomainGuard`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H3a): moving zero-sky saturation neighborhood `W_sat`,
two-part `U₃_tgt ⊔ U₃_zero` finite refinement `(O1', O3')`, direct calibrated-affine restriction
`g` (avoiding coarse saturation at moved `x3`), and phase/module/unit factorization for H2 and S4
across all `Lam : ℂ`. -/
def T_h_4c2c_moving_comp_two_part_refinement_v1 : Prop :=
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
  -- (2) Two-part finite refinement `(O1', O3')`, direct restriction `g`, and H2/S4 factorizations.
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
      IsIndependentOperatorObjectV2 Lam O2 →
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
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a1 b1 z1,
        AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
          (O1.Q 0 a1 b1 z1) (O2_pb.Q 0 ab1 ab2 z)) →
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
      ∃ (m n : ℕ)
        (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
        (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
        (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to1 : CalibratedAffineHom ι₁ (Fin m))
        (h_to3 : CalibratedAffineHom ι₃ (Fin n)) (h_from3 : CalibratedAffineHom (Fin n) ι₃)
        (g : CalibratedAffineHom (Fin m) (Fin n)),
        IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
        IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
        h4HasLocalSkyModuleDataV1 O3' x3 ∧ h4IsOpRefinementNear O3 O3' p3 x3 ∧
        h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
        h_from1.f = (fun p => (p1 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
        h_to1.base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
          (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1)
          (idCalibratedAffineHom (opToCalibratedAffine O1')) ∧
        h_to3.base = id ∧ h_to3.Vtgt = O3'.UY ∧
        h_to3.fInv = (fun p => (p3 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
        (∀ a b z j, AtlasInChart O3.OY (O3.Q x3 a b z) j →
          atlasCoord O3.phiY (O3.Q x3 a b z) j ∈ h_to3.Vsrc j) ∧
        h_from3.base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
          (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3)
          (idCalibratedAffineHom (opToCalibratedAffine O3')) ∧
        g.base = h2.base ∧
        IsCalibratedAffinePhysicalArrow
          (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s2 ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3')
          g (h4CompAffHom (opToCalibratedAffine O3)
              (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_comp) h_to3) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin m),
          AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a →
          atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (b : Fin n),
          AtlasInChart O3'.OY (O3'.Q x3 ab1 ab2 z) b →
          atlasCoord O3'.phiY (O3'.Q x3 ab1 ab2 z) b ∈ g.Vtgt b) ∧
        (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
          atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) ∧
        -- Phase-space domain factorizations (including S4 `j6eCompDomainGuard`).
        (∀ a b,
          opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
          Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b))
            (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
          (∀ q ∈ opCompDtgt O1' O3' g a b,
            opCompPhaseMap O1' g a b q =
              opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
          (∀ q ∈ opCompDtgt O1' O3' g a b,
            atlasCoord O1.phiY
              (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)))
              (p1 a) ∈ h1.Vsrc (p1 a))) ∧
        (∀ a1 a2 b1 b2,
          opCompDov O1' O3' g a1 a2 b1 b2 ⊆
            opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
          Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
            (opCompDov O1' O3' g a1 a2 b1 b2)
            (opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
          (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
            atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
            atlasCoord O2_pb.phiY
              (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
              h2.Vsrc (mid b2))) ∧
        (∀ a1 a2 a3 b1 b2 b3,
          opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆
            opCompD3 O2_pb O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
          Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
            (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
            (opCompD3 O1 O2 h1 (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) ∧
        -- Moving module-domain factorization at `(0, x2, x3)`.
        (∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b →
          ∃ q2 : ℂ × ℂ,
            (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 h1 (p1 a) (mid b) ∩
              opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
            AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
              (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
              (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
            ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
                (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
                (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
              AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
                (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
                (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)) ∧
        -- Contact unit multiplication on active `(q1, q2, q3)` triples.
        (∀ a b (q1 q2 q3 : ℂ × ℂ),
          AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
          atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a ∈ g.Vsrc a →
          AtlasInChart O2_pb.OY
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) →
          atlasCoord O2_pb.phiY
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) ∈
            h2.Vsrc (mid b) →
          AtlasInChart O3'.OY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
          atlasCoord O3'.phiY (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b ∈ g.Vtgt b →
          AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) →
          AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
            (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
          g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
            h2.unit (mid b) (p3 b)
              (atlasCoord O2_pb.phiY
                (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b)) *
            h1.unit (p1 a) (mid b)
              (atlasCoord O1.phiY
                (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))))

end ProjectiveTwistorEinsteinGerms.Cards

end
