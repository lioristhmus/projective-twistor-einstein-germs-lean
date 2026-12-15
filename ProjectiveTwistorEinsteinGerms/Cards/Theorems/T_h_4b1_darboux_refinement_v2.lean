module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B1: Local Holomorphic Contact Darboux Theorem, Sky-Adapted Straightening,
and Constructive Finite Closed-Star Darboux Refinements (`T_h_4b1_darboux_refinement_v2`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
analytic-geometric Darboux and refinement infrastructure for Theorem H.4
(the v1.1 manuscript, L4711–4726):

1. **Local holomorphic contact Darboux theorem**:
   every nondegenerate holomorphic contact 1-form `α` near `y0 ∈ ℂ^5` admits a local biholomorphic
   Darboux chart `ψ : B(0, r_tgt) → U` (`ψ 0 = y0`) with nowhere-zero holomorphic conformal factor
   `λ` obeying `ψ^* α = λ · p81ContactForm`.
2. **Sky-adapted local Darboux straightening chart**:
   around every point `Q_x(ab1, ab2, z0)` of a Darboux calibrated affine object `C`, there is a
   holomorphic `MPt`-family of local contact diffeomorphisms `(Phi_st, PhiInv_st, c_st)` whose
   phase-space symplectomorphism lift `φ_st` straightens the conormal `Λ_{Q_x}` onto `h3Lambda0Set`
   on `h3Tube V rZ rTheta` (matching `OpIsLocallyStandardModuleAtV2` Clause 3 and feeding directly
   into `T_h_4a_sheaf_contact_quant_v1` Part 1).
3. **Constructive finite Darboux cover, half-canonical sky framing, and arbitrary closed-star
   shrinking**:
   - **(3a)** Every `IsCalibratedAffineObject Lam C` admits an equivalent finite Darboux calibrated
     affine object `C_Darb` (`[Fintype κ]`, `h4IsDarbouxCalibratedAffine C_Darb`) with mutually
     inverse `IsCalibratedAffineComparison`s `C ↔ C_Darb` over `id`, a sky patch assignment
     `modPatch : κ → P1P1Chart` covering `Q_x` near `0`, and a jointly holomorphic nowhere-zero
     section `skyFrame` of `𝓛|_{Q_x} ⊗ 𝒪(-1, -1)` obeying the `h4P1RootTrans` transition law.
   - **(3b)** Given any finite Darboux `C₀` and any positive radius requirement `ρ_req` along `Q₀`,
     constructive metric closed-star refinement (`T_h_4a` Part 2b) produces a finite Darboux
     refinement `C₁` (`h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref`) with ball charts
     `C₁.U a = Metric.ball (center a) (rad a)` whose closed stars sit strictly inside parent balls
     of radius `ρ_req` around points of `Q₀`, with mutually inverse `IsCalibratedAffineComparison`s
     `C₀ ↔ C₁` over `id` and preserved sky patch coverage near `0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B1: local holomorphic contact Darboux theorem, sky-adapted local Darboux
straightening charts, initial finite Darboux cover with jointly holomorphic half-canonical sky
framing, and arbitrary finite closed-star Darboux refinement. -/
def T_h_4b1_darboux_refinement_v2 : Prop :=
  -- (1) Local holomorphic contact Darboux theorem (Moser path + symplectic Gram-Schmidt).
  (∀ (U : Set P9Pt) (y0 : P9Pt) (α : P9Pt → (P9Pt →L[ℂ] ℂ)),
      IsOpen U → y0 ∈ U →
      AnalyticOnNhd ℂ α U →
      α y0 ≠ 0 →
      (∀ v : P9Pt, α y0 v = 0 → (∀ w : P9Pt, α y0 w = 0 → formDeriv α y0 v w = 0) → v = 0) →
      ∃ (r_src r_tgt : ℝ) (ψ ψInv : P9Pt → P9Pt) (lam : P9Pt → ℂ),
        0 < r_src ∧ 0 < r_tgt ∧
        Metric.ball y0 r_src ⊆ U ∧
        AnalyticOnNhd ℂ ψ (Metric.ball (0 : P9Pt) r_tgt) ∧
        AnalyticOnNhd ℂ ψInv (Metric.ball y0 r_src) ∧
        AnalyticOnNhd ℂ lam (Metric.ball (0 : P9Pt) r_tgt) ∧
        ψ 0 = y0 ∧ ψInv y0 = 0 ∧
        Set.MapsTo ψ (Metric.ball (0 : P9Pt) r_tgt) U ∧
        Set.MapsTo ψInv (Metric.ball y0 r_src) (Metric.ball (0 : P9Pt) r_tgt) ∧
        (∀ y ∈ Metric.ball y0 r_src, ψ (ψInv y) = y) ∧
        (∀ w ∈ Metric.ball (0 : P9Pt) r_tgt, ψ w ∈ Metric.ball y0 r_src → ψInv (ψ w) = w) ∧
        (∀ w ∈ Metric.ball (0 : P9Pt) r_tgt, lam w ≠ 0 ∧
          ∀ v : P9Pt, α (ψ w) (fderiv ℂ ψ w v) = lam w * p81ContactForm w v)) ∧
  -- (2) Sky-adapted local Darboux straightening chart along Q_x in any Darboux calibrated affine object.
  (∀ (Lam : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Lam C → h4IsDarbouxCalibratedAffine C →
      ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
        ∀ (x0 : MPt), x0 ∈ W_sky →
        ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x0 ab1 ab2 z0) i →
          ∃ (W_x : Set MPt) (V : Set H3ModQ) (rZ rTheta r_c : ℝ)
            (Phi_st PhiInv_st : MPt → H2ContactPt → H2ContactPt)
            (c_st : MPt → H2ContactPt → ℂ),
            IsOpen W_x ∧ x0 ∈ W_x ∧ W_x ⊆ W_sky ∧
            IsOpen V ∧ IsPreconnected V ∧ (![z0.1, z0.2] : H3ModQ) ∈ V ∧
            0 < rZ ∧ 0 < rTheta ∧ 0 < r_c ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => Phi_st p.1 p.2)
              (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
              (W_x ×ˢ Metric.ball (Phi_st x0 0) r_c) ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => c_st p.1 p.2)
              (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
            c_st x0 0 ≠ 0 ∧
            Phi_st x0 0 = p9ToH2Pt (atlasCoord C.phi (C.Q x0 ab1 ab2 z0) i) ∧
            (∀ x ∈ W_x, ∀ y ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
              h2Alpha (Phi_st x y) (fderiv ℂ (Phi_st x) y v) = c_st x y * h2Alpha y v) ∧
            (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, (0 : H2ContactPt)),
              PhiInv_st p.1 (Phi_st p.1 p.2) = p.2) ∧
            (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
              Phi_st p.1 (PhiInv_st p.1 p.2) = p.2) ∧
            let a_z0_neg : H2ContactPt := (0, ![-z0.1, -z0.2], ![0, 0])
            let φ_st : MPt → F1PhasePt → F1PhasePt := fun x =>
              f1ContactSymplect
                (fun y => h2ToP9Pt (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y))))
                (fun y => c_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y)))
            (∀ q ∈ h3Tube V rZ rTheta, h2ContactTransPhase a_z0_neg q ∈ h2ConicTube 0 r_c) ∧
            (∀ x ∈ W_x, ∀ q ∈ V, AtlasInChart C.O (C.Q x ab1 ab2 (q 0, q 1)) i) ∧
            (∀ x ∈ W_x, AnalyticOnNhd ℂ (φ_st x) (h3Tube V rZ rTheta)) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta,
              φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C.U i) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
              φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
              ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a =
                ∑ a : Fin 3, q.2 a * v.1 a) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
              let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
              ∃ t' : ℂ, t' ≠ 0 ∧
                φ_st x q = f1ContactToPhase (atlasCoord C.phi (C.Q x ab1 ab2 q2) i) t')) ∧
  -- (3a) Initial finite Darboux cover with mutually inverse comparisons, sky patch assignment,
  --      and jointly holomorphic nowhere-zero half-canonical sky framing section.
  (∀ (Lam : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Lam C →
      ∃ (n : ℕ) (C_Darb : CalibratedAffineTuple (Fin n))
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (modPatch : Fin n → P1P1Chart) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ)
        (W_sky : Set MPt),
        IsCalibratedAffineObject Lam C_Darb ∧
        h4IsDarbouxCalibratedAffine C_Darb ∧
        C_Darb.e0 = C.e0 ∧ C_Darb.beta0 = C.beta0 ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison C C_Darb h_to ∧
        IsCalibratedAffineComparison C_Darb C h_from ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom C_Darb h_to h_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_Darb C_Darb
          (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Darb) ∧
        W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
        (∀ x ∈ W_sky, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) ∧
        (∀ a : Fin n,
          let σ := modPatch a
          let D_a : Set (MPt × (ℂ × ℂ)) :=
            {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
          IsOpen D_a ∧
          AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) D_a ∧
          ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
        (∀ (x : MPt) (a b : Fin n) (q : ℂ × ℂ),
          x ∈ W_sky →
          let σ := modPatch a
          let τ := modPatch b
          (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
          AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
          AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
          C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
            h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q))) ∧
  -- (3b) Arbitrary constructive finite closed-star Darboux refinement preserving balls & sky cover.
  (∀ (Lam : ℂ) (n0 : ℕ) (C0 : CalibratedAffineTuple (Fin n0))
      (modPatch0 : Fin n0 → P1P1Chart) (W_sky0 : Set MPt)
      (ρ_req : Fin n0 → P9Pt → ℝ),
      IsCalibratedAffineObject Lam C0 → h4IsDarbouxCalibratedAffine C0 →
      W_sky0 ∈ 𝓝 (0 : MPt) → IsOpen W_sky0 →
      (∀ x ∈ W_sky0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ i : Fin n0,
          let τ := modPatch0 i
          (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart C0.O (C0.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) i) →
      (∀ (i : Fin n0) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i →
        0 < ρ_req i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i)) →
      ∃ (n1 : ℕ) (C1 : CalibratedAffineTuple (Fin n1))
        (ref : Fin n1 → Fin n0) (center : Fin n1 → P9Pt) (rad : Fin n1 → ℝ)
        (h_to : CalibratedAffineHom (Fin n0) (Fin n1))
        (h_from : CalibratedAffineHom (Fin n1) (Fin n0))
        (W_sky1 : Set MPt),
        IsCalibratedAffineObject Lam C1 ∧
        h4IsDarbouxCalibratedAffine C1 ∧
        h4IsCalibratedAffineFiniteRefinement C0 C1 ref ∧
        (∀ a : Fin n1, 0 < rad a ∧ C1.U a = Metric.ball (center a) (rad a) ∧
          Metric.closedBall (center a) (rad a) ⊆ C0.U (ref a)) ∧
        -- Every closed star sits inside a single Q_0 parent point's ρ_req balls
        (∀ a : Fin n1,
          ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            ∀ b : Fin n1, (C1.O a b).Nonempty →
              AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) (ref b) ∧
              Metric.closedBall (center b) (rad b) ⊆
                Metric.ball (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b))
                  (ρ_req (ref b) (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b)))) ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison C0 C1 h_to ∧
        IsCalibratedAffineComparison C1 C0 h_from ∧
        CalibratedAffineComparisonGermEq C0 C0
          (h4CompAffHom C1 h_to h_from) (idCalibratedAffineHom C0) ∧
        CalibratedAffineComparisonGermEq C1 C1
          (h4CompAffHom C0 h_from h_to) (idCalibratedAffineHom C1) ∧
        W_sky1 ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky1 ∧ W_sky1 ⊆ W_sky0 ∧
        (∀ x ∈ W_sky1, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∃ a : Fin n1,
            let τ := modPatch0 (ref a)
            (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
            AtlasInChart C1.O (C1.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) a))

end ProjectiveTwistorEinsteinGerms.Cards

end
