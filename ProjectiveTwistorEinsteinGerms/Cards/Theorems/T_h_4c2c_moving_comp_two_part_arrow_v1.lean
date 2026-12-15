module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H3b): Exact-Shift Chosen-Refinement Comparisons and
Direct Two-Part Calibrated-Affine Physical Arrow Restriction
(`T_h_4c2c_moving_comp_two_part_arrow_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 3 registered `D_*`
cards from `stmt-v002`; single public proposition) proving:
1. Exact-shift upgrade `(h_to, h_from)` of any `Q : H4C2cChosenRefinement Lam O ref U`, with
   exact overlap characterization `Q.object.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ ...}`,
   `IsCalibratedAffineComparison` in both directions, and roundtrip germ equivalence with `id`.
2. Direct restriction `g` of a moving physical arrow `h3 : O1 → O3` onto finite refinements
   `(O1', O3')` where `O3'` has a two-part cover (`b.val < n_tgt` covering `O3'.Q (h3.base 0)`
   and its neighborhood, `¬ b.val < n_tgt` disjoint from `O3'.Q (h3.base 0)`), setting
   `g.Vtgt b = ∅` on `¬ b.val < n_tgt`, proving `IsCalibratedAffinePhysicalArrow`, source/target
   saturation at `(0, h3.base 0)`, and germ equivalence with `h_to3 ∘ h3 ∘ h_from1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H3b): exact-shift chosen-refinement comparisons and
direct moving-target two-part physical arrow restriction across all `Lam : ℂ`. -/
def T_h_4c2c_moving_comp_two_part_arrow_v1 : Prop :=
  -- (1) Exact-shift upgrade of any `H4C2cChosenRefinement`.
  (∀ {Lam : ℂ} {ι α : Type} [Fintype α]
      {O : IndependentOperatorTuple ι} {ref : α → ι} {U : α → Set P9Pt},
      IsIndependentOperatorObjectV2 Lam O →
      (∀ a, U a ⊆ O.UY (ref a)) →
      ∀ (Q : H4C2cChosenRefinement Lam O ref U),
      ∃ (h_to : CalibratedAffineHom ι α) (h_from : CalibratedAffineHom α ι),
        (∀ a b, Q.object.OY a b =
          {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
        h_to.base = id ∧ h_from.base = id ∧
        h_from.Vsrc = U ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
        (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧
          h_from.shift a i y = O.u1Shift (ref a) i y) ∧
        (∀ i, h_to.Vsrc i = Q.toHom.Vsrc i) ∧
        h_to.Vtgt = U ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧
        (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧
          h_to.shift i a y = O.u1Shift i (ref a) y) ∧
        IsCalibratedAffineComparison
          (opToCalibratedAffine O) (opToCalibratedAffine Q.object) h_to ∧
        IsCalibratedAffineComparison
          (opToCalibratedAffine Q.object) (opToCalibratedAffine O) h_from ∧
        CalibratedAffineComparisonGermEq
          (opToCalibratedAffine Q.object) (opToCalibratedAffine Q.object)
          (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
          (idCalibratedAffineHom (opToCalibratedAffine Q.object))) ∧
  -- (2) Direct two-part calibrated-affine restriction `g` at moving target `h3.base 0`.
  (∀ {Lam : ℂ} {ι₁ ι₃ : Type} {m n n_tgt : ℕ}
      {O1 : IndependentOperatorTuple ι₁} {O3 : IndependentOperatorTuple ι₃}
      {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
      {p1 : Fin m → ι₁} {p3 : Fin n → ι₃}
      {U1 : Fin m → Set P9Pt} {U3 : Fin n → Set P9Pt}
      {h_from1 : CalibratedAffineHom (Fin m) ι₁} {h_to3 : CalibratedAffineHom ι₃ (Fin n)}
      {rho3 : ℝ} {E3 : Point → Matrix Index Index ℂ} {phi3 psi3 : Point → Point}
      {h3 : CalibratedAffineHom ι₁ ι₃} {s : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O3 →
      IsIndependentOperatorObjectV2 Lam O1' →
      IsIndependentOperatorObjectV2 Lam O3' →
      IsOpFiniteRefinementV2 O1 O1' p1 →
      IsOpFiniteRefinementV2 O3 O3' p3 →
      h4IsOpRefinementNear O3 O3' p3 (h3.base 0) →
      O1'.UY = U1 → O3'.UY = U3 →
      (∀ a b, O1'.OY a b =
        {y ∈ O1.OY (p1 a) (p1 b) | y ∈ U1 a ∧ O1.phiY (p1 a) (p1 b) y ∈ U1 b}) →
      (∀ a b, O3'.OY a b =
        {y ∈ O3.OY (p3 a) (p3 b) | y ∈ U3 a ∧ O3.phiY (p3 a) (p3 b) y ∈ U3 b}) →
      (∀ a b, O1'.phiY a b = O1.phiY (p1 a) (p1 b)) →
      (∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b)) →
      h_from1.base = id → h_from1.Vsrc = U1 → h_from1.f = (fun p => (p1 p.1, p.2)) →
      (∀ a i y, h_from1.unit a i y = O1.cY (p1 a) i y ∧
        h_from1.shift a i y = O1.u1Shift (p1 a) i y) →
      IsCalibratedAffineComparison
        (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to3.base = id →
      (∀ k, h_to3.Vsrc k =
        {y ∈ O3.UY k | ∃ b, y ∈ O3.OY k (p3 b) ∧ O3.phiY k (p3 b) y ∈ U3 b}) →
      h_to3.Vtgt = U3 → h_to3.fInv = (fun p => (p3 p.1, p.2)) →
      (∀ k b y, h_to3.unit k b y = O3.cY k (p3 b) y ∧
        h_to3.shift k b y = O3.u1Shift k (p3 b) y) →
      IsCalibratedAffineComparison
        (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 →
      (∀ a, U1 a ⊆ h3.Vsrc (p1 a)) →
      (∀ b, b.val < n_tgt → U3 b ⊆ h3.Vtgt (p3 b)) →
      (∀ b, ¬ b.val < n_tgt → ∀ ab1 ab2 z,
        ¬ AtlasInChart O3'.OY (O3'.Q (h3.base 0) ab1 ab2 z) b) →
      (∀ᶠ u in 𝓝 (h3.base 0), ∀ ab1 ab2 z,
        ∃ b : Fin n, b.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q u ab1 ab2 z) b) →
      (∀ ab1 ab2 z, ∃ a1 b1 z1,
        AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f
          (O1.Q 0 a1 b1 z1) (O3.Q (h3.base 0) ab1 ab2 z)) →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h3 s →
      ∃ g : CalibratedAffineHom (Fin m) (Fin n),
        g.base = h3.base ∧
        (∀ a, g.Vsrc a ⊆ U1 a) ∧
        (∀ b, g.Vtgt b ⊆ U3 b) ∧
        (∀ b, ¬ b.val < n_tgt → g.Vtgt b = ∅) ∧
        (∀ a b y, g.unit a b y = h3.unit (p1 a) (p3 b) y) ∧
        (∀ p, p.2 ∈ g.Vsrc p.1 →
          AtlasSame O3.OY O3.phiY (h3.f (p1 p.1, p.2)) (p3 (g.f p).1, (g.f p).2)) ∧
        (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q →
          AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2)) ∧
        (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
          atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) ∧
        IsCalibratedAffinePhysicalArrow
          (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s ∧
        (∀ ab1 ab2 z a, AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a →
          atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a) ∧
        (∀ ab1 ab2 z b, AtlasInChart O3'.OY (O3'.Q (h3.base 0) ab1 ab2 z) b →
          atlasCoord O3'.phiY (O3'.Q (h3.base 0) ab1 ab2 z) b ∈ g.Vtgt b) ∧
        CalibratedAffineComparisonGermEq
          (opToCalibratedAffine O1') (opToCalibratedAffine O3')
          g (h4CompAffHom (opToCalibratedAffine O3)
              (h4CompAffHom (opToCalibratedAffine O1) h_from1 h3) h_to3))

end ProjectiveTwistorEinsteinGerms.Cards

end
