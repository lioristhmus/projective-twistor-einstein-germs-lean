module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_complete_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_geometric_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_i_2_projective_infinity_structure_v1

/-!
# Theorem 9.11: Final Integration Card (`T_9_11_main_correspondence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 16 registered `D_*` cards and
7 standard Mathlib modules) formalizing **Theorem 9.11** of Paper v1.1
(the v1.1 manuscript, L1987–2008) on ONE single fixed presentation
`P : GenerationPresentation` (`IsP59RepairPresentation P`) and ONE single rooted source selection
`pick : SameRootedSourceSelection P`, uniformly for all `Λ : ℂ` (including `Λ = 0`, zero division
by `Λ` or Weyl determinants, zero `h4HasOrder0SymbolLaw`, zero `IsOpPhysicalComparisonV2` /
`IsOpRealStructureV2` / raw `opModGen0` in hypotheses):

1. **Assertion (1)**: Unrestricted original classes in `𝒜_Λ` act by skew order-1 analytic operators
   (`f1SkewLift`) in one F.1 half-density model (zero dual-twistor input), retaining nonzero mixed
   principal brackets (`F_{-6} = 24/ζ`), lower-order Moyal commutators (`N = 3` pure skew-lift
   discrepancy `W_{3,-1} ≠ 0`), two-wave mixed defect/repair (`P92DualRing`, `D5Q 5`), bilateral
   weight-`+2`/`-6` Čech residue records, finite/analytic nonlinear gluing (`F.1`, `F.6`, `F.7`),
   and `§F.4` local automorphism rigidity.
2. **Assertion (2)**: Einstein admission = independent holomorphic projective-extension predicate
   (Defs. 5.6, H.1, I.2) ↔ calibrated parallel normal tractor & rank-4/rank-2 local-twistor infinity
   forms (`Λ = 0` complementary rank-2 splitting without division by `Λ`, curved `ActualSpinConnection`
   parallelness, converse + round-trip + null-cone sufficiency + flat `12C` scale test); pre-admission
   reduction defect & correction = same actual `o_m`, `L_m`, six normalizations, and non-circular
   Thm. 5.5 / Prop. H.5 / Lemma I.1 identification on the exact same trial & certified radius `r > 1`,
   plus triple-overlap cocycle, nilpotent persistence, and single-`P` filtration preservation.
3. **Assertion (3)**: Physical point recognition (`I2IsCompactPointObject`), Prop. H.3 complete 4D
   moving three-edge family & full null Segre quadric with associator-compatible module comparisons,
   Lemma D.1 5-clause total normal cohomology (`h⁰ = 4 + d, H¹ = 0`) & 4-grid uniqueness, complete-sky
   cone `𝒬̂`, Schur lemma, nontrivial unitary-associator witness, G.4 framing, & compact jet/Gevrey gluing.
4. **Assertion (4)**: Two-sided actual inverses `𝒟_op 𝒮_op = 1` & `𝒮_op 𝒟_op ≃ 1` on the entire
   original and independently admitted domains (fixed, retained-family, geometric-root, prescribed-sheaf),
   physical point/full-spin Hom faithfulness, unitary intertwiner/uniqueness, cross-refinement restriction
   and descent, unconditional moving full-spin existence lift & explicit quotient bijection
   `e : QRootedOpRef ≃ QCalAff` with central Spin `(-1, -1)` separation, literal composition with
   `CalibratedAffinePhysicalArrowGermEq`, associativity & left/right unit laws, universal direct quantizer
   `Q(C)` & constructive operator precomposition equivalence `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`,
   both complete curvature records, all Weyl types, `Λ = 0` Minkowski limit, bounded holomorphic families
   & finite jets, conditioned finite diagrams, coupled Lorentz real-structure equivalence, `O_flat`
   inhabitation, global existence lift & bounded-family real compatibility (with `J_aff_p ↔ J_p` germ
   coupling), and convergent stored representatives & radial spin-frame lift of Theorem 6.3 on `P`.

v3 upgrade note:
- Upgrades `HasConjRealStructureAt` with full conjugate-atlas cone-frame normalization and
  `Cbar.line` / `Cbar.standard` conjugacy, and anchors both the general `(O, C0)` and bounded-family
  fiberwise real-structure lifts via `h4SameOriginalRootSliceV1`, `h4EndpointKeepsRootAtlasV1`,
  `C.line`/`C_p.line`, and `C.flat`/`C_p.flat` (wired from closed `T_h_4c2d_anchored_real_structure_lift_v1`).
- Wires the single 1-conjunct Artin sky constancy clause (`T_d_1_artin_sky_constancy_v1`,
  `D_d_1_complete_family_v1`) into Assertion (3).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix TensorProduct

/-- Theorem 9.11 (manuscript L1987–2008) on ONE shared `(P, pick)` across all `Λ : ℂ`. -/
def T_9_11_main_correspondence_v1 : Prop :=
  let g3Semi : Set F1PhasePt → Set G1ModPt → Set G1ModPt → (F1ZSym → F1ZSym) → (G1ModForm → G1ModForm) → Prop :=
    fun U_src W_src W_tgt φ τ =>
      (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
      (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
      (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g → g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
      (∀ d c f, g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
      (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))
  let SkyCoversOp : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ → (ι → κ → Set F1PhasePt) → Prop :=
    fun O₁ O₂ c₁ c₂ W =>
      ∀ (i : _) (j : _) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z; let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
        atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i → atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
        atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j → atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W i j
  let SkyCoversReal : ∀ {ι : Type}, IndependentOperatorTuple ι → (ι → ι) →
      CalibratedAffineHom ι ι → CalibratedAffineHom ι ι → (ι → Set F1PhasePt) → Prop :=
    fun O chartSwap J₁ J₂ W =>
      let Obar := conjOpTuple O; let J_rev1 := conjCalibratedAffineHom J₁; let J_rev2 := conjCalibratedAffineHom J₂
      ∀ (i : _) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
        AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1' ab2' z') (chartSwap i) →
        atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev1.Vsrc i → atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev2.Vsrc i →
        atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev1.Vtgt (chartSwap i) →
        atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev2.Vtgt (chartSwap i) →
        AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
        AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev2.Vsrc J_rev2.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t' ∈ W i
  let RealizesVia : ∀ (P : GenerationPresentation), SameRootedSourceSelection P → ℂ → MetricField → ℝ → ℝ → Prop :=
    fun P pick Λ h δ ρ_in =>
      ∃ ha : IsOriginalInput (germInput Λ h δ ρ_in),
        let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
        let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
        ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
          let out := pick.operator a₀ ha₀ u v 0 h0
          IsIndependentOperatorObjectV2 Λ out.tuple ∧
          ∃ g : MetricField,
            CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧
            normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
            germPlusRecord Λ g = germPlusRecord Λ h ∧ germMinusRecord Λ g = germMinusRecord Λ h ∧
            FixedMarkIsometric g h ∧ FixedMarkIsometric h g
  let HasConjRealStructureAt {ι γ : Type} [Fintype γ] (Λ : ℝ) (R : IndependentOperatorTuple ι)
      (J_aff_R : CalibratedAffineHom ι ι) (chartSwap : ι → ι) (JOp : ι → F1ZSym → F1ZSym)
      (TOp : ι → ι → F1ZSym) (ZOp : ι → F1ZSym) (jMod : ι → OpModSec → OpModSec)
      (comp_R : OpPhysicalComparison ι ι)
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple R) (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
        (fun _ => (conjCalibratedAffineHom J_aff_R).base 0)
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)) : Prop :=
      let Rbar := conjOpTuple R
      IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
      h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
      Cbar.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple R).coneFrame 0 ∧
      C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      (∀ (a : γ) (q : H3ModQ), (Cbar.line a).frame.line (0, q) 1 = star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
      (∀ (a : γ) (s : MPt) (v : OpModSec), Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
      IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
      comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
      (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
      (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
      (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
        IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
      (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)
  ∃ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
    IsP59RepairPresentation P ∧
    -- === ASSERTION (1): Unrestricted original classes in one F.1 skew order-1 operator primitive ===
    (((∀ (V : Set F1Coord) (F : F1Coord → ℂ), IsOpen V → AnalyticOnNhd ℂ F V →
         let U : Set F1PhasePt := {q ∈ f1ConicSector | q.1 ∈ V}
         f1IsHomog 1 U (f1PosSourceSym F) ∧ (∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q) ∧
         f1DropIsAnalytic 1 U (f1SkewLift (f1PosSourceSym F)) ∧
         (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift (f1PosSourceSym F)) k q.1 q.2 = -f1SkewLift (f1PosSourceSym F) k q.1 q.2) ∧
         ∀ W : Set P9Pt, IsOpen W → MapsTo p9PosChart W V → IsP95PrProjectible W (p81ContactVector (p9PosLift F))) ∧
      (∀ (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
         let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
         f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧ ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q) ∧
      (∀ (V : Set P9Pt) (h k : P9Pt → ℂ), IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
         ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
           f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h))) (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q = f1HomLift (p9Bracket h k) q) ∧
      (CechNormalArray (-6) p95NegArray ∧ (∀ (w : CechFiber) (ζ : ℂ), ζ ≠ 0 → cechNormalSeries (-6) p95NegArray (w, ζ) = 24 / ζ) ∧
       (∀ y : P9Base, y 2 ≠ 0 → derivedDualClass p95NegArray (![y 0, y 1], y 2) = p95NegWitness y) ∧
       (let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
        (∀ q ∈ S, f1NegSourcePartialSum p95NegArray 0 q = f1NegExampleSym q ∧ f1HomLift (p9NegLift p95NegWitness) q = f1NegExampleSym q) ∧
        f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧ ∀ k, ∀ q ∈ S, f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 = -f1SkewLift f1NegExampleSym k q.1 q.2) ∧
       ∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
         let hPlus := p9PosLift p95NegWitness; let hMinus := p9NegLift p95NegWitness
         hPlus ∈ p9PosLiftSpace U ∧ hMinus ∈ p9NegLiftSpace U ∧ p9Bracket hPlus hMinus ∉ p9LiftSum U ∧
         (∃ x ∈ U, x 2 * x 4 * x 0 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3) ≠ 0) ∧
         IsP95PrProjectible U (p81ContactVector hPlus) ∧ ¬ IsP95PrProjectible U (p81ContactVector hMinus) ∧ ¬ IsP95PrProjectible U (fun x => -p81ContactVector hMinus x) ∧
         ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ U → f1HomLift hMinus q = f1NegExampleSym q ∧
           f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift hPlus))) (f1OfDrop 1 (f1SkewLift (f1HomLift hMinus)))) q = f1HomLift (p9Bracket hPlus hMinus) q)) ∧
     (((∀ (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ),
         let g := p92TwoWaveMetric R t s f q; let gInv := p92TwoWaveInv R t s f q
         g * gInv = 1 ∧ g.det = 1 ∧ p92Scalar g gInv = 0 ∧
         (∀ b c : Index, p92Ricci g gInv b c = if b = p92X ∧ c = p92X then p92Half R * MvPolynomial.C (t * s) * p92EvalCoord R p92X q * p92EvalCoord R p92U f.derivative.derivative else 0) ∧
         p92Ricci (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q) = 0 ∧ p92Ricci (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q) = 0 ∧
         (∀ a' b' c' d', p92ReadMinus (p92Curv (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q)) a' b' c' d' = 0) ∧
         (∀ a b c d, p92ReadPlus (p92Curv (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q)) a b c d = 0)) ∧
       (let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2; let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
        let Hts : P92Poly P92DualRing := MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
        let gRep := p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts; let gRepInv := p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts
        p92T * p92S ≠ 0 ∧ p92SchoutenTF gA gAInv = (MvPolynomial.C (p92T * p92S) : P92Poly P92DualRing) • p92LiftTensor P92DualRing p92A5 ∧
        d5Div p92A5 = 0 ∧ (∀ phi : D5Poly, d5Hess0 phi ≠ p92A5) ∧
        (∃ hA5 : p92A5 ∈ d5SymTF (5 - 2), Submodule.Quotient.mk ⟨p92A5, hA5⟩ ≠ (0 : D5Q 5)) ∧
        d5Trace p92RepairTensor = 0 ∧ d5Div p92RepairTensor = 0 ∧ gRep * gRepInv = 1 ∧ gRep.det = 1 ∧ p92Ricci gRep gRepInv = 0 ∧ p92Scalar gRep gRepInv = 0)) ∧
      ((∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U ∧
          ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ, DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (F p - cechDiff 2 aN aS p)) ∧
       (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
          (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderPlus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (residueEncoderPlus U p)) ∧
          ∀ U' : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, CechCohomologous 2 δ₁ ρ₁ (residueEncoderPlus U) δ₂ ρ₂ (residueEncoderPlus U') → U = U') ∧
       (∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U ∧
          ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ, DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (F p - cechDiff (-6) aN aS p)) ∧
       (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
          (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderMinus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (residueEncoderMinus U p)) ∧
          ∀ U' : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, CechCohomologous (-6) δ₁ ρ₁ (residueEncoderMinus U) δ₂ ρ₂ (residueEncoderMinus U') → U = U'))) ∧
     ((∀ (ι : Type) (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt) (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
         (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Hlog : ι → ι → ℕ → F1PhasePt → ℂ),
         f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 → (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) →
         (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) → (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) →
         (∀ (N : ℕ) (i j k : ι) (a : Fin 3), let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
           let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • 1
           ∀ q ∈ O3 i j k, f1JetClassicalExp N (H_N i j) (f1JetClassicalExp N (f1JetExtendScalar N (E0 i j) (H_N j k)) (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) →
         ∀ N : ℕ, let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
           let B_N := fun u v => f1JetOfCoeffs N fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
           let B_hi := fun u v => f1JetOfCoeffs (N + 1) fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
           f1IsFiniteCoherentDescent N U O O3 O4 (fun u v => f1FiniteOverlapMap N (φ0 u v) (B_N u v)) (fun u v w => f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w)) (fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)) ∧
           (∀ i j, f1JetIsUnitary N N (O i j) (f1JetExp N (B_N i j))) ∧
           ∀ i j k, f1JetEqOn N (O3 i j k) (f1JetTrunc N (f1FiniteTripleUnit (N + 1) (φ0 i j) (B_hi i j) (B_hi j k) (B_hi i k))) (f1FiniteTripleUnit N (φ0 i j) (B_N i j) (B_N j k) (B_N i k))) ∧
      (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool) (U : ι → Set F1PhasePt)
         (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt) (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
         (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt),
         f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ →
         let B_fwd := fun i j a μ => f1OfDrop 1 (f1SkewLift (H i j a μ))
         let φ := fun i j a μ => f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
         let B_act := fun i j a μ => f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
         let E_cl := fun i j a μ => f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
         let C := fun i j k a μ => f4NegUnitZ (fun τ => f4TripleGen (φ i j τ μ 1) (φ j k τ μ 1) (φ k i τ μ 1) (B_act i j τ μ) (B_act j k τ μ) (B_act i k τ μ)) a
         (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧ f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl ∧
         ∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
           f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧ ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q) ∧
      (∀ (N : ℕ) (R_a : ℝ) (U : Set F1PhasePt) (B : ℂ → F1ZSym), 0 < R_a → U ⊆ f1ConicSector → f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U B →
         (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn U (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
         let b := fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
         (∀ t : ℂ, f1JetIsUnitary N N U (f4FiniteFundUnitAt N b t)) ∧
         ∃ X_N : F1JetSym N, (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧ f1JetInIdeal N U X_N ∧ f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧ f1JetEqOn N U (f1JetExp N X_N) (f4FiniteFundUnit N b)) ∧
      (∃ (H_an : ℂ → F1PhasePt → ℂ) (H_old : ℕ → F1PhasePt → ℂ),
         AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => H_an x.1 x.2) (Metric.ball (0 : ℂ) 2 ×ˢ f1ConicSector) ∧
         (∀ a ∈ Metric.ball (0 : ℂ) 2, f1IsHomog 1 f1ConicSector (H_an a)) ∧ (∀ r, 1 ≤ r → r ≤ 3 → AnalyticOnNhd ℂ (H_old r) f1ConicSector ∧ f1IsHomog 1 f1ConicSector (H_old r)) ∧
         let B_an := fun a => f1OfDrop 1 (f1SkewLift (H_an a)); let B_old := f1JetOfCoeffs 3 fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (H_old r))
         let W := f4FiniteEquivUnit 3 (f4FiniteFundUnit 3 fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0) B_old
         f1JetIsNormalizedUnit 3 f1ConicSector W ∧ f1JetIsUnitary 3 0 f1ConicSector W ∧ ∃ q ∈ f1ConicSector, f1JetCoeff 3 3 W (-1) q.1 q.2 ≠ 0) ∧
      (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
         (∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V → f1IsStructuredLocalAuto V ψ) →
         ∃ P_u : F1ZSym, f1ZIsFormalAnalytic 0 U P_u ∧ f1FirstUnitClass U P_u ∧ f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P_u) P_u) f1ZOne ∧ f1ZEqOn U (f1ZProd 0 0 P_u (f1ZAdjoint 0 P_u)) f1ZOne ∧
           (∀ m A, f1ZIsFormalAnalytic m U A → f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P_u A) (f1ZAdjoint 0 P_u))) ∧ (∀ G, f1ZIsFormalAnalytic 0 U G → f1FirstUnitClass U G → f1ModFNeg2 U (ψ G) G)))) ∧
    -- === ASSERTION (2): Independent projective-extension admission ↔ parallel tractor & rank-4/2 infinity forms; pre-admission defect/correction ===
    (((∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Λ O →
         I2IsAdmittedProjectiveInfinity Λ (i2OfOperator O) ∧ I2IsCompactPointObject O ∧
         (∀ Λ' : ℂ, IsCalibratedAffineObject Λ' (i2ToCalibratedAffine (i2OfOperator O)) → Λ' = Λ) ∧
         ∃ gE : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) gE ∧
           (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g' → g' =ᶠ[𝓝 (0 : Point)] gE) ∧ IsMarkedEinsteinGerm Λ gE ∧
           ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = O.e0 →
             let gAux := normalRescaledMetric gE ω; let I := normalProlongationI gAux ω
             I3IsCalibratedParallelNormalTractor Λ gAux I O.e0 O.beta0 ∧
             (∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index, normalTraceFreeHessianSchouten gAux ω x a b = 0) ∧
             (∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ) ∧ normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
             ∀ᶠ x in 𝓝 (0 : Point), normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ ∧
               i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) = i3InfinityCov (Λ / 6)) ∧
      ((∀ Λ : ℂ,
          i3InfinityCov (Λ / 6) * i3InfinityContra (Λ / 6) = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
          i3InfinityContra (Λ / 6) * i3InfinityCov (Λ / 6) = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
          2 * i3Pfaffian4 (i3InfinityCov (Λ / 6)) = -Λ / 3 ∧ i3VolumeDual4 (i3InfinityCov (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
          i3ExtInfinityCov (i3ExtLambdaP Λ) = i3InfinityCov (Λ / 6) ∧ i3ExtInfinityContra (i3ExtLambdaP Λ) = i3InfinityContra (Λ / 6) ∧
          (Λ ≠ 0 → LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6))) = ⊥ ∧ LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6))) = ⊤) ∧
          (Λ = 0 → IsCompl (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) ∧
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
          ∀ g : FullSpinGroup.Spin, (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov (Λ / 6) * i3FullSpinMatrix g⁻¹ = i3InfinityCov (Λ / 6) ∧
            i3FullSpinMatrix g * i3InfinityContra (Λ / 6) * (i3FullSpinMatrix g).transpose = i3InfinityContra (Λ / 6)) ∧
       (∀ (g inverse : MetricField) (x : Point), x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) → (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
          ∀ (a : Index) (Λ : ℂ) (v μ dμ : Point) (σ dσ ρ dρ : ℂ),
            let U := ActualSpinConnection.unprimed g inverse x a; let V := ActualSpinConnection.primed g inverse x a
            i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) (i3ExteriorSquareMap dσ (i3SolderMat dμ) dρ) (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) =
              i3ExteriorSquareMap (dσ - metricPair FixedTangent.metric v μ) (i3SolderMat (dμ + (MetricFrameConnection.frameConnection g inverse x a).mulVec μ + ((Λ / 6) * σ + ρ) • v)) (dρ - (Λ / 6) * metricPair FixedTangent.metric v μ) ∧
            i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
       (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (ω π : Fin 2 → ℂ), i3ExtTransportRHS c t ω π = -(i3SpinConnBlock c t).mulVec (i3TwistorCol ω π)) ∧
       (∀ (R : Type) [CommRing R] [Algebra ℂ R] (c : R), i3InfinityCovOver R c * i3InfinityContraOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧ 2 * i3Pfaffian4Over (i3InfinityCovOver R c) = -2 * c ∧ (i3InfinityCovOver R c).det = c ^ 2) ∧
       (Function.Injective i3FullSpinMatrix ∧ i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ i3FullSpinMatrix FullSpinGroup.central ≠ 1))) ∧
     ((∀ (Λ e0 beta0 : ℂ) (gAux : MetricField) (I : Point → Fin 6 → ℂ), I3IsCalibratedParallelNormalTractor Λ gAux I e0 beta0 →
         let σ := fun y => I y 0; let gE := normalRescaledMetric gAux (fun y => (σ y)⁻¹)
         (∀ᶠ x in 𝓝 (0 : Point), I x = normalProlongationI gAux σ x ∧ (∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0) ∧ normalProlongationLambda gAux σ x = Λ) ∧
         IsMarkedEinsteinGerm Λ gE ∧
         ∃ (ι : Type) (_ : Fintype ι) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C ∧ CalibratedAffineRecovers C gE ∧ C.e0 = e0 ∧ C.beta0 = beta0 ∧ IsCalibratedAffineProjectiveExt C) ∧
      (∀ (Λ : ℂ) (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ) (gE : MetricField),
         IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ → CalibratedAffineRecovers C₁ gE → CalibratedAffineRecovers C₂ gE →
         (∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h ∧ h.base =ᶠ[𝓝 0] id) ∧
         (∃ hInv : CalibratedAffineHom κ ι, IsCalibratedAffineComparison C₂ C₁ hInv ∧ hInv.base =ᶠ[𝓝 0] id) ∧
         (let u := C₂.e0 / C₁.e0; u ≠ 0 ∧ C₂.beta0 * u ^ 2 = C₁.beta0)) ∧
      (∀ (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point), (∀ a b : Index, g x a b = g x b a) → (g x).det ≠ 0 →
         ((∀ v : Point, metricPair (g x) v v = 0 → normalTractorD g I x v = 0) ↔ ∀ v : Point, normalTractorD g I x v = 0)) ∧
      ((∀ C : ℂ, i3FlatTestDensity C 0 = 1 ∧ (∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0) ∧ (∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C) ∧
          I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 ∧
          IsMarkedEinsteinGerm (12 * C) (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹))) ∧
       (∀ C₁ C₂ : ℂ, C₁ ≠ C₂ → i3FlatTestDensity C₁ 0 = i3FlatTestDensity C₂ 0 ∧ fderiv ℂ (i3FlatTestDensity C₁) 0 = fderiv ℂ (i3FlatTestDensity C₂) 0 ∧
          normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₁) 0 ≠ normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₂) 0)) ∧
      (∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' → ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
         IsIndependentOperatorObjectV2 Λ O₂ → CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ → IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
         ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point), IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
           ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧ ∀ (ι α β : Type) [Fintype α] [Fintype β] (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
             IsIndependentOperatorObjectV2 Λ O₁ → CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ → ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
             ∀ (comp : OpPhysicalComparison ι κ) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
               (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => 0) rs) (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => comp.affHom.base 0) rt),
               IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                 IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
                 IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
                 (i3FullSpinMatrix comp.spin⁻¹).transpose * i3InfinityCov (Λ / 6) * i3FullSpinMatrix comp.spin⁻¹ = i3InfinityCov (Λ / 6)) ∧
      (∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ) (c₁ c₂ : OpPhysicalComparison ι κ) (P_u : ι → κ → F1ZSym),
         OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P_u →
           CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) c₁.affHom c₂.affHom ∧ c₁.spin = c₂.spin ∧ i3FullSpinMatrix c₁.spin = i3FullSpinMatrix c₂.spin ∧
           ∃ W_op : ι → κ → Set F1PhasePt, SkyCoversOp O₁ O₂ c₁ c₂ W_op ∧
             (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧ W_op i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j) ∧
             ∀ (i : ι) (j : κ) (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O₁.UOp i → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
               MapsTo (opCompPhaseMap O₁ c₁.affHom i j) V_tgt V_src → MapsTo (opCompPhaseMap O₁ c₂.affHom i j) V_tgt V_src →
               ∀ A : F1ZSym, f1ZIsAnalytic 0 V_src A → f1FirstUnitClass V_tgt (c₁.kOp i j A) → f1ModFNeg2 V_tgt (c₂.kOp i j A) (c₁.kOp i j A) ∧ ∀ q ∈ V_tgt, f1UnitLog (c₂.kOp i j A) q = f1UnitLog (c₁.kOp i j A) q)) ∧
     ((∀ {k : ℕ} (P₀ : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
         HasNonCircularSec5TrialStageAt P₀ a E N p →
         let C := E.trial N p; let R := E.trialReadout N p; let R' := strictTrialRebundle C R; let L := R'.lift
         (∀ (ε : ℂ) (i j : K5Chart) (z : P9Pt), h5TrialPointMap L ε i j = ft4PolyTransition C.point ε i j ∧
           finiteSourceOpticalMatrix L ε i j z = !![1, 0; 0, strictContactMultiplier C ε i j z] * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z ∧
           (finiteSourceState L ε i z 0 ≠ 0 → finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0 →
            let phi := h5TrialPointMap L ε i j; let si := h5TrialState L ε j; let sj := h5TrialState L ε i; let B := finiteSourceOpticalMatrix L ε i j; let T := p57Adapt phi si sj B z
            pI1TrialDefect phi si sj B z = finiteSourceOpticalDefect L ε i j z ∧ pI1AdaptedDefect phi si sj B z = ![1 - T 0 0, -T 1 0] ∧
            (finiteSourceOpticalDefect L ε i j z = 0 ↔ pI1AdaptedDefect phi si sj B z = 0) ∧
            ∀ c : ℂˣ, (B z).det = (c : ℂ) → (finiteSourceOpticalDefect L ε i j z = 0 ↔ IsPI1CalibratedAffineReduction phi si sj B (fun _ => c) z))) ∧
         (∀ i j, ∀ z ∈ C.overlap i j,
           (∀ᶠ ε in 𝓝 (0 : ℂ), let u := finiteSourceState L ε j (ft4PolyTransition C.point ε i j z); let τ := h5TrialTargetClock C R ε i j z
             deriv τ 0 = (u 0)⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * u 1 * (u 0)⁻¹ ^ 3) ∧
           ∀ b : Fin 2, jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
             (-1 / 2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N + 1) = trialActualDefectAtOrder N R' i j z b) ∧
         HasH5D9ExecutedStage P₀ a E N p ∧
         ∃ r : ℝ, 1 < r ∧
           (∀ m, h5TrialClockCochain C R r m = trialActualDefectCochain N R' m ∧ h5TrialClockCochain C R r m = h5D9Cochain C R r m) ∧
           (∀ n : ℕ, let m := n + 2; ∃ (hr : WKernelZ1 r m (h5TrialClockCochain C R r m)) (E_iso : WWeightedH1 r m ≃ₗ[ℂ] D5Q m),
             (∀ (r₀ : wKernelCocycles r m) (A : d5SymTF n) (u : WChart0), WConnects r m r₀ A.1 u → E_iso (Submodule.Quotient.mk r₀) = Submodule.Quotient.mk A) ∧
             E_iso (Submodule.Quotient.mk (⟨h5TrialClockCochain C R r m, hr⟩ : wKernelCocycles r m)) = (E.stage (N + 1) p).opticalClass m) ∧
           H5D9CorrectionAt P₀ a E N p r (h5TrialClockCochain C R r)) ∧
      ((∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (c : Zj → Rˣ) (z : Zj),
          (B z).det = (c z : R) → (pI1TrialDefect phi si sj B z = 0 ↔ IsPI1CalibratedAffineReduction phi si sj B c z)) ∧
       (∀ (R Zi Zj Zk : Type) [CommRing R] (phi : Zj → Zi) (psi : Zk → Zj) (si : Zi → P57State R) (sj : Zj → P57State R) (sk : Zk → P57State R)
          (Bij : Zj → P57Matrix R) (Bjk Bik : Zk → P57Matrix R) (cij : Zj → Rˣ) (cjk : Zk → Rˣ) (z : Zk),
          let w := psi z; let cik : Zk → Rˣ := fun u => cij (psi u) * cjk u
          Bik z = Bij w * Bjk z → pI1TrialDefect phi si sj Bij w = 0 → pI1TrialDefect psi sj sk Bjk z = 0 → (Bij w).det = (cij w : R) → (Bjk z).det = (cjk z : R) →
          IsPI1CalibratedAffineReduction (phi ∘ psi) si sk Bik cik z ∧
          pI1AffineShift (phi ∘ psi) si sk Bik cik z = pI1AffineShift phi si sj Bij cij w + (↑(cij w)⁻¹ : R) * pI1AffineShift psi sj sk Bjk cjk z) ∧
       (∀ (R : Type) [CommRing R] (u0 : Rˣ) (n : R), IsNilpotent n → IsUnit ((u0 : R) + n)) ∧
       (∃ B : Unit → P57Matrix P92DualRing, let s0 : Unit → P57State P92DualRing := fun _ => (1, 0)
          (B ()).det = 1 ∧ B () = (1 : P57Matrix P92DualRing) + !![0, 0; p92T * p92S, 0] ∧ pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧ ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => 1) ())) ∧
      ((∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b → p9Bracket f g ∈ k5Ideal U (a + b - 1)) ∧
       (∀ (m : ℕ), 2 ≤ m → ∀ (h : D5C m) (i j : K5Chart) (U : Set P9Pt), IsOpen U → AnalyticOnNhd ℂ (P.liftCorrection m h i j) U → P.liftCorrection m h i j ∈ k5Ideal U (m + 1)) ∧
       (∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
          ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
            (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) → (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
            (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) → (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
            ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ → (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈ k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
            ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈ k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)) ∧
       (∀ {N : ℕ} {P₀ : GenerationPresentation} (trial_d : GenerationStage (N + 1)) {r_pt r_dir ρ₀ R : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout),
          IsGenerationPresentation P₀ → FT14LightStageGraphHyp P₀ trial_d r_pt r_dir ρ₀ → (∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i)) →
          FT14LightStageDensityHyp trial_d r_pt d_trial → (∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1) →
          FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read →
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index, jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0) →
          1 < R → (∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial_d.chart i) →
          let T_strict := strictTrialRebundle trial_d T_read; let g_trial := T_read.lift.rawMetric
          HasNonCircularTrialOpticalClass R trial_d T_read ∧
          ∀ n : ℕ, let m := n + 2; let r_m := trialActualDefectCochain N T_strict m; let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
            ∃ (hr : WKernelZ1 R m r_m) (E_iso : WWeightedH1 R m ≃ₗ[ℂ] D5Q m),
              let cls : D5Q m := E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))
              cls = Submodule.Quotient.mk A_m ∧ d5SymbolD m cls = 0 ∧
              ∀ Z : D5W m, d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧ d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
                (∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z → c = -d5L m cls + d5Iota m Z))))) ∧
    -- === ASSERTION (3): Physical point recognition, Prop H.3 4D moving 3-edge family, null Segre quadric, D.1 cohomology ===
    (((∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Lam O →
         I2IsCompactPointObject O ∧
         (∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
           ∀ x ∈ W₀, ∀ (Rcal : H1GradedRootCalibrationV1 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
             x ∈ Rcal.base → (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0, u 1)) (I a)) →
             (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
             (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0, u 1), (1 : ℂ)) ∈ O.modDom x (I a)) → ∀ R : ℝ, 1 < R →
             ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)) (U X Parent : Fin 3 → Set F1PhasePt)
               (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
               (F FInv : Fin 3 → OpModSec → OpModSec) (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
               (frame : Fin 3 → MPt × H3ModQ → ℂ) (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
               (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q) (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
               (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ) (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
               (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
               let ψ := fun a b t μ => (Clock a).L t μ ∘ ((Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv) ∘ (Clock b).K t μ
               let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t, μ, q))
               let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
               let raw := fun a b t μ d f => g2TangentEvol (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ))) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) (opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))) t
               let oldAngle := fun a z v => p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
               let root := fun a b z q => let w := (G a).U (z, q); O.rootTrans (I a) (I b) z β.1 β.2 (w 0, w 1) * frame b (z, ((G b).point z w).2.1) / frame a (z, q)
               let τ := fun a b t μ d f => g1ModSmul (root a b (x + t • μ) (((G a).point (x + t • μ) u).2.1) / g3LeadingCoeff (raw a b t μ 0) (((G a).point (x + t • μ) u).2.1, 1)) (raw a b t μ d f)
               IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
               (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a) ∧ IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ h4ReferenceSkyPhaseV1 0 1 ∈ U a ∧
                 IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧ 0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ h4ReferenceSkyPhaseV1 0 1 ∈ Nphase a ∧
                 Nphase a ⊆ Parent a ∧ Nphase a ⊆ U a ∧ g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
               Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧ IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
               (∀ a, let χstd := fun q : H3ModQ => let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
                 let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
                 IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧ IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧ OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
                 h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧ h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                 (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧ (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
               (∀ a b : Fin 3, a < b → IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
                 ∀ μ ∈ Ω, g2IsTangentConeFlow (Metric.ball (0 : ℂ) r) (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b) (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ))) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ)) ∧
               ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω, let z := x + t • μ
                 z ∈ Rcal.base ∧
                 (∀ a, ((G a).point z u).2.1 ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                   ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧ frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) * (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
                 f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
                 (∀ m P_sym, f1ZIsAnalytic m (Nphase 2) P_sym → f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P_sym)) (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P_sym)) (f1ZAdjoint 0 (C t μ)))) ∧
                 (∀ a b : Fin 3, a < b → (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧ g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                   (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter b)) f → g1ModIsAnalytic d (g1ConeDom (Vouter a)) (τ a b t μ d f)) ∧
                   ∀ m d P_sym f, f1ZIsAnalytic m (Nphase b) P_sym → g1ModIsAnalytic d (g1ConeDom (Vouter b)) f →
                     g1ModEqOn (g1ConeDom (Vouter a)) (τ a b t μ (m + d) (g1Act m P_sym f)) (g1Act m (ψ a b t μ P_sym) (τ a b t μ d f))) ∧
                 ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f → g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f)) (g3ActDeg0 (C t μ) (τ 0 2 t μ d f)))) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (D_t : Set ℂ) (K_param : Set E) (W_op : Set F1PhasePt) (W_mod : Set G1ModPt) (m : ℤ)
         (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm) (ι : Type) (Ω_chart : ι → Set E),
         IsOpen D_t → IsCompact K_param → IsOpen W_op → f1IsConic W_op → IsOpen W_mod → (∀ α : ι, IsOpen (Ω_chart α)) → K_param ⊆ ⋃ α : ι, Ω_chart α →
         (∀ α : ι, f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧ (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
           (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
           (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
           (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
             (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧ (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
           (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) →
         ∃ s : Finset ι, let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
           IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧
           (∀ (Kt : Set ℂ) (KW : Set F1PhasePt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_op → ∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (F_op x)) M A) ∧
           (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op → h5JetEq N p (fun z => F_op z.1 d z.2.1 z.2.2) (fun z => G_op z.1 d z.2.1 z.2.2) ∧
             ∀ n ≤ N, iteratedFDeriv ℂ n (fun z => F_op z.1 d z.2.1 z.2.2) p = iteratedFDeriv ℂ n (fun z => G_op z.1 d z.2.1 z.2.2) p ∧ iteratedFDeriv ℝ n (fun z => F_op z.1 d z.2.1 z.2.2) p = iteratedFDeriv ℝ n (fun z => G_op z.1 d z.2.1 z.2.2) p) ∧
           (∀ (Kt : Set ℂ) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod → ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧
           (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod → h5JetEq N p (fun z => F_mod z.1 r z.2.1 z.2.2) (fun z => G_mod z.1 r z.2.1 z.2.2) ∧
             ∀ n ≤ N, iteratedFDeriv ℂ n (fun z => F_mod z.1 r z.2.1 z.2.2) p = iteratedFDeriv ℂ n (fun z => G_mod z.1 r z.2.1 z.2.2) p ∧ iteratedFDeriv ℝ n (fun z => F_mod z.1 r z.2.1 z.2.2) p = iteratedFDeriv ℝ n (fun z => G_mod z.1 r z.2.1 z.2.2) p))) ∧
     ((∀ {ι : Type} (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
         (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧ (∃ eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0, ∀ v, (eL v).val = pol.contactValue v) ∧
         ∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
           let q := fun y => atlasCoord seed.phi (seed.sky a b y) A; let d := (fderiv ℂ q z).toLinearMap; let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
           Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
           (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
           (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ pol.contactValue v a b z A = 0 ∧ ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ∧
           ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧ (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
             ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ), ∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t, identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
      (∀ (d : ℕ) (R : ℝ) (S₀ : Set (Fin (4 + d) → ℂ)) (f : (Fin (4 + d) → ℂ) → P1P1Chart → ℂ × ℂ → (Fin d → ℂ)),
         1 < R → IsOpen S₀ → (∀ z ∈ S₀, ∀ k : Fin d, IsP1P1Cochain0 R (fun σ p => f z σ p k) ∧ IsP1P1Cocycle0 0 0 R (fun σ p => f z σ p k)) →
         let π := fun z => f z (false, false) (0, 0)
         (∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f z σ p = π z) ∧ ∀ σ₀ : P1P1Chart, ∀ p₀ ∈ p1p1ChartDomain R, AnalyticOnNhd ℂ (fun z => f z σ₀ p₀) S₀ → AnalyticOnNhd ℂ π S₀) ∧
      (∀ {F Y_tot : Type} (d : ℕ) (S₀ : Set (Fin (4 + d) → ℂ)) (p : F → (Fin (4 + d) → ℂ)) (e : F → Y_tot) (b : Y_tot → (Fin d → ℂ)) (s : (Fin (4 + d) → ℂ) → F),
         IsOpen S₀ → (0 : Fin (4 + d) → ℂ) ∈ S₀ → (∀ z ∈ S₀, p (s z) = z) → (∀ w₁ w₂ : F, p w₁ ∈ S₀ → p w₁ = p w₂ → b (e w₁) = b (e w₂)) →
         b (e (s 0)) = 0 → AnalyticOnNhd ℂ (fun z => b (e (s z))) S₀ → Function.Surjective (fderiv ℂ (fun z => b (e (s z))) 0) →
         ∃ (π : (Fin (4 + d) → ℂ) → (Fin d → ℂ)) (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (U_tot : Set (Fin (4 + d) → ℂ))
           (Ψ : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ)) (ΨInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
           AnalyticOnNhd ℂ π S₀ ∧ (∀ w : F, p w ∈ S₀ → b (e w) = π (p w)) ∧ IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧
           IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧ U_tot ⊆ S₀ ∧ AnalyticOnNhd ℂ Ψ U_S ∧ AnalyticOnNhd ℂ ΨInv U_tot ∧
           (∀ xb ∈ U_S, Ψ xb ∈ U_tot ∧ ΨInv (Ψ xb) = xb ∧ π (Ψ xb) = xb.2) ∧ (∀ z ∈ U_tot, ΨInv z ∈ U_S ∧ Ψ (ΨInv z) = z)) ∧
      ((∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d), 1 < R' → R' < R → IsH3TotalNormalExt d R ET →
          (∀ b : Fin d → ℂ, ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
          (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ), IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
            ∀ c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
              ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
          (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w → ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
          (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ) (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w → IsH3TotalNormalSection d R ET v1' v2' v3' w' →
            (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
            (∃! c : Fin 4 → ℂ, let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
              ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
            ((∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) → ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p)) ∧
          (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw → IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
       (∀ (d : ℕ) (rho zeta : ℂ), (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧ (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔ ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
          (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧ ∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔ ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0)))) ∧
      (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
         rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det → let evalGrid := fun xb : (Fin 4 → ℂ) × (Fin d → ℂ) => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
         AnalyticAt ℂ evalGrid (0, 0) → HasFDerivAt (fun x : Fin 4 → ℂ => evalGrid (x, 0)) (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
         ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)), c₁ 0 = (0, 0) → c₂ 0 = (0, 0) → ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
           (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) → c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂)) ∧
     (((∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ, f1IsConeLocalSystem g → ∃ h, f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h) ∧
       (∀ (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ) (h : F1ConeCoverIdx → F1QuadricPt → ℂ),
          q₀ ∈ f1SkyConeSlitDom I₀ → f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h → f1PreservesConeFrame I₀ q₀ v₀ h → ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h I x = 1) ∧
       ¬ f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle (-1))) ∧
      ((∀ (V : Set G1Q) (rZ rTheta : ℝ) (T : G1ModForm → G1ModForm), IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
          g3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id T → ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d (g1ConeDom V) f → g1ModEqOn (g1ConeDom V) (T f) (g1ModSmul c f)) ∧
       (∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym) (τij τjk τik : G1ModForm → G1ModForm), let U := g1Tube Set.univ 1 1; let W := g1ConeDom Set.univ
          f1ZIsAnalytic 0 U C ∧ f1FirstUnitClass U C ∧ f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
          (∀ m P_sym, f1ZIsAnalytic m U P_sym → f1ZEqOn U (φij (φjk P_sym)) (f1ZProd m 0 (f1ZProd 0 m C (φik P_sym)) (f1ZAdjoint 0 C))) ∧
          g3Semi U W W φij τij ∧ g3Semi U W W φjk τjk ∧ g3Semi U W W φik τik ∧ g3SatisfiesTripleEq W W C τij τjk τik ∧
          ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧ (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧ τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1) ∧
       (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S), IsOpen S →
          (∀ g, g4IsRelConeLocalSystem S g → ∃ h, g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem h) ∧
          ∀ (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ),
            g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ → g4IsWholeParamFrame S I_σ σ v₁ → g4IsWholeParamFrame S I_σ σ v₂ → (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, I_σ s' = I_σ s) →
            (∃ h, g4IsRelConeLocalSystemIso S g₁ g₂ h ∧ g4PreservesWholeFrame S I_σ σ v₁ v₂ h) ∧
            ∀ h₁ h₂, g4IsRelConeLocalSystemIso S g₁ g₂ h₁ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₁ → g4IsRelConeLocalSystemIso S g₁ g₂ h₂ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₂ →
              ∀ s ∈ S, ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h₁ s I x = h₂ s I x) ∧
       (∃ h : ℂ → F1ConeCoverIdx → F1QuadricPt → ℂ, g4IsRelConeLocalSystemIso Set.univ g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem h ∧
          g4PreservesSinglePointFrame (0 : ℂ) ((false, false), false) f1CalibratedConePt 1 h ∧ h 1 ((false, false), false) f1CalibratedConePt ≠ 1))) ∧
     (
      -- (1) Ring isomorphism `A ≃+* H.ArtinQuotientSections A J isOpen_univ`
      (∀ {ι I X A : Type} [TopologicalSpace X]
          [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
          (seed : RawCentralContactSeed ι)
          (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
          (P : D1AdaptedGraphCharts H Q),
          D1RawSkyAdaptedComparison seed P →
          ∀ (residue : A →ₐ[ℂ] ℂ),
            IsNilpotent (RingHom.ker residue.toRingHom) →
            ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
              D1EmbeddedSkyArtinDeform H P residue J →
              ∃ e : A ≃+* H.ArtinQuotientSections A J isOpen_univ,
                ∀ (a : A) (x : (Set.univ : Set X)),
                  (e a).val x = Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1))) ∧
      -- (2) Unique functorial constant Artin passive vector for global holomorphic functions on `X`
      (∀ {ι I X : Type} [TopologicalSpace X]
          (seed : RawCentralContactSeed ι)
          (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
          (P : D1AdaptedGraphCharts H Q),
          D1RawSkyAdaptedComparison seed P →
          ∀ (d : ℕ) (b : Fin d → H.Representatives Set.univ),
            (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                (residue : A →ₐ[ℂ] ℂ),
                IsNilpotent (RingHom.ker residue.toRingHom) →
                ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
                  D1EmbeddedSkyArtinDeform H P residue J →
                  ∃! bA : Fin d → A,
                    ∀ (k : Fin d) (x : X),
                      Ideal.Quotient.mk (J x)
                          ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                        Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) ∧
            (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                (residue : A →ₐ[ℂ] ℂ),
                IsNilpotent (RingHom.ker residue.toRingHom) →
                ∀ (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (bA : Fin d → A),
                  D1EmbeddedSkyArtinDeform H P residue J →
                  (∀ (k : Fin d) (x : X),
                    Ideal.Quotient.mk (J x)
                        ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                      Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                  ∀ (k : Fin d) (x : X), x ∈ Q → residue (bA k) = (b k).val x) ∧
            (∀ (A A' : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
                [CommRing A'] [Algebra ℂ A'] [Module.Finite ℂ A']
                (residue : A →ₐ[ℂ] ℂ) (reduce : A' →ₐ[ℂ] A),
                IsNilpotent (RingHom.ker residue.toRingHom) →
                IsNilpotent (RingHom.ker (residue.comp reduce).toRingHom) →
                ∀ (J₀ : ∀ x : X, Ideal (H.ArtinStalk A x))
                  (J₁ : ∀ x : X, Ideal (H.ArtinStalk A' x))
                  (bA : Fin d → A) (bA' : Fin d → A'),
                  D1EmbeddedSkyArtinDeform H P residue J₀ →
                  D1EmbeddedSkyArtinDeform H P (residue.comp reduce) J₁ →
                  D1ArtinDeformBaseChange H reduce J₁ = J₀ →
                  (∀ (k : Fin d) (x : X),
                    Ideal.Quotient.mk (J₀ x)
                        ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                      Ideal.Quotient.mk (J₀ x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                  (∀ (k : Fin d) (x : X),
                    Ideal.Quotient.mk (J₁ x)
                        ((1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) =
                      Ideal.Quotient.mk (J₁ x) (bA' k ⊗ₜ[ℂ] (1 : H.Stalk x))) →
                  ∀ k : Fin d, reduce (bA' k) = bA k)))) ∧
    -- === ASSERTION (4): Two-sided actual inverses 𝒟_op 𝒮_op = 1 & 𝒮_op 𝒟_op ≃ 1, physical/full-spin Hom,
    --     complete curvature records, all Weyl types, Λ = 0, bounded families/jets, conditioned diagrams,
    --     coupled Lorentz real-structure equivalence & global existence lift, and Theorem 6.3 representatives ===
    (-- (4a) Single-(P, pick) two-sided inverses, Thm 6.3 convergent stored representatives, diagrams, real/chiral & spin-frame lift
     (HasSinglePRoundTrip P ∧ HasSinglePConditionedDiagramCommonDomain P ∧ HasSinglePLorentzRealFamilyCommonDomain P ∧ HasSinglePChiralAxisFamilyAlignment P ∧
      (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a), HasSameRootedOriginalUnit P pick a ha) ∧
      (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a), HasSameRootedOriginalUnit P pick (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha)) ∧
      HasSameRootedIndependentCounit P pick ∧ HasSameRootedRetainedIndependentCounit P pick ∧
      (∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι} (G : H1FixedGeometricRootV1 Λ Q),
        ∃ (A : H1FixedAngularSymbolCalibrationV1 Λ Q) (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1, 1))
          (α : Type) (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
          (∀ i q (h : (q, (1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧ (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
          (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)) ∧
          (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p), ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
          R.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame 0 ∧
          (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
            let read := h1GermAngularReadV1 (R.line c) s hs p hp v; let v₁ := anchor (R.index c) p hp.2 v
            read = A.read (R.index c) p.1 v₁ ∧ (R.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) * read ^ 2 = h1FixedSymbolRelativeSquareV1 A (R.index c) p.1 v₁ ∧ (R.line c).frame.baseFrame s = A.baseFrame (R.index c)) ∧
          (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) → z ∈ f1SkyConeSlitDom I → ∀ hs : (0 : MPt) ∈ R.X c,
            let p := h1RootOpMarkV1 I z; ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
              h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v = A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) * h1ProjectiveFlatReadV1 (R.flat 0) I z) ∧
          HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R) ∧
      ((∀ {k : ℕ} {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {F_norm : FiniteGenerationNormalization k}, IsFullFiniteSourceNormalizationV2 P a E F_norm →
          ∀ N p, p ∈ F_norm.nearby → ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow), IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F_norm.domain N p) L A (E.readout N p) →
            ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix), 0 < rSpin ∧ rSpin ≤ A.chartRadius ∧ IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
              ∀ r : ℝ, 0 < r → r ≤ rSpin → RayTupleEqOnDomain r (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε) (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε) r A.timeRadius)
                (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε) (A.frame ε) (A.geodesic ε) (A.parallelTractor ε) r A.timeRadius)) ∧
       (∀ {k : ℕ} {a : GenerationInput k} {Tb Tin : ℝ} {W : CartanGenerationWitness k}, IsGenerationInput a → IsProp61AnalyticWitness P a Tb Tin W →
          ∀ K : Set (GenerationParam k), IsCompact K → K ⊆ a.base →
            ∃ (Ω : Set (GenerationParam k × ℂ)) (rSpin : ℝ) (Sp Sm : (GenerationParam k × ℂ) × Point → SpinConnectionAlgebra.SpinMatrix),
              IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧ Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧ 0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
              (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧ (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
              ∀ p ε, (p, ε) ∈ Ω → IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
                ∀ r : ℝ, 0 < r → r ≤ rSpin → RayTupleEqOnDomain r (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (spinInducedFrame (W.metric p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x))) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
                  (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)) ∧
       (∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix) (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (rSpin r T : ℝ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart),
          IsInitializedRadialSpinFrameOn g rSpin F Sp Sm → 0 < r → r ≤ rSpin → let physSpin := generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T; let physF := generationRayTupleWithFrame P Λ g F γ A r T
          IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) → (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval Y true x ∈ Metric.ball (0 : MPt) r) →
          (IsLaunchChartNormalization P D Y physSpin normalized ↔ IsLaunchChartNormalization P D Y physF normalized) ∧
          (IsPushedForwardSkies D Y physSpin normalized ↔ IsPushedForwardSkies D Y physF normalized) ∧
          (IsConjugateNormalizedOverlaps D Y physSpin normalized ↔ IsConjugateNormalizedOverlaps D Y physF normalized)))) ∧
     -- (4b) Relative bounded families, complete holomorphic curvature records, prescribed-root sheaf lift, all Weyl types & Λ = 0
     ((∀ {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
         (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C) (L : GenerationParam k → ℂ → ℂ)
         (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) (sites : Set (H1PassivePointV1 k)) (R : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites),
         let B := R.param; let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
         let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2; let Qh := h1CanonicalHomogeneousSkyV1 O
         ∃ P_open : Set (H1PassivePointV1 k), IsOpen P_open ∧ R.base.pointCore ⊆ P_open ∧ P_open ⊆ R.skyParent ∧ H1RelativeContactSkyCoordinatesV1 B P_open Cf Qh ∧
           ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ) (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
             let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x)); let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
             IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P_open ∧
             (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧ (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧ AnalyticOnNhd ℂ Λ Ω ∧
             (∀ s ∈ Ω, G (s, 0) = FixedTangent.metric ∧ CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧ IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧ ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g → (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
             0 < Cbd ∧ 0 < R₀ ∧ (∀ t ∈ Ω, ∀ n : ℕ, residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧ residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
             (∀ n a' j : ℕ, AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧ AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
             (∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k), let T := e ⁻¹' Ω
               IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧ IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
               ∃ δ ρ : ℝ, IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧ IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
                 ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p) (residueEncoderPlus (Up (e t)) p) ∧ HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p) (residueEncoderMinus (Um (e t)) p)) ∧
             ∀ u ∈ K, (u, (0 : MPt)) ∈ R.base.pointCore ∧ IsIndependentOperatorObjectV2 (Λ u) (O u.1 u.2) ∧ normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = Λ u ∧
               ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0, h4EndpointKeepsRootAtlasV1 R.base.rootAtlas (u, 0) K_ep ∧
                 let R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2) (fun _ => 0) :=
                   { index := K_ep.atlas.index, X := K_ep.atlas.X, V := K_ep.atlas.V, open_base := K_ep.atlas.open_base, open_angle := K_ep.atlas.open_angle, standard := K_ep.atlas.standard, line := K_ep.atlas.line, lift := K_ep.atlas.lift, flat := K_ep.atlas.flat, flat_iso := K_ep.atlas.flat_iso, square := K_ep.atlas.square, angular := K_ep.atlas.angular }
                 HasSameRootedIndependentCounitAt P pick (Λ u) (O u.1 u.2) (fun _ => 0) R_old ∧
                 ∀ g : MetricField, CalibratedAffineRecovers (Cf u) g → (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g ∧ germPlusRecord (Λ u) g = Up u ∧ germMinusRecord (Λ u) g = Um u ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ u) ∧
      (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] {P_site : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt} {K : ι → Set (B × H3ModQ)}
         (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P_site O x K),
         ∃ (anchor : ∀ (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 → H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1)) (α : Type) (finite : Fintype α), letI := finite
           ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i)) (rootCore : α → Set (B × H3ModQ)),
             (∀ s i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 (O s) (x s) i p), ∃ h : (p.1, (1 : ℂ)) ∈ v.W, anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
             (∀ c, A.X c ⊆ P_site ∧ IsCompact (rootCore c) ∧ rootCore c ⊆ K (A.index c) ∩ (A.X c ×ˢ A.V c)) ∧ (∀ i p, p ∈ K i → ∃ c, A.index c = i ∧ p ∈ rootCore c) ∧
             g4IsRelConeLocalSystemIso P_site (fun s => (O s).coneLocSys (x s)) g4TrivialRelConeLocalSystem A.flat ∧ (∀ s ∈ P_site, A.flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s)) ∧
             (∀ c s (hs : s ∈ A.X c) p (hp : p ∈ h1SymbolCone (A.V c)) (v : H1RootGermRepV1 (O s) (x s) (A.index c) p),
               h1GermAngularReadV1 (A.line c) s hs p hp (Quot.mk _ v) = χ.symbol s (A.index c) p.1 v.rep.val ∧
               (A.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) = (χ.square s (A.index c) (h1ProjectiveAngleV1 p) : ℂ) ∧
               (A.line c).frame.baseFrame s = (O s).baseCanonFactor χ.baseChart (A.index c) (x s) * (χ.baseCoordinate s : ℂ)) ∧
             ∀ (s₀ : B) (Λ : ℂ), s₀ ∈ P_site → x s₀ = 0 → IsIndependentOperatorObjectV2 Λ (O s₀) →
               (∀ (a b : Bool) (q : ℂ × ℂ), ∃ i : ι, let τ := (O s₀).modPatch i; (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧ let w := p1p1Coord (a, b) τ q; (s₀, (![w.1, w.2] : H3ModQ)) ∈ K i) →
               ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O s₀) (fun _ => (0 : MPt)),
                 (∀ c, R_old.index c = A.index c ∧ ((0 : MPt) ∈ R_old.X c ↔ s₀ ∈ A.X c) ∧ R_old.V c = A.V c ∧ R_old.standard c 0 = A.standard c s₀) ∧ R_old.flat 0 = A.flat s₀ ∧ HasSameRootedIndependentCounitAt P pick Λ (O s₀) (fun _ => 0) R_old) ∧
      ((∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a), let a₀ := singleGenerationInput Λ a; let ha₀ := sameRootedSingleInput Λ a ha
          ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v), let out := pick.operator a₀ ha₀ u v 0 h0
            IsIndependentOperatorObjectV2 Λ out.tuple ∧ IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧
            ∃ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm Λ g ∧ normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
              germPlusRecord Λ g = generationPlus a ∧ germMinusRecord Λ g = generationMinus a ∧ ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') → OriginalInputEquiv (germInput Λ g δ' ρ') a) ∧
       (∀ (Λ : ℂ) (U₀ : Spinor.FreePlus ℂ 0) (V₀ : Spinor.FreeMinus ℂ 0),
          (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germPlusRecord Λ h 0 = U₀ ∧ (∀ r : ℕ, germPlusRecord Λ h (r + 1) = 0) ∧ IsPurePositiveChiralRecord Λ h ∧ IsSelfDualWeylOn Λ h ρ E ∧ IsPurePositiveInput (germInput Λ h δ ρ_in) ∧
            (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧ RealizesVia P pick Λ h δ ρ_in) ∧
          (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germMinusRecord Λ h 0 = V₀ ∧ (∀ r : ℕ, germMinusRecord Λ h (r + 1) = 0) ∧ IsPureNegativeChiralRecord Λ h ∧ IsAntiSelfDualWeylOn Λ h ρ E ∧ IsPureNegativeInput (germInput Λ h δ ρ_in) ∧
            (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧ RealizesVia P pick Λ h δ ρ_in) ∧
          (∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (δ ρ_in : ℝ), IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
            germPlusRecord Λ h 0 = U₀ ∧ germMinusRecord Λ h 0 = V₀ ∧
            (∀ A B C D : SpinIndex, positiveWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount ![A, B, C, D]) 0 U₀) ∧
            (∀ A B C D : SpinIndex, negativeWeylSpinor Λ h E 0 A B C D = Spinor.mixedComponent ℂ 0 4 0 (Spinor.onesCount ![A, B, C, D]) V₀) ∧ RealizesVia P pick Λ h δ ρ_in)) ∧
       (∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput 0 flatMetricField δ ρ_in)),
          IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ_in) ∧
          let a₀ := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ_in)
          let ha₀ := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ_in) ha
          ∃ (u : SameSourceAnalyticRequest P a₀) (v : SameSourceOverlapRequest u.Tc) (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
            let out := pick.operator a₀ ha₀ u v 0 h0
            IsIndependentOperatorObjectV2 0 out.tuple ∧
            ∃ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧ IsMarkedEinsteinGerm 0 g ∧
              normalProlongationLambda g (fun _ => 1) 0 = 0 ∧ IsPurePositiveChiralRecord 0 g ∧ IsPureNegativeChiralRecord 0 g ∧
              FixedMarkIsometric g flatMetricField ∧ FixedMarkIsometric flatMetricField g))) ∧
     -- (4c) Physical point/full-spin Hom faithfulness, rooted assembly, unitary intertwiner/uniqueness, C0-anchored central Spin, and full H.4 Card 1D2b (common-refinement descent, moving full-spin lift, `QRootedOpRef ≃ QCalAff`, composition + `CalibratedAffinePhysicalArrowGermEq` + associativity/units, universal `Q(C)` & `Φ_op`)
     ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
         {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
         {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
         {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => 0) rs} {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt},
         IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
         h4c2cHasOperatorOverlapUnits O1 O2 h k TOp → h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
         (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧ f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧ hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x)) →
         ∀ M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct, IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi ⟨h, A, k, TOp, Classical.choose (Classical.choose_spec M)⟩ Cs Ct) ∧
      (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
         {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {c1 c2 : OpPhysicalComparison ι κ}
         {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
         (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
         (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
         (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
         IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
         OpPhysicalHomEquivV2 O1 O2 c1 c1 ∧ (OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
         (∀ (c3 : OpPhysicalComparison ι κ) (Ct3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c3.affHom.base 0) rt),
           IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c3 Cs Ct3 → OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c3 → OpPhysicalHomEquivV2 O1 O2 c1 c3) ∧
         (CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin) →
          ∃ (W_op : ι → κ → Set F1PhasePt) (P_u : ι → κ → F1ZSym), SkyCoversOp O1 O2 c1 c2 W_op ∧
            (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧ W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
              f1ZIsAnalytic 0 (W_op i j) (P_u i j) ∧ f1FirstUnitClass (W_op i j) (P_u i j) ∧ f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P_u i j)) (P_u i j)) f1ZOne ∧ f1ZEqOn (W_op i j) (f1ZProd 0 0 (P_u i j) (f1ZAdjoint 0 (P_u i j))) f1ZOne ∧
              ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j → MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
                ∀ m A, f1ZIsAnalytic m V_src A → f1ZEqOn V_tgt (c2.kOp i j A) (f1ZProd m 0 (f1ZProd 0 m (P_u i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P_u i j)))) ∧
            ∀ i1 i2 j1 j2, let W_ov := {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 | q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
              f1ZEqOn W_ov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P_u i2 j2))) (f1ZProd 0 0 (P_u i1 j1) (c1.TOp i1 i2 j1 j2))) ∧
         (∀ P_u P_u' : ι → κ → F1ZSym, OpNormalizedCompIsoV2 O1 O2 c1 c2 P_u → OpNormalizedCompIsoV2 O1 O2 c1 c2 P_u' →
           ∃ W_eq : ι → κ → Set F1PhasePt, SkyCoversOp O1 O2 c1 c2 W_eq ∧ ∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧ W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧ f1ZEqOn (W_eq i j) (P_u' i j) (P_u i j)) ∧
         (h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
           (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
       (∀ {Lam : ℂ} {ι α : Type} [Fintype ι] [Fintype α]
           {O : IndependentOperatorTuple ι}
           {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
           {r0 : MPt → ι → H3ModQ → Prop}
           (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
           IsIndependentOperatorObjectV2 Lam O →
           IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
             rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
           h4RootSliceStandardAtV1 C0 →
           (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i → r0 0 i q) →
           C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
           ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
             (γ : Type) (fγ : Fintype γ),
             letI := fγ
             let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
               ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
             ∃ (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
                 keepR)
               (oldR : γ → α),
               IsIndependentOperatorObjectV2 Lam R ∧
               IsOpFiniteRefinementV2 O R ref ∧
               h4SameOriginalRootSliceV1 C0 CR oldR ∧
               CR.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
               IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
               IsRootedOpPhysicalComparisonV1 R R rho E phi psi
                 (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
               FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) ∧
               ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
                   (h4IdOpComparison R FullSpinGroup.central)) ∧
      (
        -- (1) Common-refinement existence & restriction compatibility for `IsRootedOpPhysicalComparisonV1`.
        (-- (1a.1) Nested finite-refinement restriction preserves `IsRootedOpPhysicalComparisonV1`.
         (∀ {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
            [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
            {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
            {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
            {ref1 : α → ι} {ref2 : β → κ}
            {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
            {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
            {c : OpPhysicalComparison ι κ}
            {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
            (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
            (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
              (fun _ => c.affHom.base 0) rt),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            let x2 := c.affHom.base 0
            IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
            IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
            h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 x2 →
            h4HasLocalSkyModuleDataV1 O1' 0 → h4HasLocalSkyModuleDataV1 O2' x2 →
            h4IsOpRefinementNear O1 O1' ref1 0 → h4IsOpRefinementNear O2 O2' ref2 x2 →
            h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
            h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
            (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
              atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) →
            (∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a)) →
            h4RootSliceStandardAtV1 Cs → h4RootSliceStandardAtV1 Ct →
            (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → rs 0 (ref1 a) q) →
            (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b → rt x2 (ref2 b) q) →
            Cs.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
            Ct.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
            IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
            ∃ (c' : OpPhysicalComparison α β) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
              letI := fγ
              letI := fδ
              ∃ (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                  (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
                (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                  (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b))
                (old1 : γ → α₁) (old2 : δ → β₁) (hc'0 : c'.affHom.base 0 = x2),
                c'.affHom.base = c.affHom.base ∧
                c'.spin = c.spin ∧
                (∀ a b, c'.kOp a b = c.kOp (ref1 a) (ref2 b)) ∧
                (∀ a1 a2 b1 b2, c'.TOp a1 a2 b1 b2 = c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) ∧
                (∀ a b, c'.FMod a b = c.FMod (ref1 a) (ref2 b)) ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                  (c'.affHom, c'.spin)
                  (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c.affHom) h_to2, c.spin) ∧
                h4SameOriginalRootSliceV1 Cs Cs' old1 ∧
                (∀ a, Cs.index (old1 a) = ref1 (Cs'.index a)) ∧
                (∀ s, Cs'.flat s = Cs.flat 0) ∧
                (∀ b, Ct.index (old2 b) = ref2 (Ct'.index b)) ∧
                (∀ b, x2 ∈ Ct.X (old2 b) ∧ Ct'.V b ⊆ Ct.V (old2 b)) ∧
                (∀ b s, Ct'.standard b s = Ct.standard (old2 b) x2) ∧
                (∀ s, Ct'.flat s = Ct.flat x2) ∧
                (∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) =
                  (Ct.line (old2 b)).frame.relativeSquare (x2, q)) ∧
                (∀ b s, (Ct'.line b).frame.baseFrame s = (Ct.line (old2 b)).frame.baseFrame x2) ∧
                (∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
                  ∃ (hs₀ : x2 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
                    (e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p),
                    (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
                      h1GermAngularReadV1 (Ct.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
                    (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
                      ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
                        e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
                    ∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
                      let U := v.U ∩ O2'.UOp (Ct'.index b)
                      let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
                      ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W)
                        (hv : opModIsAnalytic 0 W v.rep.val),
                        e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) ∧
                IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c' Cs' (hc'0.symm ▸ Ct')) ∧
         -- (1a.2) Nested finite-refinement restriction preserves `OpPhysicalHomEquivV2` bidirectionally.
         (∀ {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
            [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
            {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
            {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
            {ref1 : α → ι} {ref2 : β → κ}
            {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
            {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
            {c1 c2 : OpPhysicalComparison ι κ} {c1' c2' : OpPhysicalComparison α β}
            {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
            {rs' : MPt → α → H3ModQ → Prop} {rt' : MPt → β → H3ModQ → Prop}
            (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
            (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
              (fun _ => c1.affHom.base 0) rt)
            (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
              (fun _ => c2.affHom.base 0) rt)
            (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) rs')
            (Ct1' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
              (fun _ => c1'.affHom.base 0) rt')
            (Ct2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
              (fun _ => c2'.affHom.base 0) rt'),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
            IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
            h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
            h4HasLocalSkyModuleDataV1 O2' (c1'.affHom.base 0) →
            h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
            h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
            (∀ a b z j, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a b z) j →
              atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) a b z) j ∈ h_to2.Vsrc j) →
            h4RootSliceStandardAtV1 Ct1 → h4RootSliceStandardAtV1 Ct1' →
            (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
            (∀ h0 : c1'.affHom.base 0 = c2'.affHom.base 0, h0 ▸ Ct1' = Ct2') →
            IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
            IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
            IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c1' Cs' Ct1' →
            IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c2' Cs' Ct2' →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1') (opToCalibratedAffine O2')
              (c1'.affHom, c1'.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c1.affHom) h_to2, c1.spin) →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1') (opToCalibratedAffine O2')
              (c2'.affHom, c2'.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c2.affHom) h_to2, c2.spin) →
            (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ OpPhysicalHomEquivV2 O1' O2' c1' c2')) ∧
         -- (1b.1) Cross-refinement common-refinement existence & `OpPhysicalHomEquivV2` descent (forward).
         (∀ {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₁ β₁ α₂ β₂ : Type}
            [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
            [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
            {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
            {O1_A : IndependentOperatorTuple α} {O2_A : IndependentOperatorTuple β}
            {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
            {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
            {h_from1A : CalibratedAffineHom α ι} {h_to2A : CalibratedAffineHom κ β}
            {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
            {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
            {h1_O h2_O : CalibratedAffineHom ι κ}
            {c1 : OpPhysicalComparison α β} {c2 : OpPhysicalComparison γ δ}
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
            (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h1_O.base 0))
            {asrc : MPt → α → H3ModQ → Prop} {atgt : MPt → β → H3ModQ → Prop}
            {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
            (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
              (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
            (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2)
              (fun _ => h1_O.base 0)
              (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
            (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
              (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
            (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2)
              (fun _ => h1_O.base 0)
              (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
            (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
            (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2_A)
              (fun _ => c1.affHom.base 0) atgt)
            (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
            (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B)
              (fun _ => c2.affHom.base 0) btgt)
            (oldAS : α₁ → α × α₀) (oldAT : β₁ → β × β₀) (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            let x2 := h1_O.base 0
            IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O1_A → IsIndependentOperatorObjectV2 Lam O2_A →
            IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
            h4HasLocalSkyModuleDataV1 O2 x2 →
            (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O2 x) →
            IsOpFiniteRefinementV2 O1 O1_A r1A → IsOpFiniteRefinementV2 O2 O2_A r2A →
            IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
            h4HasLocalSkyModuleDataV1 O2_A x2 →
            h4HasLocalSkyModuleDataV1 O2_B x2 →
            h4IsOpRefinementNear O2 O2_A r2A x2 →
            h4IsOpRefinementNear O2 O2_B r2B x2 →
            h_from1A.base = id → h_from1A.Vsrc = O1_A.UY → h_from1A.f = (fun p => (r1A p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O1_A) C1 h_from1A →
            h_to2A.base = id → h_to2A.Vtgt = O2_A.UY → h_to2A.fInv = (fun p => (r2A p.1, p.2)) →
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_A) h_to2A →
            (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
              atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2A.Vsrc j) →
            h_from1B.base = id → h_from1B.Vsrc = O1_B.UY → h_from1B.f = (fun p => (r1B p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O1_B) C1 h_from1B →
            h_to2B.base = id → h_to2B.Vtgt = O2_B.UY → h_to2B.fInv = (fun p => (r2B p.1, p.2)) →
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_B) h_to2B →
            (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
              atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2B.Vsrc j) →
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
              (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A, c1.spin) →
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
              (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B, c2.spin) →
            h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
            h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
            h4AnchoredEndpointRootV1 (C := oldS) r1B CsB →
            h4AnchoredEndpointRootV1 (C := oldT) r2B CtB →
            (∀ a, CsA.index (oldAS a) = r1A (A1.index a)) →
            (∀ a, CtA.index (oldAT a) = r2A (A2.index a)) →
            (∀ a, CsB.index (oldBS a) = r1B (B1.index a)) →
            (∀ a, CtB.index (oldBT a) = r2B (B2.index a)) →
            (∀ s, A1.flat s = CsA.flat 0) → (∀ s, A2.flat s = CtA.flat 0) →
            (∀ s, B1.flat s = CsB.flat 0) → (∀ s, B2.flat s = CtB.flat 0) →
            (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1_A.modDom 0 a → asrc 0 a q) →
            (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b → atgt (c1.affHom.base 0) b q) →
            h4SameOriginalRootSliceV1 CsA A1 oldAS → h4SameOriginalRootSliceV1 CtA A2 oldAT →
            h4SameOriginalRootSliceV1 CsB B1 oldBS → h4SameOriginalRootSliceV1 CtB B2 oldBT →
            IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2 →
            IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
            CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, c1.spin) (h2_O, c2.spin) →
            ∃ (m n : ℕ)
              (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
              (p1A : Fin m → α) (p2A : Fin n → β) (p1B : Fin m → γ) (p2B : Fin n → δ)
              (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
              (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n))
              (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
              letI := fγC
              letI := fδC
              let r1C : Fin m → ι := r1A ∘ p1A
              let r2C : Fin n → κ := r2A ∘ p2A
              let keep1C : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
              let keep2C : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
              ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
                  keep1C)
                (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                  keep2C)
                (old1C : γC → α₁) (old2C : δC → β₁)
                (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
                IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
                IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
                h4HasLocalSkyModuleDataV1 O1_C 0 ∧ h4HasLocalSkyModuleDataV1 O2_C x2 ∧
                h4IsOpRefinementNear O1 O1_C r1C 0 ∧ h4IsOpRefinementNear O2 O2_C r2C x2 ∧
                (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
                  Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a))) ∧
                (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
                  Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) ∧
                h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
                h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
                h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
                h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
                IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
                (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                  atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
                h4SameOriginalRootSliceV1 A1 Cs_C old1C ∧ h4SameOriginalRootSliceV1 CtA Ct_C (oldAT ∘ old2C) ∧
                (∀ a, A1.index (old1C a) = p1A (Cs_C.index a)) ∧
                (∀ b, A2.index (old2C b) = p2A (Ct_C.index b)) ∧
                (∀ b, x2 ∈ A2.X (old2C b) ∧ Ct_C.V b ⊆ A2.V (old2C b)) ∧
                c1_C.spin = c1.spin ∧ c1_C.affHom.base = c1.affHom.base ∧
                (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
                (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
                (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
                CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                  (c1_C.affHom, c1_C.spin)
                  (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin) ∧
                c2_C.spin = c2.spin ∧ c2_C.affHom.base = c2.affHom.base ∧
                (∀ a b, c2_C.kOp a b =
                  O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                    O1.phiOp (r1B (p1B a)) (r1C a)) ∧
                (∀ a1 a2 b1 b2,
                  let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                    (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                  let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                    (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                  c2_C.TOp a1 a2 b1 b2 =
                    f1ZProd 0 0
                      (O2.phiOp (r2C b1) (r2B (p2B b1))
                        (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                          (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                      dT) ∧
                (∀ a b, c2_C.FMod a b =
                  O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                    O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
                CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                  (c2_C.affHom, c2_C.spin)
                  (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin) ∧
                IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
                IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
                OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) ∧
         -- (1b.2) Cross-refinement converse: `OpPhysicalHomEquivV2` on common refinement implies original arrow germ equality.
         (∀ {Lam : ℂ} {ι κ : Type} {m n : ℕ}
            {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
            {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
            {r1C : Fin m → ι} {r2C : Fin n → κ}
            {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
            {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
            {h1_O h2_O : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
            {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)},
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
            IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
            h_from1C.base = id → h_from1C.Vsrc = O1_C.UY →
            h_from1C.f = (fun p => (r1C p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C →
            h_to2C.base = id → h_to2C.Vtgt = O2_C.UY →
            h_to2C.fInv = (fun p => (r2C p.1, p.2)) →
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C →
            (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
              atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j) →
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O s1 →
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O s2 →
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
              (c1_C.affHom, c1_C.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, s1) →
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
              (c2_C.affHom, c2_C.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, s2) →
            OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C →
            CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, s1) (h2_O, s2))) ∧
        -- (2) Unconditional existence lift (surjectivity) and explicit full-spin physical Hom bijection.
        (-- (2a) Unconditional moving full-spin existence lift to `IsRootedOpPhysicalComparisonV1`.
         (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
            (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
            (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
            (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
            (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h.base 0)),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            let x2 := h.base 0
            IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
            h4HasLocalSkyModuleDataV1 O2 x2 →
            (∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 O2 u) →
            (∃ (W2 : Set MPt) (f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
              W2 ∈ 𝓝 x2 ∧ IsOpen W2 ∧
              (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
                f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
                O2.coneFrame x ≠ 0) ∧
              ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
            ∃ (m n : ℕ)
              (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
              (ref1 : Fin m → ι) (ref2 : Fin n → κ)
              (h_from1 : CalibratedAffineHom (Fin m) ι) (h_to2 : CalibratedAffineHom κ (Fin n))
              (comp : OpPhysicalComparison (Fin m) (Fin n))
              (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
              letI := fγ
              letI := fδ
              let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
                (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
              let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
              let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
              let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
              ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₀) (fun _ => O1)
                  (fun _ => (0 : MPt)) keepS)
                (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2)
                  (fun _ => x2) keepT)
                (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                  keep1)
                (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
                (old1 : γ → Fin m × α₀) (old2 : δ → Fin n × β₀)
                (hc0 : comp.affHom.base 0 = x2),
                IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
                IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
                h4HasLocalSkyModuleDataV1 O2' x2 ∧
                h4IsOpRefinementNear O2 O2' ref2 x2 ∧
                h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
                h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
                h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
                h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
                IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
                (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                  atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
                comp.affHom.base = h.base ∧ comp.spin = A ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                  (comp.affHom, comp.spin)
                  (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2, A) ∧
                h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                h4AnchoredEndpointRootV1 (C := oldT) ref2 Ct ∧
                (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2)) ∧
         -- (2b) Genuine common-refinement equivalence relation and explicit `Equiv` bijection
         --      `QRootedOpRef ≃ QCalAff` (retaining central Spin `(-1, -1)` distinction in both quotients).
         (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
            (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
            (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
            (W2 : Set MPt)
            (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            IsIndependentOperatorObjectV2 Lam O1 →
            IsIndependentOperatorObjectV2 Lam O2 →
            IsOpen W2 →
            (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
            (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
              (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
                f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
                O2.coneFrame x ≠ 0) ∧
              ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
            (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
              IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A → h.base 0 ∈ W2) →
            let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi q.1 q.2}
            let CalAffGermRel : CalAff → CalAff → Prop := fun q1 q2 =>
              CalibratedAffinePhysicalArrowGermEq C1 C2 q1.1 q2.1
            let QCalAff := Quot CalAffGermRel
            let RootedOpRef := {d : Σ (n1 n2 : ℕ),
                IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
                (Fin n1 → ι) × (Fin n2 → κ) ×
                CalibratedAffineHom (Fin n1) ι × CalibratedAffineHom κ (Fin n2) ×
                OpPhysicalComparison (Fin n1) (Fin n2) //
              let O1' := d.2.2.1
              let O2' := d.2.2.2.1
              let ref1 := d.2.2.2.2.1
              let ref2 := d.2.2.2.2.2.1
              let h_from1 := d.2.2.2.2.2.2.1
              let h_to2 := d.2.2.2.2.2.2.2.1
              let comp := d.2.2.2.2.2.2.2.2
              let x2 := comp.affHom.base 0
              IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
              IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
              h4HasLocalSkyModuleDataV1 O2' x2 ∧
              h4IsOpRefinementNear O2 O2' ref2 x2 ∧
              h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
              h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
              IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
              h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
              h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
              IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
              (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
              (∃ (h_base : CalibratedAffineHom ι κ),
                IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
                h_base.base 0 = x2 ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                  (comp.affHom, comp.spin)
                  (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
              (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
                letI := fγ
                letI := fδ
                let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
                  (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
                let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                  (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
                let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
                let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
                ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α₀) (fun _ => O1)
                    (fun _ => (0 : MPt)) keepS)
                  (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × β₀) (fun _ => O2)
                    (fun _ => x2) keepT)
                  (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
                    keep1)
                  (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
                  (old1 : γ → Fin d.1 × α₀) (old2 : δ → Fin d.2.1 × β₀),
                  h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                  h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                  (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                  (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                  (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                  h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                  IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
            let CommonRefOpEquiv : RootedOpRef → RootedOpRef → Prop := fun d1 d2 =>
              let O1_A := d1.1.2.2.1
              let O2_A := d1.1.2.2.2.1
              let r1A := d1.1.2.2.2.2.1
              let r2A := d1.1.2.2.2.2.2.1
              let c1 := d1.1.2.2.2.2.2.2.2.2
              let O1_B := d2.1.2.2.1
              let O2_B := d2.1.2.2.2.1
              let r1B := d2.1.2.2.2.2.1
              let r2B := d2.1.2.2.2.2.2.1
              let c2 := d2.1.2.2.2.2.2.2.2.2
              ∃ (m n : ℕ)
                (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
                (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
                (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
                (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
                (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
                let r1C : Fin m → ι := r1A ∘ p1A
                let r2C : Fin n → κ := r2A ∘ p2A
                let x2 := c1.affHom.base 0
                IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
                IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
                IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
                h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
                h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
                h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
                h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
                IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
                (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                  atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
                c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
                (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
                (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
                (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
                (∀ a b, c2_C.kOp a b =
                  O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                    O1.phiOp (r1B (p1B a)) (r1C a)) ∧
                (∀ a1 a2 b1 b2,
                  let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                    (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                  let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                    (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                  c2_C.TOp a1 a2 b1 b2 =
                    f1ZProd 0 0
                      (O2.phiOp (r2C b1) (r2B (p2B b1))
                        (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                          (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                      dT) ∧
                (∀ a b, c2_C.FMod a b =
                  O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                    O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
                (∀ h1_O,
                  IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
                  CalibratedAffinePhysicalArrowGermEq
                    (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                    (c1.affHom, c1.spin)
                    (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                      c1.spin) →
                  CalibratedAffinePhysicalArrowGermEq
                    (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                    (c1_C.affHom, c1_C.spin)
                    (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
                (∀ h2_O,
                  IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
                  CalibratedAffinePhysicalArrowGermEq
                    (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                    (c2.affHom, c2.spin)
                    (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                      c2.spin) →
                  CalibratedAffinePhysicalArrowGermEq
                    (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                    (c2_C.affHom, c2_C.spin)
                    (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
                (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                  letI := fγC
                  letI := fδC
                  ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
                      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                    (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                    IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
                    IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C)) ∧
                OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
            let QRootedOpRef := Quot CommonRefOpEquiv
            Equivalence CommonRefOpEquiv ∧
            Equivalence CalAffGermRel ∧
            ∃ e : QRootedOpRef ≃ QCalAff,
              (∀ (d : RootedOpRef) (q : CalAff),
                e (Quot.mk _ d) = Quot.mk _ q ↔
                  CalibratedAffinePhysicalArrowGermEq
                    (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                    (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                    (h4CompAffHom C2 (h4CompAffHom C1 d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                      q.1.2)) ∧
              (∀ d1 d2 : RootedOpRef,
                CommonRefOpEquiv d1 d2 ↔ e (Quot.mk _ d1) = e (Quot.mk _ d2)) ∧
              (∀ (h : CalibratedAffineHom ι κ)
                (h1 : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h 1)
                (hC : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h FullSpinGroup.central),
                (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩ : QCalAff) ≠
                  Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩ ∧
                e.symm (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩) ≠
                  e.symm (Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩)) ∧
              FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin))) ∧
        -- (3) Identity / central-spin distinction, composition naturality, and H.4 counit compatibility.
        (-- (3a) Identity vs central-spin twist distinction on `QRootedOpRef ≃ QCalAff` and saturated `h4IdOpComparison`.
         (∀ {Lam : ℂ} {ι α₀ : Type} [Fintype α₀]
            (O : IndependentOperatorTuple ι)
            (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
            let C := opToCalibratedAffine O
            IsIndependentOperatorObjectV2 Lam O →
            IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1 →
            let CalAff := {q : CalibratedAffineHom ι ι × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C C rho E phi psi q.1 q.2}
            let QCalAff := Quot (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
            ∃ (hId1 : IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1)
              (hIdC : IsCalibratedAffinePhysicalArrow C C rho E phi psi
                (idCalibratedAffineHom C) FullSpinGroup.central),
              (Quot.mk (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
                ⟨(idCalibratedAffineHom C, 1), hId1⟩ : QCalAff) ≠
              Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩ ∧
              FullSpinGroup.central * FullSpinGroup.central = (1 : FullSpinGroup.Spin) ∧
              (∀ (QOp : Type) (e : QOp ≃ QCalAff),
                e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, 1), hId1⟩) ≠
                e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩)) ∧
              (∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
                (γ : Type) (fγ : Fintype γ),
                letI := fγ
                let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
                  (∃ a, ref a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i
                let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
                ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × α₀) (fun _ => O)
                    (fun _ => (0 : MPt)) keepS)
                  (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
                    keepR)
                  (oldR : γ → Fin n × α₀),
                  IsIndependentOperatorObjectV2 Lam R ∧
                  IsOpFiniteRefinementV2 O R ref ∧
                  h4AnchoredEndpointRootV1 (C := oldS) ref Cs ∧
                  h4SameOriginalRootSliceV1 Cs CR oldR ∧
                  IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
                  IsRootedOpPhysicalComparisonV1 R R rho E phi psi
                    (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
                  ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
                      (h4IdOpComparison R FullSpinGroup.central))) ∧
         -- (3b) Composition naturality: fixed-mark-first + moving-second congruence, moving-first + fixed-second
         --      right congruence, and operator-level rooted composition / associativity / unit laws.
         ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
            (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
            (O3 : IndependentOperatorTuple ι₃)
            (rho2 rho3 : ℝ)
            (E2 E3 : Point → Matrix Index Index ℂ) (phi2 psi2 phi3 psi3 : Point → Point),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            let C3 := opToCalibratedAffine O3
            IsIndependentOperatorObjectV2 Lam O1 →
            IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O3 →
            ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 h23' : CalibratedAffineHom ι₂ ι₃)
              (s12 s12' s23 s23' : FullSpinGroup.Spin),
              IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
              IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
              IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23 s23 →
              IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23' s23' →
              h12.base 0 = 0 →
              CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
              CalibratedAffinePhysicalArrowGermEq C2 C3 (h23, s23) (h23', s23') →
              CalibratedAffinePhysicalArrowGermEq C1 C3
                (h4CompAffHom C2 h12 h23, s23 * s12)
                (h4CompAffHom C2 h12' h23', s23' * s12')) ∧
          (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
            (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
            (O3 : IndependentOperatorTuple ι₃)
            (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point),
            let C1 := opToCalibratedAffine O1
            let C2 := opToCalibratedAffine O2
            let C3 := opToCalibratedAffine O3
            IsIndependentOperatorObjectV2 Lam O1 →
            IsIndependentOperatorObjectV2 Lam O2 →
            IsIndependentOperatorObjectV2 Lam O3 →
            ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃)
              (s12 s12' s23 : FullSpinGroup.Spin),
              IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
              IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
              h23.base = id →
              IsCalibratedAffineComparison C2 C3 h23 →
              (∀ a b z j, AtlasInChart O2.OY (O2.Q (h12.base 0) a b z) j →
                atlasCoord O2.phiY (O2.Q (h12.base 0) a b z) j ∈ h23.Vsrc j) →
              CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
              CalibratedAffinePhysicalArrowGermEq C1 C3
                (h4CompAffHom C2 h12 h23, s23 * s12)
                (h4CompAffHom C2 h12' h23, s23 * s12')) ∧
          -- Operator-level rooted literal composition on a finite refinement, plus associativity & unit laws.
          ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
              [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₂] [Fintype α₃]
              {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
              {O3 : IndependentOperatorTuple ι₃}
              {rho1 rho2 rho3 : ℝ}
              {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
              {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
              {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
              {r3 : MPt → ι₃ → H3ModQ → Prop}
              (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
              (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2)
              (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3)
              (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0),
              IsIndependentOperatorObjectV2 Lam O1 →
              IsIndependentOperatorObjectV2 Lam O2 →
              IsIndependentOperatorObjectV2 Lam O3 →
              h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2 → h4RootSliceStandardAtV1 C3 →
              (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
              (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j → r2 0 j q) →
              (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 k → r3 0 k q) →
              C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
              C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
              C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0 →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2) →
              IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3) →
              IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3)
                rho3 E3 phi3 psi3 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom)
                (c2.spin * c1.spin) →
              ∃ (m n : ℕ) (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
                (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
                (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
                (c3 : OpPhysicalComparison (Fin m) (Fin n))
                (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
                letI := fγ₁
                letI := fγ₃
                let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
                let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom 0 b
                ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt))
                    keep1)
                  (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt))
                    keep3)
                  (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = 0),
                  IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
                  IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
                  h_from1.base = id ∧
                  IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
                  (∃ h_to1 : CalibratedAffineHom ι₁ (Fin m), h_to1.base = id ∧
                    IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
                    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
                      (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1)
                      (idCalibratedAffineHom (opToCalibratedAffine O1'))) ∧
                  h_to3.base = id ∧
                  IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
                  (∃ h_from3 : CalibratedAffineHom (Fin n) ι₃, h_from3.base = id ∧
                    IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
                    CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
                      (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3)
                      (idCalibratedAffineHom (opToCalibratedAffine O3'))) ∧
                  h4SameOriginalRootSliceV1 C1 C1' old1 ∧ h4SameOriginalRootSliceV1 C3 C3' old3 ∧
                  C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 ∧
                  C3'.flat 0 ((false, false), false) f1CalibratedConePt = O3'.coneFrame 0 ∧
                  c3.affHom.base = (fun x => c2.affHom.base (c1.affHom.base x)) ∧
                  c3.spin = c2.spin * c1.spin ∧
                  (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
                  (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
                    f1ZProd 0 0
                      (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
                      (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
                  (∀ a b, c3.FMod a b = c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
                  CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3')
                    (c3.affHom, c3.spin)
                    (h4CompAffHom (opToCalibratedAffine O3)
                      (h4CompAffHom (opToCalibratedAffine O1) h_from1
                        (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
                      h_to3,
                      c2.spin * c1.spin) ∧
                  IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
                  (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'),
                    h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod)) ∧
           ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ α₁ α₄ : Type} [Fintype α₁] [Fintype α₄]
              {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
              {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
              {rho1 rho2 rho3 rho : ℝ}
              {E1 E2 E3 E : Point → Matrix Index Index ℂ}
              {phi1 psi1 phi2 psi2 phi3 psi3 phi psi : Point → Point}
              {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
              {c3 : OpPhysicalComparison ι₃ ι₄}
              {cL cR : OpPhysicalComparison ι₁ ι₄}
              {r1 : MPt → ι₁ → H3ModQ → Prop} {r4 : MPt → ι₄ → H3ModQ → Prop}
              (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
              (C4L : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
                (fun _ => cL.affHom.base 0) r4)
              (C4R : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
                (fun _ => cR.affHom.base 0) r4),
              let D1 := opToCalibratedAffine O1
              let D2 := opToCalibratedAffine O2
              let D3 := opToCalibratedAffine O3
              let D4 := opToCalibratedAffine O4
              IsIndependentOperatorObjectV2 Lam O1 →
              IsIndependentOperatorObjectV2 Lam O2 →
              IsIndependentOperatorObjectV2 Lam O3 →
              IsIndependentOperatorObjectV2 Lam O4 →
              h4HasLocalSkyModuleDataV1 O4 (cL.affHom.base 0) →
              h4RootSliceStandardAtV1 C4L →
              (∀ h0 : cL.affHom.base 0 = cR.affHom.base 0, h0 ▸ C4L = C4R) →
              IsCalibratedAffinePhysicalArrow D1 D2 rho1 E1 phi1 psi1 c1.affHom c1.spin →
              c1.affHom.base 0 = 0 →
              IsCalibratedAffinePhysicalArrow D2 D3 rho2 E2 phi2 psi2 c2.affHom c2.spin →
              c2.affHom.base 0 = 0 →
              IsCalibratedAffinePhysicalArrow D3 D4 rho3 E3 phi3 psi3 c3.affHom c3.spin →
              IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cL C1 C4L →
              IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cR C1 C4R →
              CalibratedAffinePhysicalArrowGermEq D1 D4 (cL.affHom, cL.spin)
                (h4CompAffHom D3 (h4CompAffHom D2 c1.affHom c2.affHom) c3.affHom,
                  (c3.spin * c2.spin) * c1.spin) →
              CalibratedAffinePhysicalArrowGermEq D1 D4 (cR.affHom, cR.spin)
                (h4CompAffHom D2 c1.affHom (h4CompAffHom D3 c2.affHom c3.affHom),
                  c3.spin * (c2.spin * c1.spin)) →
              OpPhysicalHomEquivV2 O1 O4 cL cR) ∧
            (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
              {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
              {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
              {c cL : OpPhysicalComparison ι κ}
              {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
              (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
              (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
                (fun _ => c.affHom.base 0) rt)
              (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
                (fun _ => cL.affHom.base 0) rt),
              let D1 := opToCalibratedAffine O1
              let D2 := opToCalibratedAffine O2
              IsIndependentOperatorObjectV2 Lam O1 →
              IsIndependentOperatorObjectV2 Lam O2 →
              h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
              h4RootSliceStandardAtV1 Ct →
              (∀ h0 : c.affHom.base 0 = cL.affHom.base 0, h0 ▸ Ct = CtL) →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cL Cs CtL →
              CalibratedAffinePhysicalArrowGermEq D1 D2 (cL.affHom, cL.spin)
                (h4CompAffHom D2 c.affHom (idCalibratedAffineHom D2), 1 * c.spin) →
              OpPhysicalHomEquivV2 O1 O2 cL c) ∧
            (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
              {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
              {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
              {c cR : OpPhysicalComparison ι κ}
              {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
              (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
              (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
                (fun _ => c.affHom.base 0) rt)
              (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
                (fun _ => cR.affHom.base 0) rt),
              let D1 := opToCalibratedAffine O1
              let D2 := opToCalibratedAffine O2
              IsIndependentOperatorObjectV2 Lam O1 →
              IsIndependentOperatorObjectV2 Lam O2 →
              h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
              h4RootSliceStandardAtV1 Ct →
              (∀ h0 : c.affHom.base 0 = cR.affHom.base 0, h0 ▸ Ct = CtR) →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cR Cs CtR →
              CalibratedAffinePhysicalArrowGermEq D1 D2 (cR.affHom, cR.spin)
                (h4CompAffHom D1 (idCalibratedAffineHom D1) c.affHom, c.spin * 1) →
              OpPhysicalHomEquivV2 O1 O2 cR c)))) ∧
         -- (3c) Universal direct quantizer `Q(C)`, universal fixed-mark rooted physical counit for any
         --      independently admitted `(O, Q_C)`, and genuine operator-level naturality on exact Part 2
         --      quotient carriers `QRootedOpRef` and `QCalAff`.
         (-- (3c.1) Universal direct quantizer `Q_C = Q(C)` depending ONLY on `C` (quantified before `O`),
          --        carrying the H.4 fixed-mark rooted physical counit for every admitted `O` over `C`.
          (∀ {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι),
             IsCalibratedAffineObject Lam C →
             ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
               (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
               (oldQ : H4OriginalRootAtEndpointV1 (α := Fin n) Q_C 0),
               let C_Q := opToCalibratedAffine Q_C
               IsIndependentOperatorObjectV2 Lam Q_C ∧
               Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
               h_to.base = id ∧ h_from.base = id ∧
               IsCalibratedAffineComparison C C_Q h_to ∧
               IsCalibratedAffineComparison C_Q C h_from ∧
               CalibratedAffineComparisonGermEq C C
                 (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) ∧
               CalibratedAffineComparisonGermEq C_Q C_Q
                 (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) ∧
               (∀ {α₀ : Type} [Fintype α₀]
                  (O : IndependentOperatorTuple ι)
                  (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
                  IsIndependentOperatorObjectV2 Lam O →
                  opToCalibratedAffine O = C →
                  h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
                    h_to h_from (fun _ => 0) (fun _ => 0) oldS.atlas oldQ.atlas)) ∧
          -- (3c.2) Universal fixed-mark rooted physical counit for ANY two independently admitted
          --        operator objects `(O, Q_C)` linked by a fixed-mark calibrated-affine equivalence.
          (∀ {Lam : ℂ} {ι μ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
             (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
             (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
             (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
             (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
             let C := opToCalibratedAffine O
             let C_Q := opToCalibratedAffine Q_C
             IsIndependentOperatorObjectV2 Lam O →
             IsIndependentOperatorObjectV2 Lam Q_C →
             IsCalibratedAffineComparison C C_Q h_to →
             IsCalibratedAffineComparison C_Q C h_from →
             (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id →
             (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id →
             h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
               h_to h_from (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas) ∧
          -- (3c.3) Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
          --        on the EXACT Part 2 carrier types `QRootedOpRef` and `QCalAff`, commuting with every
          --        Part 2 Hom-bijection `(eO, eQ)` and preserving central Spin `(-1, -1)` separation.
          (∀ {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
             (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
             (O2 : IndependentOperatorTuple κ)
             (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
             (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
             (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
             (W2 : Set MPt)
             (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
             (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
             let C := opToCalibratedAffine O
             let C_Q := opToCalibratedAffine Q_C
             let C2 := opToCalibratedAffine O2
             IsIndependentOperatorObjectV2 Lam O →
             IsIndependentOperatorObjectV2 Lam Q_C →
             IsIndependentOperatorObjectV2 Lam O2 →
             h_to.base = id → h_from.base = id →
             IsCalibratedAffineComparison C C_Q h_to →
             IsCalibratedAffineComparison C_Q C h_from →
             CalibratedAffineComparisonGermEq C C
               (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) →
             CalibratedAffineComparisonGermEq C_Q C_Q
               (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) →
             IsOpen W2 →
             (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
             (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
               (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
                 f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
                 O2.coneFrame x ≠ 0) ∧
               ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
             (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
               IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h A → h.base 0 ∈ W2) →
             (∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
               IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi h A → h.base 0 ∈ W2) →
             let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
               IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
             let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
               CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
             let QCalAffO := Quot CalAffGermRelO
             let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
               IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
             let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
               CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
             let QCalAffQ := Quot CalAffGermRelQ
             let mkRootedOpRef : ∀ {ν α' : Type} [Fintype α']
                 (O1 : IndependentOperatorTuple ν),
                 H4OriginalRootAtEndpointV1 (α := α') O1 0 → Type :=
               fun {ν α'} fα' O1 oldS =>
                 letI := fα'
                 let C1 := opToCalibratedAffine O1
                 {d : Σ (n1 n2 : ℕ),
                    IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
                    (Fin n1 → ν) × (Fin n2 → κ) ×
                    CalibratedAffineHom (Fin n1) ν × CalibratedAffineHom κ (Fin n2) ×
                    OpPhysicalComparison (Fin n1) (Fin n2) //
                  let O1' := d.2.2.1
                  let O2' := d.2.2.2.1
                  let ref1 := d.2.2.2.2.1
                  let ref2 := d.2.2.2.2.2.1
                  let h_from1 := d.2.2.2.2.2.2.1
                  let h_to2 := d.2.2.2.2.2.2.2.1
                  let comp := d.2.2.2.2.2.2.2.2
                  let x2 := comp.affHom.base 0
                  IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
                  IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
                  h4HasLocalSkyModuleDataV1 O2' x2 ∧
                  h4IsOpRefinementNear O2 O2' ref2 x2 ∧
                  h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
                  h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
                  IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
                  h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
                  h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
                  IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
                  (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                    atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
                  (∃ (h_base : CalibratedAffineHom ν κ),
                    IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
                    h_base.base 0 = x2 ∧
                    CalibratedAffinePhysicalArrowGermEq
                      (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                      (comp.affHom, comp.spin)
                      (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
                  (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
                    letI := fγ
                    letI := fδ
                    let keepS : MPt → ν → H3ModQ → Prop := fun _ i q =>
                      (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
                    let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                      (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
                    let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                      ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
                    let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                      ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
                    ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α') (fun _ => O1)
                        (fun _ => (0 : MPt)) keepS)
                      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × γ₀) (fun _ => O2)
                        (fun _ => x2) keepT)
                      (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1')
                        (fun _ => (0 : MPt)) keep1)
                      (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                        keep2)
                      (old1 : γ → Fin d.1 × α') (old2 : δ → Fin d.2.1 × γ₀),
                      h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                      h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                      (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                      (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                      (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                      h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
             let mkCommonRefOpEquiv : ∀ {ν α' : Type} [Fintype α']
                 (O1 : IndependentOperatorTuple ν)
                 (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
                 mkRootedOpRef O1 oldS → mkRootedOpRef O1 oldS → Prop :=
               fun {ν _} _ O1 _ d1 d2 =>
                 let C1 := opToCalibratedAffine O1
                 let O1_A := d1.1.2.2.1
                 let O2_A := d1.1.2.2.2.1
                 let r1A := d1.1.2.2.2.2.1
                 let r2A := d1.1.2.2.2.2.2.1
                 let c1 := d1.1.2.2.2.2.2.2.2.2
                 let O1_B := d2.1.2.2.1
                 let O2_B := d2.1.2.2.2.1
                 let r1B := d2.1.2.2.2.2.1
                 let r2B := d2.1.2.2.2.2.2.1
                 let c2 := d2.1.2.2.2.2.2.2.2.2
                 ∃ (m n : ℕ)
                   (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
                   (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
                   (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
                   (h_from1C : CalibratedAffineHom (Fin m) ν) (h_to2C : CalibratedAffineHom κ (Fin n))
                   (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
                   let r1C : Fin m → ν := r1A ∘ p1A
                   let r2C : Fin n → κ := r2A ∘ p2A
                   let x2 := c1.affHom.base 0
                   IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
                   IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
                   IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
                   h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
                   h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
                   IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
                   h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
                   h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
                   IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
                   (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
                     atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
                   c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
                   (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
                   (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
                   (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
                   (∀ a b, c2_C.kOp a b =
                     O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                       O1.phiOp (r1B (p1B a)) (r1C a)) ∧
                   (∀ a1 a2 b1 b2,
                     let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                       (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
                     let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                       (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
                     c2_C.TOp a1 a2 b1 b2 =
                       f1ZProd 0 0
                         (O2.phiOp (r2C b1) (r2B (p2B b1))
                           (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                             (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                         dT) ∧
                   (∀ a b, c2_C.FMod a b =
                     O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                       O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
                   (∀ h1_O,
                     IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                       (c1.affHom, c1.spin)
                       (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                         c1.spin) →
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                       (c1_C.affHom, c1_C.spin)
                       (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
                   (∀ h2_O,
                     IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                       (c2.affHom, c2.spin)
                       (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                         c2.spin) →
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                       (c2_C.affHom, c2_C.spin)
                       (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
                   (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                     letI := fγC
                     letI := fδC
                     ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C)
                         (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                       (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                         (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                       (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                       IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C
                         (h1C0.symm ▸ Ct_C) ∧
                       IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C
                         (h2C0.symm ▸ Ct_C)) ∧
                   OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
             let RootedOpRefO := mkRootedOpRef O oldO
             let CommonRefOpEquivO := mkCommonRefOpEquiv O oldO
             let QRootedOpRefO := Quot CommonRefOpEquivO
             let RootedOpRefQ := mkRootedOpRef Q_C oldQ
             let CommonRefOpEquivQ := mkCommonRefOpEquiv Q_C oldQ
             let QRootedOpRefQ := Quot CommonRefOpEquivQ
             ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : QRootedOpRefO ≃ QRootedOpRefQ),
               (∀ (q : CalAffO),
                 ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
                     (h4CompAffHom C h_from q.1.1) q.1.2,
                   Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
               (∀ (q : CalAffQ),
                 ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
                     (h4CompAffHom C_Q h_to q.1.1) q.1.2,
                   Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
               (∀ (dO : RootedOpRefO) (dQ : RootedOpRefQ),
                 Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
                   ∃ (hO : CalibratedAffineHom ι κ),
                     IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO dO.1.2.2.2.2.2.2.2.2.spin ∧
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                       (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2 (h4CompAffHom C dO.1.2.2.2.2.2.2.1 hO) dO.1.2.2.2.2.2.2.2.1,
                         dO.1.2.2.2.2.2.2.2.2.spin) ∧
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                       (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2
                         (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                         dQ.1.2.2.2.2.2.2.2.1,
                         dO.1.2.2.2.2.2.2.2.2.spin)) ∧
               (∀ (dQ : RootedOpRefQ) (dO : RootedOpRefO),
                 Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
                   ∃ (hQ : CalibratedAffineHom μ κ),
                     IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ dQ.1.2.2.2.2.2.2.2.2.spin ∧
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                       (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2 (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 hQ) dQ.1.2.2.2.2.2.2.2.1,
                         dQ.1.2.2.2.2.2.2.2.2.spin) ∧
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                       (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2
                         (h4CompAffHom C dO.1.2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                         dO.1.2.2.2.2.2.2.2.1,
                         dQ.1.2.2.2.2.2.2.2.2.spin)) ∧
               (∀ (h : CalibratedAffineHom ι κ)
                 (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
                 (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
                 (d1 dC : RootedOpRefO),
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
                   (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
                   (h4CompAffHom C2 (h4CompAffHom C d1.1.2.2.2.2.2.2.1 h) d1.1.2.2.2.2.2.2.2.1, 1) →
                 CalibratedAffinePhysicalArrowGermEq
                   (opToCalibratedAffine dC.1.2.2.1) (opToCalibratedAffine dC.1.2.2.2.1)
                   (dC.1.2.2.2.2.2.2.2.2.affHom, dC.1.2.2.2.2.2.2.2.2.spin)
                   (h4CompAffHom C2 (h4CompAffHom C dC.1.2.2.2.2.2.2.1 h) dC.1.2.2.2.2.2.2.2.1,
                     FullSpinGroup.central) →
                 (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
                   Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
                 Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
                   Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
                 (Quot.mk CommonRefOpEquivO d1 : QRootedOpRefO) ≠ Quot.mk CommonRefOpEquivO dC ∧
                 Φ_op (Quot.mk CommonRefOpEquivO d1) ≠ Φ_op (Quot.mk CommonRefOpEquivO dC)) ∧
               (∀ (eO : QRootedOpRefO ≃ QCalAffO) (eQ : QRootedOpRefQ ≃ QCalAffQ),
                 (∀ (d : RootedOpRefO) (q : CalAffO),
                   eO (Quot.mk _ d) = Quot.mk _ q ↔
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                       (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2 (h4CompAffHom C d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                         q.1.2)) →
                 (∀ (d : RootedOpRefQ) (q : CalAffQ),
                   eQ (Quot.mk _ d) = Quot.mk _ q ↔
                     CalibratedAffinePhysicalArrowGermEq
                       (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                       (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                       (h4CompAffHom C2 (h4CompAffHom C_Q d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                         q.1.2)) →
                 ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z)))))
      )) ∧
     -- (4d) Coupled Lorentz celestial sphere `S²` / `U(1)` fibers, rooted real-structure equivalence, `O_flat` inhabitation, global existence lift & bounded-family real compatibility
     (((∀ P_m : Matrix (Fin 2) (Fin 2) ℂ, (i3IsPosNullMom P_m ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P_m) ∧
          (i3IsPosNullMom P_m → i3IsUnitSphere3 (i3CelestialVec P_m) ∧ P_m = ((i3LorentzTrace P_m : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P_m))) ∧
       (∀ π π' : Fin 2 → ℂ, π ≠ 0 → (i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π)) ∧
       (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n → i3IsPosNullMom (i3MomOfCelestial n) ∧ i3LorentzTrace (i3MomOfCelestial n) = 1 ∧ i3CelestialVec (i3MomOfCelestial n) = n) ∧
       (∀ π : Fin 2 → ℂ, i3PointOfMat (i3LorentzNullMom π) ∈ LorentzWavePair.hermitianSubspace ∧ FullSpinLorentz.tensorConjugation ((fun a => star (π a)) ⊗ₜ[ℂ] π) = (fun a => star (π a)) ⊗ₜ[ℂ] π) ∧
       (∀ A : FullSpinGroup.Spin, (IsRealLorentzSpin A ↔ spinConj A = A)) ∧ IsRealLorentzSpin FullSpinGroup.central ∧
       ∀ π : Fin 2 → ℂ, π ≠ 0 → (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) = -i3TwistorCol 0 π ∧ i3LorentzNullMom (-π) = i3LorentzNullMom π) ∧
      ((∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {chartSwap : ι → ι} {rbar r : MPt → ι → H3ModQ → Prop}
          (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar), IsIndependentOperatorObjectV2 Lam O →
          (∀ {J_aff : CalibratedAffineHom ι ι} {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym} {jMod : ι → OpModSec → OpModSec}
              (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
              IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C → RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp TOp TOp ZOp ZOp jMod jMod (fun _ => f1ZOne)) ∧
          (∀ {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym} {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {P_u P_u' : ι → F1ZSym}
              (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
              (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r),
              IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 → IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
              RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P_u →
              RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff1 JOp2 JOp1 TOp2 TOp1 ZOp2 ZOp1 jMod2 jMod1 (fun i => f1ZAdjoint 0 (P_u i)) ∧
              (RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P_u' →
                ∃ W_eq : ι → Set F1PhasePt, SkyCoversReal O chartSwap J_aff1 J_aff2 W_eq ∧
                  ∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                    W_eq i ⊆ opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff1) i (chartSwap i) ∩
                      opCompDtgt (conjOpTuple O) O (conjCalibratedAffineHom J_aff2) i (chartSwap i) ∧
                    f1ZEqOn (W_eq i) (P_u' i) (P_u i))) ∧
          (∀ {J_aff1 J_aff2 J_aff3 : CalibratedAffineHom ι ι} {JOp1 JOp2 JOp3 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 TOp3 : ι → ι → F1ZSym} {ZOp1 ZOp2 ZOp3 : ι → F1ZSym} {jMod1 jMod2 jMod3 : ι → OpModSec → OpModSec} {P12 P23 : ι → F1ZSym}
              (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
              (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r)
              (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff3).base 0) r),
              IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 → IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 → IsRootedOpRealStructureV1 O J_aff3 chartSwap JOp3 TOp3 ZOp3 jMod3 Cbar C3 →
              RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P12 → RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff3 JOp2 JOp3 TOp2 TOp3 ZOp2 ZOp3 jMod2 jMod3 P23 →
              RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff3 JOp1 JOp3 TOp1 TOp3 ZOp1 ZOp3 jMod1 jMod3 (fun i => f1ZProd 0 0 (P23 i) (P12 i)))) ∧
       (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
          {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
          {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {c1 c2 : OpPhysicalComparison ι ι} {rbar r : MPt → ι → H3ModQ → Prop}
          (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c1.affHom.base 0) r) (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c2.affHom.base 0) r),
          IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam (conjOpTuple O) → h4HasLocalSkyModuleDataV1 O (c1.affHom.base 0) → h4RootSliceStandardAtV1 C1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ C1 = C2) →
          c1.affHom = conjCalibratedAffineHom J_aff1 → c2.affHom = conjCalibratedAffineHom J_aff2 → c1.spin = c2.spin →
          (∀ i, c1.kOp i (chartSwap i) = JOp1 i ∧ c2.kOp i (chartSwap i) = JOp2 i ∧ c1.FMod i (chartSwap i) = jMod1 i ∧ c2.FMod i (chartSwap i) = jMod2 i) →
          (∀ i j, c1.TOp i j (chartSwap i) (chartSwap j) = TOp1 i j ∧ c2.TOp i j (chartSwap i) (chartSwap j) = TOp2 i j) →
          IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c1 Cbar C1 → IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c2 Cbar C2 →
          (∀ h1 : c1.affHom.base 0 = (conjCalibratedAffineHom J_aff1).base 0, IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar (h1 ▸ C1)) →
          (∀ h2 : c2.affHom.base 0 = (conjCalibratedAffineHom J_aff2).base 0, IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar (h2 ▸ C2)) →
          (RootedOpRealEquivV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 ↔ CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2)) ∧
       (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ},
          IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2 →
          (∀ {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
              (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs) (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt) (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
              h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
              IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2 →
              (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin))) ∧
          (∀ {rhoB : ℝ} {EB : Point → Matrix Index Index ℂ} {phiB psiB : Point → Point} {c cA cB : OpPhysicalComparison ι κ} {rbar : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
              (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar) (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt) (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rt),
              IsIndependentOperatorObjectV2 Lam (conjOpTuple O1) → h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) → h4RootSliceStandardAtV1 CtA → (∀ h0 : cA.affHom.base 0 = cB.affHom.base 0, h0 ▸ CtA = CtB) →
              IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rhoB EB phiB psiB c.affHom c.spin →
              cA.affHom = h4CompAffHom (opToCalibratedAffine O1) (conjCalibratedAffineHom J1) c.affHom → cA.spin = c.spin →
              cB.affHom = h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (conjCalibratedAffineHom c.affHom) (conjCalibratedAffineHom J2) → cB.spin = spinConj c.spin →
              IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cA Cbar1 CtA → IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cB Cbar1 CtB →
              (OpPhysicalHomEquivV2 (conjOpTuple O1) O2 cA cB ↔ IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c))) ∧
       (g5RulingSwapMatrix.det = -1 ∧ g5IsCompatibleLorentzPhase Complex.I ∧ f1CalibratedConePt ∈ g5RealConeLocus ∧
        IsRealLorentzSpin 1 ∧ IsRealLorentzSpin FullSpinGroup.central ∧ FullSpinGroup.central ≠ 1 ∧ realLorentzMatrix FullSpinGroup.central = 1 ∧ IsSOPlus13 (realLorentzMatrix FullSpinGroup.central))) ∧
      ((∃ (O_flat : IndependentOperatorTuple P1P1Chart) (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart) (JOp : P1P1Chart → F1ZSym → F1ZSym) (TOp : P1P1Chart → P1P1Chart → F1ZSym) (ZOp : P1P1Chart → F1ZSym) (jMod : P1P1Chart → OpModSec → OpModSec) (comp_flat : OpPhysicalComparison P1P1Chart P1P1Chart)
          (Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => conjOpTuple O_flat) (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_flat).modDom 0 i))
          (C_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => O_flat) (fun _ => (conjCalibratedAffineHom J_aff).base 0) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i)),
          HasConjRealStructureAt (0 : ℝ) O_flat J_aff (fun p => (p.2, p.1)) JOp TOp ZOp jMod comp_flat Cbar_flat C_flat) ∧
       (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}, IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)) ∧
       (∀ {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι} {r0 : MPt → ι → H3ModQ → Prop}
          (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
          IsIndependentOperatorObjectV2 (Λ : ℂ) O → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff → h4RootSliceStandardAtV1 C0 →
          (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ), P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
          ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n) (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
            (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec) (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ), letI := fγ
            ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
              (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)) (old : γ → α),
              IsOpFiniteRefinementV2 O R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧ IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧ IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
              IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
              CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O)) (h4CompAffHom (opToCalibratedAffine O) h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
              (∀ a : γ, (0 : MPt) ∈ C0.X (old a) ∧ C0.index (old a) = ref (C.index a)) ∧
              h4SameOriginalRootSliceV1 C0 C old ∧
              (∀ (a : γ) (s : MPt) (q : H3ModQ), (C.line a).frame.line (s, q) = (C0.line (old a)).frame.line (0, q)) ∧
              (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), C.flat s I z = lam * C0.flat 0 I z) ∧
              (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 → ∀ (s : MPt), C.flat s = C0.flat 0) ∧
              HasConjRealStructureAt Λ R J_aff_R chartSwap JOp TOp ZOp jMod comp_R Cbar C) ∧
       (∀ {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField}, IsIndependentOperatorObjectV2 (Λ : ℂ) O → CalibratedAffineRecovers (opToCalibratedAffine O) g →
          IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) → ∃ J_aff : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff) ∧
       (∀ {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β] {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ}
          {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites) (p : H1PassiveParameterV1 k) (Λ_r : ℝ),
          p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R → L p.1 p.2 = (Λ_r : ℂ) →
          (∀ J_p : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p →
            ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
              (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι) (chartSwap_p : Fin n → Fin n)
              (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι)
              (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
              (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym) (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec) (comp_p : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ), letI := fγ
              ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple R_p) (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R_p).modDom 0 c))
                (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c)) (old_p : γ → α),
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
                IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧ (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
                h_to_p.base = id ∧ h_from_p.base = id ∧
                IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
                IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
                  (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
                    (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p)
                    (conjCalibratedAffineHom h_to_p)) ∧
                (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
                h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
                (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
                (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
                HasConjRealStructureAt Λ_r R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p comp_p Cbar_p C_p) ∧
          (∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g → IsLorentzRealRecordPair (Λ_r : ℂ) (germPlusRecord (Λ_r : ℂ) g) (germMinusRecord (Λ_r : ℂ) g) →
            ∃ J_p : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
