module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_i_2_projective_infinity_structure_v1

/-!
# Theorem I.4: Operator, Infinity-Structure, and Point Comparisons (`T_i_4_operator_infinity_point_comparisons_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing **Theorem I.4**
(the v1.1 manuscript, L4989–5012) for all `Λ : ℂ` (including
`Λ = 0`, never dividing by `Λ`), supplying Theorem 9.11 (L1987–2008) with:
1. **Assertion 1**: Both helicity classes in one analytic half-density operator primitive
   (`f1SkewLift`), coupled on `F_{-6} = 24 / ζ` (`p95NegArray`/`p95NegWitness`/`f1NegExampleSym`)
   with positive `pr`-projectibility, negative non-projectibility, and mixed-bracket nonclosure;
   two-wave mixed Einstein defect & repair (`P92DualRing`, `D5Q 5`); bilateral weight-`2`/`-6`
   residue records; and finite/analytic nonlinear gluing (`F.1`, `F.6`, `F.7` including the genuine
   order-`3` pure skew-lift Moyal discrepancy `W_3 ∈ 1 + F_{-1} ⊗ A_3` with `(W_3)_{-1} ≠ 0`)
   plus `§F.4` quantization uniqueness.
2. **Assertion 2**: For every `IsIndependentOperatorObjectV2 Λ O`, Definition I.2 infinity admission
   ↔ calibrated parallel normal tractor & rank-4 local-twistor infinity forms (with the `Λ`-only
   rank-4 / rank-2 infinity-twistor algebra hoisted unconditionally for all `Λ : ℂ`, zero division
   by `Λ`, `ActualSpinConnection` intertwining, external `ε_P` transport, converse + round-trip,
   null-span parallelism, flat `12C` test, rooted & inner-unit naturality); plus Lemma I.1 reduction
   defect coupled directly to Proposition H.5 clock & D.9 correction on the same trial witness and
   the same non-vacuously certified radius `r > 1`, and global `IsP59RepairPresentation` over an
   open neighborhood `U` with `a.retained ⊆ U ⊆ a.base`.
3. **Assertion 3**: Compact point modules (`I2IsCompactPointObject O`) → H.3 shared 3-edge descent
   (with `frame` tied to `Rcal.squareCoord`, inverse standardizations `(F, FInv)`, `g2IsTangentConeFlow`,
   and analyticity of `τ`), saturated refinement identity with central-spin distinction, and
   retained-compact jet gluing; coupled on `RawCentralContactSeed`, the contact normal sequence,
   `H⁰(Q, 𝓛|_Q) ≃ ℂ⁴`, and 1D first-jet null Segre quadric kernel, plus quadric fiberwise constancy,
   4D straightening, Čech total normal cohomology (`h⁰ = 4 + d, H¹ = 0`) & Segre incidence ranks,
   and 4-grid classifying uniqueness; complete-sky cone `𝒬̂`, Schur lemma, unitary-associator module
   descent, and whole-parameter framing; rooted comparison assembly / intertwiner (`W_op ⊆ Dtgt1 ∩ Dtgt2`,
   two-sided unitarity) / counit uniqueness / equivalence / unconditional same-atlas faithfulness iff
   (`OpPhysicalHomEquivV2 ↔ CalibratedAffinePhysicalArrowGermEq`, including `FMod`); Lorentz sky `S²`
   & `U(1)` phase-scaled fibers; and operator/module real-structure transport & H.4 uniqueness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix TensorProduct

/-- Theorem I.4 (manuscript L4995–5012): operator/helicity primitive & nonlinear gluing,
holomorphic infinity / tractor / rank-four local-twistor equivalence with Lemma I.1 + Prop H.5
pre-admission defect removal, and compact point-module / 4D family / Lorentz-sky / rooted
comparison structure. -/
def T_i_4_operator_infinity_point_comparisons_v1 : Prop :=
  let g3Semi : Set F1PhasePt → Set G1ModPt → Set G1ModPt → (F1ZSym → F1ZSym) →
      (G1ModForm → G1ModForm) → Prop := fun U_src W_src W_tgt φ τ =>
    (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
    (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
    (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g → g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
    (∀ d c f, g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
    (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))
  let SkyCoversOp : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ → (ι → κ → Set F1PhasePt) → Prop :=
    fun O₁ O₂ c₁ c₂ W =>
      ∀ (i : _) (j : _) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z
        let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
        atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i → atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
        atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j → atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W i j
  -- === ASSERTION 1: Helicity operator primitive, mixed bracket/defect, residues, nonlinear gluing ===
  (-- (1a) Both helicities in one skew half-density primitive, commutator, and coupled F_{-6}=24/ζ witness
   ((∀ (V : Set F1Coord) (F : F1Coord → ℂ), IsOpen V → AnalyticOnNhd ℂ F V →
       let U : Set F1PhasePt := {q ∈ f1ConicSector | q.1 ∈ V}
       f1IsHomog 1 U (f1PosSourceSym F) ∧ (∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q) ∧
       f1DropIsAnalytic 1 U (f1SkewLift (f1PosSourceSym F)) ∧
       (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift (f1PosSourceSym F)) k q.1 q.2 = -f1SkewLift (f1PosSourceSym F) k q.1 q.2) ∧
       ∀ W : Set P9Pt, IsOpen W → MapsTo p9PosChart W V → IsP95PrProjectible W (p81ContactVector (p9PosLift F))) ∧
    (∀ (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
       let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
       f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧
       ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q) ∧
    (∀ (V : Set P9Pt) (h k : P9Pt → ℂ), IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
       ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
         f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h)))
           (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q = f1HomLift (p9Bracket h k) q) ∧
    (CechNormalArray (-6) p95NegArray ∧
     (∀ (w : CechFiber) (ζ : ℂ), ζ ≠ 0 → cechNormalSeries (-6) p95NegArray (w, ζ) = 24 / ζ) ∧
     (∀ y : P9Base, y 2 ≠ 0 → derivedDualClass p95NegArray (![y 0, y 1], y 2) = p95NegWitness y) ∧
     (let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
      (∀ q ∈ S, f1NegSourcePartialSum p95NegArray 0 q = f1NegExampleSym q ∧ f1HomLift (p9NegLift p95NegWitness) q = f1NegExampleSym q) ∧
      f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧
      ∀ k, ∀ q ∈ S, f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 = -f1SkewLift f1NegExampleSym k q.1 q.2) ∧
     ∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
       let hPlus := p9PosLift p95NegWitness; let hMinus := p9NegLift p95NegWitness
       hPlus ∈ p9PosLiftSpace U ∧ hMinus ∈ p9NegLiftSpace U ∧ p9Bracket hPlus hMinus ∉ p9LiftSum U ∧
       (∃ x ∈ U, x 2 * x 4 * x 0 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3) ≠ 0) ∧
       IsP95PrProjectible U (p81ContactVector hPlus) ∧
       ¬ IsP95PrProjectible U (p81ContactVector hMinus) ∧ ¬ IsP95PrProjectible U (fun x => -p81ContactVector hMinus x) ∧
       ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ U → f1HomLift hMinus q = f1NegExampleSym q ∧
         f1Principal 1 (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift hPlus)))
           (f1OfDrop 1 (f1SkewLift (f1HomLift hMinus)))) q = f1HomLift (p9Bracket hPlus hMinus) q)) ∧
   -- (1b) Mixed Einstein defect & explicit repair (Prop 9.2) and bilateral residue records (Thm 3.1)
   (((∀ (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ),
       let g := p92TwoWaveMetric R t s f q; let gInv := p92TwoWaveInv R t s f q
       g * gInv = 1 ∧ g.det = 1 ∧ p92Scalar g gInv = 0 ∧
       (∀ b c : Index, p92Ricci g gInv b c = if b = p92X ∧ c = p92X then
         p92Half R * MvPolynomial.C (t * s) * p92EvalCoord R p92X q * p92EvalCoord R p92U f.derivative.derivative else 0) ∧
       p92Ricci (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q) = 0 ∧
       p92Ricci (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q) = 0 ∧
       (∀ a' b' c' d', p92ReadMinus (p92Curv (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q)) a' b' c' d' = 0) ∧
       (∀ a b c d, p92ReadPlus (p92Curv (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q)) a b c d = 0)) ∧
     (let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2; let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
      let Hts : P92Poly P92DualRing := MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
      let gRep := p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts; let gRepInv := p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts
      p92T * p92S ≠ 0 ∧ p92SchoutenTF gA gAInv = (MvPolynomial.C (p92T * p92S) : P92Poly P92DualRing) • p92LiftTensor P92DualRing p92A5 ∧
      d5Div p92A5 = 0 ∧ (∀ phi : D5Poly, d5Hess0 phi ≠ p92A5) ∧
      (∃ hA5 : p92A5 ∈ d5SymTF (5 - 2), Submodule.Quotient.mk ⟨p92A5, hA5⟩ ≠ (0 : D5Q 5)) ∧
      d5Trace p92RepairTensor = 0 ∧ d5Div p92RepairTensor = 0 ∧
      gRep * gRepInv = 1 ∧ gRep.det = 1 ∧ p92Ricci gRep gRepInv = 0 ∧ p92Scalar gRep gRepInv = 0)) ∧
    ((∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U ∧
        ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ,
          DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
          ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (F p - cechDiff 2 aN aS p)) ∧
     (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
        (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderPlus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n => cechNormalTerm 2 (residuePlusArray U) n p) (residueEncoderPlus U p)) ∧
        ∀ U' : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
          CechCohomologous 2 δ₁ ρ₁ (residueEncoderPlus U) δ₂ ρ₂ (residueEncoderPlus U') → U = U') ∧
     (∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F → ∃ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U ∧
        ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧ ∃ aN aS : CechPt → ℂ,
          DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧ DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
          ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (F p - cechDiff (-6) aN aS p)) ∧
     (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
        (∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderMinus U) ∧ ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n => cechNormalTerm (-6) (residueMinusArray U) n p) (residueEncoderMinus U p)) ∧
        ∀ U' : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U' → ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
          CechCohomologous (-6) δ₁ ρ₁ (residueEncoderMinus U) δ₂ ρ₂ (residueEncoderMinus U') → U = U'))) ∧
   -- (1c) Finite & analytic nonlinear operator gluing (Thms F.1, F.6, Prop F.7) & quantization uniqueness (§F.4)
   ((∀ (ι : Type) (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt) (O3 : ι → ι → ι → Set F1PhasePt)
       (O4 : ι → ι → ι → ι → Set F1PhasePt) (φ0 : ι → ι → F1ZSym → F1ZSym)
       (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Hlog : ι → ι → ℕ → F1PhasePt → ℂ),
       f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 →
       (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) →
       (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) → (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) →
       (∀ (N : ℕ) (i j k : ι) (a : Fin 3),
         let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
         let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • 1
         ∀ q ∈ O3 i j k, f1JetClassicalExp N (H_N i j) (f1JetClassicalExp N (f1JetExtendScalar N (E0 i j) (H_N j k))
           (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) →
       ∀ N : ℕ,
         let H_N := fun u v q => ∑ r ∈ Finset.range (N + 1), (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
         let B_N := fun u v => f1JetOfCoeffs N fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
         let B_hi := fun u v => f1JetOfCoeffs (N + 1) fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
         f1IsFiniteCoherentDescent N U O O3 O4 (fun u v => f1FiniteOverlapMap N (φ0 u v) (B_N u v))
           (fun u v w => f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w))
           (fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)) ∧
         (∀ i j, f1JetIsUnitary N N (O i j) (f1JetExp N (B_N i j))) ∧
         ∀ i j k, f1JetEqOn N (O3 i j k)
           (f1JetTrunc N (f1FiniteTripleUnit (N + 1) (φ0 i j) (B_hi i j) (B_hi j k) (B_hi i k)))
           (f1FiniteTripleUnit N (φ0 i j) (B_N i j) (B_N j k) (B_N i k))) ∧
    (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
       (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool) (U : ι → Set F1PhasePt)
       (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
       (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
       (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
       (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt),
       f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ →
       let B_fwd := fun i j a μ => f1OfDrop 1 (f1SkewLift (H i j a μ))
       let φ := fun i j a μ => f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
       let B_act := fun i j a μ => f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ) (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
       let E_cl := fun i j a μ => f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
       let C := fun i j k a μ => f4NegUnitZ (fun τ => f4TripleGen (φ i j τ μ 1) (φ j k τ μ 1) (φ k i τ μ 1) (B_act i j τ μ) (B_act j k τ μ) (B_act i k τ μ)) a
       (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧ f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl ∧
       ∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
         f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧ ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q) ∧
    (∀ (N : ℕ) (R_a : ℝ) (U : Set F1PhasePt) (B : ℂ → F1ZSym),
       0 < R_a → U ⊆ f1ConicSector → f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U B →
       (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn U (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
       let b := fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
       (∀ t : ℂ, f1JetIsUnitary N N U (f4FiniteFundUnitAt N b t)) ∧
       ∃ X_N : F1JetSym N, (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧ f1JetInIdeal N U X_N ∧
         f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧ f1JetEqOn N U (f1JetExp N X_N) (f4FiniteFundUnit N b)) ∧
    (∃ (H_an : ℂ → F1PhasePt → ℂ) (H_old : ℕ → F1PhasePt → ℂ),
       AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => H_an x.1 x.2) (Metric.ball (0 : ℂ) 2 ×ˢ f1ConicSector) ∧
       (∀ a ∈ Metric.ball (0 : ℂ) 2, f1IsHomog 1 f1ConicSector (H_an a)) ∧
       (∀ r, 1 ≤ r → r ≤ 3 → AnalyticOnNhd ℂ (H_old r) f1ConicSector ∧ f1IsHomog 1 f1ConicSector (H_old r)) ∧
       let B_an := fun a => f1OfDrop 1 (f1SkewLift (H_an a))
       let B_old := f1JetOfCoeffs 3 fun r => if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (H_old r))
       let W := f4FiniteEquivUnit 3 (f4FiniteFundUnit 3 fun k d y p =>
         ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0) B_old
       f1JetIsNormalizedUnit 3 f1ConicSector W ∧ f1JetIsUnitary 3 0 f1ConicSector W ∧
       ∃ q ∈ f1ConicSector, f1JetCoeff 3 3 W (-1) q.1 q.2 ≠ 0) ∧
    (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym), IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
       (∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V → f1IsStructuredLocalAuto V ψ) →
       ∃ P : F1ZSym, f1ZIsFormalAnalytic 0 U P ∧ f1FirstUnitClass U P ∧
         f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧ f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
         (∀ m A, f1ZIsFormalAnalytic m U A → f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P))) ∧
         (∀ G, f1ZIsFormalAnalytic 0 U G → f1FirstUnitClass U G → f1ModFNeg2 U (ψ G) G)))) ∧
  -- === ASSERTION 2: Holomorphic infinity ↔ parallel tractor & rank-4 forms; Lemma I.1 + Prop H.5 ===
  (-- (2a) Coupled forward chain on any `IsIndependentOperatorObjectV2 Λ O` + unconditional rank-4 algebra & curved spin transport
   ((∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Λ O →
       I2IsAdmittedProjectiveInfinity Λ (i2OfOperator O) ∧ I2IsCompactPointObject O ∧
       (∀ Λ' : ℂ, IsCalibratedAffineObject Λ' (i2ToCalibratedAffine (i2OfOperator O)) → Λ' = Λ) ∧
       ∃ gE : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) gE ∧
         (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g' → g' =ᶠ[𝓝 (0 : Point)] gE) ∧
         IsMarkedEinsteinGerm Λ gE ∧
         ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = O.e0 →
           let gAux := normalRescaledMetric gE ω; let I := normalProlongationI gAux ω
           I3IsCalibratedParallelNormalTractor Λ gAux I O.e0 O.beta0 ∧
           (∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index, normalTraceFreeHessianSchouten gAux ω x a b = 0) ∧
           (∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ) ∧
           normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
           ∀ᶠ x in 𝓝 (0 : Point), normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ ∧
             i3ExteriorSquareOfTractor (normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x)) = i3InfinityCov (Λ / 6)) ∧
    ((∀ Λ : ℂ,
        i3InfinityCov (Λ / 6) * i3InfinityContra (Λ / 6) = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
        i3InfinityContra (Λ / 6) * i3InfinityCov (Λ / 6) = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
        2 * i3Pfaffian4 (i3InfinityCov (Λ / 6)) = -Λ / 3 ∧ i3VolumeDual4 (i3InfinityCov (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
        i3ExtInfinityCov (i3ExtLambdaP Λ) = i3InfinityCov (Λ / 6) ∧ i3ExtInfinityContra (i3ExtLambdaP Λ) = i3InfinityContra (Λ / 6) ∧
        (Λ ≠ 0 → LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6))) = ⊥ ∧ LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6))) = ⊤) ∧
        (Λ = 0 → IsCompl (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) ∧
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
          Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
        ∀ g : FullSpinGroup.Spin,
          (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov (Λ / 6) * i3FullSpinMatrix g⁻¹ = i3InfinityCov (Λ / 6) ∧
          i3FullSpinMatrix g * i3InfinityContra (Λ / 6) * (i3FullSpinMatrix g).transpose = i3InfinityContra (Λ / 6)) ∧
     (∀ (g inverse : MetricField) (x : Point), x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) →
        (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
        ∀ (a : Index) (Λ : ℂ) (v μ dμ : Point) (σ dσ ρ dρ : ℂ),
          let U := ActualSpinConnection.unprimed g inverse x a; let V := ActualSpinConnection.primed g inverse x a
          i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v))
              (i3ExteriorSquareMap dσ (i3SolderMat dμ) dρ) (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) =
            i3ExteriorSquareMap (dσ - metricPair FixedTangent.metric v μ)
              (i3SolderMat (dμ + (MetricFrameConnection.frameConnection g inverse x a).mulVec μ + ((Λ / 6) * σ + ρ) • v))
              (dρ - (Λ / 6) * metricPair FixedTangent.metric v μ) ∧
          i3CovExtDeriv (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
     (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (ω π : Fin 2 → ℂ), i3ExtTransportRHS c t ω π = -(i3SpinConnBlock c t).mulVec (i3TwistorCol ω π)) ∧
     (∀ (R : Type) [CommRing R] [Algebra ℂ R] (c : R),
        i3InfinityCovOver R c * i3InfinityContraOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
        2 * i3Pfaffian4Over (i3InfinityCovOver R c) = -2 * c ∧ (i3InfinityCovOver R c).det = c ^ 2) ∧
     (Function.Injective i3FullSpinMatrix ∧ i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ i3FullSpinMatrix FullSpinGroup.central ≠ 1))) ∧
   -- (2b) Converse equivalence, round-trip, null-span parallelism, flat 12C test, rooted & inner naturality
   ((∀ (Λ e0 beta0 : ℂ) (gAux : MetricField) (I : Point → Fin 6 → ℂ),
       I3IsCalibratedParallelNormalTractor Λ gAux I e0 beta0 →
       let σ := fun y => I y 0; let gE := normalRescaledMetric gAux (fun y => (σ y)⁻¹)
       (∀ᶠ x in 𝓝 (0 : Point), I x = normalProlongationI gAux σ x ∧
         (∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0) ∧ normalProlongationLambda gAux σ x = Λ) ∧
       IsMarkedEinsteinGerm Λ gE ∧
       ∃ (ι : Type) (_ : Fintype ι) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C ∧
         CalibratedAffineRecovers C gE ∧ C.e0 = e0 ∧ C.beta0 = beta0 ∧ IsCalibratedAffineProjectiveExt C) ∧
    (∀ (Λ : ℂ) (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ) (gE : MetricField),
       IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
       CalibratedAffineRecovers C₁ gE → CalibratedAffineRecovers C₂ gE →
       (∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h ∧ h.base =ᶠ[𝓝 0] id) ∧
       (∃ hInv : CalibratedAffineHom κ ι, IsCalibratedAffineComparison C₂ C₁ hInv ∧ hInv.base =ᶠ[𝓝 0] id) ∧
       (let u := C₂.e0 / C₁.e0; u ≠ 0 ∧ C₂.beta0 * u ^ 2 = C₁.beta0)) ∧
    (∀ (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point), (∀ a b : Index, g x a b = g x b a) → (g x).det ≠ 0 →
       ((∀ v : Point, metricPair (g x) v v = 0 → normalTractorD g I x v = 0) ↔ ∀ v : Point, normalTractorD g I x v = 0)) ∧
    ((∀ C : ℂ, i3FlatTestDensity C 0 = 1 ∧ (∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0) ∧
        (∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C) ∧
        I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 ∧
        IsMarkedEinsteinGerm (12 * C) (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹))) ∧
     (∀ C₁ C₂ : ℂ, C₁ ≠ C₂ → i3FlatTestDensity C₁ 0 = i3FlatTestDensity C₂ 0 ∧
        fderiv ℂ (i3FlatTestDensity C₁) 0 = fderiv ℂ (i3FlatTestDensity C₂) 0 ∧
        normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₁) 0 ≠ normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₂) 0)) ∧
    (∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' → ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
       IsIndependentOperatorObjectV2 Λ O₂ → CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
       IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
       ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
         IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
         ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧ ∀ (ι α β : Type) [Fintype α] [Fintype β] (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
           IsIndependentOperatorObjectV2 Λ O₁ → CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
           ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' → ∀ (comp : OpPhysicalComparison ι κ)
             {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
             (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => 0) rs)
             (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => comp.affHom.base 0) rt),
             IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
               IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
               IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
               (i3FullSpinMatrix comp.spin⁻¹).transpose * i3InfinityCov (Λ / 6) * i3FullSpinMatrix comp.spin⁻¹ = i3InfinityCov (Λ / 6)) ∧
    (∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
       (c₁ c₂ : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym), OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P →
         CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) c₁.affHom c₂.affHom ∧
         c₁.spin = c₂.spin ∧ i3FullSpinMatrix c₁.spin = i3FullSpinMatrix c₂.spin ∧
         ∃ W_op : ι → κ → Set F1PhasePt, SkyCoversOp O₁ O₂ c₁ c₂ W_op ∧
           (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧ W_op i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j) ∧
           ∀ (i : ι) (j : κ) (V_src V_tgt : Set F1PhasePt),
             IsOpen V_src → f1IsConic V_src → V_src ⊆ O₁.UOp i → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
             MapsTo (opCompPhaseMap O₁ c₁.affHom i j) V_tgt V_src → MapsTo (opCompPhaseMap O₁ c₂.affHom i j) V_tgt V_src →
             ∀ A : F1ZSym, f1ZIsAnalytic 0 V_src A → f1FirstUnitClass V_tgt (c₁.kOp i j A) →
               f1ModFNeg2 V_tgt (c₂.kOp i j A) (c₁.kOp i j A) ∧ ∀ q ∈ V_tgt, f1UnitLog (c₂.kOp i j A) q = f1UnitLog (c₁.kOp i j A) q)) ∧
   -- (2c) Lemma I.1 reduction defect DIRECTLY COUPLED to Prop H.5 clock & D.9 correction on the SAME trial & radius
   ((∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
       (N : ℕ) (p : GenerationParam k), HasNonCircularSec5TrialStageAt P a E N p →
       let C := E.trial N p; let R := E.trialReadout N p; let R' := strictTrialRebundle C R; let L := R'.lift
       (∀ (ε : ℂ) (i j : K5Chart) (z : P9Pt), h5TrialPointMap L ε i j = ft4PolyTransition C.point ε i j ∧
         finiteSourceOpticalMatrix L ε i j z = !![1, 0; 0, strictContactMultiplier C ε i j z] * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z ∧
         (finiteSourceState L ε i z 0 ≠ 0 → finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0 →
          let phi := h5TrialPointMap L ε i j; let si := h5TrialState L ε j; let sj := h5TrialState L ε i
          let B := finiteSourceOpticalMatrix L ε i j; let T := p57Adapt phi si sj B z
          pI1TrialDefect phi si sj B z = finiteSourceOpticalDefect L ε i j z ∧ pI1AdaptedDefect phi si sj B z = ![1 - T 0 0, -T 1 0] ∧
          (finiteSourceOpticalDefect L ε i j z = 0 ↔ pI1AdaptedDefect phi si sj B z = 0) ∧
          ∀ c : ℂˣ, (B z).det = (c : ℂ) → (finiteSourceOpticalDefect L ε i j z = 0 ↔ IsPI1CalibratedAffineReduction phi si sj B (fun _ => c) z))) ∧
       (∀ i j, ∀ z ∈ C.overlap i j,
         (∀ᶠ ε in 𝓝 (0 : ℂ),
           let u := finiteSourceState L ε j (ft4PolyTransition C.point ε i j z)
           let τ := h5TrialTargetClock C R ε i j z
           deriv τ 0 = (u 0)⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * u 1 * (u 0)⁻¹ ^ 3) ∧
         ∀ b : Fin 2, jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
           (-1 / 2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N + 1) = trialActualDefectAtOrder N R' i j z b) ∧
       HasH5D9ExecutedStage P a E N p ∧
       ∃ r : ℝ, 1 < r ∧
         (∀ m, h5TrialClockCochain C R r m = trialActualDefectCochain N R' m ∧
           h5TrialClockCochain C R r m = h5D9Cochain C R r m) ∧
         (∀ n : ℕ,
           let m := n + 2
           ∃ (hr : WKernelZ1 r m (h5TrialClockCochain C R r m))
             (E_iso : WWeightedH1 r m ≃ₗ[ℂ] D5Q m),
             (∀ (r₀ : wKernelCocycles r m) (A : d5SymTF n) (u : WChart0),
               WConnects r m r₀ A.1 u → E_iso (Submodule.Quotient.mk r₀) = Submodule.Quotient.mk A) ∧
             E_iso (Submodule.Quotient.mk (⟨h5TrialClockCochain C R r m, hr⟩ : wKernelCocycles r m)) =
               (E.stage (N + 1) p).opticalClass m) ∧
         H5D9CorrectionAt P a E N p r (h5TrialClockCochain C R r)) ∧
    ((∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R) (sj : Zj → P57State R)
        (B : Zj → P57Matrix R) (c : Zj → Rˣ) (z : Zj),
        (B z).det = (c z : R) → (pI1TrialDefect phi si sj B z = 0 ↔ IsPI1CalibratedAffineReduction phi si sj B c z)) ∧
     (∃ B : Unit → P57Matrix P92DualRing,
        let s0 : Unit → P57State P92DualRing := fun _ => (1, 0)
        (B ()).det = 1 ∧ B () = (1 : P57Matrix P92DualRing) + !![0, 0; p92T * p92S, 0] ∧
        pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧ ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => 1) ())) ∧
    (∃ P : GenerationPresentation, IsP59RepairPresentation P ∧
      (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a → ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ U ⊆ a.base ∧ HasFamilyUniformSec5TranscriptV2 P a E ∧ ∀ p ∈ U, ∀ N, HasH5D9ExecutedStage P a E N p) ∧
      (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a → ∃ E : Sec5ExecutionTranscript 0,
        HasFamilyUniformSec5TranscriptV2 P (singleGenerationInput Λ a) E ∧ ∀ N, HasH5D9ExecutedStage P (singleGenerationInput Λ a) E N 0)))) ∧
  -- === ASSERTION 3: Compact simple modules → 4D point family, Lorentz sky S², rooted comparisons ===
  (-- (3a) Coupled on `IsIndependentOperatorObjectV2 Lam O`: H.3 shared 3-edge descent, saturated identity, & compact jets
   ((∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι), IsIndependentOperatorObjectV2 Lam O →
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
             let raw := fun a b t μ d f => g2TangentEvol (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ)))
               (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) (opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))) t
             let oldAngle := fun a z v => p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
             let root := fun a b z q => let w := (G a).U (z, q); O.rootTrans (I a) (I b) z β.1 β.2 (w 0, w 1) * frame b (z, ((G b).point z w).2.1) / frame a (z, q)
             let τ := fun a b t μ d f => g1ModSmul (root a b (x + t • μ) (((G a).point (x + t • μ) u).2.1) / g3LeadingCoeff (raw a b t μ 0) (((G a).point (x + t • μ) u).2.1, 1)) (raw a b t μ d f)
             IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
             (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a) ∧
               IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ h4ReferenceSkyPhaseV1 0 1 ∈ U a ∧
               IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧
               0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ h4ReferenceSkyPhaseV1 0 1 ∈ Nphase a ∧
               Nphase a ⊆ Parent a ∧ Nphase a ⊆ U a ∧ g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
             Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
             IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
             (∀ a, let χstd := fun q : H3ModQ =>
                 let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
               let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
               IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧
               IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
               OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
               h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
               h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
               (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
               (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
             (∀ a b : Fin 3, a < b →
               IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
               ∀ μ ∈ Ω, g2IsTangentConeFlow (Metric.ball (0 : ℂ) r) (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
                 (fun v => f1ZSub (B a v μ) (ψ a b v μ (B b v μ))) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ)) ∧
             ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω,
               let z := x + t • μ
               z ∈ Rcal.base ∧
               (∀ a, ((G a).point z u).2.1 ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                 ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧
                   frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                     (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
               f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
               (∀ m P, f1ZIsAnalytic m (Nphase 2) P → f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P))
                 (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
               (∀ a b : Fin 3, a < b → (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧ g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                 (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter b)) f → g1ModIsAnalytic d (g1ConeDom (Vouter a)) (τ a b t μ d f)) ∧
                 ∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d (g1ConeDom (Vouter b)) f →
                   g1ModEqOn (g1ConeDom (Vouter a)) (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
               ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f → g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f)) (g3ActDeg0 (C t μ) (τ 0 2 t μ d f))) ∧
       (∀ [Fintype ι] (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
         IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O) rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
         ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
           IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
           IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
           IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
           ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) ∧
           ∀ {α : Type} [Fintype α] {rt : MPt → Fin n → H3ModQ → Prop}
             (CR : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => R) (fun _ => 0) rt) (spin : FullSpinGroup.Spin)
             (W : H4RootedPhysicalSliceWindowV1 (h := (h4IdOpComparison R spin).affHom) (k := (h4IdOpComparison R spin).kOp) CR CR),
             h4GluedSliceWindowSlitMarkComparisonV1 W (h4IdOpComparison R spin).FMod)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (D_t : Set ℂ) (K_param : Set E) (W_op : Set F1PhasePt) (W_mod : Set G1ModPt) (m : ℤ)
       (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm) (ι : Type) (Ω_chart : ι → Set E),
       IsOpen D_t → IsCompact K_param → IsOpen W_op → f1IsConic W_op → IsOpen W_mod → (∀ α : ι, IsOpen (Ω_chart α)) → K_param ⊆ ⋃ α : ι, Ω_chart α →
       (∀ α : ι, f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧
         (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
         (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
         (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
         (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
           (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧ (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
         (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) →
       ∃ s : Finset ι,
         let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
         IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧ f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧
         (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op →
           h5JetEq N p (fun z => F_op z.1 d z.2.1 z.2.2) (fun z => G_op z.1 d z.2.1 z.2.2) ∧
           ∀ n ≤ N, iteratedFDeriv ℝ n (fun z => F_op z.1 d z.2.1 z.2.2) p = iteratedFDeriv ℝ n (fun z => G_op z.1 d z.2.1 z.2.2) p) ∧
         (∀ (Kt : Set ℂ) (KW : Set G1ModPt), IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
           ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧
         (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod →
           h5JetEq N p (fun z => F_mod z.1 r z.2.1 z.2.2) (fun z => G_mod z.1 r z.2.1 z.2.2) ∧
           ∀ n ≤ N, iteratedFDeriv ℝ n (fun z => F_mod z.1 r z.2.1 z.2.2) p = iteratedFDeriv ℝ n (fun z => G_mod z.1 r z.2.1 z.2.2) p))) ∧
   -- (3b) Complete 4D physical point family, null Segre quadric, fiberwise constancy, Čech cohomology,
   --      4D straightening, Segre incidence ranks, and joint 4-grid classifying uniqueness (D.1/H.3)
   ((∀ {ι : Type} (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
       (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧
       (∃ eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0, ∀ v, (eL v).val = pol.contactValue v) ∧
       ∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
         let q := fun y => atlasCoord seed.phi (seed.sky a b y) A; let d := (fderiv ℂ q z).toLinearMap
         let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
         Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
         (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
         (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔
           pol.contactValue v a b z A = 0 ∧ ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ∧
         ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧ (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
           ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ), ∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
             identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
    (∀ (d : ℕ) (R : ℝ) (S₀ : Set (Fin (4 + d) → ℂ)) (f : (Fin (4 + d) → ℂ) → P1P1Chart → ℂ × ℂ → (Fin d → ℂ)),
       1 < R → IsOpen S₀ → (∀ z ∈ S₀, ∀ k : Fin d, IsP1P1Cochain0 R (fun σ p => f z σ p k) ∧ IsP1P1Cocycle0 0 0 R (fun σ p => f z σ p k)) →
       let π := fun z => f z (false, false) (0, 0)
       (∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f z σ p = π z) ∧
       ∀ σ₀ : P1P1Chart, ∀ p₀ ∈ p1p1ChartDomain R, AnalyticOnNhd ℂ (fun z => f z σ₀ p₀) S₀ → AnalyticOnNhd ℂ π S₀) ∧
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
          ∀ c : Fin 4 → ℂ,
            let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
            ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ, IsH3TotalNormalSection d R' ET v1 v2 (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
        (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ), IsH3TotalNormalSection d R ET v1 v2 v3 w →
          ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
        (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ) (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
          IsH3TotalNormalSection d R ET v1 v2 v3 w → IsH3TotalNormalSection d R ET v1' v2' v3' w' →
          (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
          (∃! c : Fin 4 → ℂ,
            let C : ℕ → ℕ → ℂ := fun m n => if m = 0 ∧ n = 0 then c 0 else if m = 1 ∧ n = 0 then c 1 else if m = 0 ∧ n = 1 then c 2 else if m = 1 ∧ n = 1 then c 3 else 0
            ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
          ((∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) →
            ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p)) ∧
        (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
          IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw → IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
     (∀ (d : ℕ) (rho zeta : ℂ), (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧
        (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔ ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
        (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧
        ∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔ ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0)))) ∧
    (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
       rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det →
       let evalGrid := fun xb : (Fin 4 → ℂ) × (Fin d → ℂ) => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
       AnalyticAt ℂ evalGrid (0, 0) →
       HasFDerivAt (fun x : Fin 4 → ℂ => evalGrid (x, 0)) (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
       ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)), c₁ 0 = (0, 0) → c₂ 0 = (0, 0) → ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
         (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) → c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂)) ∧
   -- (3c) Complete-sky cone `𝒬̂`, Schur lemma, unitary-associator module descent, whole-parameter framing
   (((∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ, f1IsConeLocalSystem g → ∃ h, f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h) ∧
     (∀ (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ) (h : F1ConeCoverIdx → F1QuadricPt → ℂ),
        q₀ ∈ f1SkyConeSlitDom I₀ → f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
        f1PreservesConeFrame I₀ q₀ v₀ h → ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h I x = 1) ∧
     ¬ f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle (-1))) ∧
    ((∀ (V : Set G1Q) (rZ rTheta : ℝ) (T : G1ModForm → G1ModForm), IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
        g3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id T →
        ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d (g1ConeDom V) f → g1ModEqOn (g1ConeDom V) (T f) (g1ModSmul c f)) ∧
     (∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym) (τij τjk τik : G1ModForm → G1ModForm),
        let U := g1Tube Set.univ 1 1; let W := g1ConeDom Set.univ
        f1ZIsAnalytic 0 U C ∧ f1FirstUnitClass U C ∧ f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
        (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (φij (φjk P)) (f1ZProd m 0 (f1ZProd 0 m C (φik P)) (f1ZAdjoint 0 C))) ∧
        g3Semi U W W φij τij ∧ g3Semi U W W φjk τjk ∧ g3Semi U W W φik τik ∧ g3SatisfiesTripleEq W W C τij τjk τik ∧
        ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧ (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧
        τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1) ∧
     (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S), IsOpen S →
        (∀ g, g4IsRelConeLocalSystem S g → ∃ h, g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem h) ∧
        ∀ (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ),
          g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ → g4IsWholeParamFrame S I_σ σ v₁ → g4IsWholeParamFrame S I_σ σ v₂ →
          (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, I_σ s' = I_σ s) →
          (∃ h, g4IsRelConeLocalSystemIso S g₁ g₂ h ∧ g4PreservesWholeFrame S I_σ σ v₁ v₂ h) ∧
          ∀ h₁ h₂, g4IsRelConeLocalSystemIso S g₁ g₂ h₁ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₁ →
            g4IsRelConeLocalSystemIso S g₁ g₂ h₂ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₂ →
            ∀ s ∈ S, ∀ I, ∀ x ∈ f1SkyConeSlitDom I, h₁ s I x = h₂ s I x) ∧
     (∃ h : ℂ → F1ConeCoverIdx → F1QuadricPt → ℂ, g4IsRelConeLocalSystemIso Set.univ g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem h ∧
        g4PreservesSinglePointFrame (0 : ℂ) ((false, false), false) f1CalibratedConePt 1 h ∧ h 1 ((false, false), false) f1CalibratedConePt ≠ 1))) ∧
   -- (3d) Unconditional rooted comparison assembly, intertwiner, counit uniqueness, equivalence, & same-atlas faithfulness (Thm H.4)
   ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
       {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
       {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
       {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => 0) rs}
       {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt},
       IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
       h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k → h4c2cHasOperatorOverlapUnits O1 O2 h k TOp →
       h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
       (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
         f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
         hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x)) →
       ∀ M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct,
         IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi ⟨h, A, k, TOp, Classical.choose (Classical.choose_spec M)⟩ Cs Ct) ∧
    (∀ {Lam : ℂ} {ι κ α₁ β₁ α₂ β₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
       {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
       (c1 c2 : OpPhysicalComparison ι κ) {rs1 : MPt → ι → H3ModQ → Prop} {rt1 : MPt → κ → H3ModQ → Prop}
       {rs2 : MPt → ι → H3ModQ → Prop} {rt2 : MPt → κ → H3ModQ → Prop}
       (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => 0) rs1)
       (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c1.affHom.base 0) rt1)
       (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1) (fun _ => 0) rs2)
       (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2) (fun _ => c2.affHom.base 0) rt2),
       IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
       IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 Cs1 Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c2 Cs2 Ct2 →
       OpPhysicalHomEquivV2 O1 O2 c1 c1 ∧ (OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
       (∀ {α₃ β₃ : Type} [Fintype α₃] [Fintype β₃] (c3 : OpPhysicalComparison ι κ) {rs3 : MPt → ι → H3ModQ → Prop} {rt3 : MPt → κ → H3ModQ → Prop}
          (Cs3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O1) (fun _ => 0) rs3)
          (Ct3 : H1SlitProjectiveCalibrationAtlasV1 (α := β₃) (fun _ => O2) (fun _ => c3.affHom.base 0) rt3),
         IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c3 Cs3 Ct3 →
         OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c3 → OpPhysicalHomEquivV2 O1 O2 c1 c3) ∧
       (CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin) →
        ∃ (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym), SkyCoversOp O1 O2 c1 c2 W_op ∧
          (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧
            W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
            f1ZIsAnalytic 0 (W_op i j) (P i j) ∧ f1FirstUnitClass (W_op i j) (P i j) ∧
            f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne ∧
            f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne ∧
            ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
              IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j → MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
              ∀ m A, f1ZIsAnalytic m V_src A → f1ZEqOn V_tgt (c2.kOp i j A) (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) ∧
          ∀ i1 i2 j1 j2,
            let W_ov : Set F1PhasePt :=
              {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
                q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
            f1ZEqOn W_ov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2))) (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2))) ∧
       (∀ P P' : ι → κ → F1ZSym, OpNormalizedCompIsoV2 O1 O2 c1 c2 P → OpNormalizedCompIsoV2 O1 O2 c1 c2 P' →
         ∃ W_eq : ι → κ → Set F1PhasePt, SkyCoversOp O1 O2 c1 c2 W_eq ∧
           ∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
             W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
             f1ZEqOn (W_eq i j) (P' i j) (P i j))) ∧
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
       {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
       {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
       {c1 c2 : OpPhysicalComparison ι κ}
       {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
       (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
       (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
       (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
       IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
       h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 →
       (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
       IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
       IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
       (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔
         CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
           (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
   -- (3e) Coupled Lorentz sky `S²`, `U(1)` phase-scaled fibers, and operator/module real-structure transport & H.4 uniqueness
   (((∀ P : Matrix (Fin 2) (Fin 2) ℂ, (i3IsPosNullMom P ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P) ∧
        (i3IsPosNullMom P → i3IsUnitSphere3 (i3CelestialVec P) ∧ P = ((i3LorentzTrace P : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P) ∧
          PhysicalFrame.pointToCoordinates (i3PointOfMat P) = ![(i3LorentzTrace P : ℂ) * PhysicalFrame.halfRoot,
            ((i3LorentzTrace P * i3CelestialVec P 0 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
            ((i3LorentzTrace P * i3CelestialVec P 1 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
            ((i3LorentzTrace P * i3CelestialVec P 2 : ℝ) : ℂ) * PhysicalFrame.halfRoot])) ∧
     (∀ π π' : Fin 2 → ℂ, π ≠ 0 → (i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π)) ∧
     (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n → i3IsPosNullMom (i3MomOfCelestial n) ∧ i3LorentzTrace (i3MomOfCelestial n) = 1 ∧ i3CelestialVec (i3MomOfCelestial n) = n) ∧
     (∀ π : Fin 2 → ℂ, i3PointOfMat (i3LorentzNullMom π) ∈ LorentzWavePair.hermitianSubspace ∧
        FullSpinLorentz.tensorConjugation ((fun a => star (π a)) ⊗ₜ[ℂ] π) = (fun a => star (π a)) ⊗ₜ[ℂ] π) ∧
     (∀ A : FullSpinGroup.Spin, (IsRealLorentzSpin A ↔ spinConj A = A)) ∧ IsRealLorentzSpin FullSpinGroup.central ∧
     ∀ π : Fin 2 → ℂ, π ≠ 0 → (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) = -i3TwistorCol 0 π ∧ i3LorentzNullMom (-π) = i3LorentzNullMom π) ∧
    ((∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (i ci : ι) (j cj : κ)
        (U1 U1c U2 U2c : Set F1PhasePt) (W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ)) (ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv : F1PhasePt → F1PhasePt)
        (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 U_c V : F1ZSym) (j1 j1_c F FInv F_c F_cInv : OpModSec → OpModSec),
        OpIsLocallyStandardModuleAtV2 O1 0 → OpIsLocallyStandardModuleAtV2 O2 0 →
        OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O1 0 ci U1c W1c → OpModDomLiftsInto O2 0 j U2 W2 → OpModDomLiftsInto O2 0 cj U2c W2c →
        MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c) → MapsTo Φk U2 U1 →
        f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) → f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
        f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) → f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) → f1IsLocalOpMap U2c U1c k_cInv (fun f q => f (ΦkcInv q)) →
        g5IsNormalizedUnitary U1 Z1 → g5IsNormalizedUnitary U1c U_c → g5IsNormalizedUnitary U2 V →
        (∀ m P, f1ZIsAnalytic m U1 P → f1ZEqOn U1 (J1_c (f1ZConj (J1 (f1ZConj P)))) (g5Ad Z1 m P)) →
        (∀ m Q, f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (k_cInv (k_c Q)) (g5Ad U_c m Q)) →
        (∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (k (kInv P)) (g5Ad V m P)) →
        h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c ((conjOpTuple O1).modAct 0 i) (O1.modAct 0 ci) J1 j1 →
        h4IsOpModSemiOn (f1ConjPhaseSet U1c) (opConjModDom W1c) W1 ((conjOpTuple O1).modAct 0 ci) (O1.modAct 0 i) J1_c j1_c →
        h4IsOpModSemiOn U1 W1 W2 (O1.modAct 0 i) (O2.modAct 0 j) k F → h4IsOpModSemiOn U2 W2 W1 (O2.modAct 0 j) (O1.modAct 0 i) kInv FInv →
        h4IsOpModSemiOn U1c W1c W2c (O1.modAct 0 ci) (O2.modAct 0 cj) k_c F_c → h4IsOpModSemiOn U2c W2c W1c (O2.modAct 0 cj) (O1.modAct 0 ci) k_cInv F_cInv →
        (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (j1_c (opModSecConj (j1 (opModSecConj v)))) (O1.modAct 0 i Z1 v)) →
        (∀ d v, opModIsAnalytic d W1c v → opModEqOn W1c (F_cInv (F_c v)) (O1.modAct 0 ci U_c v)) →
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F (FInv w)) (O2.modAct 0 j V w)) →
        let J2 := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P)))); let J2_c := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
        let Z2 := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
        let j2 := fun w => F_c (j1 (opModSecConj (FInv (opModSecConj w)))); let j2_c := fun w => F (j1_c (opModSecConj (F_cInv (opModSecConj w))))
        g5IsNormalizedUnitary U2 Z2 ∧ (∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P)) ∧
        h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 ∧
        h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2 ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c ∧
        ∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w)) ∧
     (∀ {κ : Type} (O2 : IndependentOperatorTuple κ) (j cj : κ) (U2 U2c : Set F1PhasePt) (W2 W2c : Set ((ℂ × ℂ) × ℂ))
        (ΦJ2 ΦJ2c : F1PhasePt → F1PhasePt) (J2 J2_c J2' J2'_c : F1ZSym → F1ZSym) (Z2 Z2' P P_c : F1ZSym) (j2 j2_c j2' j2'_c : OpModSec → OpModSec),
        OpIsLocallyStandardModuleAtV2 O2 0 → OpModDomLiftsInto O2 0 j U2 W2 → (hL2c : OpModDomLiftsInto O2 0 cj U2c W2c) →
        MapsTo ΦJ2c U2 (f1ConjPhaseSet U2c) → f1IsLocalOpMap (f1ConjPhaseSet U2) U2c J2 (fun f q => f (ΦJ2 q)) →
        f1IsLocalOpMap (f1ConjPhaseSet U2c) U2 J2_c (fun f q => f (ΦJ2c q)) →
        g5IsNormalizedUnitary U2 Z2 → g5IsNormalizedUnitary U2 Z2' → g5IsNormalizedUnitary U2 P → g5IsNormalizedUnitary U2c P_c →
        (∀ m Q, f1ZIsAnalytic m U2 Q → f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj Q)))) (g5Ad Z2 m Q)) →
        (∀ m Q, f1ZIsAnalytic m U2 Q → f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q)))) (g5Ad Z2' m Q)) →
        (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2) Q → f1ZEqOn U2c (J2' Q) (g5Ad P_c m (J2 Q))) →
        (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2c) Q → f1ZEqOn U2 (J2'_c Q) (g5Ad P m (J2_c Q))) →
        h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 →
        h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2 ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c →
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w)) →
        (∀ d w, opModIsAnalytic d (opConjModDom W2) w → opModEqOn W2c (j2' w) (O2.modAct 0 cj P_c (j2 w))) →
        (∀ d w, opModIsAnalytic d (opConjModDom W2c) w → opModEqOn W2 (j2'_c w) (O2.modAct 0 j P (j2_c w))) →
        f1ZEqOn U2 Z2' (f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2) ∧
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w)) ∧
        ∀ (w : H1SymbolSection (opConjModDom W2)) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W2c)
          (hj2 : opModIsAnalytic 0 W2c (j2 w.val)) (hj2' : opModIsAnalytic 0 W2c (j2' w.val)),
          (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := cj) (p := p)) ⟨U2c, W2c, hL2c, hp, ⟨j2' w.val, hj2'⟩⟩ : H1RootGermV1 O2 0 cj p) =
            Quot.mk _ ⟨U2c, W2c, hL2c, hp, ⟨j2 w.val, hj2⟩⟩ ∧ opModPrincipal 0 (j2' w.val) p.1 p.2 = opModPrincipal 0 (j2 w.val) p.1 p.2))))

end ProjectiveTwistorEinsteinGerms.Cards

end
