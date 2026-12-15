module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_obs_and_i1_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology Classical

/-- The base map in the same optical lift from which the Cauchy states and (B) are read.
The argument (i) denotes the source in the finite conventions, and (j) the target. -/
def h5TrialPointMap (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) : P9Pt → P9Pt :=
  match L.raw ε with
  | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j

/-- Lift the value of a Cauchy column to a unit wherever it is nonzero. The value outside
this set serves only to totalize the function for germ operations. -/
def h5TrialState (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    P57State ℂ :=
  let c := finiteSourceState L ε i z
  (if h : c 0 ≠ 0 then Units.mk0 (c 0) h else 1, c 1)

/-- Recover the raw Cauchy column from the entries of the adapted D.9 transition.
The target frame, including its amplitude and moving-point dependence, acts before
coefficient extraction. -/
def h5D9RawColumn (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt) :
    Fin 2 → ℂ :=
  let φ := h5TrialPointMap L ε i j
  let T := p57Adapt φ (h5TrialState L ε j) (h5TrialState L ε i)
    (finiteSourceOpticalMatrix L ε i j) z
  (p57Frame (h5TrialState L ε j (φ z))).mulVec ![1 - T 0 0, -T 1 0]

/-- Nonzero section values are required throughout the amplitude germ at a given pair
of points, rather than for arbitrary amplitudes or outside the retained charts. -/
def H5TrialUnits (L : RawSourceOpticalLift) (i j : K5Chart) (z : P9Pt) : Prop :=
  ∀ᶠ ε in 𝓝 (0 : ℂ), finiteSourceState L ε i z 0 ≠ 0 ∧
    finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0

/-- Read the adapted transition entries at the same flat sky point as the 5.5 extraction.
Both the unadaptation and the chosen (N+1) amplitude coefficient precede the linear
combination of the two scalar slots and the spatial homogeneous part. -/
def h5D9Scalar (N : ℕ) (L : RawSourceOpticalLift)
    (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt) : ℂ :=
  let i := trialK5Chart t
  let j := trialK5Chart s
  let z := trialFlatSkyPoint t (p1p1Coord s t p) x
  let coeff := fun q => ampTaylorCoeff (fun ε => h5D9RawColumn L ε i j z q) (N + 1)
  coeff 0 + (ft2Sign j * x (wPivot s)) * coeff 1

/-- The D.9 read on its Čech domain. The off-overlap values use the same total
extension as 5.5, since `WChart1` consists of total functions. -/
def h5D9Cochain {N : ℕ} (trial : GenerationStage (N + 1)) (T_read : SourceStageReadout)
    (R : ℝ) (m : ℕ) : WChart1 :=
  fun s t p =>
    if p ∈ p1p1Overlap R s t then
      trialSpatialHomogeneous m (h5D9Scalar N (strictTrialRebundle trial T_read).lift s t p)
    else trialActualDefectCochain N (strictTrialRebundle trial T_read) m s t p

/-- The class from D.9 enters the actual logarithm correction, with the record read
from the same original input and the same successor stage. -/
def H5D9CorrectionAt {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k) (R : ℝ)
    (cochain : ℕ → WChart1) : Prop :=
  ∀ (E_iso : ∀ n : ℕ, WWeightedH1 R (n + 2) ≃ₗ[ℂ] D5Q (n + 2)),
    (∀ (n : ℕ) (r : wKernelCocycles R (n + 2)) (A : d5SymTF n) (u : WChart0),
      WConnects R (n + 2) r A.1 u →
        E_iso n (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
    ∀ (hr : ∀ n : ℕ, WKernelZ1 R (n + 2) (cochain (n + 2))),
      ∀ i j, P.independent i j → ∀ z ∈ (E.stage (N + 1) p).overlap j i,
        HasSum
          (fun n : ℕ =>
            let cls : D5Q (n + 2) :=
              E_iso n (Submodule.Quotient.mk (⟨cochain (n + 2), hr n⟩ : wKernelCocycles R (n + 2)))
            P.liftCorrection (n + 2)
              (-d5L (n + 2) cls + d5Iota (n + 2)
                ((if N = 0 then
                  (generationPlus (a.input p) (n + 2 - 2), generationMinus (a.input p) (n + 2 - 2))
                  else 0) - (E.stage (N + 1) p).trialRecord (n + 2))) i j z)
          ((E.stage (N + 1) p).logCoeff i j (N + 1) z - (E.trial N p).logCoeff i j (N + 1) z)

/-- At the very trial used by the executed successor, D.9 gives the 5.5 cochain and the
connecting class used by the correction formula. -/
def HasH5D9ExecutedStage {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k) : Prop :=
  let trial := E.trial N p
  let T_read := E.trialReadout N p
  ∃ R : ℝ, 1 < R ∧
    (∀ m, h5D9Cochain trial T_read R m =
      trialActualDefectCochain N (strictTrialRebundle trial T_read) m) ∧
    (∀ n : ℕ,
      let m := n + 2
      let r_m := h5D9Cochain trial T_read R m
      ∃ (hr : WKernelZ1 R m r_m) (E_iso : WWeightedH1 R m ≃ₗ[ℂ] D5Q m),
        let cls := E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))
        (∀ (r : wKernelCocycles R m) (A : d5SymTF n) (u : WChart0),
          WConnects R m r A.1 u →
            E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
        WConnects R m (⟨r_m, hr⟩ : wKernelCocycles R m)
          (ft3TrialSchoutenOf N T_read.lift.rawMetric m).1
          (wTrialPrimitive (ft3TrialSchoutenOf N T_read.lift.rawMetric m).1) ∧
        cls = (E.stage (N + 1) p).opticalClass m ∧
        d5SymbolD m cls = 0 ∧
        (∀ Z : D5W m,
          d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧
          d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
          ∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z →
            c = -d5L m cls + d5Iota m Z)) ∧
    H5D9CorrectionAt P a E N p R (h5D9Cochain trial T_read R)

end ProjectiveTwistorEinsteinGerms.Cards

end
