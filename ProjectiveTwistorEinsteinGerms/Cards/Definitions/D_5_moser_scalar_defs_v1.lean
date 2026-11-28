module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_projection_polynomial
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_four_coefficients
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

/-!
# Shared Moser finite scalar graph definitions (Section 5, v1)

Pure definition card collecting the verbatim public definitions shared by
`ActualStageRowConstructionProof` and `LocalTrialAllDirectionsStepProof`
(`MoserShared15`) directly on `D_2_4_generation_interfaces_v2`, reusing
`finiteProjectionPolynomial` (`D_6_3_finite_projection_polynomial`) and
`scalarFourCoefficients` (`D_5_scalar_four_coefficients`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

def stagePointJetBody (N : ℕ) (Z : Fin 5 → JetAlgebra N) : P9Pt :=
  fun d => residue N (Z d)

def stagePointJetEval (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N)
    (Z : Fin 5 → JetAlgebra N) : Fin 5 → JetAlgebra N :=
  fun d => jetTrunc N (fun ε => jetLift N (f (fun s => jetLift N (Z s) ε) d) ε)

/-- The angular bidisc in the native two coordinates. -/
def finiteScalarDirectionDomain (R : ℝ) : Set K5Dir :=
  {p | ‖p 0‖ < R ∧ ‖p 1‖ < R}

/-- The scalar residue in the original finite chart and at the original
base point. -/
def finiteScalarResidue {N : ℕ} (C : GenerationStage N) (x : MPt)
    (σ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  residue N (C.graph σ.swap x ![p.1, p.2])

/-- The actual finite first jet of the stored scalar at a constant
input direction. -/
def finiteFixedGraphPoint {N : ℕ} (C : GenerationStage N) (i : K5Chart)
    (x : MPt) (p : ℂ × ℂ) : Fin 5 → JetAlgebra N :=
  jetTruncVec N (fun ε => k5Jet1 (fun q => jetLift N (C.graph i x q) ε) ![p.1, p.2])

/-- The exact finite scalar graph action at this input. The target scalar
is evaluated at the two moving angles of the same image point. -/
def FiniteScalarGraphActionAt {N : ℕ} (C : GenerationStage N)
    (σ τ : P1P1Chart) (x : MPt) (p : ℂ × ℂ) : Prop :=
  let Z := finiteFixedGraphPoint C σ.swap x p
  let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
  stagePointJetBody N Z ∈ C.overlap σ.swap τ.swap ∧
    jetTrunc N (fun ε => jetLift N (C.graph τ.swap x ![jetLift N (W 2) ε, jetLift N (W 4) ε]) ε) =
      W 0 + W 2 * W 1

/-- The same fixed inverse four-evaluation matrix as `generationEvaluation`,
applied in the finite coefficient algebra. -/
def finiteScalarFourEvaluation {N : ℕ} (f : K5Dir → JetAlgebra N)
    (i : Fin 2 × Fin 2) : JetAlgebra N :=
  let a := f ![0, 0]
  let b := f ![1, 0]
  let c := f ![0, 1]
  let d := f ![1, 1]
  if i.1 = 0 then (if i.2 = 0 then a else c - a)
  else if i.2 = 0 then b - a else d - b - c + a

/-- Evaluate a scalar at a moving pair of finite angles. -/
def finiteScalarEval {N : ℕ} (f : K5Dir → JetAlgebra N) (α β : JetAlgebra N) : JetAlgebra N :=
  jetTrunc N (fun ε => jetLift N (f ![jetLift N α ε, jetLift N β ε]) ε)

abbrev FiniteScalarFamily (N : ℕ) := K5Chart → K5Dir → JetAlgebra N

/-- The actual finite first-jet formula for an arbitrary scalar candidate
over the prescribed contact charts. -/
def finiteScalarFamilyGraphPoint {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ) :
    Fin 5 → JetAlgebra N :=
  jetTruncVec N (fun ε => k5Jet1 (fun q => jetLift N (f q) ε) ![p.1, p.2])

/-- Scalar action of one fixed stage point map, on a scalar candidate.
Only the scalar coordinate and the moving target directions enter this law. -/
def FiniteScalarFamilyActionAt {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) : Prop :=
  let Z := finiteScalarFamilyGraphPoint (f σ.swap) p
  let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
  stagePointJetBody N Z ∈ C.overlap σ.swap τ.swap ∧
    finiteScalarEval (f τ.swap) (W 2) (W 4) = W 0 + W 2 * W 1

/-- Two candidates may be compared over the same contact stage, with
holomorphy, scalar action and four evaluations on the retained cover. -/
structure IsNormalizedFiniteScalarFamilyOn {N : ℕ} (C : GenerationStage N)
    (f : FiniteScalarFamily N) (x : MPt) (R : ℝ) : Prop where
  hol : ∀ i, JetHolomorphicOn N (f i) (finiteScalarDirectionDomain R)
  action : ∀ σ τ p, p ∈ p1p1Overlap R σ τ → FiniteScalarFamilyActionAt C f σ τ p
  four : finiteScalarFourEvaluation (f (false, false)) = (fun o => algebraMap ℂ (JetAlgebra N) (x o))

abbrev FiniteTrialScalar := K5Chart → ℂ × K5Dir → ℂ

/-- First jet on the original source direction, before changing chart. -/
def finiteTrialScalarGraph (F : FiniteTrialScalar) (i : K5Chart) (v : ℂ × K5Dir) :
    P9Pt := k5Jet1 (fun p => F i (v.1, p)) v.2

/-- The actual polynomial representative of the prescribed stage point
map applied to the provisional graph. -/
def finiteTrialScalarImage {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar)
    (i j : K5Chart) (v : ℂ × K5Dir) : P9Pt :=
  finiteProjectionPolynomial N (C.point i j) (v.1, finiteTrialScalarGraph F i v)

/-- The target provisional first jet at the angle of that same image. -/
def finiteTrialScalarTarget {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar)
    (i j : K5Chart) (v : ℂ × K5Dir) : P9Pt :=
  finiteTrialScalarGraph F j (v.1, k5GraphQ (finiteTrialScalarImage C F i j v))

/-- Defect of the provisional scalar at the target angle of its actual image.
It is read in the target line frame here. -/
def finiteTrialScalarDefect {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar)
    (i j : K5Chart) (v : ℂ × K5Dir) : ℂ :=
  k5GraphU (finiteTrialScalarImage C F i j v) - F j (v.1, k5GraphQ (finiteTrialScalarImage C F i j v))

def finitePointU {N : ℕ} (Z : Fin 5 → JetAlgebra N) : JetAlgebra N :=
  Z 0 + Z 2 * Z 1

def trialDirection (p : ℂ × ℂ) : K5Dir := ![p.1, p.2]

/-- Provisional scalar graphs are retained in the exact new-stage domains.
Only their lower graph action is required, in all five coordinates. -/
structure IsFiniteTrialScalarOn (n : ℕ) (C : GenerationStage (n + 1))
    (F : FiniteTrialScalar) (R : ℝ) : Prop where
  hol : ∀ i q, q ∈ finiteScalarDirectionDomain R → AnalyticAt ℂ (F i) (0, q)
  retained : ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
    finiteTrialScalarGraph F σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap
  lower : ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
    jetTruncVec n (fun ε => finiteTrialScalarImage C F σ.swap τ.swap (ε, trialDirection p)) =
    jetTruncVec n (fun ε => finiteTrialScalarTarget C F σ.swap τ.swap (ε, trialDirection p))

/-- The highest residual in the original source line frame of the
Čech cover. The point map in the expression is the actual stage map. -/
def finiteTrialScalarResidual (n : ℕ) (C : GenerationStage (n + 1)) (F : FiniteTrialScalar)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  p1p1Mult 1 1 σ τ p *
    ampTaylorCoeff (fun ε => finiteTrialScalarDefect C F σ.swap τ.swap (ε, trialDirection p)) (n + 1)

/-- The provisional graph uses the old scalar coefficient polynomial. Its
new coefficient is zero before solving the new residual. -/
def finiteTrialScalarOfLower {n : ℕ} (f : FiniteScalarFamily n) : FiniteTrialScalar :=
  fun i v => jetLift n (f i v.2) v.1

end ProjectiveTwistorEinsteinGerms.Cards
