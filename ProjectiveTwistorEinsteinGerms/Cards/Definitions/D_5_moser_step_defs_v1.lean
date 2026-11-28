module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_flat_scalar_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_polarized_direction

/-!
# Local trial scalar step definitions (Section 5, v1)

Pure definition card for the local trial all-directions scalar induction step
and its joint representative tower on `D_5_moser_flat_scalar_defs_v1` and
`D_5_polarized_direction` (`D_2_4_generation_interfaces_v2`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric

def finiteTrialScalarEdgeJet (n : ℕ) (C : GenerationStage (n + 1)) (F : FiniteTrialScalar)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) : JetAlgebra (n + 1) :=
  jetTrunc (n + 1) (fun ε => finiteTrialScalarDefect C F σ.swap τ.swap (ε, trialDirection p))

abbrev finiteScalarLift {n : ℕ} (f : FiniteScalarFamily n) : FiniteScalarFamily (n + 1) :=
  fun i q => jetCoeffLift n (f i q)

/-- The point image and the target scalar of the zero-new-coefficient
lift, in the exact source and target charts of one overlap. -/
structure IsFiniteScalarLiftEdgeAt (n : ℕ) (C : GenerationStage (n + 1))
    (f : FiniteScalarFamily n) (σ τ : P1P1Chart) (p : ℂ × ℂ) : Prop where
  retained : stagePointJetBody (n + 1) (finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p) ∈
    C.overlap σ.swap τ.swap
  regular : stagePointJetBody (n + 1) (finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p) ∈
    k5Overlap σ.swap τ.swap
  sourceAngle :
    let z := stagePointJetBody (n + 1) (finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p)
    (z 2, z 4) = p
  targetAngle :
    let Z := finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p
    let B := stagePointJetEval (n + 1) (C.point σ.swap τ.swap) Z
    (![residue (n + 1) (B 2), residue (n + 1) (B 4)] : K5Dir) = trialDirection (p1p1Coord σ τ p)
  defect :
    let Z := finiteScalarFamilyGraphPoint (finiteScalarLift f σ.swap) p
    let B := stagePointJetEval (n + 1) (C.point σ.swap τ.swap) Z
    finiteTrialScalarEdgeJet n C (finiteTrialScalarOfLower f) σ τ p =
      finitePointU B - finiteScalarEval (finiteScalarLift f τ.swap) (B 2) (B 4)
  defect_lower : restriction n (finiteTrialScalarEdgeJet n C (finiteTrialScalarOfLower f) σ τ p) = 0

/-- Add only the new scalar coefficient to the fixed lift of the old
family. The spin indices of the scalar cochain and the contact atlas
are in opposite order. -/
def finiteScalarCorrectHighest {n : ℕ} (f : FiniteScalarFamily n)
    (g : P1P1Chart → ℂ × ℂ → ℂ) : FiniteScalarFamily (n + 1) :=
  fun i q => jetCoeffLift n (f i q) + g i.swap (q 0, q 1) • highestGenerator n

/-- The coefficient-polynomial graph of a finite generation stage. -/
def generationGraphFamily {N : ℕ} (C : GenerationStage N) (i : K5Chart)
    (y : ℂ × (MPt × K5Dir)) : P9Pt :=
  k5Jet1 (fun q => jetLift N (C.graph i y.2.1 q) y.1) y.2.2

/-- Scalar coefficients as functions of the marked base and native angles. -/
abbrev SpatialFiniteScalarFamily (n : ℕ) := K5Chart → MPt → K5Dir → JetAlgebra n

/-- A single jointly holomorphic primitive corrects the whole spatial
scalar family, with the same finite formula in each base fibre. -/
def finiteJointScalarCorrectHighest {n : ℕ} (f : SpatialFiniteScalarFamily n)
    (g : P1P1Chart → MPt → ℂ × ℂ → ℂ) : SpatialFiniteScalarFamily (n + 1) :=
  fun i x q => finiteScalarCorrectHighest (fun l => f l x) (fun σ => g σ x) i q

/-- The closed central overlap, with the whole unit circle retained in a changed factor. -/
def boundedDirectionOverlap (s : ℝ) (σ τ : P1P1Chart) (u : ℂ × ℂ) : Prop :=
  ‖u.1‖ ≤ s ∧ ‖u.2‖ ≤ s ∧ (σ.1 ≠ τ.1 → 1 ≤ s * ‖u.1‖) ∧ (σ.2 ≠ τ.2 → 1 ≤ s * ‖u.2‖)

/-- All five graph coordinates, using the actual generated point map. -/
def HasFiniteScalarGraphAction {n : ℕ} (C : GenerationStage n) (f : FiniteScalarFamily n) (R : ℝ) : Prop :=
  ∀ σ τ u, u ∈ p1p1Overlap R σ τ →
    jetTruncVec n (fun e => finiteTrialScalarImage C (finiteTrialScalarOfLower f) σ.swap τ.swap (e, trialDirection u)) =
      jetTruncVec n (fun e => finiteTrialScalarTarget C (finiteTrialScalarOfLower f) σ.swap τ.swap (e, trialDirection u))

/-- The normalized scalar on each base fibre has one jointly holomorphic
coefficient family on the retained product. -/
structure IsJointNormalizedFiniteScalarFamilyOn {n : ℕ} (C : GenerationStage n)
    (f : SpatialFiniteScalarFamily n) (U : Set MPt) (R : ℝ) : Prop where
  hol : ∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
    (U ×ˢ finiteScalarDirectionDomain R)
  normalized : ∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn C (fun i => f i x) x R

/-- One chosen family at each order through N, with all graph equations,
all marked values and all adjacent reductions on the same product. -/
structure HasJointFiniteScalarGraphHistoryOn
    (C : (m : ℕ) → GenerationStage m) (U : Set MPt) (R : ℝ) (N : ℕ)
    (F : (m : ℕ) → SpatialFiniteScalarFamily m) : Prop where
  joint : ∀ m ≤ N, IsJointNormalizedFiniteScalarFamilyOn (C m) (F m) U R
  graph : ∀ m ≤ N, ∀ x ∈ U, HasFiniteScalarGraphAction (C m) (fun i => F m i x) R
  adjacent : ∀ m < N, ∀ x ∈ U,
    (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
      F (m + 1) (false, false) x q = jetCoeffLift m (F m (false, false) x q)) ∧
    ∀ i q, restriction m (F (m + 1) i x q) = F m i x q

/-- A jointly holomorphic normalized scalar on one retained product, with
the actual graph action in every overlapping pair of charts. -/
structure JointFiniteScalarRepresentative {n : ℕ} (C : GenerationStage n) where
  baseRadius : ℝ
  directionRadius : ℝ
  positive : 0 < baseRadius
  wide : 1 < directionRadius
  scalar : SpatialFiniteScalarFamily n
  joint : IsJointNormalizedFiniteScalarFamilyOn C scalar (ball (0 : MPt) baseRadius) directionRadius
  graph : ∀ x ∈ ball (0 : MPt) baseRadius,
    HasFiniteScalarGraphAction C (fun i => scalar i x) directionRadius

/-- The next representative lies on a smaller product. Its four marked
values lift the previous ones and reducing its coefficients recovers
the previous scalar on the common product. -/
structure HasJointFiniteScalarRestriction {n : ℕ} {B : GenerationStage n} {C : GenerationStage (n + 1)}
    (lower : JointFiniteScalarRepresentative B) (upper : JointFiniteScalarRepresentative C) : Prop where
  base_le : upper.baseRadius ≤ lower.baseRadius
  direction_lt : upper.directionRadius < lower.directionRadius
  four : ∀ x ∈ ball (0 : MPt) upper.baseRadius, ∀ a b : Bool,
    let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
    upper.scalar (false, false) x q = jetCoeffLift n (lower.scalar (false, false) x q)
  reduce : ∀ x ∈ ball (0 : MPt) upper.baseRadius, ∀ i q,
    restriction n (upper.scalar i x q) = lower.scalar i x q

end ProjectiveTwistorEinsteinGerms.Cards
