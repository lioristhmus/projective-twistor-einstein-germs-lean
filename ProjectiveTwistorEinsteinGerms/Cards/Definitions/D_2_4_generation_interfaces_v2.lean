module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_generation_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

abbrev GenerationParam (k : ℕ) := Fin k → ℂ

/-- The original analytic representatives and numerical labels in a parameter chart. -/
structure GenerationInput (k : ℕ) where
  base : Set (GenerationParam k)
  retained : Set (GenerationParam k)
  label : GenerationParam k → ℂ
  input : GenerationParam k → OriginalInputRep
  spin : Bool → GenerationParam k → P57Matrix ℂ
  spinInv : Bool → GenerationParam k → P57Matrix ℂ

/-- The bounded family case of Definition 2.1, in one marked parameter chart. -/
def IsBoundedGenerationInput {k : ℕ} (a : GenerationInput k) : Prop :=
  ∃ δ ρ M : ℝ,
    (∀ p ∈ a.base,
      (a.input p).1.1 = δ ∧ (a.input p).1.2.1 = ρ ∧
      (a.input p).2.1 = δ ∧ (a.input p).2.2.1 = ρ) ∧
    IsCechBoundedFamily k a.base δ ρ (fun p => (a.input p).1.2.2) ∧
    IsCechBoundedFamily k a.base δ ρ (fun p => (a.input p).2.2.2) ∧
    DifferentiableOn ℂ a.label a.base ∧
    (∀ b i j, DifferentiableOn ℂ (fun p => a.spin b p i j) a.base ∧
      DifferentiableOn ℂ (fun p => a.spinInv b p i j) a.base) ∧
    ∀ p ∈ a.base, ‖a.label p‖ ≤ M ∧ ∀ b,
      (a.spin b p).det = 1 ∧ a.spin b p * a.spinInv b p = 1 ∧
      a.spinInv b p * a.spin b p = 1 ∧
      ∀ i j, ‖a.spin b p i j‖ ≤ M ∧ ‖a.spinInv b p i j‖ ≤ M

/-- The zero-dimensional case allows an arbitrary original input representative. -/
def IsGenerationInput {k : ℕ} (a : GenerationInput k) : Prop :=
  IsOpen a.base ∧ IsCompact a.retained ∧ a.retained.Nonempty ∧ a.retained ⊆ a.base ∧
  (∀ p ∈ a.base, IsOriginalInput (a.input p)) ∧ (k = 0 ∨ IsBoundedGenerationInput a)

/-- Literal complete contour records of the supplied original representatives. -/
def generationPlus (a : OriginalInputRep) (r : ℕ) : Spinor.FreePlus ℂ r :=
  residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) r

def generationMinus (a : OriginalInputRep) (r : ℕ) : Spinor.FreeMinus ℂ r :=
  residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) r

/-- The geometric choices and the cochain operators are separately certified.
The one-cochain lift represents the given contact class by the difference of
local primitives with the C.2 normalization. The two-cochain repair is fixed
and linear, with its actual differential and cubic order checked on each
defect used by the execution transcript. -/
def IsFixedSec5CochainOperations (P : GenerationPresentation) : Prop :=
  (∀ m, 2 ≤ m →
    (P.liftCorrection m 0 = 0) ∧
    ∀ (f g : D5C m) (c : ℂ),
      P.liftCorrection m (f + c • g) = P.liftCorrection m f + c • P.liftCorrection m g) ∧
  P.repair 0 = 0 ∧
  (∀ (r t : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (c : ℂ),
    P.repair (r + c • t) = P.repair r + c • P.repair t) ∧
  ∀ m, 2 ≤ m → ∀ h : d5SymTF m,
    ∃ (δ R : ℝ) (u : K5Chart → K5Dir → D5Poly), 0 < δ ∧ 1 < R ∧
      (∀ i j, AnalyticOnNhd ℂ (P.liftCorrection m (Submodule.Quotient.mk h) i j)
        {z | z ∈ k5Tube δ R ∧ z ∈ k5Overlap j i ∧ k5Transition j i z ∈ k5Tube δ R}) ∧
      (∀ i, ∀ z ∈ k5Tube δ R,
        let p := k5GraphQ z
        let k := generationFlatNull P i z
        u i p ∈ d5Hom (m + 1) ∧ wRayD k (u i p) = (1 / 2 : ℂ) • wTensorValue h.1 k) ∧
      ∀ i j, ∀ z ∈ k5Tube δ R, z ∈ k5Overlap i j →
        let w := k5Transition i j z
        let x := hitBase (P.physicalChart i) (generationFlatToPhysical z)
        w ∈ k5Tube δ R →
        P.liftCorrection m (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * MvPolynomial.eval x (u i (k5GraphQ z)) -
          MvPolynomial.eval x (u j (k5GraphQ w))

/-- The initial Hamiltonians in the chart with both first spin coordinates normalized. -/
def generationInitialPlus (a : OriginalInputRep) : P9Pt → ℂ :=
  p9PosLift fun z => residueEncoderPlus (generationPlus a) (![z 0, z 1], z 2)

def generationInitialMinus (a : OriginalInputRep) : P9Pt → ℂ :=
  p9NegLift fun z => derivedDualClass (residueMinusArray (generationMinus a)) (![z 0, z 1], z 2)

/-- Coefficientwise action of the positive Hamiltonian logarithm on a chart function.
Nonconstant amplitude coefficients are indexed by k + 1. -/
def generationLogAction (N : ℕ) (h : ℕ → P9Pt → ℂ)
    (f : P9Pt → JetAlgebra N) (z : P9Pt) : JetAlgebra N :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N + 1),
    algebraMap ℂ _ (p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) l) z) *
      parameter N ^ (k + 1 + l)

/-- The point map applies the negative flow in the target chart after the flat
substitution. The Hamiltonian coefficients of E_North,South are in the north
chart, so their negative point flow is postcomposed with the south-to-north
reference transition. RayTuple indices are in source-to-target order. -/
def generationPointFromLog (N : ℕ) (h : ℕ → P9Pt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 5) : JetAlgebra N :=
  ∑ n ∈ Finset.range (N + 1),
    algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
      ((generationLogAction N h)^[n]) (fun w => algebraMap ℂ _ (w q)) (k5Transition i j z)

/-- A finite source stage and its selected local data, over the actual algebra A_N.
The partial chart functions are only used on the corresponding chart and overlap domains. -/
structure GenerationStage (N : ℕ) where
  chart : K5Chart → Set P9Pt
  overlap : K5Chart → K5Chart → Set P9Pt
  logCoeff : K5Chart → K5Chart → ℕ → P9Pt → ℂ
  point : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra N
  graph : K5Chart → MPt → K5Dir → JetAlgebra N
  trialCauchy : K5Chart → P9Pt → Fin 2 → JetAlgebra N
  density : MPt → JetAlgebra N
  cauchy : K5Chart → P9Pt → Fin 2 → JetAlgebra N
  trialDefect : K5Chart → K5Chart → K5Chart → P9Pt → ℂ
  trialSchouten : (m : ℕ) → d5SymTF (m - 2)
  opticalClass : (m : ℕ) → D5Q m
  trialRecord : (m : ℕ) → D5W m
  scalarBeforeConstantCorrection : ℂ
  densityBeforeConstantCorrection : MPt → JetAlgebra N

abbrev GenerationStages (k : ℕ) := (N : ℕ) → GenerationParam k → GenerationStage N

/-- Composition of the finite point maps at their moving arguments, expressed by
polynomial lift and truncation. Identifying this with intrinsic finite-algebra
substitution is part of the finite source and normalizer obligations. -/
def generationPointComp (N : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra N)
    (z : P9Pt) (q : Fin 5) : JetAlgebra N :=
  jetTrunc N fun ε => jetLift N (f (fun s => jetLift N (g z s) ε) q) ε

def IsFiniteContactStage {N : ℕ} (C : GenerationStage N) : Prop :=
  (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ i, k5Tube δ R ⊆ C.chart i) ∧
  (∀ i j, IsOpen (C.overlap i j) ∧ C.overlap i j ⊆ C.chart i) ∧
  (∀ i, C.overlap i i = C.chart i ∧ ∀ z ∈ C.chart i, ∀ q,
    C.point i i z q = algebraMap ℂ _ (z q)) ∧
  (∀ i j, ∀ z ∈ C.chart i, z ∈ k5Sky → z ∈ k5Overlap i j →
    k5Transition i j z ∈ C.chart j → z ∈ C.overlap i j) ∧
  (∀ i j q, JetHolomorphicOn N (fun z => C.point i j z q) (C.overlap i j)) ∧
  (∀ i j, ∀ z ∈ C.overlap i j,
    (fun q => residue N (C.point i j z q)) ∈ C.overlap j i ∧ ∀ q,
    generationPointComp N (C.point j i) (C.point i j) z q = algebraMap ℂ _ (z q)) ∧
  ∀ i j l, ∀ z ∈ C.overlap i j, (fun q => residue N (C.point i j z q)) ∈ C.overlap j l →
    z ∈ C.overlap i l ∧ ∀ q,
    generationPointComp N (C.point j l) (C.point i j) z q = C.point i l z q

/-- One step of the corrected source law: zero-new-coefficient lift, cubic
contact cocycle repair, the fixed simultaneous class correction, and the numerical
constant normalization. Its typed trial readouts must be constructed from that trial
incidence and its optical equation in a proof of the source premise. -/
def IsGenerationStep {N : ℕ} (P : GenerationPresentation) (Λ : ℂ)
    (previous : GenerationStage N) (next : GenerationStage (N + 1)) : Prop :=
  (∀ i j, next.overlap i j ⊆ previous.overlap i j) ∧
  (∀ i, next.chart i ⊆ previous.chart i) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i, ∀ n, n ≤ N →
    next.logCoeff i j n z = previous.logCoeff i j n z) ∧
  (∀ i, ∀ z ∈ next.chart i, ∀ q, next.trialCauchy i z q = jetCoeffLift N (previous.cauchy i z q)) ∧
  (∀ m, 2 ≤ m → next.opticalClass m = Submodule.Quotient.mk (next.trialSchouten m)) ∧
  (∀ m, 2 ≤ m → d5SymbolD m (next.opticalClass m) = 0) ∧
  (∀ x, next.density x = next.densityBeforeConstantCorrection x +
    (highestGenerator N) * algebraMap ℂ _
      (((if N = 0 then Λ else 0) - next.scalarBeforeConstantCorrection) / 12 *
        metricPair FixedTangent.metric x x))

/-- The still-open source construction. In particular the domain of a finite stage
can initially depend on N. The trial readout and the identification of P.liftCorrection
and P.repair with the analytic representatives of Appendix C are separate proof debts
inside this premise. -/
def IsSec5SourceExecution {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (C : GenerationStages k) : Prop :=
  P.independent (true, false) (false, false) ∧
  P.independent (false, true) (false, false) ∧
  (∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i)) ∧
  ∀ p ∈ a.base,
    (∀ N, IsFiniteContactStage (C N p)) ∧
    (∀ i j, ∀ z ∈ (C 0 p).overlap i j, ∀ q,
      (C 0 p).point i j z q = algebraMap ℂ _ (k5Transition i j z q)) ∧
    (∀ x, (C 0 p).density x = 1) ∧
    (∀ z ∈ (C 1 p).overlap (false, false) (true, false),
      (C 1 p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
    (∀ z ∈ (C 1 p).overlap (false, false) (false, true),
      (C 1 p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
    (∀ N i j, P.independent i j → ∀ z ∈ (C N p).overlap i j, ∀ q,
      (C N p).point i j z q = generationPointFromLog N ((C N p).logCoeff i j) i j z q) ∧
    (∀ N i j n, (C N p).logCoeff i j n ∈ k5CubicGauge ((C N p).overlap j i)) ∧
    ∀ N, IsGenerationStep P (a.label p) (C N p) (C (N + 1) p)

/-- Individual scalar components of the augmented stored tuple, with chart
directions and matrix indices included. Two overlap orientations give two point maps. -/
inductive StoredRayComponent
  | moser (i : K5Chart) (inverse : Bool) (s : Fin 5)
  | moserMultiplier (i : K5Chart) (inverse : Bool)
  | contact (i j : K5Chart) (s : Fin 5)
  | multiplier (i j : K5Chart) (inverse : Bool)
  | graph (i : K5Chart)
  | graphBeforeEvaluation (i : K5Chart)
  | graphDirectionInverse (i : K5Chart) (s : Fin 2)
  | evaluation (inverse : Bool) (s : Index)
  | density (inverse : Bool)
  | cauchy (i : K5Chart) (s : Fin 2)
  | hit (i j : K5Chart) (s : Fin 5)
  | hitTime (i j : K5Chart)
  | optical (i j : K5Chart) (inverse : Bool) (b c : Fin 2)
  | affine (i j : K5Chart) (s : Fin 6)

/-- Natural coordinate spaces of the stored maps. -/
def StoredRayArgument : StoredRayComponent → Type
  | .graph _ | .graphBeforeEvaluation _ | .graphDirectionInverse _ _ => MPt × K5Dir
  | .evaluation _ _ | .density _ => MPt
  | .affine _ _ _ => P9Pt × ℂ
  | _ => P9Pt

instance (s : StoredRayComponent) : NormedAddCommGroup (StoredRayArgument s) := by
  cases s <;> dsimp only [StoredRayArgument] <;> infer_instance

/-- Scalar functions of the natural chart variables, with coefficients in ℂ or A_N. -/
abbrev StoredRayTuple (R : Type) := (s : StoredRayComponent) → StoredRayArgument s → R

def storedPoint (Y : StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt) : P9Pt :=
  fun q => Y (.contact i j q) z

def storedOptical (Y : StoredRayTuple ℂ) (i j : K5Chart) (inv : Bool)
    (z : P9Pt) : P57Matrix ℂ := Matrix.of fun b c => Y (.optical i j inv b c) z

def storedMoser (Y : StoredRayTuple ℂ) (i : K5Chart) (inv : Bool) (z : P9Pt) : P9Pt :=
  fun q => Y (.moser i inv q) z

def storedEval (Y : StoredRayTuple ℂ) (inv : Bool) (x : MPt) : MPt :=
  fun q => Y (.evaluation inv q) x

/-- The fixed inverse four-evaluation matrix of 1, ϱ, ζ, ϱζ in the marked
north-north frame, with the unprimed index written first. -/
def generationEvaluation (f : K5Dir → ℂ) : MPt :=
  let a := f ![0, 0]
  let b := f ![1, 0]
  let c := f ![0, 1]
  let d := f ![1, 1]
  fun j => if j.1 = 0 then (if j.2 = 0 then a else c - a)
    else if j.2 = 0 then b - a else d - b - c + a

/-- Common core and buffered parent for every stored component. The four model
chart cores include the product-chart tube of one whole compact sky. -/
structure GenerationDomains where
  chart : K5Chart → Set P9Pt
  pointRadius : ℝ
  directionRadius : ℝ
  affineRadius : ℝ
  parent : (s : StoredRayComponent) → Set (StoredRayArgument s)
  core : (s : StoredRayComponent) → Set (StoredRayArgument s)

def componentAnalyticOn {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (base : Set (GenerationParam k)) (Tc : ℝ) (parent : Set E)
    (Y : GenerationParam k → ℂ → E → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × E => Y v.1 v.2.1 v.2.2)
    (base ×ˢ (Metric.closedBall 0 Tc ×ˢ parent))

/-- Joint analyticity in each component's standard coordinate space. -/
def StoredRayAnalyticOn {k : ℕ} (base : Set (GenerationParam k)) (Tc : ℝ) (D : GenerationDomains)
    (Y : GenerationParam k → ℂ → StoredRayTuple ℂ) : StoredRayComponent → Prop
  | .moser i inv q => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.moser i inv q)) (fun p ε => Y p ε (.moser i inv q))
  | .moserMultiplier i inv => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.moserMultiplier i inv)) (fun p ε => Y p ε (.moserMultiplier i inv))
  | .contact i j q => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.contact i j q)) (fun p ε => Y p ε (.contact i j q))
  | .multiplier i j inv => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.multiplier i j inv)) (fun p ε => Y p ε (.multiplier i j inv))
  | .graph i => componentAnalyticOn (E := MPt × K5Dir) base Tc
      (D.parent (.graph i)) (fun p ε => Y p ε (.graph i))
  | .graphBeforeEvaluation i => componentAnalyticOn (E := MPt × K5Dir) base Tc
      (D.parent (.graphBeforeEvaluation i)) (fun p ε => Y p ε (.graphBeforeEvaluation i))
  | .graphDirectionInverse i q => componentAnalyticOn (E := MPt × K5Dir) base Tc
      (D.parent (.graphDirectionInverse i q)) (fun p ε => Y p ε (.graphDirectionInverse i q))
  | .evaluation inv q => componentAnalyticOn (E := MPt) base Tc
      (D.parent (.evaluation inv q)) (fun p ε => Y p ε (.evaluation inv q))
  | .density inv => componentAnalyticOn (E := MPt) base Tc
      (D.parent (.density inv)) (fun p ε => Y p ε (.density inv))
  | .cauchy i q => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.cauchy i q)) (fun p ε => Y p ε (.cauchy i q))
  | .hit i j q => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.hit i j q)) (fun p ε => Y p ε (.hit i j q))
  | .hitTime i j => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.hitTime i j)) (fun p ε => Y p ε (.hitTime i j))
  | .optical i j inv a b => componentAnalyticOn (E := P9Pt) base Tc
      (D.parent (.optical i j inv a b)) (fun p ε => Y p ε (.optical i j inv a b))
  | .affine i j q => componentAnalyticOn (E := P9Pt × ℂ) base Tc
      (D.parent (.affine i j q)) (fun p ε => Y p ε (.affine i j q))

def HasCommonSkyBuffer (D : GenerationDomains) : Prop :=
  0 < D.pointRadius ∧ 1 < D.directionRadius ∧ 0 < D.affineRadius ∧
  (∀ i, IsOpen (D.chart i)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ i, k5Tube δ D.directionRadius ⊆ D.chart i) ∧
  (∀ i s, D.chart i ⊆ D.core (.moser i false s)) ∧
  (∀ i inv, D.chart i ⊆ D.core (.moserMultiplier i inv)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
    (∀ inv s, x ∈ D.core (.evaluation inv s)) ∧ (∀ inv, x ∈ D.core (.density inv)) ∧
    ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
      (x, q) ∈ D.core (.graph i) ∧ (x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
      ∀ s, (x, q) ∈ D.core (.graphDirectionInverse i s)) ∧
  ∃ margin : ℝ, 0 < margin ∧ ∀ s,
    IsOpen (D.parent s) ∧ IsOpen (D.core s) ∧ D.core s ⊆ D.parent s ∧
    ∀ x ∈ D.core s, Metric.ball x margin ⊆ D.parent s

/-- The analytic part of the contact Moser prescription, with the actual Hilbert form
as input. The same point flow, inverse and multiplier are used by the normalized overlap. -/
def IsPrescribedMoser (P : GenerationPresentation) (α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  ∃ (flow field : K5Chart → ℝ → P9Pt → P9Pt),
    ∀ i, ∀ z ∈ D.chart i,
      flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = storedMoser Y i false z ∧
      storedMoser Y i true (storedMoser Y i false z) = z ∧
      (∀ v : P9Pt,
        generationHilbertFrameSign i *
          α i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v) =
          Y (.moserMultiplier i false) z * k5AlphaCLM z v) ∧
      Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1 ∧
      (∀ s, storedMoser Y i false z ∈ D.core (.moser i true s)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let u := flow i t z
        let physicalForm := fun w =>
          (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
        let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
        P.fromPhysical i (P.toPhysical i u) = u ∧
        HasDerivAt (fun s => flow i s z) (field i t u) t ∧
        form u (field i t u) = 0 ∧
        ∀ v : P9Pt, form u v = 0 →
          formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v

/-- Relation between the stored data and the normalized tuple that carries them.
This uses the source-to-target chart convention of RayTuple. The matrix inverse
is stored over the source overlap and also equals the reverse transition at its image. -/
def IsStoredRayGeometry (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) : Prop :=
  match S with
  | (U, O, φ, _, c, _, _, _, _, _, _) =>
    U = D.chart ∧
    (∀ i j q, O i j ⊆ D.core (.contact i j q) ∩ D.core (.hit i j q)) ∧
    (∀ i j, O i j ⊆ D.core (.hitTime i j)) ∧
    (∀ i j inv, O i j ⊆ D.core (.multiplier i j inv)) ∧
    (∀ i j inv b c, O i j ⊆ D.core (.optical i j inv b c)) ∧
    (∀ i q, U i ⊆ D.core (.cauchy i q)) ∧
    (∀ i j, ∀ z ∈ O i j, ∀ t ∈ Metric.ball (0 : ℂ) D.affineRadius, ∀ s,
      (z, t) ∈ D.core (.affine i j s)) ∧
    IsHoloAtlas 5 U O φ ∧
    IsHoloBundle U O φ 2 (fun i j => storedOptical Y i j false) ∧
    ∀ i j, ∀ z ∈ O i j,
      φ i j z = storedPoint Y i j z ∧ c i j z = Y (.multiplier i j false) z ∧
      Y (.multiplier i j false) z * Y (.multiplier i j true) z = 1 ∧
      storedOptical Y i j true z = (storedOptical Y i j false z)⁻¹ ∧
      storedOptical Y i j true z = storedOptical Y j i false (φ i j z) ∧
      (storedOptical Y i j false z).det = c i j z

def IsStoredCauchySection (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) : Prop :=
  match S with
  | (U, O, φ, _, _, _, _, _, _, _, _) =>
    IsBundleSectionOn O φ (fun i j => storedOptical Y i j false) U
      (fun i z q => Y (.cauchy i q) z)

/-- The Cauchy section of a finite stage obeys the overlap equation modulo ε^(N+1). -/
def IsFiniteStoredCauchySection (N : ℕ) (Y : ℂ → StoredRayTuple ℂ)
    (S : ℂ → RayTuple K5Chart) : Prop :=
  match S 0 with
  | (_, O, _, _, _, _, _, _, _, _, _) =>
    ∀ i j, ∀ z ∈ O i j, ∀ q : Fin 2,
      jetTrunc N (fun ε => match S ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => Y ε (.cauchy j q) (φ i j z)) =
      jetTrunc N (fun ε => ((storedOptical (Y ε) i j false z).mulVec
        (fun r => Y ε (.cauchy i r) z)) q)

/-- Read the fixed physical hit atlas and tractor charts of the given metric. -/
def generationRayTupleWithFrame (P : GenerationPresentation) (Λ : ℂ) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (r T : ℝ) : RayTuple K5Chart :=
  let e := P.physicalChart
  let φ := hitTransition F γ T r e
  ((fun i => canonChart r (e i)), (fun i j => hitOverlap F γ T r (e i) (e j)), φ,
    hilbertForm g F e, hitContactScale F γ T e φ, skyFamily F γ T r e,
    tractorTransition F γ A T e φ, tractorChartForm, tractorI Λ, tractorY, tractorT e)

/-- Data for the direct Cartan comparison. Its ray tuple uses the physical hit
charts before the Moser and four-evaluation normalization. -/
structure CartanGenerationWitness (k : ℕ) where
  Tb : ℝ
  Tin : ℝ
  radius : ℝ
  chartRadius : ℝ
  velocityBound : ℝ
  timeRadius : ℝ
  metric : GenerationParam k → ℂ → MetricField
  frame : GenerationParam k → ℂ → Point → Matrix Index Index ℂ
  geodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point
  parallelTractor : GenerationParam k → ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ
  ray : GenerationParam k → ℂ → RayTuple K5Chart

def IsCartanGenerationWitness {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) : Prop :=
  1 < W.Tb ∧ W.Tb < W.Tin ∧ 0 < W.radius ∧
  (∀ i j, AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × Point =>
    W.metric v.1 v.2.1 v.2.2 i j)
      (a.base ×ˢ (Metric.ball 0 W.Tin ×ˢ Metric.ball 0 W.radius))) ∧
  (∀ i j, AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × Point =>
    W.frame v.1 v.2.1 v.2.2 i j)
      (a.base ×ˢ (Metric.ball 0 W.Tin ×ˢ Metric.ball 0 W.radius))) ∧
  ∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) W.Tb,
    IsMarkedEinsteinGerm (ε * a.label p) (W.metric p ε) ∧
    IsMarkedNormalEinsteinOn (ε * a.label p) (W.metric p ε) W.radius ∧
    IsRadialFrameOn (W.metric p ε) W.radius (W.frame p ε) ∧
    IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
      W.radius W.chartRadius W.velocityBound W.timeRadius ∧
    IsTractorTransportOn (ε * a.label p) (W.metric p ε)
      W.chartRadius W.velocityBound W.timeRadius (W.geodesic p ε) (W.parallelTractor p ε) ∧
    IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) ∧
    W.ray p ε = generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) (W.frame p ε)
      (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius ∧
    IsCanonicalRayOf (ε * a.label p) (W.metric p ε) (W.ray p ε) ∧
    IsRayObjectT (ε * a.label p) (W.ray p ε) ∧ RayRecoversT (W.ray p ε) (W.metric p ε) ∧
    germPlusRecord (ε * a.label p) (W.metric p ε) = (fun r => ε • generationPlus (a.input p) r) ∧
    germMinusRecord (ε * a.label p) (W.metric p ε) = (fun r => ε • generationMinus (a.input p) r)

def generationRayForms (S : RayTuple K5Chart) : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ) :=
  match S with
  | (_, _, _, α, _, _, _, _, _, _, _) => α

def IsPresentationRayAtlas (P : GenerationPresentation) (S : RayTuple K5Chart) : Prop :=
  match S with
  | (U, _, _, _, _, _, _, _, _, _, _) =>
    ∃ r : ℝ, 0 < r ∧ ∀ i, U i = canonChart r (P.physicalChart i)

/-- Fixed chart conjugation, four-evaluation coordinates and the scalar graphs of
the same physical skies. The old angular argument is evaluated at the stored inverse. -/
def IsStoredChartNormalization (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (physical normalized : RayTuple K5Chart) : Prop :=
  match physical, normalized with
  | (U₀, O₀, φ₀, _, c₀, Q₀, _, _, _, _, _), (U, O, φ, α, c, Q, _, _, _, _, _) =>
    (∀ i, ∀ z ∈ U i, α i z = k5AlphaCLM z) ∧
    (∀ i j, ∀ z ∈ O i j,
      let w := storedMoser Y i false z
      w ∈ O₀ i j ∧
        (∀ s, φ₀ i j w ∈ D.core (.moser j true s)) ∧
        φ i j z = storedMoser Y j true (φ₀ i j w) ∧
        c i j z = (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          c₀ i j w * Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) (φ i j z)) ∧
    ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
      storedEval Y false (storedEval Y true x) = x ∧
      storedEval Y false x = generationEvaluation
        (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
      Y (.density false) x * Y (.density true) x = 1 ∧
      (x = 0 → Y (.density false) x = 1) ∧
      ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
        let z := (q 0, q 1)
        let w := fun s => Y (.graphDirectionInverse i s) (x, q)
        let label := P.physicalChart i
        let old := Q₀ (storedEval Y true x) label.1 label.2 (w 0, w 1)
        let new := Q x i.2 i.1 z
        AtlasInChart O₀ old i ∧ AtlasInChart O new i ∧
        atlasCoord φ₀ old i ∈ U₀ i ∧
        (∀ s, atlasCoord φ₀ old i ∈ D.core (.moser i true s)) ∧
        (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
        Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q) ∧
        atlasCoord φ new i = storedMoser Y i true (atlasCoord φ₀ old i) ∧
        atlasCoord φ new i = k5Jet1 (fun q' => Y (.graph i) (x, q')) q

def generationAuxMetric (Y : StoredRayTuple ℂ) (physicalMetric : MetricField) : MetricField :=
  fun x => (Y (.density false) x ^ 2) •
    ActualNonlinearMetricPullback.pullback (storedEval Y true) physicalMetric x

/-- The nine null equations and the fixed trace of the inverse auxiliary metric,
evaluated on the same pulled-back scalar graphs used in the normalized incidence. -/
def IsNineDirectionMetric (r : ℝ) (f : MPt → K5Dir → ℂ) (g : MetricField) : Prop :=
  ∀ x ∈ Metric.ball (0 : MPt) r,
    let A := g x
    A.det ≠ 0 ∧ (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (A⁻¹) i j) = 4 ∧
    ∀ (r s : ℂ), r ∈ ({-1, 0, 1} : Set ℂ) → s ∈ ({-1, 0, 1} : Set ℂ) →
      let ell : MPt := fun j =>
        fderiv ℂ (fun y => f y ![r, s]) x (Pi.single j 1)
      dotProduct ell ((A⁻¹).mulVec ell) = 0

def IsPrescribedAuxiliaryMetric (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (physicalMetric : MetricField) : Prop :=
  IsNineDirectionMetric D.pointRadius
    (fun x q => Y (.graph (false, false)) (x, q)) (generationAuxMetric Y physicalMetric)

/-- Evaluation of the companion of the selected solution in the initial
Cauchy frame. Its initial value is zero and its initial slope is σ₀⁻¹, as
in the determinant-one D.9 frame. Divide its value at the endpoint by σ there. -/
def generationAffineDisplacement (F : P57Matrix ℂ) (σ₀ σ : ℂ) : ℂ :=
  F 0 1 / (σ₀ * σ)

/-- Fresh optical Cauchy data read from the tangent-sky graph of the normalized
incidence. The source time is the stored time and the matrix uses the actual
contact unit. The stored affine law is derived from those very Cauchy states. -/
def IsFreshStoredOptics (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (physicalMetric : MetricField) : Prop :=
  match S with
  | (_, O, φ, α, c, Q, _, _, _, _, _) =>
    ∀ i j, ∀ z ∈ O i j,
      ∃ (A B : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ)
        (e f : Fin 2 → P9Pt) (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
        (F : ℂ → P57Matrix ℂ) (unit : ℂˣ)
        (si sj : P9Pt → P57State ℂ),
        let τ := Y (.hitTime i j) z
        let σ := Y (.density false)
        let gAux := generationAuxMetric Y physicalMetric
        IsTangentSkyGraph O φ α Q i z A B x w e f U G ∧
        τ ∈ U ∧ IsPreconnected U ∧ IsOpticalFundamentalOn U (opticalPotential G) F ∧
        storedEval Y true (x 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        storedEval Y true (x τ) =
          hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
        (∀ t ∈ U, ∀ v : MPt,
          metricPair (gAux (x t)) (deriv x t) v = skyKod φ α Q (x t) v A B (w t) i) ∧
        (unit : ℂ) = c i j z ∧
        (∀ s, Y (.hit i j s) z = atlasCoord φ (Q (x τ) A B (w τ)) j s) ∧
        storedOptical Y i j false z = opticalHitMatrix (fun _ : P9Pt => unit)
          (fun _ => τ) (fun t _ => F t) z ∧
        p57Column (si z) = opticalCauchyJet (σ ∘ x) 0 ∧
        p57Column (si z) = (fun q => Y (.cauchy i q) z) ∧
        p57Column (sj (φ i j z)) = (fun q => Y (.cauchy j q) (φ i j z)) ∧
        (p57Adapt (φ i j) sj si (storedOptical Y i j false) z) 0 1 =
          generationAffineDisplacement (F τ) (si z).1 (sj (φ i j z)).1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) D.affineRadius,
          let M := p57Adapt (φ i j) sj si (storedOptical Y i j false) z
          let affine := p57AffineMap (φ i j) (fun _ => unit)
            (fun _ => p57Translation (M 0 1) unit) (z, t)
          (∀ q : Fin 5, Y (.affine i j q.castSucc) (z, t) = affine.1 q) ∧
          Y (.affine i j (Fin.last 5)) (z, t) = affine.2

/-- The normalizer's analytic output and its comparison with the unnormalised
canonical ray atlas. Both the point and bundle comparisons are retained. -/
structure AnalyticGenerationNormalization (k : ℕ) where
  nearby : Set (GenerationParam k)
  D : GenerationDomains
  Tc : ℝ
  bound : ℝ
  Y : GenerationParam k → ℂ → StoredRayTuple ℂ
  ray : GenerationParam k → ℂ → RayTuple K5Chart
  comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart

def ModelSkyIn (D : GenerationDomains) (z : P9Pt) : Prop :=
  z ∈ k5Sky ∧ ‖z 2‖ < D.directionRadius ∧ ‖z 4‖ < D.directionRadius

def ModelSkyOverlap (D : GenerationDomains) (i j : K5Chart) (z : P9Pt) : Prop :=
  ModelSkyIn D z ∧ z ∈ k5Overlap i j ∧ ModelSkyIn D (k5Transition i j z)

/-- The actual fixed central cores for the components, with the model and
physical five-chart conventions kept separate. -/
def CompactModelSky (z : P9Pt) : Prop := z ∈ k5Sky ∧ ‖z 2‖ ≤ 1 ∧ ‖z 4‖ ≤ 1

def CompactModelSkyOverlap (i j : K5Chart) (z : P9Pt) : Prop :=
  CompactModelSky z ∧ z ∈ k5Overlap i j ∧ CompactModelSky (k5Transition i j z)

def StoredSkyCore :
    (s : StoredRayComponent) → Set (StoredRayArgument s)
  | .moser _ false _ | .moserMultiplier _ _ | .cauchy _ _ => {z | CompactModelSky z}
  | .moser _ true _ =>
      {z | z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ ‖z 3‖ ≤ 1 ∧ ‖z 4‖ ≤ 1}
  | .contact i j _ | .multiplier i j _ | .hit i j _ | .hitTime i j | .optical i j _ _ _ =>
      {z | CompactModelSkyOverlap i j z}
  | .graph _ | .graphBeforeEvaluation _ | .graphDirectionInverse _ _ =>
      {z | z.1 = 0 ∧ ‖z.2‖ ≤ 1}
  | .evaluation _ _ | .density _ => {x | x = 0}
  | .affine i j _ => {z | CompactModelSkyOverlap i j z.1 ∧ z.2 = 0}

/-- The fixed compact model core is the actual marked sky in the normalized
incidence. Actual chart transitions on its overlaps and physical inverse
arguments use the same marked chart identifications. -/
def IsActualCentralStorage (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) : Prop :=
  match S with
  | (U, O, φ, _, _, Q, _, _, _, _, _) =>
    storedEval Y false 0 = 0 ∧ storedEval Y true 0 = 0 ∧
    HasFDerivAt (storedEval Y false) (ContinuousLinearMap.id ℂ MPt) 0 ∧
    HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0 ∧
    (∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
      let s := Q 0 i.2 i.1 (q 0, q 1)
      AtlasInChart O s i ∧ atlasCoord φ s i = ![0, 0, q 0, 0, q 1]) ∧
    (∀ i, ∀ z ∈ U i, ModelSkyIn D z →
      storedMoser Y i false z = generationFlatToPhysical z ∧
      storedMoser Y i true (generationFlatToPhysical z) = z ∧
      fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z ∧
      ∀ s, generationFlatToPhysical z ∈ D.core (.moser i true s)) ∧
    ∀ i j, ∀ z : P9Pt, ModelSkyOverlap D i j z →
      z ∈ O i j ∧ φ i j z = k5Transition i j z

def IsAnalyticGenerationNormalization {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  (IsOpen B.nearby ∧ a.retained ⊆ B.nearby ∧ B.nearby ⊆ a.base) ∧
  HasCommonSkyBuffer B.D ∧ 1 < B.Tc ∧ B.Tc < W.Tb ∧
  (∀ s, StoredSkyCore s ⊆ B.D.core s) ∧
  (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) ∧
  (∀ p ∈ B.nearby, ∀ s x, x ∈ B.D.parent s →
    DifferentiableOn ℂ (fun ε => B.Y p ε s x) (Metric.ball 0 B.Tc) ∧
    ContinuousOn (fun ε => B.Y p ε s x) (Metric.closedBall 0 B.Tc)) ∧
  (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
    ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ B.bound) ∧
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    IsPresentationRayAtlas P (W.ray p ε) ∧
    IsPrescribedMoser P (generationRayForms (W.ray p ε)) B.D (B.Y p ε) ∧
    IsStoredChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
    IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) ∧
    IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
    IsStoredCauchySection (B.Y p ε) (B.ray p ε) ∧
    IsActualCentralStorage B.D (B.Y p ε) (B.ray p ε) ∧
    IsFreshStoredOptics P B.D (B.Y p ε) (B.ray p ε) (W.metric p ε) ∧
    IsRayObjectT (ε * a.label p) (B.ray p ε) ∧
    IsRayComparisonT (B.ray p ε) (W.ray p ε) (B.comparison p ε) ∧
    (RayHom.base (B.comparison p ε)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p ε) true

/-- The source-side normalized finite output. This is supplied by its own
construction from C_N, with no analytic witness in the input of that premise. -/
structure FiniteGenerationNormalization (k : ℕ) where
  nearby : Set (GenerationParam k)
  domain : (N : ℕ) → GenerationParam k → GenerationDomains
  jointCore : (N : ℕ) → (s : StoredRayComponent) → Set (GenerationParam k × StoredRayArgument s)
  X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)
  formalMetric : (N : ℕ) → GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)

def generationFormalLambda (N : ℕ) (Λ : ℂ) : JetAlgebra N :=
  parameter N * algebraMap ℂ _ Λ

def IsFiniteGenerationMetric (N : ℕ) (Λ : ℂ) (a : OriginalInputRep)
    (g : FormalNormalMetric.Metric (JetAlgebra N)) : Prop :=
  FormalNormalMetric.IsMarkedMetric g ∧ FormalNormalMetric.GeodesicNormal g ∧
  (∀ i j, FormalParallelRicci.ricci g i j = MvPowerSeries.C (generationFormalLambda N Λ) * g i j) ∧
  ∀ (r : ℕ) (u : FiniteCurvature.ProjectionRow r),
    recordOver g (generationFormalLambda N Λ) r u =
      parameter N * algebraMap ℂ _
        (FormalOriginalCompletedCurvature.originalAssignment
          (fun d => (generationPlus a d, generationMinus a d)) Λ (.inr ⟨r, u⟩))

/-- Source-local data of the finite normalizer, including the selected metric
before and after normal development. Equalities carrying the selected data
are taken in A_N. -/
structure RawSourceOpticalLift where
  raw : ℂ → RayTuple K5Chart
  graph : ℂ → K5Chart → MPt → K5Dir → ℂ
  density : ℂ → MPt → ℂ
  auxMetric : ℂ → MetricField
  rawMetric : ℂ → MetricField
  rayPoint : ℂ → K5Chart → P9Pt → ℂ → MPt
  rayDir : ℂ → K5Chart → P9Pt → ℂ → ℂ × ℂ
  hitTime : ℂ → K5Chart → K5Chart → P9Pt → ℂ
  fundamental : ℂ → K5Chart → ℂ → P9Pt → P57Matrix ℂ

structure FiniteSourceMetricLift extends RawSourceOpticalLift where
  metric : ℂ → MetricField
  rawGeodesic : ℂ → Point → Point → ℂ → Point
  fromNormal : ℂ → MPt → MPt
  toNormal : ℂ → MPt → MPt
  chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt
  chartToSource : ℂ → K5Chart → P9Pt → P9Pt
  bundleToPhysical : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ
  affineOrigin : ℂ → K5Chart → P9Pt → ℂ
  affineSlope : ℂ → K5Chart → P9Pt → ℂ
  projectedVelocityScale : ℂ → K5Chart → P9Pt → ℂ
  physicalHitTime : ℂ → K5Chart → P9Pt → ℂ

def finiteSourceState (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    Fin 2 → ℂ := opticalCauchyJet (L.density ε ∘ L.rayPoint ε i z) 0

def generationRicci (g : MetricField) (x : MPt) (a b : Index) : ℂ :=
  WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b

/-- The finite-jet readout (weakened version). Every condition linking the analytic
representative `L` to the stage is a congruence modulo `ε^(N+1)`:
the stored graphs are the truncated representative graphs; the auxiliary metric is the
nine-direction metric of the north graphs over `A_N`; the representative transitions act on
the graphs as the scalar graph action of Proposition 5.2 over `A_N`; the density and Cauchy
states are truncations; each source ray is incident with its sky point, solves the ray
equation of the auxiliary metric and hits the target ray, all over `A_N`. The optical
fundamental matrix solves the optical equation whose potential is `½ Ric_aux(ẋ, ẋ)`
(Proposition 5.3, manuscript line 923), exactly for small `ε`; this concerns only the
representative itself. -/
def IsRawIncidenceOpticalReadout {N : ℕ} (C : GenerationStage N) (r R : ℝ)
    (L : RawSourceOpticalLift) (rayDomain : K5Chart → P9Pt → Set ℂ) : Prop :=
  (∀ i, ∀ x ∈ Metric.ball (0 : MPt) r, ∀ q : K5Dir, ‖q‖ < R →
    C.graph i x q = jetTrunc N (fun ε => L.graph ε i x q)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) r,
    (L.auxMetric 0 x).det ≠ 0 ∧
    jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index,
        FixedTangent.metric a b * ((L.auxMetric ε x)⁻¹) a b) =
      jetTrunc N (fun _ => (4 : ℂ)) ∧
    ∀ (u v : ℂ), u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      jetTrunc N (fun ε =>
        dotProduct (fun b => fderiv ℂ (fun y => L.graph ε (false, false) y ![u, v]) x
            (Pi.single b 1))
          (((L.auxMetric ε x)⁻¹).mulVec (fun b =>
            fderiv ℂ (fun y => L.graph ε (false, false) y ![u, v]) x (Pi.single b 1)))) = 0) ∧
  (∀ i j, ∀ x ∈ Metric.ball (0 : MPt) r, ∀ q : K5Dir, ‖q‖ < R →
    k5Jet1 (L.graph 0 i x) q ∈ C.overlap i j → ∀ m : Fin 5,
    jetTrunc N (fun ε => match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j (k5Jet1 (L.graph ε i x) q) m) =
    jetTrunc N (fun ε => match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        k5Jet1 (L.graph ε j x) (k5DirProj (φ i j) (L.graph ε i x) q) m)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) r,
    C.density x = jetTrunc N (fun ε => L.density ε x) ∧
    ∀ a b : Index, jetTrunc N (fun ε => L.auxMetric ε x a b) =
      jetTrunc N (fun ε => L.density ε x ^ 2 * L.rawMetric ε x a b)) ∧
  (∀ i, ∀ z ∈ C.chart i, ∀ q,
    C.cauchy i z q = jetTrunc N (fun ε => finiteSourceState L ε i z q)) ∧
  ∀ i j, ∀ z ∈ C.overlap i j,
    L.hitTime 0 i j z ∈ rayDomain i z ∧ IsPreconnected (rayDomain i z) ∧
    (∀ t ∈ rayDomain i z, ∀ m : Fin 5,
      jetTrunc N (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t))
        ![(L.rayDir ε i z t).1, (L.rayDir ε i z t).2] m) =
        jetTrunc N (fun _ => z m)) ∧
    (∀ t ∈ rayDomain i z, ∀ v : MPt,
      jetTrunc N (fun ε =>
        metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v) =
      jetTrunc N (fun ε =>
        fderiv ℂ (fun y => L.graph ε i y ![(L.rayDir ε i z t).1, (L.rayDir ε i z t).2])
          (L.rayPoint ε i z t) v)) ∧
    (∀ b : Index, jetTrunc N (fun ε => L.rayPoint ε i z (L.hitTime ε i j z) b) =
      jetTrunc N (fun ε => match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => L.rayPoint ε j (φ i j z) 0 b)) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ), IsOpticalFundamentalOn (rayDomain i z)
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
          deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b)
      (fun t => L.fundamental ε i t z)

def finiteSourceOpticalMatrix (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart)
    (z : P9Pt) : P57Matrix ℂ :=
  match L.raw ε with
  | (_, _, _, _, c, _, _, _, _, _, _) =>
    !![1, 0; 0, c i j z] * L.fundamental ε i (L.hitTime ε i j z) z

def finiteSourceOpticalDefect (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart)
    (z : P9Pt) : Fin 2 → ℂ :=
  match L.raw ε with
  | (_, _, φ, _, _, _, _, _, _, _, _) =>
    finiteSourceState L ε j (φ i j z) -
      (finiteSourceOpticalMatrix L ε i j z).mulVec (finiteSourceState L ε i z)

/-- The corrected section glues at the retained order. -/
def IsRawFiniteOpticalReadout {N : ℕ} (C : GenerationStage N) (r R : ℝ)
    (L : RawSourceOpticalLift) (rayDomain : K5Chart → P9Pt → Set ℂ) : Prop :=
  IsRawIncidenceOpticalReadout C r R L rayDomain ∧ jetTrunc N (fun ε => L.density ε 0) = 1 ∧
  ∀ i j, ∀ z ∈ C.overlap i j, ∀ q,
    jetTrunc N (fun ε => finiteSourceOpticalDefect L ε i j z q) = 0

def generationEinsteinTrace (g : MetricField) (x : MPt) : ℂ :=
  (∑ a : Index, ∑ b : Index, (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x) a b *
    generationRicci g x a b) / 4

/-- The trace-free part of the four-dimensional Schouten tensor of the given
trial metric in its incidence coordinates. -/
def generationTraceFreeSchouten (g : MetricField) (x : MPt) (a b : Index) : ℂ :=
  (generationRicci g x a b - generationEinsteinTrace g x * g x a b) / 2

def generationJetDerivative (N : ℕ) (f : MPt → JetAlgebra N) (x v : MPt) : JetAlgebra N :=
  ∑ l ∈ Finset.range (N + 1),
    parameter N ^ l * algebraMap ℂ _ (fderiv ℂ (fun y => jetCoeff N (f y) l) x v)

structure SourceStageReadout where
  pointRadius : ℝ
  directionRadius : ℝ
  lift : RawSourceOpticalLift
  rayDomain : K5Chart → P9Pt → Set ℂ

def sourceRayDensity (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt)
    (t : ℂ) : ℂ :=
  L.density ε (L.rayPoint ε i z t)

/-- The affine displacement in the same Cauchy frame as the source optical
equation, using the selected density along the actual source ray. -/
def sourceReadoutAffineOffset (R : SourceStageReadout) (ε : ℂ) (i : K5Chart) (z : P9Pt)
    (t : ℂ) : ℂ :=
  generationAffineDisplacement (R.lift.fundamental ε i t z)
    (sourceRayDensity R.lift ε i z 0) (sourceRayDensity R.lift ε i z t)

/-- The actual physical-scale position on one affine ray in the source
parallel tractor coordinates. -/
def sourceReadoutPosition (R : SourceStageReadout) (ε : ℂ) (i : K5Chart) (z : P9Pt)
    (t : ℂ) : Fin 6 → ℂ :=
  match R.lift.raw ε with
  | (_, _, _, _, _, _, _, _, _, Y, T) => Y i z + sourceReadoutAffineOffset R ε i z t • T i z

/-- The auxiliary-scale position and the fixed section read the very same
value and derivative of the optical density. The source chart fiber is the
parallel frame along its actual ray. -/
def IsSourceSelectedTractor {N : ℕ} (Λ : ℂ) (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  ∀ i, ∀ z ∈ C.chart i,
    let sectionPair := fun ε (u : Fin 6 → ℂ) => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, H, I, _, _) => bundleForm (H i z) (I i z) u
    let auxiliary := fun ε t =>
      sourceRayDensity R.lift ε i z t • sourceReadoutPosition R ε i z t
    IsOpen (R.rayDomain i z) ∧ IsPreconnected (R.rayDomain i z) ∧ 0 ∈ R.rayDomain i z ∧
    jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z 0) = 0 ∧
    jetTrunc N (fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, _, Y, _) => sectionPair ε (Y i z)) = 1 ∧
    jetTrunc N (fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, _, _, T) => sectionPair ε (T i z)) = 0 ∧
    jetTrunc N (fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, I, _, _) => sectionPair ε (I i z)) =
      jetTrunc N (fun ε => -(ε * Λ) / 3) ∧
    C.cauchy i z 0 = jetTrunc N (fun ε => sectionPair ε (auxiliary ε 0)) ∧
    C.cauchy i z 1 = jetTrunc N (fun ε => sectionPair ε (deriv (auxiliary ε) 0)) ∧
    ∀ t ∈ R.rayDomain i z,
      AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) ∧
      (∀ q r, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 z q r) (0, t)) ∧
      sourceRayDensity R.lift 0 i z t ≠ 0 ∧
      jetTrunc N (fun ε => (R.lift.fundamental ε i t z).det) = 1 ∧
      (∀ q, jetTrunc N (fun ε => ((R.lift.fundamental ε i t z).mulVec
          (finiteSourceState R.lift ε i z)) q) =
        jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) t q)) ∧
      jetTrunc N (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =
        jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z t)⁻¹ ^ 2) ∧
      jetTrunc N (fun ε => sectionPair ε (auxiliary ε t)) =
        jetTrunc N (fun ε => sourceRayDensity R.lift ε i z t) ∧
      jetTrunc N (fun ε => sectionPair ε (deriv (auxiliary ε) t)) =
        jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) t) ∧
      jetTrunc N (fun ε => sectionPair ε (deriv (sourceReadoutPosition R ε i z) t)) = 0

/-- In the adapted D.9 frame the transported companion's value coefficient is
the source affine displacement at the actual target slice. The same bundle map
transports the affine point there and its Wronskian-calibrated translation. -/
def IsSourceAffineOverlap {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  ∀ i j, ∀ z ∈ C.overlap i j,
    let τ := fun ε => R.lift.hitTime ε i j z
    jetTrunc N (fun ε => match R.lift.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        generationAffineDisplacement (R.lift.fundamental ε i (τ ε) z)
          (sourceRayDensity R.lift ε i z 0) (sourceRayDensity R.lift ε j (φ i j z) 0)) =
      jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (τ ε)) ∧
    ∀ q : Fin 6,
      (jetTrunc N (fun ε => match R.lift.raw ε with
        | (_, _, _, _, _, _, G, _, _, _, _) =>
          ((G i j z).mulVec (sourceReadoutPosition R ε i z (τ ε))) q) =
        jetTrunc N (fun ε => match R.lift.raw ε with
          | (_, _, φ, _, _, _, _, _, _, Y, _) => Y j (φ i j z) q)) ∧
      jetTrunc N (fun ε => match R.lift.raw ε with
        | (_, _, _, _, _, _, G, _, _, _, T) => ((G i j z).mulVec (T i z)) q) =
        jetTrunc N (fun ε => match R.lift.raw ε with
          | (_, _, φ, _, c, _, _, _, _, _, T) => (c i j z)⁻¹ * T j (φ i j z) q)

def IsSourceStageReadout {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  0 < R.pointRadius ∧ 1 < R.directionRadius ∧
  IsRawIncidenceOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain ∧
  (∀ x ∈ Metric.ball (0 : MPt) R.pointRadius,
    AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.density p.1 p.2) (0, x) ∧
    ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.rawMetric p.1 p.2 a b) (0, x)) ∧
  ∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
    let point := fun p : ℂ × P9Pt => match R.lift.raw p.1 with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j p.2 q
    AnalyticAt ℂ point (0, z) ∧ C.point i j z q = jetTrunc N (fun ε => point (ε, z))

/-- The calibrated corrected source has the label and complete free records of
ε times the original data, in the actual independent raw ray readout. -/
def IsCorrectedSourceStage {N : ℕ} (Λ : ℂ) (a : OriginalInputRep)
    (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  IsSourceStageReadout C R ∧
  IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain ∧
  IsSourceSelectedTractor Λ C R ∧
  IsSourceAffineOverlap C R ∧
  C.density 0 = 1 ∧
  (∀ x ∈ Metric.ball (0 : MPt) R.pointRadius, ∀ b c : Index,
    jetTrunc N (fun ε => generationRicci (R.lift.rawMetric ε) x b c) =
    jetTrunc N (fun ε => (ε * Λ) * R.lift.rawMetric ε x b c)) ∧
  ∀ r a₁ j : ℕ,
    jetTrunc N (fun ε =>
      residuePlusComp r (germPlusRecord (ε * Λ) (R.lift.rawMetric ε) r) a₁ j) =
      parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus a r) a₁ j) ∧
    jetTrunc N (fun ε =>
      residueMinusComp r (germMinusRecord (ε * Λ) (R.lift.rawMetric ε) r) a₁ j) =
      parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus a r) a₁ j)

/-- The trial starts with zero new logarithm coefficient. The opposite
orientations are exact inverses, and the resulting unrepaired cocycle defect
is read in the target of the same actual point maps. -/
def IsUnrepairedSourceLift {N : ℕ} (P : GenerationPresentation) (a : OriginalInputRep)
    (previous : GenerationStage N) (next uncorrected : GenerationStage (N + 1)) : Prop :=
  (∀ i j, next.overlap i j ⊆ uncorrected.overlap i j) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    (N ≠ 0 → uncorrected.logCoeff i j (N + 1) z = 0) ∧
    ∀ n, n ≤ N → uncorrected.logCoeff i j n z = previous.logCoeff i j n z) ∧
  (N = 0 →
    (∀ z ∈ next.overlap (false, false) (true, false),
      uncorrected.logCoeff (true, false) (false, false) 1 z = generationInitialPlus a z) ∧
    (∀ z ∈ next.overlap (false, false) (false, true),
      uncorrected.logCoeff (false, true) (false, false) 1 z = generationInitialMinus a z)) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap i j, ∀ q,
    uncorrected.point i j z q =
      generationPointFromLog (N + 1) (uncorrected.logCoeff i j) i j z q) ∧
  (∀ i j, ∀ z ∈ next.overlap i j, ∀ q,
    generationPointComp (N + 1) (uncorrected.point j i) (uncorrected.point i j) z q =
      algebraMap ℂ _ (z q)) ∧
  ∀ i j k, ∀ x ∈ next.overlap i j, x ∈ next.overlap i k →
    k5Transition i j x ∈ next.overlap j k →
    let z := k5Transition i k x
    let displacement := fun q =>
      jetCoeff (N + 1)
        (generationPointComp (N + 1) (uncorrected.point j k) (uncorrected.point i j) x q -
          uncorrected.point i k x q) (N + 1)
    next.trialDefect i j k z = -k5Alpha z displacement

/-- Every supplied trial datum is tied to the same corrected source sequence.
The intermediate stage before the constant correction has already had its
local optical residual cancelled. -/
structure Sec5ExecutionTranscript (k : ℕ) where
  stage : GenerationStages k
  readout : (N : ℕ) → GenerationParam k → SourceStageReadout
  zeroLift : (N : ℕ) → GenerationParam k → GenerationStage (N + 1)
  trial : (N : ℕ) → GenerationParam k → GenerationStage (N + 1)
  trialReadout : (N : ℕ) → GenerationParam k → SourceStageReadout
  beforeConstant : (N : ℕ) → GenerationParam k → GenerationStage (N + 1)
  beforeConstantReadout : (N : ℕ) → GenerationParam k → SourceStageReadout

/-- The §5 source construction binds its algebraic correction to the actual
highest angular/curvature readouts and the calibrated scalar normalization of
that stage. The choice of cutoff domains may depend on N. -/
def HasSec5ExecutionTranscript {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) : Prop :=
  IsSec5SourceExecution P a E.stage ∧
  ∀ p ∈ a.base, ∀ N : ℕ,
    let previous := E.stage N p
    let next := E.stage (N + 1) p
    let trial := E.trial N p
    let beforeConstant := E.beforeConstant N p
    let T := E.trialReadout N p
    let K := E.beforeConstantReadout N p
    IsCorrectedSourceStage (a.label p) (a.input p) previous (E.readout N p) ∧
    IsCorrectedSourceStage (a.label p) (a.input p) next (E.readout (N + 1) p) ∧
    IsUnrepairedSourceLift P (a.input p) previous next (E.zeroLift N p) ∧
    IsFiniteContactStage trial ∧ IsSourceStageReadout trial T ∧
    (∀ i j, next.overlap i j ⊆ trial.overlap i j) ∧
    (∀ i j, P.repair next.trialDefect i j ∈ k5CubicGauge (next.overlap j i)) ∧
    (∀ i j k, ∀ z ∈ next.overlap i j, z ∈ next.overlap i k →
      let w := k5Transition i j z
      let y := k5Transition i k z
      w ∈ next.overlap j k →
      P.repair next.trialDefect j k y + k5Multiplier j k w * P.repair next.trialDefect i j w -
        P.repair next.trialDefect i k y = next.trialDefect i j k y) ∧
    (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
      trial.logCoeff i j (N + 1) z =
        (E.zeroLift N p).logCoeff i j (N + 1) z - P.repair next.trialDefect i j z ∧
      ∀ t, t ≤ N → trial.logCoeff i j t z = previous.logCoeff i j t z) ∧
    (∀ i j, P.independent i j → ∀ z ∈ trial.overlap i j, ∀ q, trial.point i j z q =
      generationPointFromLog (N + 1) (trial.logCoeff i j) i j z q) ∧
    (∀ i, next.chart i ⊆ trial.chart i ∧ ∀ z ∈ next.chart i, ∀ q,
      trial.trialCauchy i z q = next.trialCauchy i z q) ∧
    (∀ x ∈ Metric.ball (0 : MPt) T.pointRadius,
      trial.density x = jetCoeffLift N (previous.density x)) ∧
    (∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
      MvPolynomial.eval v ((next.trialSchouten (r + 2)).1 a₁ b₁) =
      ampTaylorCoeff (fun ε =>
        ampTaylorCoeff (fun t =>
          generationTraceFreeSchouten (T.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1)) ∧
    (∀ r a₁ j : ℕ,
      residuePlusComp (r + 2 - 2) (next.trialRecord (r + 2)).1 a₁ j =
        ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
          (germPlusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
            (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
      residueMinusComp (r + 2 - 2) (next.trialRecord (r + 2)).2 a₁ j =
        ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
          (germMinusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
            (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1)) ∧
    (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
      HasSum
        (fun r : ℕ => P.liftCorrection (r + 2)
          (-d5L (r + 2) (next.opticalClass (r + 2)) + d5Iota (r + 2)
            ((if N = 0 then
              (generationPlus (a.input p) (r + 2 - 2), generationMinus (a.input p) (r + 2 - 2))
              else 0) - next.trialRecord (r + 2))) i j z)
        (next.logCoeff i j (N + 1) z - trial.logCoeff i j (N + 1) z)) ∧
    IsSourceStageReadout beforeConstant K ∧
    (∀ i j, next.overlap i j ⊆ beforeConstant.overlap i j ∧ ∀ z ∈ next.overlap i j, ∀ q,
      beforeConstant.point i j z q = next.point i j z q) ∧
    (∀ i x q, beforeConstant.graph i x q = next.graph i x q) ∧
    (∀ i j, ∀ z ∈ beforeConstant.overlap i j, ∀ q,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) ∧
    next.densityBeforeConstantCorrection = beforeConstant.density ∧
    beforeConstant.density 0 = jetCoeffLift N (previous.density 0) ∧
    (∀ v : MPt, generationJetDerivative (N + 1) beforeConstant.density 0 v =
      jetCoeffLift N (generationJetDerivative N previous.density 0 v)) ∧
    next.scalarBeforeConstantCorrection =
      ampTaylorCoeff (fun ε => generationEinsteinTrace (K.lift.rawMetric ε) 0) (N + 1)


structure FinitePhysicalRayFlow where
  ambientRadius : ℝ
  chartRadius : ℝ
  velocityBound : ℝ
  timeRadius : ℝ
  frame : ℂ → Point → Matrix Index Index ℂ
  geodesic : ℂ → Point → Point → ℂ → Point
  parallelTractor : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ

/-- The physical short-ray charts from the same developed metric, its orthonormal
frame, initialized geodesics and canonical tractor transport. -/
def generationPhysicalRay (P : GenerationPresentation) (Λ : ℂ)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (ε : ℂ) : RayTuple K5Chart :=
  generationRayTupleWithFrame P (ε * Λ) (L.metric ε) (A.frame ε)
    (A.geodesic ε) (A.parallelTractor ε) A.chartRadius A.timeRadius

/-- The actual source-to-physical identification of the finite metric, point and
tractor data is imposed coefficient by coefficient. -/
def IsFinitePhysicalRayTransport {N : ℕ} (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout) : Prop :=
  (∀ᶠ ε in 𝓝 (0 : ℂ),
    IsHitFlowData (L.metric ε) (A.frame ε) (A.geodesic ε) A.ambientRadius A.chartRadius
      A.velocityBound A.timeRadius ∧
    IsTractorTransportOn (ε * Λ) (L.metric ε) A.chartRadius A.velocityBound A.timeRadius
      (A.geodesic ε) (A.parallelTractor ε) ∧
    IsHitTransition (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius P.physicalChart
      (hitTransition (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius P.physicalChart)) ∧
  (∃ ρ K T : ℝ, 0 < ρ ∧ D.pointRadius ≤ K ∧ 1 < T ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (L.rawMetric ε) ρ K T (L.rawGeodesic ε)) ∧
    (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ q : Index,
      jetTrunc N (fun ε => L.fromNormal ε x q) =
        jetTrunc N (fun ε => L.rawGeodesic ε 0 x 1 q) ∧
      jetTrunc N (fun ε => L.toNormal ε (L.fromNormal ε x) q) = algebraMap ℂ _ (x q) ∧
      jetTrunc N (fun ε => L.fromNormal ε (L.toNormal ε x) q) = algebraMap ℂ _ (x q)) ∧
    (∀ q : Index, jetTrunc N (fun ε => L.fromNormal ε 0 q) = 0 ∧
      jetTrunc N (fun ε => L.toNormal ε 0 q) = 0) ∧
    ∀ v : MPt, ∀ q : Index,
      jetTrunc N (fun ε => fderiv ℂ (L.fromNormal ε) 0 v q) = algebraMap ℂ _ (v q) ∧
      jetTrunc N (fun ε => fderiv ℂ (L.toNormal ε) 0 v q) = algebraMap ℂ _ (v q)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ a b : Index,
    jetTrunc N (fun ε => L.rawMetric ε x a b) =
      jetTrunc N (fun ε => ActualNonlinearMetricPullback.pullback
        (L.toNormal ε) (L.metric ε) x a b)) ∧
  (∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
    jetTrunc N (fun ε => match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) => L.chartToPhysical ε j (φ i j z) q) =
    jetTrunc N (fun ε => match generationPhysicalRay P Λ L A ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j (L.chartToPhysical ε i z) q)) ∧
  (∀ i j, ∀ z ∈ C.overlap i j, ∀ q r : Fin 6,
    jetTrunc N (fun ε => match L.raw ε with
      | (_, _, ψ, _, _, _, G, _, _, _, _) =>
        (L.bundleToPhysical ε j (ψ i j z) * G i j z) q r) =
    jetTrunc N (fun ε => match generationPhysicalRay P Λ L A ε with
      | (_, _, _, _, _, _, G, _, _, _, _) =>
        (G i j (L.chartToPhysical ε i z) * L.bundleToPhysical ε i z) q r)) ∧
  ∀ i, ∀ z ∈ C.chart i,
    (L.bundleToPhysical 0 i z).det ≠ 0 ∧ L.affineSlope 0 i z ≠ 0 ∧
    L.projectedVelocityScale 0 i z ≠ 0 ∧
    jetTrunc N (fun ε => L.affineSlope ε i z) = jetTrunc N (fun ε =>
      sourceRayDensity R.lift ε i z (L.physicalHitTime ε i z) ^ 2 *
        L.projectedVelocityScale ε i z) ∧
    jetTrunc N (fun ε => L.affineOrigin ε i z) = jetTrunc N (fun ε =>
      -sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z) * L.affineSlope ε i z) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), L.physicalHitTime ε i z ∈ R.rayDomain i z) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), L.chartToPhysical ε i z ∈ canonChart A.chartRadius (P.physicalChart i)) ∧
    (∀ q : Fin 5, jetTrunc N (fun ε => L.chartToSource ε i (L.chartToPhysical ε i z) q) =
      algebraMap ℂ _ (z q)) ∧
    (∀ a : Index, jetTrunc N (fun ε =>
      L.toNormal ε (L.rayPoint ε i z (L.physicalHitTime ε i z)) a) =
      jetTrunc N (fun ε => hitBase (P.physicalChart i) (L.chartToPhysical ε i z) a)) ∧
    (∀ a : Index, jetTrunc N (fun ε =>
      let t := L.physicalHitTime ε i z
      fderiv ℂ (L.toNormal ε) (L.rayPoint ε i z t) (deriv (L.rayPoint ε i z) t) a) =
      jetTrunc N (fun ε => L.projectedVelocityScale ε i z *
        canonDir (A.frame ε) (P.physicalChart i) (L.chartToPhysical ε i z) a)) ∧
    (∀ q : Fin 2,
      jetTrunc N (fun ε =>
        let t := L.physicalHitTime ε i z
        ((L.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) q) =
      jetTrunc N (fun ε => opticalCauchyJet (L.density ε ∘ L.rayPoint ε i z)
        (L.physicalHitTime ε i z) q)) ∧
    (∀ q r : Fin 6,
      jetTrunc N (fun ε => match L.raw ε with
        | (_, _, _, _, _, _, _, H, _, _, _) => H i z q r) =
      jetTrunc N (fun ε => match generationPhysicalRay P Λ L A ε with
        | (_, _, _, _, _, _, _, H, _, _, _) =>
          ((L.bundleToPhysical ε i z).transpose * H i (L.chartToPhysical ε i z) *
            L.bundleToPhysical ε i z) q r)) ∧
    ∀ q : Fin 6,
      let s := fun ε => L.chartToPhysical ε i z
      let B := fun ε => L.bundleToPhysical ε i z
      (jetTrunc N (fun ε => ((B ε).mulVec
        (sourceReadoutPosition R ε i z (L.physicalHitTime ε i z))) q) =
        jetTrunc N (fun ε => tractorY i (s ε) q)) ∧
      (jetTrunc N (fun ε => match L.raw ε with
        | (_, _, _, _, _, _, _, _, I, _, _) => ((B ε).mulVec (I i z)) q) =
        jetTrunc N (fun ε => tractorI (ε * Λ) i (s ε) q)) ∧
      (jetTrunc N (fun ε => match L.raw ε with
        | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) =
        jetTrunc N (fun ε => tractorY i (s ε) q +
          L.affineOrigin ε i z * tractorT P.physicalChart i (s ε) q)) ∧
      (jetTrunc N (fun ε => match L.raw ε with
        | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) =
        jetTrunc N (fun ε => L.affineSlope ε i z * tractorT P.physicalChart i (s ε) q))


/-- The source's old Cauchy frames are transported to the new slices at the
actual hit, then changed by the derivative of the time and density frames.
The two charts use their own re-hits, and the target factor is evaluated
at the image of the original point. -/
def IsFiniteRehitOpticalComparison {N : ℕ} (C : GenerationStage N)
    (L : FiniteSourceMetricLift) (Y : ℂ → StoredRayTuple ℂ)
    (normalized : ℂ → RayTuple K5Chart) : Prop :=
  ∃ (timeChange : ℂ → K5Chart → P9Pt → ℂ → ℂ)
    (angle : ℂ → K5Chart → P9Pt → ℂ → ℂ × ℂ)
    (clockUnit rootUnit : ℂ → K5Chart → P9Pt → ℂˣ),
    let storedZ := fun ε i z => storedMoser (Y ε) i true (L.chartToPhysical ε i z)
    let normalizedPoint := fun ε i z t =>
      storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t))
    let densityChange := fun ε i z t =>
      Y ε (.density false) (normalizedPoint ε i z t) / L.density ε (L.rayPoint ε i z t)
    let frameChange := fun ε i z =>
      let t := L.physicalHitTime ε i z
      opticalJetChange (clockUnit ε i z) (rootUnit ε i z) (deriv (densityChange ε i z) t) *
        L.fundamental ε i t z
    (∀ i, ∀ z ∈ C.chart i,
      let τ := L.physicalHitTime 0 i z
      ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ τ ∈ U ∧
        jetTrunc N (fun ε => timeChange ε i z (L.physicalHitTime ε i z)) = 0 ∧
        jetTrunc N (fun ε => (clockUnit ε i z : ℂ)) =
          jetTrunc N (fun ε => deriv (timeChange ε i z) (L.physicalHitTime ε i z)) ∧
        jetTrunc N (fun ε => (rootUnit ε i z : ℂ)) =
          jetTrunc N (fun ε => densityChange ε i z (L.physicalHitTime ε i z)) ∧
        ∀ t ∈ U,
          (∀ q : Fin 5, jetTrunc N (fun ε => match normalized ε with
            | (_, _, φ, _, _, Q, _, _, _, _, _) =>
              atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
            jetTrunc N (fun ε => storedZ ε i z q)) ∧
          ∀ v : MPt,
            jetTrunc N (fun ε => metricPair (generationAuxMetric (Y ε) (L.metric ε) (normalizedPoint ε i z t))
              (deriv (normalizedPoint ε i z) t) v) =
            jetTrunc N (fun ε => match normalized ε with
              | (_, _, φ, α, _, Q, _, _, _, _, _) =>
                deriv (timeChange ε i z) t *
                  skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i)) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ∀ a b : Fin 2,
      jetTrunc N (fun ε => storedOptical (Y ε) i j false (storedZ ε i z) a b) =
      jetTrunc N (fun ε => match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          (frameChange ε j (φ i j z) * finiteSourceOpticalMatrix L.toRawSourceOpticalLift ε i j z *
            (frameChange ε i z)⁻¹) a b)


/-- The analytic polynomial-lift interface for the finite normalizer. The lift
must be of the independently constructed C_N, including its selected scale and
Cauchy data. The output is its own normalized jet. The remaining equations of
the direct finite-algebra normalizer and the independence of this lifting
description are obligations of the finite normalization premise. -/
def IsFiniteSourceNormalization {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k) : Prop :=
  (IsOpen F.nearby ∧ a.retained ⊆ F.nearby ∧ F.nearby ⊆ a.base) ∧
  (∀ N s, IsOpen (F.jointCore N s) ∧ F.nearby ×ˢ StoredSkyCore s ⊆ F.jointCore N s ∧
    ∀ z ∈ F.jointCore N s, z.1 ∈ F.nearby ∧ z.2 ∈ (F.domain N z.1).core s) ∧
  ∀ N p, p ∈ F.nearby →
    HasCommonSkyBuffer (F.domain N p) ∧
    IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p) ∧
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (normalized : ℂ → RayTuple K5Chart)
      (Y : ℂ → StoredRayTuple ℂ),
      let physical := generationPhysicalRay P (a.label p) L A
      L.toRawSourceOpticalLift = (E.readout N p).lift ∧
      (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius ∧
      (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius ∧
      IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F.domain N p) L A (E.readout N p) ∧
      IsFiniteRehitOpticalComparison (E.stage N p) L Y normalized ∧
      IsFiniteStoredCauchySection N Y normalized ∧
      IsActualCentralStorage (F.domain N p) (Y 0) (normalized 0) ∧
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
        (fun _ => Y) s) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
        IsStoredChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
        IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
        IsFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε)) ∧
      (∀ i j d,
        ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
          (∀ᶠ ε in 𝓝 (0 : ℂ),
            ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
          MvPowerSeries.coeff d (F.formalMetric N p i j) =
            jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) ∧
      ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)


/-- The same open parameter neighborhood is used for every order. The finite
spatial neighborhood is supplied by the finite normalizer and can depend on N. -/
def storedJetComparisonBase {k : ℕ}
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k) : Set (GenerationParam k) :=
  F.nearby ∩ B.nearby

def storedJetComparisonDomain {k : ℕ}
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (N : ℕ) (s : StoredRayComponent) : Set (GenerationParam k × StoredRayArgument s) :=
  F.jointCore N s ∩ (B.nearby ×ˢ B.D.core s)

def IsStoredJetExtension {k : ℕ}
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)) : Prop :=
  (∀ N s, ∃ V : Set (GenerationParam k × StoredRayArgument s),
    IsOpen V ∧ storedJetComparisonBase F B ×ˢ StoredSkyCore s ⊆ V ∧
    V ⊆ storedJetComparisonDomain F B N s ∧
    Set.EqOn (fun z => X N z.1 s z.2) (fun z => F.X N z.1 s z.2) V) ∧
  ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ B.D.core s →
    X N p s x = jetTrunc N (fun ε => B.Y p ε s x)

/-- The finite normalized representatives agree with the corresponding Taylor
jets as joint parameter and spatial germs at the fixed compact marked sky. -/
def HasStoredJetGermMatch {k : ℕ}
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k) : Prop :=
  ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
    (fun z : GenerationParam k × StoredRayArgument s => F.X N z.1 s z.2) =ᶠ[𝓝 (p, x)]
      (fun z => jetTrunc N (fun ε => B.Y z.1 ε s z.2))

end ProjectiveTwistorEinsteinGerms.Cards
