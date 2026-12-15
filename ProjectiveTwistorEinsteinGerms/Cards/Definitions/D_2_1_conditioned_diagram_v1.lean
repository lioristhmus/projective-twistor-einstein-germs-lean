module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Conditioned Finite Diagrams and Real-Compatible Slices (`D_2_1_conditioned_diagram_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) independently
formalizing Definition 2.1 of the v1.1 manuscript (L149–175,
especially L168):

- A finite directed graph `(V, E)` of coordinate vertex domains `(parent v, core v)` with
  positive coordinate Cauchy buffers `coordBuf v > 0` and positive conic/overlap Cauchy buffers
  `conicBuf v > 0` on `(conicParent v, conicCore v)`.
- Uniformly bounded jointly holomorphic edge maps `edgeMap e` and inverse maps `edgeInv e`
  over `a.base × Metric.ball (0 : ℂ) Tin` (with `1 < Tin` retaining the amplitude path through
  `ε = 1`), satisfying two-sided inverse identities on `core`.
- A finite family `U` of scalar unit factors tagged by the four manuscript unit classes
  (`determinant`, `contactMultiplier`, `rootCoefficient`, `frameCoefficient`), each jointly
  holomorphic with a strictly positive uniform lower bound `unitLower u > 0` and uniform upper
  bound `unitUpper u`.
- A finite family `C` of specified finite directed paths `compPath c` (arbitrary finite
  compositions of forward edge maps and inverse edge maps), whose intermediate steps stay inside
  the assigned parent domains and whose endpoints land inside `parent (compEnd c)` with positive
  buffer `compBuf c > 0`.
- Real-slice predicates `IsLorentzRealGenerationFamily` and `IsRealCompatibleDiagram` for
  Lorentz-real bounded real-analytic families over `ofRealVec '' realBase ⊆ a.base`.

No conclusions or existence assertions are baked into any definition.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- The four scalar unit classes listed in Manuscript Definition 2.1 (L168):
determinants, contact multipliers, root coefficients, and frame coefficients. -/
inductive DiagramUnitKind : Type where
  | determinant
  | contactMultiplier
  | rootCoefficient
  | frameCoefficient
  deriving DecidableEq

/-- A single oriented step in a finite diagram: either a forward edge map or its inverse. -/
inductive DiagramStep {V E : Type} (src tgt : E → V) : V → V → Type where
  | fwd (e : E) : DiagramStep src tgt (src e) (tgt e)
  | bwd (e : E) : DiagramStep src tgt (tgt e) (src e)

/-- A finite directed path of forward and inverse edge steps in a finite diagram. -/
inductive DiagramPath {V E : Type} (src tgt : E → V) : V → V → Type where
  | nil (v : V) : DiagramPath src tgt v v
  | cons {u v w : V} (s : DiagramStep src tgt u v) (rest : DiagramPath src tgt v w) :
      DiagramPath src tgt u w

/-- Length (number of edge/inverse steps) of a finite diagram path. -/
def diagramPathLen {V E : Type} {src tgt : E → V} {u w : V} :
    DiagramPath src tgt u w → ℕ
  | .nil _ => 0
  | .cons _ rest => diagramPathLen rest + 1

/-- Raw data of a finite diagram of holomorphic coordinate maps, inverses, scalar units, and
specified finite compositions parameterized by `(p, ε) : GenerationParam k × ℂ`. -/
structure ConditionedDiagramData (k : ℕ) (V E U C : Type) where
  dim : V → ℕ
  parent : (v : V) → Set (Fin (dim v) → ℂ)
  core : (v : V) → Set (Fin (dim v) → ℂ)
  conicParent : (v : V) → Set (Fin (dim v) → ℂ)
  conicCore : (v : V) → Set (Fin (dim v) → ℂ)
  coordBuf : V → ℝ
  conicBuf : V → ℝ
  src : E → V
  tgt : E → V
  edgeMap : (e : E) → GenerationParam k → ℂ →
    (Fin (dim (src e)) → ℂ) → (Fin (dim (tgt e)) → ℂ)
  edgeInv : (e : E) → GenerationParam k → ℂ →
    (Fin (dim (tgt e)) → ℂ) → (Fin (dim (src e)) → ℂ)
  mapBound : E → ℝ
  unitKind : U → DiagramUnitKind
  unitVertex : U → V
  unitVal : (u : U) → GenerationParam k → ℂ → (Fin (dim (unitVertex u)) → ℂ) → ℂ
  unitLower : U → ℝ
  unitUpper : U → ℝ
  compStart : C → V
  compEnd : C → V
  compPath : (c : C) → DiagramPath src tgt (compStart c) (compEnd c)
  compDomain : (c : C) → Set (Fin (dim (compStart c)) → ℂ)
  compBuf : C → ℝ

/-- Evaluate a single forward or inverse diagram step at `(p, ε)`. -/
def stepEval {k : ℕ} {V E U C : Type} (D : ConditionedDiagramData k V E U C)
    (p : GenerationParam k) (ε : ℂ) {u v : V} :
    DiagramStep D.src D.tgt u v → (Fin (D.dim u) → ℂ) → (Fin (D.dim v) → ℂ)
  | .fwd e, z => D.edgeMap e p ε z
  | .bwd e, w => D.edgeInv e p ε w

/-- Evaluate a finite directed diagram path by sequential composition of steps at `(p, ε)`. -/
def pathEval {k : ℕ} {V E U C : Type} (D : ConditionedDiagramData k V E U C)
    (p : GenerationParam k) (ε : ℂ) {u w : V} :
    DiagramPath D.src D.tgt u w → (Fin (D.dim u) → ℂ) → (Fin (D.dim w) → ℂ)
  | .nil _, z => z
  | .cons s rest, z => pathEval D p ε rest (stepEval D p ε s z)

/-- Every intermediate iterate along `path` stays in the assigned open parent domain. -/
def PathAdmissibleOn {k : ℕ} {V E U C : Type} (D : ConditionedDiagramData k V E U C)
    (p : GenerationParam k) (ε : ℂ) {u w : V} :
    DiagramPath D.src D.tgt u w → (Fin (D.dim u) → ℂ) → Prop
  | .nil v, z => z ∈ D.parent v
  | @DiagramPath.cons _ _ _ _ u _ _ s rest, z =>
      z ∈ D.parent u ∧ PathAdmissibleOn D p ε rest (stepEval D p ε s z)

/-- Definition 2.1 (manuscript L168) conditioned finite diagram over `(a, Tin)`:
positive coordinate and conic Cauchy buffers, jointly holomorphic bounded maps and inverses,
strictly positive uniform lower bounds on all four scalar unit classes, and all specified finite
composites staying admissible and landing inside their assigned parent domains with positive
buffers. -/
def IsConditionedFiniteDiagram {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C) : Prop :=
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  1 < Tin ∧
  (∀ v : V,
    IsOpen (D.parent v) ∧
    IsOpen (D.conicParent v) ∧
    D.conicParent v ⊆ D.parent v ∧
    0 < D.coordBuf v ∧
    0 < D.conicBuf v ∧
    (∀ z ∈ D.core v, Metric.ball z (D.coordBuf v) ⊆ D.parent v) ∧
    (∀ z ∈ D.conicCore v, Metric.ball z (D.conicBuf v) ⊆ D.conicParent v)) ∧
  (∀ e : E,
    0 ≤ D.mapBound e ∧
    AnalyticOnNhd ℂ
      (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.src e)) → ℂ) =>
        D.edgeMap e x.1.1 x.1.2 x.2)
      (Ω ×ˢ D.parent (D.src e)) ∧
    AnalyticOnNhd ℂ
      (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.tgt e)) → ℂ) =>
        D.edgeInv e x.1.1 x.1.2 x.2)
      (Ω ×ˢ D.parent (D.tgt e)) ∧
    (∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin,
      (∀ z ∈ D.parent (D.src e), ‖D.edgeMap e p ε z‖ ≤ D.mapBound e) ∧
      (∀ w ∈ D.parent (D.tgt e), ‖D.edgeInv e p ε w‖ ≤ D.mapBound e) ∧
      (∀ z ∈ D.core (D.src e),
        D.edgeMap e p ε z ∈ D.parent (D.tgt e) ∧
        D.edgeInv e p ε (D.edgeMap e p ε z) = z) ∧
      (∀ w ∈ D.core (D.tgt e),
        D.edgeInv e p ε w ∈ D.parent (D.src e) ∧
        D.edgeMap e p ε (D.edgeInv e p ε w) = w))) ∧
  (∀ u : U,
    0 < D.unitLower u ∧
    0 ≤ D.unitUpper u ∧
    AnalyticOnNhd ℂ
      (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
        D.unitVal u x.1.1 x.1.2 x.2)
      (Ω ×ˢ D.parent (D.unitVertex u)) ∧
    ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.parent (D.unitVertex u),
      D.unitLower u ≤ ‖D.unitVal u p ε z‖ ∧ ‖D.unitVal u p ε z‖ ≤ D.unitUpper u) ∧
  (∀ c : C,
    0 < D.compBuf c ∧
    D.compDomain c ⊆ D.parent (D.compStart c) ∧
    ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.compDomain c,
      PathAdmissibleOn D p ε (D.compPath c) z ∧
      Metric.ball (pathEval D p ε (D.compPath c) z) (D.compBuf c) ⊆ D.parent (D.compEnd c))

/-- Real coordinate slice `{x ∈ ℝ^n | ofRealVec x ∈ S}` of a complex coordinate set `S ⊆ ℂ^n`. -/
def realSliceSet {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℝ) :=
  {x | ofRealVec x ∈ S}

/-- Componentwise real-part projection `ℂ^n → ℝ^n`. -/
def realPartVec {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ :=
  fun i => (z i).re

/-- Predicate that a complex vector has zero imaginary part in every coordinate. -/
def IsRealVec {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, (z i).im = 0

/-- Real-part evaluation of a single diagram step along a real parameter/amplitude/point slice. -/
def realStepEval {k : ℕ} {V E U C : Type} (D : ConditionedDiagramData k V E U C)
    (s : Fin k → ℝ) (t : ℝ) {u v : V}
    (st : DiagramStep D.src D.tgt u v) (x : Fin (D.dim u) → ℝ) : Fin (D.dim v) → ℝ :=
  realPartVec (stepEval D (ofRealVec s) (t : ℂ) st (ofRealVec x))

/-- Real-part sequential evaluation of a finite diagram path along the real slice. -/
def realPathEval {k : ℕ} {V E U C : Type} (D : ConditionedDiagramData k V E U C)
    (s : Fin k → ℝ) (t : ℝ) {u w : V} :
    DiagramPath D.src D.tgt u w → (Fin (D.dim u) → ℝ) → (Fin (D.dim w) → ℝ)
  | .nil _, x => x
  | .cons st rest, x => realPathEval D s t rest (realStepEval D s t st x)

/-- A bounded holomorphic generation input family equipped with a real parameter slice on which
both the cosmological constant `a.label` and the Čech input `a.input` are Lorentz-real. -/
def IsLorentzRealGenerationFamily {k : ℕ} (a : GenerationInput k)
    (realBase realRetained : Set (Fin k → ℝ)) : Prop :=
  IsGenerationInput a ∧
  IsOpen realBase ∧
  IsCompact realRetained ∧
  realRetained.Nonempty ∧
  realRetained ⊆ realBase ∧
  ofRealVec '' realBase ⊆ a.base ∧
  ofRealVec '' realRetained ⊆ a.retained ∧
  (∀ s ∈ realBase, star (a.label (ofRealVec s)) = a.label (ofRealVec s)) ∧
  (∀ s ∈ realBase, IsLorentzRealInput (a.input (ofRealVec s)))

/-- A conditioned finite diagram whose edge maps and inverse maps preserve the real slice
over `realBase × (-Tin, Tin)`. -/
def IsRealCompatibleDiagram {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (realBase : Set (Fin k → ℝ))
    (D : ConditionedDiagramData k V E U C) : Prop :=
  IsConditionedFiniteDiagram a Tin D ∧
  IsOpen realBase ∧
  ofRealVec '' realBase ⊆ a.base ∧
  ∀ e : E, ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
    (∀ x ∈ realSliceSet (D.parent (D.src e)),
      IsRealVec (D.edgeMap e (ofRealVec s) (t : ℂ) (ofRealVec x))) ∧
    (∀ y ∈ realSliceSet (D.parent (D.tgt e)),
      IsRealVec (D.edgeInv e (ofRealVec s) (t : ℂ) (ofRealVec y)))

end ProjectiveTwistorEinsteinGerms.Cards

end
