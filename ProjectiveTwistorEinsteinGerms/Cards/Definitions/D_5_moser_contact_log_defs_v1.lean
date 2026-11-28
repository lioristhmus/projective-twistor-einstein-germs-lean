module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs

/-!
# Contact logarithm and point-polynomial definitions (Section 5, v1)

Pure definition card for the finite directional log/exp, tangent contact lift,
single-log Darboux pullback, and finite point polynomial on
`D_2_4_generation_interfaces_v2`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude FixedTangent CoordinateFields

/-- Canonical polynomial representative of a finite point map, before
choosing a graph, incidence readout, optical state, or normalization. -/
def finitePointPolynomial {N : ℕ} (C : GenerationStage N) (i j : K5Chart)
    (u : ℂ × P9Pt) : P9Pt :=
  fun d => jetLift N (C.point i j u.2 d) u.1

/-- Directional derivative in the spatial argument, keeping the truncated
amplitude coefficient ring. -/
def finiteSpatialJetDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (f : E → JetAlgebra N) (x v : E) : JetAlgebra N :=
  ∑ i ∈ Finset.range (N + 1), (fderiv ℂ (fun y => jetCoeff N (f y) i) x v) • parameter N ^ i

/-- The actual directional derivative of one stored coordinate in `A_N`.
Its range has no imposed norm; each spatial coefficient is differentiated. -/
def generatedPointDifferential (N : ℕ) (point : P9Pt → JetAlgebra N) (z : P9Pt) :
    P9Pt →ₗ[ℂ] JetAlgebra N where
  toFun v := ∑ k ∈ Finset.range (N + 1), (fderiv ℂ (fun y => jetCoeff N (point y) k) z v) • parameter N ^ k
  map_add' v w := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [map_smul, smul_smul, RingHom.id_apply, Finset.smul_sum, smul_eq_mul]

/-- Pull back the target Darboux form using the coordinates stored
by the finite stage and their spatial derivatives on its source overlap. -/
def generatedContactPullback {N : ℕ} (C : GenerationStage N) (i j : K5Chart) (z : P9Pt) :
    P9Pt →ₗ[ℂ] JetAlgebra N :=
  let d := fun l : Fin 5 => generatedPointDifferential N (fun y => C.point i j y l) z
  d 0 + C.point i j z 2 • d 1 + C.point i j z 3 • d 4

/-- The actual Darboux pullback computed from one prescribed finite
list of logarithm coefficients in its target frame. -/
def singleLogContactForm (N : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) :
    P9Pt →ₗ[ℂ] JetAlgebra N :=
  let T := generationPointFromLog N h i j
  let d := fun l => generatedPointDifferential N (fun y => T y l) z
  d 0 + T z 2 • d 1 + T z 3 • d 4

/-- Five actual coordinates inside `generationPointFromLog` before the
reference transition. -/
def targetHamiltonianCoordinates (N : ℕ) (h : ℕ → P9Pt → ℂ) (d : Fin 5) (x : P9Pt) : JetAlgebra N :=
  ∑ m ∈ Finset.range (N + 1), ((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
    ((generationLogAction N h)^[m]) (fun z => algebraMap ℂ _ (z d)) x

/-- Coefficients of the finite logarithm have the convolution weight
`degree(H) + degree(f)`. There is no contribution from degree zero of `H`. -/
def hamiltonianLogSlice (N r : ℕ) (c : ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), if r = i + 1 + j then c i j else 0

def finiteDirectionalLog {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (f : E → JetAlgebra N) (x : E) : JetAlgebra N :=
  ∑ i ∈ Finset.range N, parameter N ^ (i + 1) * finiteSpatialJetDerivative N f x (V i x)

def finiteDirectionalExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (f : E → JetAlgebra N) (x : E) : JetAlgebra N :=
  ∑ n ∈ Finset.range (N + 1), (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) • ((finiteDirectionalLog N V)^[n]) f x

/-- Tangent version of the finite logarithmic derivation, with the identical
order range, powers, and coefficient conventions as `generationLogAction`. -/
def generationTangentLog (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt × P9Pt → JetAlgebra N)
    (p : P9Pt × P9Pt) : JetAlgebra N :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N + 1),
    algebraMap ℂ _ (fderiv ℂ (fun z => jetCoeff N (f z) l) p
      (p81ContactVector (h (k + 1)) p.1, fderiv ℂ (p81ContactVector (h (k + 1))) p.1 p.2)) *
      parameter N ^ (k + 1 + l)

/-- The second polynomial is the actual spatial differential of the first,
coefficient by coefficient on the indicated open set. -/
def IsContactTangentLift (N : ℕ) (U : Set P9Pt) (f : P9Pt → JetAlgebra N)
    (g : P9Pt × P9Pt → JetAlgebra N) : Prop :=
  ∀ j ≤ N, ∀ x ∈ U,
    AnalyticAt ℂ (fun y => jetCoeff N (f y) j) x ∧ ∀ v : P9Pt,
      jetCoeff N (g (x, v)) j = fderiv ℂ (fun y => jetCoeff N (f y) j) x v

def tangentHamiltonianField (h : ℕ → P9Pt → ℂ) (i : ℕ) (z : P9Pt × P9Pt) : P9Pt × P9Pt :=
  (p81ContactVector (h (i + 1)) z.1, fderiv ℂ (p81ContactVector (h (i + 1))) z.1 z.2)

def spatialContact (B : ℂ × MPt → P9Pt) (x v : MPt) (e : ℂ) : ℂ :=
  k5Alpha (B (e, x)) (fun i => fderiv ℂ (fun y => B (e, y) i) x v)

end ProjectiveTwistorEinsteinGerms.Cards
