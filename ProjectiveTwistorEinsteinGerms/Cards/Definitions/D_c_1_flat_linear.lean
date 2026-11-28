module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Flat linearized gravity on complexified `ℂ^4` (Lemma C.1)

Coordinates `x^0 = t, x^1, x^2, x^3`; `η = diag(ε, 1, 1, 1)`, `ε = ±1`. Points carry the sup
norm, so `Metric.ball 0 R` is the open polydisc `D_R^4`. Two-tensors are arrays
`Fin 4 → Fin 4 → ℂ` with the sup norm over components. Partial derivatives are complex
Frechet derivatives in coordinate directions. Indices are raised with the inverse metric
`η^{-1} = diag(ε⁻¹, 1, 1, 1)`.

The linearized curvature is the manuscript's last-slot formula
`R⁽¹⁾_{abcd} = ½(∂_a∂_c h_{bd} + ∂_b∂_d h_{ac} − ∂_a∂_d h_{bc} − ∂_b∂_c h_{ad})`
(`eq:gg-last-slot-linear-curvature`), and the linearized Ricci tensor is its contraction
`Ric(b,c) = η^{ad} R⁽¹⁾_{abcd}` (`Ric(b,c) = tr(a ↦ R(a,b)c)`, the output vector in the
last slot).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A point of complexified flat space, coordinates `x^0 = t, x^1, x^2, x^3`. -/
abbrev C1Pt := Fin 4 → ℂ

/-- Components `S_ab` of a covariant two-tensor at one point. -/
abbrev C1Tensor := Fin 4 → Fin 4 → ℂ

/-- A two-tensor field on complexified flat space. -/
abbrev C1Field := C1Pt → C1Tensor

/-- The open polydisc `D_R^4` of polyradius `(R, R, R, R)` about the origin. -/
def c1Polydisc (R : ℝ) : Set C1Pt := Metric.ball 0 R

/-- Diagonal entries of `η = diag(ε, 1, 1, 1)`. -/
def c1Eta (ε : ℂ) : Fin 4 → ℂ := ![ε, 1, 1, 1]

/-- Diagonal entries of the inverse metric `η^{-1}`. -/
def c1EtaInv (ε : ℂ) : Fin 4 → ℂ := ![ε⁻¹, 1, 1, 1]

/-- The metric `η_ab` as a two-tensor. -/
def c1EtaTensor (ε : ℂ) : C1Tensor := fun a b => if a = b then c1Eta ε a else 0

/-- The coordinate partial derivative `∂_a f`. -/
def c1D (a : Fin 4) (f : C1Pt → ℂ) : C1Pt → ℂ :=
  fun x => fderiv ℂ f x (Pi.single a 1)

/-- One component `x ↦ h_ab(x)` of a tensor field. -/
def c1Comp (h : C1Field) (a b : Fin 4) : C1Pt → ℂ := fun x => h x a b

/-- The metric trace `tr S = η^{ab} S_ab`. -/
def c1Trace (ε : ℂ) (S : C1Tensor) : ℂ := ∑ a, c1EtaInv ε a * S a a

/-- The wave operator `□ f = η^{ab} ∂_a ∂_b f`. -/
def c1Box (ε : ℂ) (f : C1Pt → ℂ) : C1Pt → ℂ :=
  fun x => ∑ a, c1EtaInv ε a * c1D a (c1D a f) x

/-- The divergence `(div S)_b = ∂^a S_ab`. -/
def c1Div (ε : ℂ) (S : C1Field) (b : Fin 4) : C1Pt → ℂ :=
  fun x => ∑ a, c1EtaInv ε a * c1D a (c1Comp S a b) x

/-- The linearized last-slot curvature `R⁽¹⁾_{abcd}(h)`. -/
def c1LinRiemann (h : C1Field) (x : C1Pt) (a b c d : Fin 4) : ℂ :=
  (1 / 2 : ℂ) *
    (c1D a (c1D c (c1Comp h b d)) x + c1D b (c1D d (c1Comp h a c)) x
      - c1D a (c1D d (c1Comp h b c)) x - c1D b (c1D c (c1Comp h a d)) x)

/-- The linearized Ricci tensor `𝖱(h)_bc = η^{ad} R⁽¹⁾_{abcd}(h)`. -/
def c1LinRicci (ε : ℂ) (h : C1Field) : C1Field :=
  fun x b c => ∑ a, c1EtaInv ε a * c1LinRiemann h x a b c a

/-- Trace reversal `h ↦ h − ½ (tr h) η`. -/
def c1TraceReverse (ε : ℂ) (h : C1Field) : C1Field :=
  fun x a b => h x a b - (1 / 2 : ℂ) * c1Trace ε (h x) * c1EtaTensor ε a b

/-- `S` is symmetric at every point of `U`. -/
def IsC1Symmetric (S : C1Field) (U : Set C1Pt) : Prop :=
  ∀ x ∈ U, ∀ a b, S x a b = S x b a

/-- The conservation law `∂^a S_ab = ½ ∂_b tr S` on `U`. -/
def IsC1Conserved (ε : ℂ) (S : C1Field) (U : Set C1Pt) : Prop :=
  ∀ x ∈ U, ∀ b, c1Div ε S b x = (1 / 2 : ℂ) * c1D b (fun y => c1Trace ε (S y)) x

/-- An admissible source on `D_R^4`: holomorphic, symmetric and conserved there. -/
def IsC1Source (ε : ℂ) (R : ℝ) (S : C1Field) : Prop :=
  DifferentiableOn ℂ S (c1Polydisc R) ∧ IsC1Symmetric S (c1Polydisc R) ∧
    IsC1Conserved ε S (c1Polydisc R)

/-- The real point `(y^0, …, y^3)` of complexified space. -/
def c1RealPt (y : Fin 4 → ℝ) : C1Pt := fun i => (y i : ℂ)

/-- The properties asserted for the potential operator `G` in Lemma C.1, with radius
factor `c` and constant `C`:
1. for every admissible source on `D_R^4` bounded by `M`, `G S` is holomorphic and
   symmetric on `D_{cR}^4`, solves `𝖱(G S) = S` there, and `‖G S‖ ≤ C R² M` there;
2. complex linearity on `D_{cR}^4` for admissible sources on `D_R^4`;
3. an entire source that is homogeneous of degree `d` goes to an entire potential
   homogeneous of degree `d + 2`;
4. a source family holomorphic jointly in a parameter from an open `U ⊆ ℂ^k`,
   admissible and uniformly bounded, goes to a jointly holomorphic family;
5. for `ε = -1`, a source real at real points goes to a potential real at real points. -/
def IsC1BoundedPotential (ε : ℂ) (G : C1Field → C1Field) (c C : ℝ) : Prop :=
  (∀ (R M : ℝ) (S : C1Field), 0 < R → IsC1Source ε R S →
      (∀ x ∈ c1Polydisc R, ‖S x‖ ≤ M) →
        DifferentiableOn ℂ (G S) (c1Polydisc (c * R)) ∧
        IsC1Symmetric (G S) (c1Polydisc (c * R)) ∧
        (∀ x ∈ c1Polydisc (c * R), c1LinRicci ε (G S) x = S x) ∧
        (∀ x ∈ c1Polydisc (c * R), ‖G S x‖ ≤ C * R ^ 2 * M)) ∧
  (∀ (R : ℝ) (S S' : C1Field) (z z' : ℂ), 0 < R → IsC1Source ε R S →
      IsC1Source ε R S' →
        ∀ x ∈ c1Polydisc (c * R), G (z • S + z' • S') x = z • G S x + z' • G S' x) ∧
  (∀ (d : ℕ) (S : C1Field), Differentiable ℂ S → IsC1Symmetric S Set.univ →
      IsC1Conserved ε S Set.univ → (∀ (w : ℂ) (x : C1Pt), S (w • x) = w ^ d • S x) →
        Differentiable ℂ (G S) ∧
          ∀ (w : ℂ) (x : C1Pt), G S (w • x) = w ^ (d + 2) • G S x) ∧
  (∀ (k : ℕ) (U : Set (Fin k → ℂ)) (R M : ℝ) (S : (Fin k → ℂ) → C1Field),
      IsOpen U → 0 < R →
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => S q.1 q.2) (U ×ˢ c1Polydisc R) →
      (∀ p ∈ U, IsC1Source ε R (S p)) →
      (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖S p x‖ ≤ M) →
        DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => G (S q.1) q.2)
          (U ×ˢ c1Polydisc (c * R))) ∧
  (ε = -1 → ∀ (R : ℝ) (S : C1Field), 0 < R → IsC1Source ε R S →
      (∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc R → ∀ a b, (S (c1RealPt y) a b).im = 0) →
        ∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc (c * R) →
          ∀ a b, (G S (c1RealPt y) a b).im = 0)

end ProjectiveTwistorEinsteinGerms.Cards
