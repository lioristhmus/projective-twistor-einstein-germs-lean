module

public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Flat polynomial tensors on `V = ℂ⁴` (manuscript 1011–1035, C.2–C.3, D.4–D.5)

Coordinates are the source's spinor coordinates `x^{AA'}`, indexed by
`FixedTangent.Index = Fin 2 × Fin 2`; the flat metric is `η = FixedTangent.metric`
(`η = 2 dx^{00'} dx^{11'} − 2 dx^{01'} dx^{10'}`), indices are raised with
`FixedTangent.metricInverse`. Polynomials are `MvPolynomial Index ℂ`; `P_k` is the
submodule of homogeneous polynomials of degree `k`. Covariant tensors are arrays of
polynomials: a one-form (or a lowered vector field) is `Index → D5Poly`, a two-tensor is
`Index → Index → D5Poly`.

* `Hess₀ f = (∂_a∂_b f)°`, where `X° = X − ¼ (tr X) η` and `tr X = η^{ab} X_ab`;
  `Δ f = η^{ab} ∂_a∂_b f`.
* `(div A)_b = ∂^a A_ab = η^{ac} ∂_c A_ab`; `(dα)_ab = ∂_a α_b − ∂_b α_a`;
  `(dω)_abc = ∂_a ω_bc + ∂_b ω_ca + ∂_c ω_ab`.
* The linearized last-slot curvature (`eq:gg-last-slot-linear-curvature`)
  `R⁽¹⁾_abcd = ½(∂_a∂_c h_bd + ∂_b∂_d h_ac − ∂_a∂_d h_bc − ∂_b∂_c h_ad)`, the linearized
  Ricci tensor `𝖱(h)_bc = η^{ad} R⁽¹⁾_abcd` (the same formulas as `D_c_1_flat_linear`,
  here on polynomials and with the spinor metric), and
  `𝖯(h) = ½(𝖱(h) − tr 𝖱(h) η / 6)` (C.3, 2890), and the linearized Weyl tensor
  `C⁽¹⁾(h) = R⁽¹⁾(h) − η ∧ 𝖯(h)` with `(η ∧ P)_abcd = η_ad P_bc − η_bd P_ac − η_ac P_bd + η_bc P_ad`
  (110–114).
* `(𝖪ξ)_ab = ∂_a ξ_b + ∂_b ξ_a − ½ ∂^c ξ_c η_ab` (C.2, eq:gg-contact-conformal-quotient),
  `∂^c ξ_c = η^{ce} ∂_e ξ_c`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- Polynomials on `V = ℂ⁴` in the spinor coordinates `x^{AA'}`. -/
abbrev D5Poly := MvPolynomial Index ℂ

/-- Polynomial one-forms (lowered components). -/
abbrev D5Vec := Index → D5Poly

/-- Polynomial covariant two-tensors. -/
abbrev D5Tensor := Index → Index → D5Poly

/-- Polynomial covariant three-tensors. -/
abbrev D5Tensor3 := Index → Index → Index → D5Poly

/-- Polynomial covariant four-tensors. -/
abbrev D5Tensor4 := Index → Index → Index → Index → D5Poly

/-- The coordinate derivative `∂_a`. -/
def d5PD (a : Index) : D5Poly →ₗ[ℂ] D5Poly := (MvPolynomial.pderiv a).toLinearMap

/-- `P_k`: homogeneous polynomials of degree `k`. -/
def d5Hom (k : ℕ) : Submodule ℂ D5Poly := MvPolynomial.homogeneousSubmodule Index ℂ k

/-- The component `α ↦ α_a`. -/
def d5Ev1 (a : Index) : D5Vec →ₗ[ℂ] D5Poly :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Index => D5Poly) a

/-- The component `h ↦ h_ab`. -/
def d5Ev2 (a b : Index) : D5Tensor →ₗ[ℂ] D5Poly :=
  d5Ev1 b ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ : Index => D5Vec) a

/-- The component `R ↦ R_abcd`. -/
def d5Ev4 (a b c d : Index) : D5Tensor4 →ₗ[ℂ] D5Poly :=
  d5Ev2 c d ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ : Index => D5Tensor) b ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : Index => Index → D5Tensor) a

/-- `f ↦ f η`. -/
def d5EtaMul : D5Poly →ₗ[ℂ] D5Tensor :=
  LinearMap.pi fun a => LinearMap.pi fun b => (FixedTangent.metric a b) • LinearMap.id

/-- The trace `tr X = η^{ab} X_ab`. -/
def d5Trace : D5Tensor →ₗ[ℂ] D5Poly :=
  ∑ a, ∑ b, FixedTangent.metricInverse a b • d5Ev2 a b

/-- The trace-free part `X° = X − ¼ (tr X) η`. -/
def d5TF : D5Tensor →ₗ[ℂ] D5Tensor :=
  LinearMap.id - (1 / 4 : ℂ) • (d5EtaMul ∘ₗ d5Trace)

/-- The Hessian `(∂²f)_ab = ∂_a∂_b f`. -/
def d5Hess : D5Poly →ₗ[ℂ] D5Tensor :=
  LinearMap.pi fun a => LinearMap.pi fun b => d5PD a ∘ₗ d5PD b

/-- The trace-free Hessian `Hess₀ f = (∂²f)°`. -/
def d5Hess0 : D5Poly →ₗ[ℂ] D5Tensor := d5TF ∘ₗ d5Hess

/-- The flat Laplacian `Δ f = η^{ab} ∂_a∂_b f`. -/
def d5Lap : D5Poly →ₗ[ℂ] D5Poly := d5Trace ∘ₗ d5Hess

/-- The divergence `(div A)_b = ∂^a A_ab = η^{ac} ∂_c A_ab`. -/
def d5Div : D5Tensor →ₗ[ℂ] D5Vec :=
  LinearMap.pi fun b => ∑ a, ∑ c, FixedTangent.metricInverse a c • (d5PD c ∘ₗ d5Ev2 a b)

/-- The divergence of a lowered vector field, `∂^c ξ_c = η^{ce} ∂_e ξ_c`. -/
def d5DivVec : D5Vec →ₗ[ℂ] D5Poly :=
  ∑ c, ∑ e, FixedTangent.metricInverse c e • (d5PD e ∘ₗ d5Ev1 c)

/-- The exterior derivative of a one-form, `(dα)_ab = ∂_a α_b − ∂_b α_a`. -/
def d5Ext : D5Vec →ₗ[ℂ] D5Tensor :=
  LinearMap.pi fun a => LinearMap.pi fun b => d5PD a ∘ₗ d5Ev1 b - d5PD b ∘ₗ d5Ev1 a

/-- The exterior derivative of a two-form, `(dω)_abc = ∂_a ω_bc + ∂_b ω_ca + ∂_c ω_ab`. -/
def d5Ext2 : D5Tensor →ₗ[ℂ] D5Tensor3 :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c =>
    d5PD a ∘ₗ d5Ev2 b c + d5PD b ∘ₗ d5Ev2 c a + d5PD c ∘ₗ d5Ev2 a b

/-- The linearized last-slot curvature
`R⁽¹⁾_abcd = ½(∂_a∂_c h_bd + ∂_b∂_d h_ac − ∂_a∂_d h_bc − ∂_b∂_c h_ad)`. -/
def d5LinRiemann : D5Tensor →ₗ[ℂ] D5Tensor4 :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c => LinearMap.pi fun d =>
    (1 / 2 : ℂ) •
      (d5PD a ∘ₗ d5PD c ∘ₗ d5Ev2 b d + d5PD b ∘ₗ d5PD d ∘ₗ d5Ev2 a c
        - d5PD a ∘ₗ d5PD d ∘ₗ d5Ev2 b c - d5PD b ∘ₗ d5PD c ∘ₗ d5Ev2 a d)

/-- The linearized Ricci tensor `𝖱(h)_bc = η^{ad} R⁽¹⁾_abcd`. -/
def d5LinRicci : D5Tensor →ₗ[ℂ] D5Tensor :=
  LinearMap.pi fun b => LinearMap.pi fun c =>
    ∑ a, ∑ d, FixedTangent.metricInverse a d • (d5Ev4 a b c d ∘ₗ d5LinRiemann)

/-- The linearized Schouten tensor `𝖯(h) = ½(𝖱(h) − tr 𝖱(h) η / 6)`. -/
def d5Schouten : D5Tensor →ₗ[ℂ] D5Tensor :=
  (1 / 2 : ℂ) • (d5LinRicci - (1 / 6 : ℂ) • (d5EtaMul ∘ₗ d5Trace ∘ₗ d5LinRicci))

/-- The Kulkarni–Nomizu part `(η ∧ P)_abcd = η_ad P_bc − η_bd P_ac − η_ac P_bd + η_bc P_ad`
(manuscript 110–114: `C = R − (η ∧ P)`). -/
def d5KN : D5Tensor →ₗ[ℂ] D5Tensor4 :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c => LinearMap.pi fun d =>
    FixedTangent.metric a d • d5Ev2 b c - FixedTangent.metric b d • d5Ev2 a c
      - FixedTangent.metric a c • d5Ev2 b d + FixedTangent.metric b c • d5Ev2 a d

/-- The linearized Weyl tensor `C⁽¹⁾(h) = R⁽¹⁾(h) − η ∧ 𝖯(h)`. -/
def d5LinWeyl : D5Tensor →ₗ[ℂ] D5Tensor4 := d5LinRiemann - d5KN ∘ₗ d5Schouten

/-- Its trace-free part `𝖯(h)°`. -/
def d5SchoutenTF : D5Tensor →ₗ[ℂ] D5Tensor := d5TF ∘ₗ d5Schouten

/-- The conformal Killing operator `(𝖪ξ)_ab = ∂_a ξ_b + ∂_b ξ_a − ½ ∂^c ξ_c η_ab`. -/
def d5Killing : D5Vec →ₗ[ℂ] D5Tensor :=
  LinearMap.pi fun a => LinearMap.pi fun b =>
    d5PD a ∘ₗ d5Ev1 b + d5PD b ∘ₗ d5Ev1 a - ((1 / 2 : ℂ) * FixedTangent.metric a b) • d5DivVec

/-- `P_k ⊗ Sym²₀V^*`: symmetric trace-free two-tensors with homogeneous coefficients of
degree `k`. -/
def d5SymTF (k : ℕ) : Submodule ℂ D5Tensor :=
  (⨅ a, ⨅ b, (d5Hom k).comap (d5Ev2 a b)) ⊓
    (⨅ a, ⨅ b, LinearMap.ker (d5Ev2 a b - d5Ev2 b a)) ⊓ LinearMap.ker d5Trace

/-- `P_k ⊗ V` (lowered components): one-forms with homogeneous coefficients of degree `k`. -/
def d5HomVec (k : ℕ) : Submodule ℂ D5Vec := ⨅ a, (d5Hom k).comap (d5Ev1 a)

/-- Closed polynomial two-forms with homogeneous coefficients of degree `k`. -/
def d5ClosedTwo (k : ℕ) : Submodule ℂ D5Tensor :=
  (⨅ a, ⨅ b, (d5Hom k).comap (d5Ev2 a b)) ⊓
    (⨅ a, ⨅ b, LinearMap.ker (d5Ev2 a b + d5Ev2 b a)) ⊓ LinearMap.ker d5Ext2

/-- `Hess₀ P_m`. -/
def d5HessImage (m : ℕ) : Submodule ℂ D5Tensor := (d5Hom m).map d5Hess0

/-- `𝖪(P_n ⊗ V)`. -/
def d5KillingImage (n : ℕ) : Submodule ℂ D5Tensor := (d5HomVec n).map d5Killing

end ProjectiveTwistorEinsteinGerms.Cards
