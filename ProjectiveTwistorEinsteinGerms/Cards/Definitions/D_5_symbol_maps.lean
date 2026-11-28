module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces

/-!
# The symbol maps `o_m`, `d_m`, `Π_{m+1}`, `ι_{m+1}` (manuscript 1023–1035, C.3, D.4–D.5)

All four maps are defined on representatives and then taken to be *the* linear map between
the quotients with that value on every representative (`Classical.epsilon`). That such a
linear map exists (well-definedness on the quotients) is a separate lemma card; the
exactness statements are made about these maps.

* `o_m J[h] = [𝖯(h)°]` (`eq:gg-optical-symbol-exact-sequence`,
  `eq:gg-app-intrinsic-contact-derivative`): `d5Obstruction m`.
* `d_m [A] = d div A` (same display): `d5SymbolD m`.
* `Π_{m+1}`: the free Weyl projection of C.3 (`eq:gg-contact-free-projection-readout`), with
  `r = m − 2`: the `r`-th derivatives at `x = 0` of the linearized Weyl tensor `C⁽¹⁾(h)` form an
  ordered curvature jet `J`, and `Π[h]` is the averaged projection of Lemma A.2
  (`Paper.averagedProjection`, i.e. `Sym ∂^r (𝔭₊ C⁽¹⁾, 𝔭₋ C⁽¹⁾)|₀` with the readout signs of §3):
  `d5Record m`.
* `ι_{m+1} U = J[v(U)₀]` (`eq:gg-linear-vacuum-radial-homotopy`): `C(x)_abcd =
  (1/r!) Σ_v J_U(v)_abcd x^{v_1} ⋯ x^{v_r}` with `J_U = ofInputs U` (the flat Weyl polynomials,
  `r` copies of `x` inserted into `U/r!`), and, unwinding `𝒲`, `ω`, `e`,
  `v(U)_ab = η_ac e^c_b + η_bc e^c_a = x^p x^q (C_qbpa + C_qapb) / ((r+2)(r+3))`:
  `d5Iota m`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- The flat Weyl polynomial `C(x)_abcd = (1/r!) Σ_v J(v)_abcd x^{v_1} ⋯ x^{v_r}`. -/
def d5CurvPoly (r : ℕ) (J : HighestCurvature.Jet r) (a b c d : Index) : D5Poly :=
  ((Nat.factorial r : ℂ))⁻¹ •
    ∑ v : Fin r → Index, J v a b c d • ∏ i, (MvPolynomial.X (v i) : D5Poly)

/-- The radial vacuum metric `v(U)_ab = x^p x^q (C_qbpa + C_qapb) / ((r+2)(r+3))` with
`C = d5CurvPoly r (ofInputs U)`. -/
def d5RadialMetric (r : ℕ) (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) : D5Tensor :=
  fun a b =>
    ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ •
      ∑ p, ∑ q, (MvPolynomial.X p * MvPolynomial.X q : D5Poly) *
        (d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q b p a +
          d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q a p b)

/-- The iterated derivative `∂_{v_1} ⋯ ∂_{v_k}`. -/
def d5IterPD (v : List Index) (P : D5Poly) : D5Poly :=
  v.foldr (fun a Q => MvPolynomial.pderiv a Q) P

/-- The ordered curvature jet `J(v)_abcd = ∂_{v_1} ⋯ ∂_{v_r} C⁽¹⁾(h)_abcd |_{x=0}`. -/
def d5RecordJet (r : ℕ) (h : D5Tensor) : HighestCurvature.Jet r := fun v a b c d =>
  MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h a b c d))

/-- The free record of a metric polynomial: the averaged projection of Lemma A.2 applied to
`d5RecordJet r h`. -/
def d5RecordFun (r : ℕ) (h : D5Tensor) : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  Paper.averagedProjection (TensorCurvature.tensor (d5RecordJet r h))

/-- `o_m : 𝒞_{m+1} → 𝒬_m`, `o_m [h] = [𝖯(h)°]`. -/
def d5Obstruction (m : ℕ) : D5C m →ₗ[ℂ] D5Q m :=
  Classical.epsilon fun g : D5C m →ₗ[ℂ] D5Q m =>
    ∀ h : d5SymTF m, ∃ hP : d5SchoutenTF h.1 ∈ d5SymTF (m - 2),
      g (Submodule.Quotient.mk h) = Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP⟩

/-- `d_m : 𝒬_m → Z²_{m−4}`, `d_m [A] = d div A`. -/
def d5SymbolD (m : ℕ) : D5Q m →ₗ[ℂ] D5Z m :=
  Classical.epsilon fun g : D5Q m →ₗ[ℂ] D5Z m =>
    ∀ A : d5SymTF (m - 2), ((g (Submodule.Quotient.mk A) : D5Z m) : D5Tensor) =
      d5Ext (d5Div A.1)

/-- `Π_{m+1} : 𝒞_{m+1} → W⁺_{m−2} ⊕ W⁻_{m−2}`, the free Weyl projection. -/
def d5Record (m : ℕ) : D5C m →ₗ[ℂ] D5W m :=
  Classical.epsilon fun g : D5C m →ₗ[ℂ] D5W m =>
    ∀ h : d5SymTF m, g (Submodule.Quotient.mk h) = d5RecordFun (m - 2) h.1

/-- `ι_{m+1} : W⁺_{m−2} ⊕ W⁻_{m−2} → 𝒞_{m+1}`, `ι U = J[v(U)₀]`. -/
def d5Iota (m : ℕ) : D5W m →ₗ[ℂ] D5C m :=
  Classical.epsilon fun g : D5W m →ₗ[ℂ] D5C m =>
    ∀ U : D5W m, ∃ hv : d5TF (d5RadialMetric (m - 2) U) ∈ d5SymTF m,
      g U = Submodule.Quotient.mk ⟨d5TF (d5RadialMetric (m - 2) U), hv⟩

end ProjectiveTwistorEinsteinGerms.Cards
