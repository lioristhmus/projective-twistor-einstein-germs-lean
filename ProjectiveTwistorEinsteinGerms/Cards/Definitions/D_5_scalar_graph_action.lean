module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

/-!
# The scalar graph action of a contact map (§5, 768–777)

In the graph coordinates `q = (ϱ, ζ)`, `u = w⁰ + ϱ w¹`, `p = (w¹, −s)` of a chart
(`α = du − p dq`, `D_5_flat_incidence_charts`), a scalar `f(q)` represents its Legendrian
graph `j¹f(q) = (u, p, q) = (f, ∂_q f, q)`. In the stored coordinates `(w⁰, w¹, ϱ, s, ζ)`:
`j¹f(ϱ, ζ) = (f − ϱ f_ϱ, f_ϱ, ϱ, −f_ζ, ζ)` (`k5Jet1`; `q 0 = ϱ`, `q 1 = ζ`).

For a map `Φ` of the chart, the direction projection is `ψ_{Φ,f}(q) = pr_q Φ(j¹f(q))`
(`k5DirProj`), and the scalar graph action `𝒜_Φ(f)` is defined by
`𝒜_Φ(f)(ψ_{Φ,f}(q)) = pr_u Φ(j¹f(q))`. Since `𝒜_Φ(f)` is defined through the inverse of `ψ`,
it is recorded as a relation: `IsK5GraphAction Φ f V g` says that `g` is `𝒜_Φ(f)` over the
image `ψ_{Φ,f}(V)`. `IsK5ContactMapOn Φ W` says that `Φ` is complex differentiable at every
point `x ∈ W` and pulls `α` back to a nonzero multiple of `α` there.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Direction coordinates `q = (ϱ, ζ)` (`q 0 = ϱ`, `q 1 = ζ`). -/
abbrev K5Dir := Fin 2 → ℂ

/-- The Legendrian graph `j¹f(q) = (f − ϱ f_ϱ, f_ϱ, ϱ, −f_ζ, ζ)` of a scalar `f(q)`. -/
def k5Jet1 (f : K5Dir → ℂ) (q : K5Dir) : P9Pt :=
  ![f q - q 0 * fderiv ℂ f q (Pi.single 0 1), fderiv ℂ f q (Pi.single 0 1), q 0,
    -fderiv ℂ f q (Pi.single 1 1), q 1]

/-- The direction projection `ψ_{Φ,f}(q) = pr_q Φ(j¹f(q))`. -/
def k5DirProj (Φ : P9Pt → P9Pt) (f : K5Dir → ℂ) (q : K5Dir) : K5Dir :=
  ![Φ (k5Jet1 f q) 2, Φ (k5Jet1 f q) 4]

/-- `g` is the scalar graph action `𝒜_Φ(f)` over `ψ_{Φ,f}(V)`:
`g(ψ_{Φ,f}(q)) = pr_u Φ(j¹f(q))` for `q ∈ V`. -/
def IsK5GraphAction (Φ : P9Pt → P9Pt) (f : K5Dir → ℂ) (V : Set K5Dir) (g : K5Dir → ℂ) :
    Prop :=
  ∀ q ∈ V, g (k5DirProj Φ f q) = k5GraphU (Φ (k5Jet1 f q))

/-- `Φ` is a contact map at the points of `W`: differentiable, with `Φ^* α = m α`, `m ≠ 0`. -/
def IsK5ContactMapOn (Φ : P9Pt → P9Pt) (W : Set P9Pt) : Prop :=
  ∀ x ∈ W, DifferentiableAt ℂ Φ x ∧
    ∃ m : ℂ, m ≠ 0 ∧ ∀ v : P9Pt, k5Alpha (Φ x) (fderiv ℂ Φ x v) = m * k5Alpha x v

end ProjectiveTwistorEinsteinGerms.Cards
