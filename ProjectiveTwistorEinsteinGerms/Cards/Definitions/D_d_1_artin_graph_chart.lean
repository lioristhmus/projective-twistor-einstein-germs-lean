module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

noncomputable section

variable (A : Type*) [CommRing A] [Algebra ℂ A]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Analytic functions on a finite coefficient thickening of the chart germ at `x`. -/
abbrev D1ArtinAnalyticChart (x : E) := A ⊗[ℂ] D1AnalyticGerm x

/-- The ordinary graph restriction, extended along the coefficient algebra. -/
def d1_artinGraph_restrict {q : E} (g : E → F) (hg : AnalyticAt ℂ g q) :
    D1ArtinAnalyticChart A (q, g q) →ₐ[A] D1ArtinAnalyticChart A q :=
  Algebra.TensorProduct.map (AlgHom.id A A) (d1_analyticGraph_restrict g hg)

/-- The tangential pullback, extended along the coefficient algebra. -/
def d1_artinGraph_parameters (q : E) (z : F) :
    D1ArtinAnalyticChart A q →ₐ[A] D1ArtinAnalyticChart A (q, z) :=
  Algebra.TensorProduct.map (AlgHom.id A A) (d1_analyticGraph_parameters q z)

/-- The `i`th ordinary normal coordinate inside the coefficient extension. -/
def d1_artinGraph_normal {ι : Type*} [Fintype ι] {q : E} (g : E → ι → ℂ)
    (hg : AnalyticAt ℂ g q) (i : ι) : D1ArtinAnalyticChart A (q, g q) :=
  1 ⊗ₜ[ℂ] d1_analyticGraph_normal g hg i

@[simp] theorem d1_artinGraph_restrict_tmul {q : E} (g : E → F) (hg : AnalyticAt ℂ g q)
    (a : A) (p : D1AnalyticGerm (q, g q)) :
    d1_artinGraph_restrict A g hg (a ⊗ₜ[ℂ] p) = a ⊗ₜ[ℂ] d1_analyticGraph_restrict g hg p := by
  rw [d1_artinGraph_restrict, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

@[simp] theorem d1_artinGraph_parameters_tmul (q : E) (z : F) (a : A) (b : D1AnalyticGerm q) :
    d1_artinGraph_parameters A q z (a ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] d1_analyticGraph_parameters q z b := by
  rw [d1_artinGraph_parameters, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

@[simp] theorem d1_artinGraph_split {q : E} (g : E → F) (hg : AnalyticAt ℂ g q)
    (b : D1ArtinAnalyticChart A q) :
    d1_artinGraph_restrict A g hg (d1_artinGraph_parameters A q (g q) b) = b := by
  refine b.inductionOn (fun a b => ?_) (fun b c hb hc => ?_)
  · rw [d1_artinGraph_parameters_tmul, d1_artinGraph_restrict_tmul, d1_analyticGraph_split]
  · simp only [map_add, hb, hc]

@[simp] theorem d1_artinGraph_restrict_normal {ι : Type*} [Fintype ι] {q : E}
    (g : E → ι → ℂ) (hg : AnalyticAt ℂ g q) (i : ι) :
    d1_artinGraph_restrict A g hg (d1_artinGraph_normal A g hg i) = 0 := by
  rw [d1_artinGraph_normal, d1_artinGraph_restrict_tmul, d1_analyticGraph_restrict_normal,
    TensorProduct.tmul_zero]

end

end ProjectiveTwistorEinsteinGerms.Cards
