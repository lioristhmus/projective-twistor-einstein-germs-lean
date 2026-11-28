module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The ring of complex analytic function germs at `x`. Its underlying equality is
equality on some neighborhood of `x`. -/
def d1_analyticGermSubring (x : E) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ Germ.ofFun f = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

abbrev D1AnalyticGerm (x : E) := ↥(d1_analyticGermSubring x)

def d1_analyticGerm_mk {x : E} (f : E → ℂ) (hf : AnalyticAt ℂ f x) : D1AnalyticGerm x :=
  ⟨Germ.ofFun f, ⟨f, hf, rfl⟩⟩

theorem d1_analyticGerm_mk_eq {x : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) : d1_analyticGerm_mk f hf = d1_analyticGerm_mk g hg ↔ f =ᶠ[𝓝 x] g :=
  ⟨fun h => Germ.coe_eq.mp (congrArg Subtype.val h), fun h => Subtype.ext h.germ_eq⟩

theorem d1_analyticGerm_exists_rep {x : E} (a : D1AnalyticGerm x) :
    ∃ f : E → ℂ, ∃ hf : AnalyticAt ℂ f x, d1_analyticGerm_mk f hf = a := by
  obtain ⟨f, hf, he⟩ := a.property
  exact ⟨f, hf, Subtype.ext he⟩

def d1_analyticGerm_const (x : E) : ℂ →+* D1AnalyticGerm x where
  toFun z := d1_analyticGerm_mk (fun _ => z) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance d1_instAnalyticGermAlgebra (x : E) : Algebra ℂ (D1AnalyticGerm x) :=
  (d1_analyticGerm_const x).toAlgebra

/-- Pullback of analytic function germs by a pointed analytic map. -/
def d1_analyticGerm_pullback {x : E} {y : F} (u : E → F) (hu : AnalyticAt ℂ u x)
    (hy : u x = y) : D1AnalyticGerm y →ₐ[ℂ] D1AnalyticGerm x where
  toFun g := ⟨g.val.compTendsto u (by rw [← hy]; exact hu.continuousAt), by
    obtain ⟨f, hf, he⟩ := g.property
    refine ⟨f ∘ u, hf.comp_of_eq hu hy, ?_⟩
    rw [← he]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g, hg, rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g, hg, rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  commutes' _ := rfl

@[simp] theorem d1_analyticGerm_pullback_mk {x : E} {y : F} (u : E → F)
    (hu : AnalyticAt ℂ u x) (hy : u x = y) (f : F → ℂ) (hf : AnalyticAt ℂ f y) :
    d1_analyticGerm_pullback u hu hy (d1_analyticGerm_mk f hf) =
      d1_analyticGerm_mk (f ∘ u) (hf.comp_of_eq hu hy) := rfl

/-- Differentiate a germ in a fixed direction, keeping the point of differentiation variable. -/
def d1_analyticGerm_directional {x : E} (a : D1AnalyticGerm x) (v : E) : D1AnalyticGerm x :=
  ⟨a.val.map' (fun f y => fderiv ℂ f y v)
      (fun _ _ h => h.eventuallyEq_nhds.mono fun _ hy => DFunLike.congr_fun hy.fderiv_eq v), by
    obtain ⟨f, hf, he⟩ := a.property
    refine ⟨fun y => fderiv ℂ f y v,
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv, ?_⟩
    rw [← he]
    rfl⟩

@[simp] theorem d1_analyticGerm_directional_mk {x : E} (f : E → ℂ) (hf : AnalyticAt ℂ f x)
    (v : E) : d1_analyticGerm_directional (d1_analyticGerm_mk f hf) v =
      d1_analyticGerm_mk (fun y => fderiv ℂ f y v)
        (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv) := rfl

/-- Restriction of ambient germs to the graph of an analytic map. -/
def d1_analyticGraph_restrict {q : E} (g : E → F) (hg : AnalyticAt ℂ g q) :
    D1AnalyticGerm (q, g q) →ₐ[ℂ] D1AnalyticGerm q :=
  d1_analyticGerm_pullback (fun t => (t, g t)) (analyticAt_id.prod hg) rfl

/-- Pullback by the projection onto the tangential and parameter variables. -/
def d1_analyticGraph_parameters (q : E) (z : F) :
    D1AnalyticGerm q →ₐ[ℂ] D1AnalyticGerm (q, z) :=
  d1_analyticGerm_pullback (Prod.fst : E × F → E) analyticAt_fst rfl

@[simp] theorem d1_analyticGraph_split {q : E} (g : E → F) (hg : AnalyticAt ℂ g q)
    (a : D1AnalyticGerm q) :
    d1_analyticGraph_restrict g hg (d1_analyticGraph_parameters q (g q) a) = a := by
  obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
  rfl

/-- The normal graph coordinate `z_i - g_i(q)` as a genuine germ. -/
def d1_analyticGraph_normal {ι : Type*} [Fintype ι] {q : E} (g : E → (ι → ℂ))
    (hg : AnalyticAt ℂ g q) (i : ι) : D1AnalyticGerm (q, g q) :=
  d1_analyticGerm_mk (fun p => p.2 i - g p.1 i) <| by
    have hg_fst : AnalyticAt ℂ (fun p : E × (ι → ℂ) => g p.1) (q, g q) :=
      hg.fun_comp analyticAt_fst
    have h₁ : AnalyticAt ℂ (fun p : E × (ι → ℂ) => p.2 i) (q, g q) :=
      (analyticAt_pi_iff (f := fun j (p : E × (ι → ℂ)) => p.2 j)).mp analyticAt_snd i
    have h₂ : AnalyticAt ℂ (fun p : E × (ι → ℂ) => g p.1 i) (q, g q) :=
      (analyticAt_pi_iff (f := fun j (p : E × (ι → ℂ)) => g p.1 j)).mp hg_fst i
    exact h₁.sub h₂

@[simp] theorem d1_analyticGraph_restrict_normal {ι : Type*} [Fintype ι] {q : E}
    (g : E → (ι → ℂ)) (hg : AnalyticAt ℂ g q) (i : ι) :
    d1_analyticGraph_restrict g hg (d1_analyticGraph_normal g hg i) = 0 := by
  apply Subtype.ext
  change (Germ.ofFun (fun t : E => g t i - g t i) : Germ (𝓝 q) ℂ) = Germ.ofFun (fun _ => 0)
  exact Germ.coe_eq.mpr (Eventually.of_forall fun t => sub_self (g t i))

/-- An invertible analytic coordinate germ gives the contravariant isomorphism of its
analytic function rings. The inverse identities are equalities of map germs. -/
noncomputable def d1_analyticGerm_equiv {x : E} {y : F} (u : E → F) (v : F → E)
    (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v y) (huy : u x = y) (hvx : v y = x)
    (hvu : v ∘ u =ᶠ[𝓝 x] id) (huv : u ∘ v =ᶠ[𝓝 y] id) :
    D1AnalyticGerm y ≃ₐ[ℂ] D1AnalyticGerm x := by
  refine AlgEquiv.ofAlgHom (d1_analyticGerm_pullback u hu huy)
    (d1_analyticGerm_pullback v hv hvx) (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
    apply Subtype.ext
    change Germ.ofFun (fun t => f (v (u t))) = Germ.ofFun f
    exact Germ.coe_eq.mpr (hvu.fun_comp f)
  · obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
    apply Subtype.ext
    change Germ.ofFun (fun t => f (u (v t))) = Germ.ofFun f
    exact Germ.coe_eq.mpr (huv.fun_comp f)

end

end ProjectiveTwistorEinsteinGerms.Cards
