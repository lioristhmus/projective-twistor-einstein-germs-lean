module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- An analytic atlas on the underlying topological ambient space. All transitions are actual
coordinate compositions on open overlaps. -/
structure D1AnalyticAtlas (X E ι : Type) [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  chart : ι → OpenPartialHomeomorph X E
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  transition : ∀ (i j : ι) (x : X), x ∈ (chart i).source → x ∈ (chart j).source →
    AnalyticAt ℂ (chart i ∘ (chart j).symm) (chart j x)

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas

open Filter
open scoped Topology

variable {X E ι : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (H : D1AnalyticAtlas X E ι)

/-- Holomorphy at a point of the ambient space, expressed in its analytic atlas. -/
def IsAnalyticAt (f : X → ℂ) (x : X) : Prop :=
  ∀ i, x ∈ (H.chart i).source → AnalyticAt ℂ (f ∘ (H.chart i).symm) (H.chart i x)

theorem transition_point (i j : ι) {x : X} (hj : x ∈ (H.chart j).source) :
    (H.chart i ∘ (H.chart j).symm) (H.chart j x) = H.chart i x := by
  rw [Function.comp_apply, (H.chart j).left_inv hj]

theorem analyticAt_of_chart {f : X → ℂ} {x : X} (i : ι) (hi : x ∈ (H.chart i).source)
    (hf : AnalyticAt ℂ (f ∘ (H.chart i).symm) (H.chart i x)) : H.IsAnalyticAt f x := by
  intro j hj
  refine (hf.comp_of_eq (H.transition i j x hi hj) (H.transition_point i j hj)).congr ?_
  filter_upwards [((H.chart j).tendsto_symm hj).eventually ((H.chart i).eventually_left_inverse hi)] with y hy
  exact congrArg f hy

theorem analyticAt_congr {f g : X → ℂ} {x : X} (hf : H.IsAnalyticAt f x)
    (he : f =ᶠ[𝓝 x] g) : H.IsAnalyticAt g x := by
  intro i hi
  exact (hf i hi).congr (((H.chart i).tendsto_symm hi).eventually he)

theorem analyticAt_eventually {f : X → ℂ} {x : X} (hf : H.IsAnalyticAt f x) :
    ∀ᶠ y in 𝓝 x, H.IsAnalyticAt f y := by
  obtain ⟨i, hi⟩ := H.cover x
  filter_upwards [(H.chart i).open_source.eventually_mem hi,
    ((H.chart i).continuousAt hi).eventually (hf i hi).eventually_analyticAt] with y hy hfy
  exact H.analyticAt_of_chart i hy hfy

/-- The intrinsic subring of the usual neighborhood germ ring on the ambient space. -/
def germSubring (x : X) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : X → ℂ, H.IsAnalyticAt f x ∧ Germ.ofFun f = g}
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun i hi => (hf i hi).add (hg i hi), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, fun i hi => (hf i hi).mul (hg i hi), rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun i hi => (hf i hi).neg, rfl⟩

abbrev Stalk (x : X) := ↥(H.germSubring x)

def germ {x : X} (f : X → ℂ) (hf : H.IsAnalyticAt f x) : H.Stalk x :=
  ⟨Germ.ofFun f, ⟨f, hf, rfl⟩⟩

theorem germ_eq {x : X} {f g : X → ℂ} (hf : H.IsAnalyticAt f x) (hg : H.IsAnalyticAt g x) :
    H.germ f hf = H.germ g hg ↔ f =ᶠ[𝓝 x] g :=
  ⟨fun h => Germ.coe_eq.mp (congrArg Subtype.val h), fun h => Subtype.ext h.germ_eq⟩

theorem germ_exists_rep {x : X} (a : H.Stalk x) :
    ∃ f, ∃ hf : H.IsAnalyticAt f x, H.germ f hf = a := by
  obtain ⟨f, hf, he⟩ := a.property
  exact ⟨f, hf, Subtype.ext he⟩

def germConst (x : X) : ℂ →+* H.Stalk x where
  toFun z := H.germ (fun _ => z) (fun _ _ => analyticAt_const)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance instStalkAlgebra (x : X) : Algebra ℂ (H.Stalk x) := (H.germConst x).toAlgebra

/-- Read an intrinsic analytic germ in an actual chart. -/
def toChart {x : X} (i : ι) (hi : x ∈ (H.chart i).source) :
    H.Stalk x →ₐ[ℂ] D1AnalyticGerm (H.chart i x) where
  toFun g := ⟨g.val.compTendsto (H.chart i).symm ((H.chart i).tendsto_symm hi), by
    obtain ⟨f, hf, he⟩ := g.property
    refine ⟨f ∘ (H.chart i).symm, hf i hi, ?_⟩
    rw [← he]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := H.germ_exists_rep a
    obtain ⟨g, hg, rfl⟩ := H.germ_exists_rep b
    rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := H.germ_exists_rep a
    obtain ⟨g, hg, rfl⟩ := H.germ_exists_rep b
    rfl
  commutes' _ := rfl

theorem fromChart_analytic {x : X} (i : ι) (hi : x ∈ (H.chart i).source) (f : E → ℂ)
    (hf : AnalyticAt ℂ f (H.chart i x)) : H.IsAnalyticAt (f ∘ H.chart i) x := by
  refine H.analyticAt_of_chart i hi (hf.congr ?_)
  exact ((H.chart i).eventually_right_inverse' hi).mono fun _ hy => (congrArg f hy).symm

/-- Read a chart germ back as an intrinsic analytic germ on the ambient. -/
def fromChart {x : X} (i : ι) (hi : x ∈ (H.chart i).source) :
    D1AnalyticGerm (H.chart i x) →ₐ[ℂ] H.Stalk x where
  toFun g := ⟨g.val.compTendsto (H.chart i) ((H.chart i).continuousAt hi), by
    obtain ⟨f, hf, he⟩ := g.property
    refine ⟨f ∘ H.chart i, H.fromChart_analytic i hi f hf, ?_⟩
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

@[simp] theorem toChart_germ {x : X} (i : ι) (hi : x ∈ (H.chart i).source)
    (f : X → ℂ) (hf : H.IsAnalyticAt f x) :
    H.toChart i hi (H.germ f hf) = d1_analyticGerm_mk (f ∘ (H.chart i).symm) (hf i hi) := rfl

@[simp] theorem fromChart_mk {x : X} (i : ι) (hi : x ∈ (H.chart i).source)
    (f : E → ℂ) (hf : AnalyticAt ℂ f (H.chart i x)) :
    H.fromChart i hi (d1_analyticGerm_mk f hf) =
      H.germ (f ∘ H.chart i) (H.fromChart_analytic i hi f hf) := rfl

def chartEquiv {x : X} (i : ι) (hi : x ∈ (H.chart i).source) :
    H.Stalk x ≃ₐ[ℂ] D1AnalyticGerm (H.chart i x) := by
  refine AlgEquiv.ofAlgHom (H.toChart i hi) (H.fromChart i hi)
    (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
    rw [AlgHom.comp_apply, fromChart_mk, toChart_germ, AlgHom.id_apply]
    exact (d1_analyticGerm_mk_eq _ _).2
      (((H.chart i).eventually_right_inverse' hi).mono fun _ hy => congrArg f hy)
  · obtain ⟨f, hf, rfl⟩ := H.germ_exists_rep a
    rw [AlgHom.comp_apply, toChart_germ, fromChart_mk, AlgHom.id_apply]
    exact (H.germ_eq _ _).2
      (((H.chart i).eventually_left_inverse hi).mono fun _ hy => congrArg f hy)

@[simp] theorem chartEquiv_apply {x : X} (i : ι) (hi : x ∈ (H.chart i).source)
    (a : H.Stalk x) : H.chartEquiv i hi a = H.toChart i hi a := rfl

end ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas
