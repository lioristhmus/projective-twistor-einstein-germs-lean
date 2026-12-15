module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open TopologicalSpace
open scoped BoundedContinuousFunction

/-- Index for the full sup norm. The discrete topology here allows zero
extension across an open boundary. Holomorphy uses the original spin charts. -/
structure H3Sample (I : Type) where
  label : I
  point : SkySpinPoint

instance {I : Type} : TopologicalSpace (H3Sample I) := ⊥
instance {I : Type} : DiscreteTopology (H3Sample I) := ⟨rfl⟩

variable {I : Type}

/-- The collection of bounded holomorphic cochains on an arbitrary system
of opens on the fixed quadric, with no boundary continuity requirement. -/
def h3SkySub (U : I → Opens SkySpinPoint) (d : ℕ) :
    Submodule ℂ (H3Sample I →ᵇ (Fin d → ℂ)) where
  carrier := { f |
    (∀ i x, x ∉ U i → f ⟨i,x⟩ = 0) ∧
    ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y => f ⟨i,skySpinChart a b y⟩) z }
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => differentiableAt_const _⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨fun i x hx => ?_, fun i a b z hz => (hf.2 i a b z hz).add (hg.2 i a b z hz)⟩
    change f ⟨i,x⟩ + g ⟨i,x⟩ = 0
    rw [hf.1 i x hx, hg.1 i x hx, add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨fun i x hx => ?_, fun i a b z hz => (hf.2 i a b z hz).const_smul c⟩
    change c • f ⟨i,x⟩ = 0
    rw [hf.1 i x hx, smul_zero]

/-- Sup-norm space used in H.3 for the vertices, edges and triangles. -/
abbrev H3SkySup (U : I → Opens SkySpinPoint) (d : ℕ) := ↥(h3SkySub U d)

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.H3SkySup

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {I : Type}

variable {U : I → Opens SkySpinPoint} {d : ℕ}

/-- Evaluation at a fixed point, zero outside the nominated open. -/
def ev (U : I → Opens SkySpinPoint) (d : ℕ) (i : I) (x : SkySpinPoint) :
    H3SkySup U d →L[ℂ] (Fin d → ℂ) :=
  (BoundedContinuousFunction.evalCLM ℂ (⟨i,x⟩ : H3Sample I)).comp (h3SkySub U d).subtypeL

theorem ev_le (i : I) (x : SkySpinPoint) (f : H3SkySup U d) :
    ‖ev U d i x f‖ ≤ ‖f‖ := f.val.norm_coe_le_norm ⟨i,x⟩

theorem off (i : I) (x : SkySpinPoint) (hx : x ∉ U i) (f : H3SkySup U d) :
    ev U d i x f = 0 := f.property.1 i x hx

theorem hol (i : I) (a b : Bool) (z : ℂ × ℂ) (hz : skySpinChart a b z ∈ U i)
    (f : H3SkySup U d) :
    DifferentiableAt ℂ (fun y => ev U d i (skySpinChart a b y) f) z :=
  f.property.2 i a b z hz

theorem bound (f : H3SkySup U d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i x, x ∈ U i → ‖ev U d i x f‖ ≤ C) : ‖f‖ ≤ C := by
  change ‖f.val‖ ≤ C
  apply (BoundedContinuousFunction.norm_le hC).2
  rintro ⟨i,x⟩
  change ‖ev U d i x f‖ ≤ C
  by_cases hx : x ∈ U i
  · exact h i x hx
  · rw [off i x hx, norm_zero]
    exact hC

theorem ext {f g : H3SkySup U d}
    (h : ∀ i x, x ∈ U i → ev U d i x f = ev U d i x g) : f = g := by
  apply Subtype.ext
  apply DFunLike.ext
  rintro ⟨i,x⟩
  change ev U d i x f = ev U d i x g
  by_cases hx : x ∈ U i
  · exact h i x hx
  · rw [off i x hx, off i x hx]

/-- Realize functions on each open without imposing any choices on
representatives outside the open. -/
theorem realize (U : I → Opens SkySpinPoint) (f : I → SkySpinPoint → Fin d → ℂ)
    (hf : ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y => f i (skySpinChart a b y)) z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i x, x ∈ U i → ‖f i x‖ ≤ C) :
    ∃ g : H3SkySup U d, ∀ i x, x ∈ U i → ev U d i x g = f i x := by
  classical
  let F : H3Sample I → Fin d → ℂ := fun p => if p.point ∈ U p.label then f p.label p.point else 0
  have Fbd : ∀ p, ‖F p‖ ≤ C := by
    rintro ⟨i,x⟩
    by_cases hx : x ∈ U i
    · simpa [F, hx] using hb i x hx
    · simpa [F, hx] using hC
  let g := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete F C Fbd
  have gin (i : I) (x : SkySpinPoint) (hx : x ∈ U i) : g ⟨i,x⟩ = f i x :=
    ite_eq_left hx
  have hg : g ∈ h3SkySub U d := by
    refine ⟨fun i x hx => ite_eq_right hx, ?_⟩
    intro i a b z hz
    apply (hf i a b z hz).congr_of_eventuallyEq
    filter_upwards [((U i).isOpen a b).mem_nhds hz] with y hy
    exact gin i _ hy
  exact ⟨⟨g,hg⟩, gin⟩

/-- Lift a family of linear maps to a continuous linear map into the
space of cochains, using one bound valid on the full system of opens. -/
theorem liftCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : I → Opens SkySpinPoint) (f : I → SkySpinPoint → E →L[ℂ] (Fin d → ℂ))
    (hf : ∀ u i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y => f i (skySpinChart a b y) u) z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i x, x ∈ U i → ∀ u, ‖f i x u‖ ≤ C * ‖u‖) :
    ∃ g : E →L[ℂ] H3SkySup U d, ∀ i x, x ∈ U i → ∀ u, ev U d i x (g u) = f i x u := by
  choose G hG using fun u => realize U (fun i x => f i x u) (hf u)
    (mul_nonneg hC (norm_nonneg u)) (fun i x hx => hb i x hx u)
  let L : E →ₗ[ℂ] H3SkySup U d :=
    { toFun := G
      map_add' := by
        intro u v
        apply ext
        intro i x hx
        rw [map_add, hG _ i x hx, hG _ i x hx, hG _ i x hx, map_add]
      map_smul' := by
        intro c u
        change G (c • u) = c • G u
        apply ext
        intro i x hx
        rw [map_smul, hG _ i x hx, hG _ i x hx, map_smul] }
  have hL (u : E) : ‖L u‖ ≤ C * ‖u‖ := by
    apply bound _ (mul_nonneg hC (norm_nonneg u))
    intro i x hx
    change ‖ev U d i x (G u)‖ ≤ _
    rw [hG _ i x hx]
    exact hb i x hx u
  let K : E →L[ℂ] H3SkySup U d := ⟨L, AddMonoidHomClass.continuous_of_bound L C hL⟩
  refine ⟨K, ?_⟩
  intro i x hx u
  exact hG u i x hx

end ProjectiveTwistorEinsteinGerms.Cards.H3SkySup
