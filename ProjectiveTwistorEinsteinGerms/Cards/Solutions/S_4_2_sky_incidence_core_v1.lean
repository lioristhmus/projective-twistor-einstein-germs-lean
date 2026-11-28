module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_legendre
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_complete_abstract
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology Matrix

/-- A map whose derivative is surjective onto `ℂ⁵` is differentiable there. -/
theorem S_4_2_sky_incidence_core_v1.diff_of_surj {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → (Fin 5 → ℂ)) (p : E)
    (hs : Function.Surjective (fderiv ℂ f p)) : DifferentiableAt ℂ f p := by
  by_contra h
  rw [fderiv_zero_of_not_differentiableAt h] at hs
  obtain ⟨y, hy⟩ := hs (fun _ => 1)
  have := congrFun hy 0
  simp at this

/-- The `z`-derivative is the restriction of the joint derivative. -/
theorem S_4_2_sky_incidence_core_v1.zderiv (f : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (x : MPt)
    (z w : ℂ × ℂ) (hf : DifferentiableAt ℂ f (x, z)) :
    fderiv ℂ (fun z' => f (x, z')) z w = fderiv ℂ f (x, z) (0, w) := by
  have h := HasFDerivAt.comp (x := z) hf.hasFDerivAt (hasFDerivAt_prodMk_right x z)
  rw [show (fun z' => f (x, z')) = f ∘ (fun z' => (x, z')) from rfl, h.fderiv]
  rfl

/-- The frame image of a null direction is nonzero. -/
theorem S_4_2_sky_incidence_core_v1.frame_null_ne (A M : Matrix Index Index ℂ)
    (h : Aᵀ * M * A = metric) (c : Bool × Bool) (z : ℂ × ℂ) :
    A.mulVec (nullDir c z) ≠ 0 := by
  have hdetM : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have hdet : A.det ≠ 0 := by
    intro h0
    apply hdetM
    rw [← h, Matrix.det_mul, h0, mul_zero]
  intro h0
  have hn := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
  have := congrFun hn (p1Hat c.1, p1Hat c.2)
  simp [nullDir, p1Spinor] at this

theorem S_4_2_sky_incidence_core_v1 (hHA : T_4_2_hit_atlas_core)
    (hCT : T_4_2_hilbert_contact_core) (hB : T_4_2_sky_basic) (hL : T_4_2_sky_legendre)
    (hK : T_4_2_sky_kodaira) (hT : T_4_2_sky_twist) (hS : T_4_2_sky_submersion)
    (hKer : T_4_2_sky_kernel_abstract) (hC : T_4_2_sky_complete_abstract) :
    T_4_2_sky_incidence_core := by
  unfold T_4_2_sky_incidence_core
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hCo := (hCT g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ).1
  obtain ⟨hhol, hx⟩ := hB g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hWmem : {x : MPt | ‖x‖ < r / 5} ∈ 𝓝 (0 : MPt) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (by show ‖(0 : MPt)‖ < r / 5; rw [norm_zero]; linarith)
  have hframe : ∀ x : MPt, ‖x‖ < r / 5 → (F x)ᵀ * g x * F x = metric := by
    intro x hx'
    have hR := hD.2.2.2.2.2.1
    exact (hR.2 x (by rw [Metric.mem_ball, dist_zero_right]; linarith)).2.1
  refine ⟨hA, hCo, ⟨_, hWmem, hhol⟩, eventually_of_mem hWmem fun x hxr => ?_⟩
  obtain ⟨hzhol, hU, hcomp, hinj⟩ := hx x hxr
  have hTw := hT g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hxr
  have hCx := hC ι (fun i => canonChart r (e i)) (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
    (hilbertForm g F e) (hitContactScale F γ Tm e φ) (skyFamily F γ Tm r e) x (g x) (F x)
    (skyTwist F γ Tm r e φ x) hA hU hzhol hcomp hTw.1 hTw.2 (hframe x hxr)
    (hK g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hxr)
  refine ⟨hcomp, ⟨hinj, fun a b z j hj => ?_⟩, hL g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hxr,
    ⟨_, hTw⟩, hCx.1, hCx.2,
    fun a b z j hj => (hS g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hxr a b z j hj).1⟩
  obtain ⟨hsurj, w₀, hw₀⟩ := hS g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hxr a b z j hj
  have hdiff := S_4_2_sky_incidence_core_v1.diff_of_surj _ _ hsurj
  have hker := (hKer _ _ w₀ hsurj hw₀
    (S_4_2_sky_incidence_core_v1.frame_null_ne _ _ (hframe x hxr) (a, b) z)).1
  rw [injective_iff_map_eq_zero]
  intro w hw
  apply hker w
  rw [← S_4_2_sky_incidence_core_v1.zderiv _ x z w hdiff]
  exact hw

end ProjectiveTwistorEinsteinGerms.Cards
