module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- The Christoffel contraction is quadratic in the velocity. -/
theorem S_4_2_flow_reparam_v1.christoffel_smul (g : MetricField) (x v : Point) (a : ℂ) :
    christoffelAction g x (a • v) (a • v) = (a * a) • christoffelAction g x v v := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A convex combination of two points of an open disc lies in it. -/
theorem S_4_2_flow_reparam_v1.comb_lt (z₁ z₂ : ℂ) (α β T : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (h₁ : ‖z₁‖ < T) (h₂ : ‖z₂‖ < T) :
    ‖(α : ℂ) * z₁ + (β : ℂ) * z₂‖ < T := by
  have hM : max ‖z₁‖ ‖z₂‖ < T := max_lt h₁ h₂
  have e1 : α * ‖z₁‖ ≤ α * max ‖z₁‖ ‖z₂‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) hα
  have e2 : β * ‖z₂‖ ≤ β * max ‖z₁‖ ‖z₂‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
  have e3 : α * max ‖z₁‖ ‖z₂‖ + β * max ‖z₁‖ ‖z₂‖ = max ‖z₁‖ ‖z₂‖ := by
    rw [← add_mul, hαβ, one_mul]
  calc ‖(α : ℂ) * z₁ + (β : ℂ) * z₂‖ ≤ ‖(α : ℂ) * z₁‖ + ‖(β : ℂ) * z₂‖ := norm_add_le _ _
    _ = α * ‖z₁‖ + β * ‖z₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hα, Complex.norm_of_nonneg hβ]
    _ < T := by linarith

theorem S_4_2_flow_reparam_v1 (hU : T_4_2_geodesic_unique) : T_4_2_flow_reparam := by
  unfold T_4_2_flow_reparam
  intro g γ ρ₀ R K T hg hflow hρ x k τ a hx hk hτ hx' hk' t ht hta
  have hU' := hU
  unfold T_4_2_geodesic_unique at hU'
  have hopenF : IsOpen (flowDom R K T) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hdt : ∀ (y v : Point) (s : ℂ), ‖y‖ < R → ‖v‖ < K → ‖s‖ < T →
      DifferentiableAt ℂ (γ y v) s := by
    intro y v s hy hv hs
    have hm : ((y, v, s) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hy, hv, hs⟩
    have h1 := (hflow.1 _ hm).differentiableAt (hopenF.mem_nhds hm)
    exact (h1.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk ((hasDerivAt_const s v).prodMk (hasDerivAt_id s)))
      ).differentiableAt
  have haff : ∀ s : ℂ, HasDerivAt (fun u : ℂ => τ + a * u) a s := by
    intro s
    have h := ((hasDerivAt_id' s).const_mul a).const_add τ
    rwa [mul_one] at h
  have hD2 : ∀ s : ℂ, ‖τ + a * s‖ < T →
      HasDerivAt (fun u => γ x k (τ + a * u)) (a • deriv (γ x k) (τ + a * s)) s := by
    intro s hs
    have h1 : HasDerivAt (γ x k) (deriv (γ x k) (τ + a * s)) (τ + a * s) :=
      (hdt x k _ hx hk hs).hasDerivAt
    exact h1.scomp s (haff s)
  -- the common domain
  have hcont : Continuous fun s : ℂ => ‖τ + a * s‖ := by fun_prop
  let D : Set ℂ := {s | ‖s‖ < T ∧ ‖τ + a * s‖ < T}
  have hDopen : IsOpen D :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hcont continuous_const)
  have hDconv : Convex ℝ D := by
    intro s₁ hs₁ s₂ hs₂ α β hα hβ hαβ
    obtain ⟨h1, h1'⟩ := hs₁
    obtain ⟨h2, h2'⟩ := hs₂
    have hαβc : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
    have e1 : α • s₁ + β • s₂ = (α : ℂ) * s₁ + (β : ℂ) * s₂ := by
      rw [Complex.real_smul, Complex.real_smul]
    have e2 : τ + a * ((α : ℂ) * s₁ + (β : ℂ) * s₂) =
        (α : ℂ) * (τ + a * s₁) + (β : ℂ) * (τ + a * s₂) := by
      linear_combination (-τ) * hαβc
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact S_4_2_flow_reparam_v1.comb_lt s₁ s₂ α β T hα hβ hαβ h1 h2
    · rw [e1, e2]
      exact S_4_2_flow_reparam_v1.comb_lt _ _ α β T hα hβ hαβ h1' h2'
  have h0D : (0 : ℂ) ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [norm_zero]
      exact lt_of_le_of_lt (norm_nonneg τ) hτ
    · rw [mul_zero, add_zero]
      exact hτ
  have htD : t ∈ D := ⟨ht, hta⟩
  have hfl := hflow.2 _ _ hx' hk'
  have hfl0 := hflow.2 x k hx hk
  -- the two geodesics
  have hd1 : DifferentiableOn ℂ (γ (γ x k τ) (a • deriv (γ x k) τ)) D :=
    fun s hs => (hdt _ _ s hx' hk' hs.1).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun u => γ x k (τ + a * u)) D :=
    fun s hs => (hD2 s hs.2).differentiableAt.differentiableWithinAt
  have hf1 : ∀ s ∈ D, ‖γ (γ x k τ) (a • deriv (γ x k) τ) s‖ < ρ₀ ∧
      HasDerivAt (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)))
        (-christoffelAction g (γ (γ x k τ) (a • deriv (γ x k) τ) s)
          (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) s)
          (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) s)) s :=
    fun s hs => ⟨hρ _ _ s hx' hk' hs.1, hfl.2.2 s hs.1⟩
  have hf2 : ∀ s ∈ D, ‖(fun u => γ x k (τ + a * u)) s‖ < ρ₀ ∧
      HasDerivAt (deriv (fun u => γ x k (τ + a * u)))
        (-christoffelAction g ((fun u => γ x k (τ + a * u)) s)
          (deriv (fun u => γ x k (τ + a * u)) s)
          (deriv (fun u => γ x k (τ + a * u)) s)) s := by
    intro s hs
    refine ⟨hρ x k _ hx hk hs.2, ?_⟩
    have hev : deriv (fun u => γ x k (τ + a * u)) =ᶠ[𝓝 s]
        fun u => a • deriv (γ x k) (τ + a * u) := by
      have hO : IsOpen {u : ℂ | ‖τ + a * u‖ < T} := isOpen_lt hcont continuous_const
      filter_upwards [hO.mem_nhds hs.2] with u hu
      exact (hD2 u hu).deriv
    have hacc : HasDerivAt (deriv (γ x k))
        (-christoffelAction g (γ x k (τ + a * s)) (deriv (γ x k) (τ + a * s))
          (deriv (γ x k) (τ + a * s))) (τ + a * s) := hfl0.2.2 _ hs.2
    have h3 := (hacc.scomp s (haff s)).const_smul a
    have h4 := h3.congr_of_eventuallyEq hev
    rw [(hD2 s hs.2).deriv]
    convert h4 using 1
    rw [S_4_2_flow_reparam_v1.christoffel_smul]
    simp only [smul_neg, smul_smul]
  have hinit : γ (γ x k τ) (a • deriv (γ x k) τ) 0 = (fun u => γ x k (τ + a * u)) 0 := by
    rw [hfl.1]
    simp only [mul_zero, add_zero]
  have hinit' : deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) 0 =
      deriv (fun u => γ x k (τ + a * u)) 0 := by
    rw [hfl.2.1, (hD2 0 h0D.2).deriv, mul_zero, add_zero]
  have hEq := hU' g ρ₀ D _ _ 0 hg hDopen hDconv.isPreconnected h0D hd1 hd2 hf1 hf2 hinit hinit'
  have hev : γ (γ x k τ) (a • deriv (γ x k) τ) =ᶠ[𝓝 t] fun u => γ x k (τ + a * u) :=
    Filter.eventuallyEq_of_mem (hDopen.mem_nhds htD) hEq
  refine ⟨hEq htD, ?_⟩
  rw [hev.deriv_eq]
  exact (hD2 t hta).deriv

end ProjectiveTwistorEinsteinGerms.Cards
