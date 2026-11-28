module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JetVanishingFactor

open Metric Set Filter Complex Amplitude
open scoped Topology

/-- `1/(ζ-ε) = Σ_{n ≤ N} ε^n/ζ^{n+1} + ε^{N+1}/(ζ^{N+1}(ζ-ε))`. -/
private theorem S_6_2_jet_vanishing_factor_v1.jvf_geom (ζ ε : ℂ) (h0 : ζ ≠ 0) (h1 : ζ - ε ≠ 0) (N : ℕ) :
    (ζ - ε)⁻¹ = ∑ n ∈ Finset.range (N + 1), ε ^ n * (ζ ^ (n + 1))⁻¹ +
      ε ^ (N + 1) * ((ζ ^ (N + 1))⁻¹ * (ζ - ε)⁻¹) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    field_simp
    ring
  | succ N ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ _ (N + 1),
      add_assoc (∑ n ∈ Finset.range (N + 1), ε ^ n * (ζ ^ (n + 1))⁻¹)]
    congr 1
    field_simp
    ring

/-- A vanishing `N`-jet has vanishing Taylor coefficients of orders `≤ N`. -/
private theorem S_6_2_jet_vanishing_factor_v1.jvf_coeff_zero
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic) (N : ℕ) (f : ℂ → ℂ) (h : jetTrunc N f = 0) (n : ℕ)
    (hn : n ≤ N) : ampTaylorCoeff f n = 0 := by
  have e := C_6_jet_coeff_trunc_formula N f n
  simp only [hn, ↓reduceIte, h] at e
  have z : jetCoeff N (0 : JetAlgebra N) n = 0 := by
    have b := (C_5_jet_coeff_basic N).2.1 0 0 n
    rwa [zero_smul, zero_mul] at b
  rw [← e, z]

/-- **Division of a vanishing amplitude jet.** Let `F` be jointly holomorphic at `(0,0)` in the
amplitude `ε` and a point `x` of a finite-dimensional space. If, for every `x` near `0`, the
`N`-jet in `ε` of `F(·, x)` vanishes, then `F = ε^{N+1} Q` near `(0,0)` with `Q` jointly
holomorphic at `(0,0)`. The quotient is the Cauchy integral
`Q(ε,x) = (2πi)⁻¹ ∮ F(ζ,x) ζ^{-N-1} (ζ-ε)⁻¹ dζ`; its joint holomorphy comes from the
parametric circle integral and Osgood's theorem. -/
theorem S_6_2_jet_vanishing_factor_v1.jet_vanishing_factor
    (C_6_jet_amp_coeff_circle : T_6_jet_amp_coeff_circle)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic)
    (C_holo_circle_integral_differentiable : T_holo_circle_integral_differentiable)
    (C_holo_osgood : T_holo_osgood) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (N : ℕ) (F : ℂ × E → ℂ) (hF : AnalyticAt ℂ F (0, 0))
    (hjet : ∀ᶠ x in 𝓝 (0 : E), jetTrunc N (fun ε => F (ε, x)) = 0) :
    ∃ Q : ℂ × E → ℂ, AnalyticAt ℂ Q (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : E)), F q = q.1 ^ (N + 1) * Q q := by
  obtain ⟨ρ1, hρ1, h1⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  obtain ⟨ρ2, hρ2, h2⟩ := Metric.mem_nhds_iff.mp hjet
  obtain ⟨ρ, hρ, hρ1', hρ2'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ1 ∧ ρ ≤ ρ2 :=
    ⟨min ρ1 ρ2, lt_min hρ1 hρ2, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s < ρ := ⟨ρ / 2, half_pos hρ, half_lt_self hρ⟩
  have anF : ∀ ζ : ℂ, ∀ x : E, ‖ζ‖ < ρ → ‖x‖ < ρ → AnalyticAt ℂ F (ζ, x) := by
    intro ζ x hζ hx
    have hm : (ζ, x) ∈ ball ((0 : ℂ), (0 : E)) ρ1 := by
      rw [Metric.mem_ball, Prod.dist_eq]
      show max (dist ζ 0) (dist x 0) < ρ1
      rw [dist_zero_right, dist_zero_right]
      exact max_lt (hζ.trans_le hρ1') (hx.trans_le hρ1')
    exact h1 hm
  have jz : ∀ x : E, ‖x‖ < ρ → jetTrunc N (fun ε => F (ε, x)) = 0 := fun x hx =>
    h2 (mem_ball_zero_iff.mpr (hx.trans_le hρ2'))
  have hsabs : |s| = s := abs_of_pos hs
  have sph : ∀ ζ ∈ sphere (0 : ℂ) |s|, ‖ζ‖ = s := fun ζ hζ => by
    have h := Metric.mem_sphere.mp hζ
    rwa [dist_zero_right, hsabs] at h
  have ne0 : ∀ ζ : ℂ, ‖ζ‖ = s → ζ ≠ 0 := fun ζ h hz => by
    rw [hz, norm_zero] at h
    exact hs.ne h
  have ne1 : ∀ ζ ε : ℂ, ‖ζ‖ = s → ‖ε‖ < s → ζ - ε ≠ 0 := fun ζ ε h hε hz => by
    rw [sub_eq_zero] at hz
    rw [hz] at h
    exact hε.ne h
  let K : ℂ × E → ℂ → ℂ := fun q ζ => F (ζ, q.2) * ((ζ ^ (N + 1))⁻¹ * (ζ - q.1)⁻¹)
  let U : Set (ℂ × E) := ball (0 : ℂ) s ×ˢ ball (0 : E) ρ
  have Uopen : IsOpen U := isOpen_ball.prod isOpen_ball
  have cont : ContinuousOn (fun w : (ℂ × E) × ℂ => K w.1 w.2) (U ×ˢ sphere (0 : ℂ) |s|) := by
    intro w hw
    obtain ⟨⟨hε, hx⟩, hζ⟩ := hw
    have hζn := sph w.2 hζ
    have hεn : ‖w.1.1‖ < s := mem_ball_zero_iff.mp hε
    have hxn : ‖w.1.2‖ < ρ := mem_ball_zero_iff.mp hx
    apply ContinuousAt.continuousWithinAt
    have cF : ContinuousAt (fun w : (ℂ × E) × ℂ => F (w.2, w.1.2)) w :=
      ContinuousAt.comp (g := F) (f := fun w : (ℂ × E) × ℂ => (w.2, w.1.2))
        (anF w.2 w.1.2 (by rw [hζn]; exact hsρ) hxn).continuousAt
        (by fun_prop : Continuous fun w : (ℂ × E) × ℂ => (w.2, w.1.2)).continuousAt
    have cA : ContinuousAt (fun w : (ℂ × E) × ℂ => (w.2 ^ (N + 1))⁻¹) w :=
      (by fun_prop : Continuous fun w : (ℂ × E) × ℂ => w.2 ^ (N + 1)).continuousAt.fun_inv₀
        (pow_ne_zero _ (ne0 _ hζn))
    have cB : ContinuousAt (fun w : (ℂ × E) × ℂ => (w.2 - w.1.1)⁻¹) w :=
      (by fun_prop : Continuous fun w : (ℂ × E) × ℂ => w.2 - w.1.1).continuousAt.fun_inv₀
        (ne1 _ _ hζn hεn)
    exact cF.fun_mul (cA.fun_mul cB)
  have diff : ∀ ζ ∈ sphere (0 : ℂ) |s|, DifferentiableOn ℂ (fun q => K q ζ) U := by
    intro ζ hζ q hq
    have hζn := sph ζ hζ
    obtain ⟨hε, hx⟩ := hq
    have hεn : ‖q.1‖ < s := mem_ball_zero_iff.mp hε
    have hxn : ‖q.2‖ < ρ := mem_ball_zero_iff.mp hx
    apply DifferentiableAt.differentiableWithinAt
    have dF : DifferentiableAt ℂ (fun q : ℂ × E => F (ζ, q.2)) q :=
      (anF ζ q.2 (by rw [hζn]; exact hsρ) hxn).differentiableAt.comp q
        (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × E => (ζ, q.2)) q)
    have dB : DifferentiableAt ℂ (fun q : ℂ × E => (ζ - q.1)⁻¹) q :=
      (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × E => ζ - q.1) q).fun_inv
        (ne1 ζ q.1 hζn hεn)
    exact dF.fun_mul ((differentiableAt_const _).fun_mul dB)
  have dI : DifferentiableOn ℂ (fun q => circleIntegral (K q) 0 s) U :=
    C_holo_circle_integral_differentiable (ℂ × E) U K 0 s Uopen cont diff
  let Q : ℂ × E → ℂ := fun q => (2 * Real.pi * I : ℂ)⁻¹ * circleIntegral (K q) 0 s
  have dQ : DifferentiableOn ℂ Q U := dI.const_mul _
  have h0U : ((0 : ℂ), (0 : E)) ∈ U := ⟨mem_ball_self hs, mem_ball_self hρ⟩
  refine ⟨Q, C_holo_osgood (ℂ × E) U Q Uopen dQ _ h0U, ?_⟩
  filter_upwards [Uopen.mem_nhds h0U] with q hq
  obtain ⟨ε, x⟩ := q
  obtain ⟨hε, hx⟩ := hq
  have hεn : ‖ε‖ < s := mem_ball_zero_iff.mp hε
  have hxn : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  let φ : ℂ → ℂ := fun ζ => F (ζ, x)
  have φd : DifferentiableOn ℂ φ (closedBall (0 : ℂ) s) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ s := mem_closedBall_zero_iff.mp hζ
    exact ((anF ζ x (hζn.trans_lt hsρ) hxn).differentiableAt.comp ζ
      (by fun_prop : DifferentiableAt ℂ (fun ζ : ℂ => (ζ, x)) ζ)).differentiableWithinAt
  have φc : ContinuousOn φ (sphere (0 : ℂ) s) := φd.continuousOn.mono sphere_subset_closedBall
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) s, ‖ζ‖ = s := fun ζ hζ => by
    have h := Metric.mem_sphere.mp hζ
    rwa [dist_zero_right] at h
  have cauchy : (∮ ζ in C(0, s), (ζ - ε)⁻¹ • φ ζ) = (2 * Real.pi * I : ℂ) • φ ε :=
    φd.circleIntegral_sub_inv_smul hε
  have coeff : ∀ n ∈ Finset.range (N + 1),
      (∮ ζ in C(0, s), ε ^ n * ((ζ ^ (n + 1))⁻¹ * φ ζ)) = 0 := by
    intro n hn
    have hnN : n ≤ N := by
      have := Finset.mem_range.mp hn
      omega
    have c := C_6_jet_amp_coeff_circle φ s hs φd n
    rw [(jvf_coeff_zero C_6_jet_coeff_trunc_formula C_5_jet_coeff_basic) N φ (jz x hxn) n hnN] at c
    have e : (fun z => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ (n + 1))⁻¹) * φ z) =
        fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((z ^ (n + 1))⁻¹ * φ z) :=
      funext fun z => mul_assoc _ _ _
    rw [e, circleIntegral.integral_const_mul] at c
    rw [circleIntegral.integral_const_mul,
      (mul_eq_zero.mp c.symm).resolve_left (inv_ne_zero two_pi_I_ne_zero), mul_zero]
  have pt : EqOn (fun ζ => (ζ - ε)⁻¹ • φ ζ)
      (fun ζ => ∑ n ∈ Finset.range (N + 1), ε ^ n * ((ζ ^ (n + 1))⁻¹ * φ ζ) +
        ε ^ (N + 1) * K (ε, x) ζ) (sphere (0 : ℂ) s) := by
    intro ζ hζ
    have hζn := hsph ζ hζ
    show (ζ - ε)⁻¹ * F (ζ, x) = ∑ n ∈ Finset.range (N + 1), ε ^ n * ((ζ ^ (n + 1))⁻¹ * F (ζ, x)) +
      ε ^ (N + 1) * (F (ζ, x) * ((ζ ^ (N + 1))⁻¹ * (ζ - ε)⁻¹))
    conv_lhs => rw [jvf_geom ζ ε (ne0 ζ hζn) (ne1 ζ ε hζn hεn) N]
    rw [add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun n _ => by ring
    · ring
  have contT : ∀ n ∈ Finset.range (N + 1),
      ContinuousOn (fun ζ => ε ^ n * ((ζ ^ (n + 1))⁻¹ * φ ζ)) (sphere (0 : ℂ) s) := by
    intro n _
    refine continuousOn_const.fun_mul (ContinuousOn.fun_mul ?_ φc)
    exact (by fun_prop : Continuous fun ζ : ℂ => ζ ^ (n + 1)).continuousOn.fun_inv₀
      fun ζ hζ => pow_ne_zero _ (ne0 ζ (hsph ζ hζ))
  have intT : ∀ n ∈ Finset.range (N + 1),
      CircleIntegrable (fun ζ => ε ^ n * ((ζ ^ (n + 1))⁻¹ * φ ζ)) 0 s :=
    fun n hn => (contT n hn).circleIntegrable hs.le
  have intSum : CircleIntegrable
      (fun ζ => ∑ n ∈ Finset.range (N + 1), ε ^ n * ((ζ ^ (n + 1))⁻¹ * φ ζ)) 0 s :=
    (continuousOn_finsetSum _ contT).circleIntegrable hs.le
  have intK : CircleIntegrable (fun ζ => ε ^ (N + 1) * K (ε, x) ζ) 0 s := by
    apply ContinuousOn.circleIntegrable hs.le
    show ContinuousOn (fun ζ => ε ^ (N + 1) * (φ ζ * ((ζ ^ (N + 1))⁻¹ * (ζ - ε)⁻¹)))
      (sphere (0 : ℂ) s)
    refine continuousOn_const.fun_mul (φc.fun_mul (ContinuousOn.fun_mul ?_ ?_))
    · exact (by fun_prop : Continuous fun ζ : ℂ => ζ ^ (N + 1)).continuousOn.fun_inv₀
        fun ζ hζ => pow_ne_zero _ (ne0 ζ (hsph ζ hζ))
    · exact (by fun_prop : Continuous fun ζ : ℂ => ζ - ε).continuousOn.fun_inv₀
        fun ζ hζ => ne1 ζ ε (hsph ζ hζ) hεn
  have total : (∮ ζ in C(0, s), (ζ - ε)⁻¹ • φ ζ) =
      ε ^ (N + 1) * ∮ ζ in C(0, s), K (ε, x) ζ := by
    rw [circleIntegral.integral_congr hs.le pt, circleIntegral.integral_add intSum intK,
      circleIntegral.integral_fun_sum intT, Finset.sum_eq_zero coeff, zero_add,
      circleIntegral.integral_const_mul]
  have h2π : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [total, smul_eq_mul] at cauchy
  show F (ε, x) = ε ^ (N + 1) * ((2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, s), K (ε, x) ζ)
  calc F (ε, x) = (2 * Real.pi * I : ℂ)⁻¹ * ((2 * Real.pi * I : ℂ) * φ ε) :=
        (inv_mul_cancel_left₀ h2π _).symm
    _ = (2 * Real.pi * I : ℂ)⁻¹ * (ε ^ (N + 1) * ∮ ζ in C(0, s), K (ε, x) ζ) := by
        rw [← cauchy]
    _ = ε ^ (N + 1) * ((2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, s), K (ε, x) ζ) := by ring


end JetVanishingFactor

/-- Division of a vanishing amplitude jet (`jet_vanishing_factor`). -/
theorem S_6_2_jet_vanishing_factor_v1
    (C_6_jet_amp_coeff_circle : T_6_jet_amp_coeff_circle)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_5_jet_coeff_basic : T_5_jet_coeff_basic)
    (C_holo_circle_integral_differentiable : T_holo_circle_integral_differentiable)
    (C_holo_osgood : T_holo_osgood) :
    T_6_2_jet_vanishing_factor :=
  S_6_2_jet_vanishing_factor_v1.jet_vanishing_factor C_6_jet_amp_coeff_circle C_6_jet_coeff_trunc_formula C_5_jet_coeff_basic C_holo_circle_integral_differentiable C_holo_osgood

end ProjectiveTwistorEinsteinGerms.Cards
