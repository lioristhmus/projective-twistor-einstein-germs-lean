module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_complex_geodesic_endpoint
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter Set
open scoped Topology BigOperators

private def endpointAcceleration (Γ : Point → Index → Index → Index → ℂ) (y v : Point) :
    Point :=
  fun m => -(∑ a : Index, ∑ b : Index, Γ y a b m * v a * v b)

private theorem endpointAcceleration_scale (Γ : Point → Index → Index → Index → ℂ)
    (y v : Point) (t : ℂ) :
    endpointAcceleration Γ y (t • v) = (t * t) • endpointAcceleration Γ y v := by
  funext m
  simp only [endpointAcceleration, Pi.smul_apply, smul_eq_mul, mul_neg, neg_inj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem S_4_2_complex_geodesic_endpoint_v1 : T_4_2_complex_geodesic_endpoint := by
  intro χ Γ r hχ hΓ hReal k
  let γ : ℂ → Point := fun z => χ (z • k)
  let force : ℂ → Point := fun z => endpointAcceleration Γ (γ z) (deriv γ z)
  let U : Set ℂ := (fun z : ℂ => z • k) ⁻¹' Metric.ball (0 : Point) r
  have hU : IsOpen U := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hγ (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ γ z :=
    AnalyticAt.comp (f := fun u : ℂ => u • k) (x := z)
      (hχ (z • k) hz) (analyticAt_id.smul analyticAt_const)
  have hNonzero (t : ℂ) (ht : t ∈ U) (ht₀ : t ≠ 0) :
      deriv (deriv γ) t = force t := by
    obtain ⟨X, V, hX, hODE⟩ := hReal (t • k) ht
    let line : ℝ → ℂ := fun s => (s : ℂ) * t
    have hline (s : ℝ) : HasDerivAt line t s := by
      have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      simpa only [line, one_mul] using h.mul_const t
    have hline1 : line 1 = t := by simp [line]
    have hNear : ∀ᶠ s in 𝓝 (1 : ℝ), line s ∈ U := by
      have hc := (hline 1).continuousAt
      exact hc.tendsto.eventually (hU.mem_nhds (by simpa only [hline1] using ht))
    have hXγ : (fun s : ℝ => γ (line s)) =ᶠ[𝓝 (1 : ℝ)] X :=
      hX.mono fun s hs => by simpa only [γ, line, mul_smul] using hs
    have hV : (fun s : ℝ => t • deriv γ (line s)) =ᶠ[𝓝 (1 : ℝ)] V := by
      filter_upwards [hNear, hXγ.eventually_nhds, hODE] with s hs hXs hVs
      change (fun u : ℝ => γ (line u)) =ᶠ[𝓝 s] X at hXs
      have hd := (hγ _ hs).differentiableAt.hasDerivAt.scomp s (hline s)
      exact (hd.congr_of_eventuallyEq hXs.symm).unique hVs.1
    have hγ₂ := (hγ t ht).deriv.differentiableAt.hasDerivAt
    have hscale := (hγ₂.scomp_of_eq (x := (1 : ℝ)) (hline 1) hline1.symm).const_smul t
    have hV1 : t • deriv γ t = V 1 := by
      simpa only [hline1] using hV.self_of_nhds
    have hX1 : γ t = X 1 := by
      simpa only [hline1] using hXγ.self_of_nhds
    have hscaled : (t * t) • deriv (deriv γ) t = (t * t) • force t := by
      have hSecond : HasDerivAt V (endpointAcceleration Γ (X 1) (V 1)) (1 : ℝ) :=
        hODE.self_of_nhds.2
      have h := (hscale.congr_of_eventuallyEq hV.symm).unique hSecond
      simpa only [force, ← hV1, ← hX1, smul_smul, endpointAcceleration_scale] using h
    exact (smul_right_injective (M := Point) (mul_ne_zero ht₀ ht₀)) hscaled
  intro t ht
  have hEq : deriv (deriv γ) t = force t := by
    by_cases ht₀ : t = 0
    · subst t
      have hγ₀ := hγ 0 ht
      have hΓ₀ (a b m : Index) : AnalyticAt ℂ (fun z => Γ (γ z) a b m) 0 :=
        (hΓ a b m).comp_of_eq hγ₀ (by simp [γ])
      have hVel (a : Index) : AnalyticAt ℂ (fun z => deriv γ z a) 0 :=
        ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _).comp hγ₀.deriv
      have hForce : AnalyticAt ℂ force 0 := by
        apply AnalyticAt.pi
        intro m
        change AnalyticAt ℂ (fun z => -(∑ a : Index, ∑ b : Index,
          Γ (γ z) a b m * deriv γ z a * deriv γ z b)) 0
        apply AnalyticAt.neg
        apply Finset.analyticAt_fun_sum
        intro a _
        apply Finset.analyticAt_fun_sum
        intro b _
        exact ((hΓ₀ a b m).fun_mul (hVel a)).fun_mul (hVel b)
      have hev : deriv (deriv γ) =ᶠ[𝓝[≠] (0 : ℂ)] force := by
        have hmem : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ U :=
          eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds ht)
        filter_upwards [hmem, self_mem_nhdsWithin] with z hz hz₀
        exact hNonzero z hz hz₀
      exact tendsto_nhds_unique_of_eventuallyEq
        hγ₀.deriv.deriv.continuousAt.continuousWithinAt hForce.continuousAt.continuousWithinAt hev
    · exact hNonzero t ht ht₀
  change HasDerivAt (deriv γ) (force t) t
  exact (hγ t ht).deriv.differentiableAt.hasDerivAt.congr_deriv hEq

end ProjectiveTwistorEinsteinGerms.Cards
