module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateScalarTaylor
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorConvergence

open Finset BivariateScalarTaylor ActualScalarCharacteristicField CharacteristicInverseDomain
open scoped BigOperators NNReal

def totalDegreePair (u : Σ n : ℕ, Fin (n+1)) : ℕ × ℕ := (u.2.val,u.1-u.2.val)

theorem totalDegreePair_bijective : Function.Bijective totalDegreePair := by
  constructor
  · rintro ⟨n,k⟩ ⟨m,l⟩ h
    have h1 : k.val = l.val := congrArg Prod.fst h
    have h2 : n-k.val = m-l.val := congrArg Prod.snd h
    have hn : n = m := by have hk := k.isLt; have hl := l.isLt; omega
    subst m
    have hk : k = l := Fin.ext h1
    subst l
    rfl
  · rintro ⟨k,r⟩
    refine ⟨⟨k+r,⟨k,by omega⟩⟩,?_⟩
    apply Prod.ext
    · rfl
    · dsimp [totalDegreePair]
      omega

def totalDegreeEquiv : (Σ n : ℕ, Fin (n+1)) ≃ ℕ × ℕ :=
  Equiv.ofBijective totalDegreePair totalDegreePair_bijective

theorem totalDegreeEquiv_apply (n : ℕ) (k : Fin (n+1)) :
    totalDegreeEquiv ⟨n,k⟩ = (k.val,n-k.val) := rfl

theorem summable_by_total_degree (f : ℕ × ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    Summable f ↔ Summable (fun n => ∑ k : Fin (n+1), f (k.val,n-k.val)) := by
  have hnonneg : ∀ u : Σ n : ℕ, Fin (n+1), 0 ≤ f (totalDegreeEquiv u) := fun u => hf _
  constructor
  · intro hs
    have hsig := totalDegreeEquiv.summable_iff.mpr hs
    have hout := ((summable_sigma_of_nonneg hnonneg).mp hsig).2
    simpa only [tsum_fintype,totalDegreeEquiv_apply] using hout
  · intro hs
    have hs' : Summable (fun n => ∑' k : Fin (n+1), f (totalDegreeEquiv ⟨n,k⟩)) := by
      simpa only [tsum_fintype,totalDegreeEquiv_apply] using hs
    have hsig := (summable_sigma_of_nonneg hnonneg).mpr
      ⟨fun n => (hasSum_fintype (fun k : Fin (n+1) => f (totalDegreeEquiv ⟨n,k⟩))).summable,hs'⟩
    exact totalDegreeEquiv.summable_iff.mp hsig

theorem hasSum_of_total_degree (f : ℕ × ℕ → ℂ) (a : ℂ)
    (hnorm : Summable (fun u => ‖f u‖))
    (hdegree : HasSum (fun n => ∑ k : Fin (n+1), f (k.val,n-k.val)) a) : HasSum f a := by
  have hsig : Summable (fun u : Σ n : ℕ, Fin (n+1) => f (totalDegreeEquiv u)) :=
    (totalDegreeEquiv.summable_iff.mpr hnorm).of_norm
  have hfiber : ∀ n, HasSum (fun k : Fin (n+1) => f (totalDegreeEquiv ⟨n,k⟩))
      (∑ k : Fin (n+1), f (k.val,n-k.val)) := by
    intro n
    simpa only [totalDegreeEquiv_apply] using hasSum_fintype (fun k : Fin (n+1) => f (k.val,n-k.val))
  exact totalDegreeEquiv.hasSum_iff.mp (hdegree.sigma_of_hasSum hfiber hsig)

theorem weighted_degree_mono (c : ℕ → ℕ → ℂ) (n : ℕ) (x y s t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxs : x ≤ s) (hyt : y ≤ t) :
    (∑ k ∈ range (n+1), ‖c k (n-k)‖*x^k*y^(n-k)) ≤
      ∑ k ∈ range (n+1), ‖c k (n-k)‖*s^k*t^(n-k) := by
  have hs : 0 ≤ s := hx.trans hxs
  have ht : 0 ≤ t := hy.trans hyt
  apply sum_le_sum
  intro k _
  gcongr

/-- Actual ordinary double series and a summable common majorant on every strict interior rectangle. -/
theorem actual_double_series_and_normal_majorants (A M R : ℝ) :
    ∃ radius : ℝ≥0, 0 < radius ∧
      (∀ tau z : ℂ, ‖tau‖+‖z‖ < (radius : ℝ) →
        Summable (fun u : ℕ × ℕ => ‖actualCoefficient A M R u.1 u.2*tau^u.1*z^u.2‖) ∧
        HasSum (fun u : ℕ × ℕ => actualCoefficient A M R u.1 u.2*tau^u.1*z^u.2)
          (scalarSolution A M R (tau,z))) ∧
      (∀ s t : ℝ≥0, s+t < radius → ∃ b : ℕ → ℝ, Summable b ∧
        ∀ tau z : ℂ, ‖tau‖ ≤ (s : ℝ) → ‖z‖ ≤ (t : ℝ) → ∀ n : ℕ,
          (∑ k ∈ range (n+1), ‖actualCoefficient A M R k (n-k)‖*‖tau‖^k*‖z‖^(n-k)) ≤ b n) := by
  obtain ⟨radius,hradius,hexp⟩ := actual_coefficient_expansion A M R
  refine ⟨radius,hradius,?_,?_⟩
  · intro tau z hsmall
    have h := hexp tau z hsmall
    have habs : Summable (fun u : ℕ × ℕ => ‖actualCoefficient A M R u.1 u.2*tau^u.1*z^u.2‖) := by
      apply (summable_by_total_degree _ (fun u => norm_nonneg _)).mpr
      have hfin : ∀ n, (∑ k : Fin (n+1), ‖actualCoefficient A M R k.val (n-k.val)*tau^k.val*z^(n-k.val)‖) =
          ∑ k ∈ range (n+1), ‖actualCoefficient A M R k (n-k)‖*‖tau‖^k*‖z‖^(n-k) := by
        intro n
        simp only [norm_mul,norm_pow]
        exact Fin.sum_univ_eq_sum_range
          (fun k : ℕ => ‖actualCoefficient A M R k (n-k)‖*‖tau‖^k*‖z‖^(n-k)) (n+1)
      simpa only [hfin] using h.1
    refine ⟨habs,hasSum_of_total_degree _ _ habs ?_⟩
    have hfin : ∀ n, (∑ k : Fin (n+1), actualCoefficient A M R k.val (n-k.val)*tau^k.val*z^(n-k.val)) =
        ∑ k ∈ range (n+1), actualCoefficient A M R k (n-k)*tau^k*z^(n-k) := by
      intro n
      exact Fin.sum_univ_eq_sum_range
        (fun k : ℕ => actualCoefficient A M R k (n-k)*tau^k*z^(n-k)) (n+1)
    simpa only [hfin] using h.2
  · intro s t hst
    let b := fun n => ∑ k ∈ range (n+1), ‖actualCoefficient A M R k (n-k)‖*(s : ℝ)^k*(t : ℝ)^(n-k)
    have hreal : (s : ℝ)+(t : ℝ) < (radius : ℝ) := by exact_mod_cast hst
    have hsmall : ‖(s : ℂ)‖+‖(t : ℂ)‖ < (radius : ℝ) := by simpa using hreal
    have hb : Summable b := by simpa [b] using (hexp (s : ℂ) (t : ℂ) hsmall).1
    refine ⟨b,hb,?_⟩
    intro tau z htau hz n
    exact weighted_degree_mono (actualCoefficient A M R) n ‖tau‖ ‖z‖ (s : ℝ) (t : ℝ)
      (norm_nonneg tau) (norm_nonneg z) htau hz

end ProjectiveTwistorEinsteinGerms.BivariateTaylorConvergence
