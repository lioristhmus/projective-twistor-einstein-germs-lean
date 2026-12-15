module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_analytic_polynomial_jets_v1
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private theorem coordinateExpand (d n : ℕ)
    (L : (Fin d → ℂ) [×n]→L[ℂ] ℂ) (u : Fin d → ℂ) :
    L (fun _ => u) =
      ∑ σ : Fin n → Fin d, L (fun j => Pi.single (σ j) 1) * ∏ j : Fin n, u (σ j) := by
  classical
  have decomp : u = ∑ i : Fin d, u i • Pi.single i 1 := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (fun _ => ∑ i : Fin d, u i • Pi.single i 1) :=
      congrArg L (funext fun _ => decomp)
    _ = ∑ σ : Fin n → Fin d, L (fun j => u (σ j) • Pi.single (σ j) 1) :=
      L.map_sum (fun (_ : Fin n) (i : Fin d) => u i • Pi.single i 1)
    _ = _ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [L.map_smul_univ]
      exact mul_comm _ _

theorem S_h_5_analytic_polynomial_jets_v1_v1 : T_h_5_analytic_polynomial_jets_v1 := by
  intro d k x f hf
  obtain ⟨p,r,hp⟩ := hf
  let c : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ :=
    fun n => if n ≤ k then p n else 0
  have fin : ∀ n, k+1 ≤ n → c n = 0 := fun n hn => ite_eq_right (by omega)
  have keep : ∀ n ≤ k, c n = p n := fun n hn => ite_eq_left hn
  let g := fun y => c.sum (y-x)
  have hg0 := (c.hasFiniteFPowerSeriesOnBall_of_finite fin).toHasFPowerSeriesOnBall.comp_sub x
  have hg : HasFPowerSeriesOnBall g c x ⊤ := by simpa [g] using hg0
  have expand : g = fun y => ∑ n ∈ Finset.range (k+1),
      ∑ σ : Fin n → Fin d, p n (fun j => Pi.single (σ j) 1) * ∏ j : Fin n, (y (σ j)-x (σ j)) := by
    funext y
    change c.sum (y-x) = _
    rw [c.sum_of_finite fin]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [keep n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    exact coordinateExpand d n (p n) (y-x)
  refine ⟨fun n σ => p n (fun j => Pi.single (σ j) 1), ?_⟩
  rw [← expand]
  refine ⟨hp.analyticAt,hg.analyticAt,?_⟩
  intro n hn
  ext v
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, hg.iteratedFDeriv_eq_sum_of_completeSpace,keep n hn]

end ProjectiveTwistorEinsteinGerms.Cards
end
