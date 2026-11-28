module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_fiber
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Reindexing a double linear combination. -/
theorem S_4_3_frame_change_fiber_v1.resum (a : Fin 6 → ℂ) (b : Fin 6 → Fin 6 → ℂ)
    (u : Fin 6 → (Fin 6 → ℂ)) :
    ∑ l, a l • ∑ m, b l m • u m = ∑ m, (∑ l, a l * b l m) • u m := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- Differentiate `e'_k = Σ_l M_{lk} e_l` in the direction `(v, w)`, insert the two connection
relations, and compare coefficients in the independent family `e(p)`. -/
theorem S_4_3_frame_change_fiber_v1 : T_4_3_frame_change_fiber := by
  intro e e' M A A' p v w he hM hli hrel hA hA'
  have hMq : ∀ l k, HasFDerivAt (fun q : MPt × (ℂ × ℂ) => M q.1 l k)
      ((fderiv ℂ (fun y => M y l k) p.1).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) p :=
    fun l k => (hM l k).hasFDerivAt.comp p hasFDerivAt_fst
  have hR : ∀ k, HasFDerivAt (fun q => ∑ l, M q.1 l k • e l q)
      (∑ l, (M p.1 l k • fderiv ℂ (e l) p +
        ((fderiv ℂ (fun y => M y l k) p.1).comp
          (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).smulRight (e l p))) p :=
    fun k => HasFDerivAt.fun_sum (u := Finset.univ)
      (fun l _ => (hMq l k).fun_smul (he l).hasFDerivAt)
  have hd : ∀ k, fderiv ℂ (e' k) p (v, w) = ∑ l, (M p.1 l k • fderiv ℂ (e l) p (v, w) +
      fderiv ℂ (fun y => M y l k) p.1 v • e l p) := by
    intro k
    have h1 : e' k =ᶠ[nhds p] fun q => ∑ l, M q.1 l k • e l q := hrel.mono fun q hq => hq k
    rw [h1.fderiv_eq, (hR k).fderiv]
    simp
  have hp : ∀ k, e' k p = ∑ l, M p.1 l k • e l p := hrel.self_of_nhds
  have key : ∀ k, ∑ m, (fderiv ℂ (fun y => M y m k) p.1 v + ∑ l, M p.1 l k * A p.1 m l v -
      ∑ l, A' p.1 l k v * M p.1 m l) • e m p = 0 := by
    intro k
    have h2 := hd k
    rw [hA' k] at h2
    simp only [hA, hp] at h2
    rw [S_4_3_frame_change_fiber_v1.resum (fun l => A' p.1 l k v) (fun l m => M p.1 m l)
      (fun m => e m p), Finset.sum_add_distrib,
      S_4_3_frame_change_fiber_v1.resum (fun l => M p.1 l k) (fun l m => A p.1 m l v)
      (fun m => e m p)] at h2
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2]
    abel
  refine Matrix.ext fun m k => ?_
  have hc : fderiv ℂ (fun y => M y m k) p.1 v + ∑ l, M p.1 l k * A p.1 m l v -
      ∑ l, A' p.1 l k v * M p.1 m l = 0 :=
    Fintype.linearIndependent_iff.1 hli _ (key k) m
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply]
  have s1 : ∑ l, M p.1 m l * A' p.1 l k v = ∑ l, A' p.1 l k v * M p.1 m l :=
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  have s2 : ∑ l, A p.1 m l v * M p.1 l k = ∑ l, M p.1 l k * A p.1 m l v :=
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [s1, s2]
  linear_combination -hc

end ProjectiveTwistorEinsteinGerms.Cards
