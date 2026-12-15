module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology BigOperators ContDiff
open Filter

private theorem jetVal {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}
    {x : E} {f g : E → F} (h : h5JetEq k x f g) : f x = g x := by
  have e := congrArg (fun L : E [×0]→L[ℂ] F => L (fun _ => (0 : E))) (h.2.2 0 (Nat.zero_le _))
  simpa only [iteratedFDeriv_zero_apply] using e

theorem S_h_5_finite_analytic_jets_v1_v1 : T_h_5_finite_analytic_jets_v1 := by
  intro E F G _ _ _ _ _ _ _ _
  refine ⟨fun _ _ _ _ h => jetVal h, ?_, ?_, ?_, ?_⟩
  · intro k x f g hf he
    exact ⟨hf,hf.congr he,fun j _ => (Filter.EventuallyEq.iteratedFDeriv ℂ he j).eq_of_nhds⟩
  · intro k x v f g h
    let L := ContinuousLinearMap.apply ℂ F v
    refine ⟨(L.analyticAt _).comp h.1.fderiv,(L.analyticAt _).comp h.2.1.fderiv,?_⟩
    intro j hj
    change iteratedFDeriv ℂ j (L ∘ fderiv ℂ f) x =
      iteratedFDeriv ℂ j (L ∘ fderiv ℂ g) x
    rw [L.iteratedFDeriv_comp_left (n := (j : ℕ∞ω)) h.1.fderiv.contDiffAt le_rfl,
      L.iteratedFDeriv_comp_left (n := (j : ℕ∞ω)) h.2.1.fderiv.contDiffAt le_rfl]
    ext m
    have e := congrArg (fun D : E [×(j+1)]→L[ℂ] F => D (Fin.snoc m v))
      (h.2.2 (j+1) (by omega))
    change iteratedFDeriv ℂ j (fun y => fderiv ℂ f y) x m v =
      iteratedFDeriv ℂ j (fun y => fderiv ℂ g y) x m v
    simpa only [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last] using e
  · intro k x f f' g g' hf hg
    have hval := jetVal hf
    have hg' : AnalyticAt ℂ g' (f' x) := hval ▸ hg.2.1
    refine ⟨hg.1.comp hf.1,hg'.comp hf.2.1,?_⟩
    intro j hj
    rw [iteratedFDeriv_comp (n := (j : ℕ∞ω)) hg.1.contDiffAt hf.1.contDiffAt le_rfl,
      iteratedFDeriv_comp (n := (j : ℕ∞ω)) hg'.contDiffAt hf.2.1.contDiffAt le_rfl,
      ← hval]
    unfold FormalMultilinearSeries.taylorComp FormalMultilinearSeries.compAlongOrderedFinpartition
    refine Finset.sum_congr rfl fun c _ => ?_
    change c.compAlongOrderedFinpartition (iteratedFDeriv ℂ c.length g (f x))
      (fun i => iteratedFDeriv ℂ (c.partSize i) f x) =
      c.compAlongOrderedFinpartition (iteratedFDeriv ℂ c.length g' (f x))
        (fun i => iteratedFDeriv ℂ (c.partSize i) f' x)
    rw [hg.2.2 _ (c.length_le.trans hj)]
    congr 1
    funext i
    exact hf.2.2 _ ((c.partSize_le i).trans hj)
  · intro k x f f' g g' hf hg
    refine ⟨hf.1.prod hg.1,hf.2.1.prod hg.2.1,?_⟩
    intro j hj
    rw [iteratedFDeriv_prodMk (n := (j : ℕ∞ω)) hf.1.contDiffAt hg.1.contDiffAt le_rfl,
      iteratedFDeriv_prodMk (n := (j : ℕ∞ω)) hf.2.1.contDiffAt hg.2.1.contDiffAt le_rfl,
      hf.2.2 j hj,hg.2.2 j hj]

end ProjectiveTwistorEinsteinGerms.Cards
end
