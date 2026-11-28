module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_jet_trunc_eq_of_coeff_sub
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology

private theorem tr2_jetTrunc_eq_of_coeff_sub (clm : T_6_jet_coeff_clm_comp) {ι : Type} [Fintype ι]
    (N : ℕ) {f g : ℂ → ι → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ k ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) k = 0) (c : ι) :
    jetTrunc N (fun ε => f ε c) = jetTrunc N (fun ε => g ε c) := by
  have hfc : AnalyticAt ℂ (fun ε => f ε c) 0 :=
    AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c) (f := f)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).analyticAt _) hf
  have hgc : AnalyticAt ℂ (fun ε => g ε c) 0 :=
    AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c) (f := g)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).analyticAt _) hg
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ampTaylorCoeff (fun ε => f ε c - g ε c) k = 0 := by
    have e := clm (ι → ℂ) ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c)
      (fun ε => f ε - g ε) (hf.sub hg) k
    rw [h k hk', map_zero] at e
    exact e
  have h2 : ampTaylorCoeff (fun ε => f ε c - g ε c) k =
      ampTaylorCoeff (fun ε => f ε c) k - ampTaylorCoeff (fun ε => g ε c) k := by
    unfold ampTaylorCoeff
    rw [iteratedDeriv_fun_sub hfc.contDiffAt hgc.contDiffAt, smul_sub]
  have h3 : ampTaylorCoeff (fun ε => f ε c) k = ampTaylorCoeff (fun ε => g ε c) k := by
    rw [← sub_eq_zero, ← h2]
    exact h1
  rw [h3]

/-- The card `T_6_3_tr2_jet_trunc_eq_of_coeff_sub`. -/
theorem S_6_3_tr2_jet_trunc_eq_of_coeff_sub_v1
    (h1 : T_6_jet_coeff_clm_comp) :
    T_6_3_tr2_jet_trunc_eq_of_coeff_sub := by
  unfold T_6_3_tr2_jet_trunc_eq_of_coeff_sub
  intro ι x_3 N f g hf hg h c
  exact @tr2_jetTrunc_eq_of_coeff_sub h1 ι x_3 N f g hf hg h c

end ProjectiveTwistorEinsteinGerms.Cards
