module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_coeff_sub_of_jet_trunc_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr3CoeffsOf (reads : T_6_jet_coeff_trunc_formula) (N : ℕ) {f g : ℂ → ℂ}
    (h : jetTrunc N f = jetTrunc N g) (k : ℕ) (hk : k ≤ N) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  have e := congrArg (fun z => jetCoeff N z k) h
  simp only [reads N f k, reads N g k] at e
  simpa [hk] using e

private theorem tr3_coeff_sub_of_jetTruncVec (clm : T_6_jet_coeff_clm_comp)
    (reads : T_6_jet_coeff_trunc_formula) {ι : Type} [Fintype ι] (N : ℕ) {f g : ℂ → ι → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h : jetTruncVec N f = jetTruncVec N g) :
    ∀ k ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) k = 0 := by
  intro k hk
  funext c
  have hfc : AnalyticAt ℂ (fun ε => f ε c) 0 :=
    AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c) (f := f)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).analyticAt _) hf
  have hgc : AnalyticAt ℂ (fun ε => g ε c) 0 :=
    AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c) (f := g)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).analyticAt _) hg
  have h1 : ampTaylorCoeff (fun ε => f ε c - g ε c) k =
      ampTaylorCoeff (fun ε => f ε - g ε) k c :=
    clm (ι → ℂ) ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c)
      (fun ε => f ε - g ε) (hf.sub hg) k
  have h2 : ampTaylorCoeff (fun ε => f ε c - g ε c) k =
      ampTaylorCoeff (fun ε => f ε c) k - ampTaylorCoeff (fun ε => g ε c) k := by
    unfold ampTaylorCoeff
    rw [iteratedDeriv_fun_sub hfc.contDiffAt hgc.contDiffAt, smul_sub]
  have h3 : ampTaylorCoeff (fun ε => f ε c) k = ampTaylorCoeff (fun ε => g ε c) k :=
    tr3CoeffsOf reads N (congrFun h c) k hk
  rw [← h1, h2, h3, sub_self, Pi.zero_apply]

/-- The card `T_6_3_tr3_coeff_sub_of_jet_trunc_vec`. -/
theorem S_6_3_tr3_coeff_sub_of_jet_trunc_vec_v1
    (h1 : T_6_jet_coeff_clm_comp)
    (h2 : T_6_jet_coeff_trunc_formula) :
    T_6_3_tr3_coeff_sub_of_jet_trunc_vec := by
  unfold T_6_3_tr3_coeff_sub_of_jet_trunc_vec
  intro ι x_4 N f g hf hg h
  exact @tr3_coeff_sub_of_jetTruncVec h1 h2 ι x_4 N f g hf hg h

end ProjectiveTwistorEinsteinGerms.Cards
