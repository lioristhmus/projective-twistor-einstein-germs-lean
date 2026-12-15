module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_2_sky_levi_chain_v1 : T_4_2_sky_levi_chain := by
  intro E _ _ q α z hq hα u v
  have hsym : IsSymmSndFDerivAt ℂ q z := hq.isSymmSndFDerivAt (by simp)
  have hqd : ∀ᶠ p in nhds z, DifferentiableAt ℂ q p :=
    (hq.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hDq : DifferentiableAt ℂ (fderiv ℂ q) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hq0 : DifferentiableAt ℂ q z := hqd.self_of_nhds
  have hαq : HasFDerivAt (fun p => α (q p))
      ((fderiv ℂ α (q z)).comp (fderiv ℂ q z)) z :=
    hα.hasFDerivAt.comp z hq0.hasFDerivAt
  have hBd : ∀ u : E, HasFDerivAt (fun p => α (q p) (fderiv ℂ q p u))
      ((α (q z)).comp ((fderiv ℂ q z).comp 0 +
          (fderiv ℂ (fderiv ℂ q) z).flip u) +
        ((fderiv ℂ α (q z)).comp (fderiv ℂ q z)).flip (fderiv ℂ q z u)) z :=
    fun u => hαq.clm_apply (hDq.hasFDerivAt.clm_apply (hasFDerivAt_const u z))
  have hB : ∀ u h : E, fderiv ℂ (fun p => α (q p) (fderiv ℂ q p u)) z h =
      α (q z) (fderiv ℂ (fderiv ℂ q) z h u) +
        fderiv ℂ α (q z) (fderiv ℂ q z h) (fderiv ℂ q z u) := by
    intro u h
    rw [(hBd u).fderiv]
    simp
  rw [hB, hB, hsym u v]
  unfold formDeriv
  abel
end ProjectiveTwistorEinsteinGerms.Cards
