module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- With `β(p)(u) = α(q p)(dq_p u)`: `β(·)(0, w) ≡ 0` near `(x, z)` (Legendre), so its derivative
in the direction `(v, w₀)` vanishes; with `dq(v, w₀) = 0` and the symmetry of `d²q`, the
derivative of `β(·)(v, w₀)` in the direction `(0, w)` vanishes too. Near `z` the Kodaira
function equals `β(x, ·)(v, w₀)` (by linearity of `dq` and Legendre). -/
theorem S_4_3_kodaira_jet_v1 : T_4_3_kodaira_jet := by
  intro q α x z v w₀ hq hα hleg hker
  have hsym : IsSymmSndFDerivAt ℂ q (x, z) := hq.isSymmSndFDerivAt (by simp)
  have hqd : ∀ᶠ p in nhds (x, z), DifferentiableAt ℂ q p :=
    (hq.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hDq : DifferentiableAt ℂ (fderiv ℂ q) (x, z) :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hq0 : DifferentiableAt ℂ q (x, z) := hqd.self_of_nhds
  have hαq : HasFDerivAt (fun p => α (q p))
      ((fderiv ℂ α (q (x, z))).comp (fderiv ℂ q (x, z))) (x, z) :=
    hα.hasFDerivAt.comp (x, z) hq0.hasFDerivAt
  have hBd : ∀ u : MPt × (ℂ × ℂ), HasFDerivAt (fun p => α (q p) (fderiv ℂ q p u))
      ((α (q (x, z))).comp ((fderiv ℂ q (x, z)).comp 0 +
          (fderiv ℂ (fderiv ℂ q) (x, z)).flip u) +
        ((fderiv ℂ α (q (x, z))).comp (fderiv ℂ q (x, z))).flip (fderiv ℂ q (x, z) u)) (x, z) :=
    fun u => hαq.clm_apply (hDq.hasFDerivAt.clm_apply (hasFDerivAt_const u (x, z)))
  have hB : ∀ u h : MPt × (ℂ × ℂ), fderiv ℂ (fun p => α (q p) (fderiv ℂ q p u)) (x, z) h =
      α (q (x, z)) (fderiv ℂ (fderiv ℂ q) (x, z) h u) +
        fderiv ℂ α (q (x, z)) (fderiv ℂ q (x, z) h) (fderiv ℂ q (x, z) u) := by
    intro u h
    rw [(hBd u).fderiv]
    simp
  have hg0 : ∀ w h, fderiv ℂ (fun p => α (q p) (fderiv ℂ q p (0, w))) (x, z) h = 0 := by
    intro w h
    have e : (fun p => α (q p) (fderiv ℂ q p (0, w))) =ᶠ[nhds (x, z)] fun _ => (0 : ℂ) :=
      hleg.mono fun p hp => hp w
    rw [e.fderiv_eq]
    simp
  have hcross : ∀ w, α (q (x, z)) (fderiv ℂ (fderiv ℂ q) (x, z) (v, w₀) (0, w)) = 0 := by
    intro w
    simpa [hB, hker] using hg0 w (v, w₀)
  have hf' : ∀ w, fderiv ℂ (fun p => α (q p) (fderiv ℂ q p (v, w₀))) (x, z) (0, w) = 0 := by
    intro w
    rw [hB, hsym (0, w) (v, w₀), hcross w, hker, map_zero, add_zero]
  have hpair : Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  have hσeq : (fun z' => α (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x v)) =ᶠ[nhds z]
      fun z' => α (q (x, z')) (fderiv ℂ q (x, z') (v, w₀)) := by
    filter_upwards [hpair.eventually hqd, hpair.eventually hleg] with z' hd hl
    have h3 : HasFDerivAt (fun x' => q (x', z'))
        ((fderiv ℂ q (x, z')).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z')
    have hc : fderiv ℂ (fun x' => q (x', z')) x v = fderiv ℂ q (x, z') (v, 0) := by
      rw [h3.fderiv]
      rfl
    have hlin : fderiv ℂ q (x, z') (v, w₀) =
        fderiv ℂ q (x, z') (v, 0) + fderiv ℂ q (x, z') (0, w₀) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hc, hlin, map_add, hl w₀, add_zero]
  have hdB : DifferentiableAt ℂ (fun p => α (q p) (fderiv ℂ q p (v, w₀))) (x, z) :=
    (hBd (v, w₀)).differentiableAt
  have hfz : HasFDerivAt (fun z' => α (q (x, z')) (fderiv ℂ q (x, z') (v, w₀)))
      ((fderiv ℂ (fun p => α (q p) (fderiv ℂ q p (v, w₀))) (x, z)).comp
        (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) z :=
    hdB.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  refine ⟨?_, fun w => ?_⟩
  · have h0 : α (q (x, z)) (fderiv ℂ (fun x' => q (x', z)) x v) =
        α (q (x, z)) (fderiv ℂ q (x, z) (v, w₀)) := hσeq.self_of_nhds
    rw [h0, hker, map_zero]
  · rw [hσeq.fderiv_eq, hfz.fderiv]
    exact hf' w

end ProjectiveTwistorEinsteinGerms.Cards
