module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_immersion_adapted_chart
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

set_option maxHeartbeats 85000 in
theorem S_d_1_analytic_immersion_adapted_chart_v1 : T_d_1_analytic_immersion_adapted_chart := by
  intro E F _ _ _ _ _ _ f q hf hi
  let d := fderiv ℂ f q
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl d.range
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _ : CompleteSpace N := FiniteDimensional.complete ℂ N
  let i : (E × N) ≃L[ℂ] F :=
    d.coprodSubtypeLEquivOfIsCompl hN (LinearMap.ker_eq_bot.mpr hi)
  let g (p : E × N) := f p.1 + p.2.val
  let p : E × N := (q, 0)
  have hg : AnalyticAt ℂ g p :=
    (hf.comp_of_eq analyticAt_fst rfl).add (((N.subtypeL).analyticAt p.2).comp analyticAt_snd)
  let d₁ := d.comp (ContinuousLinearMap.fst ℂ E N)
  let d₂ := N.subtypeL.comp (ContinuousLinearMap.snd ℂ E N)
  have h₁ : HasFDerivAt (fun w : E × N => f w.1) d₁ p :=
    (show HasFDerivAt f d q from hf.differentiableAt.hasFDerivAt).comp p hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun w : E × N => w.2.val) d₂ p :=
    (N.subtypeL).hasFDerivAt.comp p hasFDerivAt_snd
  have hsum : HasFDerivAt g (d₁ + d₂) p := h₁.add h₂
  have hd : HasFDerivAt g i.toContinuousLinearMap p := hsum
  have hs : HasStrictFDerivAt g i.toContinuousLinearMap p := hd.fderiv ▸ hg.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph g
  have hnear : ∀ᶠ w in 𝓝 p, AnalyticAt ℂ g w ∧
      fderiv ℂ g w ∈ Set.range (fun u : (E × N) ≃L[ℂ] F => u.toContinuousLinearMap) :=
    hg.eventually_analyticAt.and (hg.fderiv.continuousAt.eventually (hd.fderiv.symm ▸ i.nhds))
  obtain ⟨V, hV, hopen, hp⟩ := mem_nhds_iff.mp hnear
  let e' := e.restrOpen V hopen
  have hread (w : E × N) : e' w = g w := rfl
  have hlocal (w : E × N) (hw : w ∈ e'.source) := hV hw.2
  have hdim : Module.finrank ℂ (E × N) = Module.finrank ℂ E + Module.finrank ℂ N :=
    Module.finrank_prod
  refine ⟨N, e', hdim.symm.trans i.toLinearEquiv.finrank_eq,
    ⟨hs.mem_toOpenPartialHomeomorph_source, hp⟩, hread, fun w hw => (hlocal w hw).1, ?_, ?_⟩
  · intro y hy
    have h := hlocal (e'.symm y) (e'.map_target hy)
    obtain ⟨u, hu⟩ := h.2
    exact e'.analyticAt_symm hy h.1 hu.symm
  · intro y hy
    constructor
    · intro hz
      let w := e'.symm y
      have he : (w.1, (0 : N)) = w := Prod.ext rfl hz.symm
      refine ⟨w.1, he.symm ▸ e'.map_target hy, ?_⟩
      have hzero : e' (w.1, (0 : N)) = f w.1 := (hread (w.1, 0)).trans (add_zero _)
      exact (e'.right_inv hy).symm.trans ((congrArg e' he.symm).trans hzero)
    · rintro ⟨x, hx, rfl⟩
      have he : e' (x, (0 : N)) = f x := (hread (x, 0)).trans (add_zero _)
      exact congrArg Prod.snd ((congrArg e'.symm he).symm.trans (e'.left_inv hx))

end ProjectiveTwistorEinsteinGerms.Cards
