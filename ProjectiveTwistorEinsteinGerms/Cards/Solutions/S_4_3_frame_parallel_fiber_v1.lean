module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_bundle_form_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_frame_parallel_fiber_v1.bf_sum_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : Fin 6 → ℂ) (z : Fin 6 → (Fin 6 → ℂ)) (y : Fin 6 → ℂ) :
    bundleForm H (∑ m, a m • z m) y = ∑ m, a m * bundleForm H (z m) y := by
  simp only [bundleForm, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem S_4_3_frame_parallel_fiber_v1.bf_sum_right (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : Fin 6 → ℂ) (z : Fin 6 → (Fin 6 → ℂ)) (y : Fin 6 → ℂ) :
    bundleForm H y (∑ m, a m • z m) = ∑ m, a m * bundleForm H y (z m) := by
  simp only [bundleForm, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

theorem S_4_3_frame_parallel_fiber_v1 (h₁ : T_4_bundle_form_fderiv) :
    T_4_3_frame_parallel_fiber := by
  intro Hc Ic c e A ιI Hm p v w hc hHc hIc he hHm hι hind hev hcδ heδ
  have hcomp : ∀ (f : MPt → ℂ), DifferentiableAt ℂ f p.1 →
      HasFDerivAt (fun q : MPt × (ℂ × ℂ) => f q.1)
        ((fderiv ℂ f p.1).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) p := by
    intro f hf
    exact hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℂ) (p := p))
  have hdiffM : ∀ i j, DifferentiableAt ℂ (fun q => Hc (c q) i j) p :=
    fun i j => (hHc i j).comp p hc
  have hdc : ∀ i j, fderiv ℂ (fun q => Hc (c q) i j) p (v, w) = 0 := by
    intro i j
    have h := ((hHc i j).hasFDerivAt.comp p hc.hasFDerivAt).fderiv
    change fderiv ℂ ((fun y => Hc y i j) ∘ c) p (v, w) = 0
    rw [h, ContinuousLinearMap.comp_apply, hcδ, map_zero]
  have hp := hev.self_of_nhds
  refine ⟨fun k l => ?_, fun l => ?_⟩
  · have heq : (fun q : MPt × (ℂ × ℂ) => Hm q.1 k l) =ᶠ[𝓝 p]
        fun q => bundleForm (Hc (c q)) (e k q) (e l q) := hev.mono (fun q hq => hq.1 k l)
    have h2 : fderiv ℂ (fun y => Hm y k l) p.1 v =
        fderiv ℂ (fun q : MPt × (ℂ × ℂ) => Hm q.1 k l) p (v, w) := by
      have h := congrArg (fun L : MPt × (ℂ × ℂ) →L[ℂ] ℂ => L (v, w))
        (hcomp (fun y => Hm y k l) (hHm k l)).fderiv
      exact h.symm
    obtain ⟨-, hd⟩ := h₁ (MPt × (ℂ × ℂ)) (fun q => Hc (c q)) (e k) (e l) p hdiffM (he k) (he l)
    rw [h2, heq.fderiv_eq]
    refine (hd (v, w)).trans ?_
    show bundleForm (Matrix.of fun i j => fderiv ℂ (fun q => Hc (c q) i j) p (v, w))
          (e k p) (e l p) +
        bundleForm (Hc (c p)) (fderiv ℂ (e k) p (v, w)) (e l p) +
        bundleForm (Hc (c p)) (e k p) (fderiv ℂ (e l) p (v, w)) = _
    rw [heδ k, heδ l]
    have hzero : (Matrix.of fun i j => fderiv ℂ (fun q => Hc (c q) i j) p (v, w)) = 0 := by
      ext i j
      simp [hdc]
    have hb0 : bundleForm (0 : Matrix (Fin 6) (Fin 6) ℂ) (e k p) (e l p) = 0 := by
      simp [bundleForm]
    rw [hzero, hb0, zero_add, S_4_3_frame_parallel_fiber_v1.bf_sum_left,
      S_4_3_frame_parallel_fiber_v1.bf_sum_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hp.1 m l, hp.1 k m]
    ring
  · have hId : ∀ k, DifferentiableAt ℂ (fun y => ιI y k) p.1 := fun k => differentiableAt_pi.1 hι k
    have hterm : ∀ k, DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => ιI q.1 k • e k q) p :=
      fun k => ((hcomp _ (hId k)).differentiableAt).fun_smul (he k)
    have heq : (fun q => Ic (c q)) =ᶠ[𝓝 p] fun q => ∑ k, ιI q.1 k • e k q :=
      hev.mono (fun q hq => hq.2)
    have hL : fderiv ℂ (fun q => Ic (c q)) p (v, w) = 0 := by
      have h := (hIc.hasFDerivAt.comp p hc.hasFDerivAt).fderiv
      change fderiv ℂ (Ic ∘ c) p (v, w) = 0
      rw [h, ContinuousLinearMap.comp_apply, hcδ, map_zero]
    rw [heq.fderiv_eq, fderiv_fun_sum (fun k _ => hterm k), _root_.sum_apply] at hL
    have hR : ∀ k, fderiv ℂ (fun q : MPt × (ℂ × ℂ) => ιI q.1 k • e k q) p (v, w) =
        fderiv ℂ ιI p.1 v k • e k p + ιI p.1 k • ∑ l, A p.1 l k v • e l p := by
      intro k
      rw [fderiv_fun_smul ((hcomp _ (hId k)).differentiableAt) (he k),
        (hcomp _ (hId k)).fderiv, fderiv_apply hι k]
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, heδ k]
      rw [add_comm]
    simp only [hR] at hL
    have hgroup : (∑ k, (fderiv ℂ ιI p.1 v k • e k p + ιI p.1 k • ∑ l, A p.1 l k v • e l p)) =
        ∑ l, (fderiv ℂ ιI p.1 v l + ∑ k, A p.1 l k v * ιI p.1 k) • e l p := by
      simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by rw [mul_comm]))
    rw [hgroup] at hL
    exact Fintype.linearIndependent_iff.1 hind
      (fun l => fderiv ℂ ιI p.1 v l + ∑ k, A p.1 l k v * ιI p.1 k) hL l

end ProjectiveTwistorEinsteinGerms.Cards
