module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_inverse_poisson_equation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_inverse_pullback_velocity_sign_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped BigOperators Topology

private def vertexBasisY (j : Fin 3) : F1PhasePt := (Pi.single j 1,0)
private def vertexBasisP (j : Fin 3) : F1PhasePt := (0,Pi.single j 1)

private theorem inverseVertexBasisEval (D : ℂ × F1PhasePt →L[ℂ] ℂ) (w : F1PhasePt) :
    D (0,w) = ∑ r : Fin 3, (w.1 r * D (0,vertexBasisY r) + w.2 r * D (0,vertexBasisP r)) := by
  have hb : (0,w) = ∑ r : Fin 3,
      (w.1 r • ((0,vertexBasisY r) : ℂ × F1PhasePt) +
        w.2 r • ((0,vertexBasisP r) : ℂ × F1PhasePt)) := by
    ext
    · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Prod.fst_sum, Prod.fst_add, Prod.smul_fst,
        vertexBasisY, vertexBasisP, smul_zero, add_zero, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, vertexBasisY, vertexBasisP,
        smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hb,map_sum]
  simp only [map_add,map_smul,smul_eq_mul]

private theorem inverseVertexPoisson (H A : ℂ × F1PhasePt → ℂ) (x : ℂ × F1PhasePt)
    (hH : DifferentiableAt ℂ H x) (hA : DifferentiableAt ℂ A x) :
    let D := fderiv ℂ H x
    let X : F1PhasePt := ((fun r => D (0,vertexBasisP r)),(fun r => -D (0,vertexBasisY r)))
    f1Poisson (fun w => -H (x.1,w)) (fun w => A (x.1,w)) x.2 = -fderiv ℂ A x (0,X) := by
  intro D X
  have hIncl : HasFDerivAt (fun w : F1PhasePt => (x.1,w))
      (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hF (F : ℂ × F1PhasePt → ℂ) (hF : DifferentiableAt ℂ F x) (w : F1PhasePt) :
      fderiv ℂ (fun u => F (x.1,u)) x.2 w = fderiv ℂ F x (0,w) :=
    congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) (hF.hasFDerivAt.comp x.2 hIncl).fderiv
  have hN (w : F1PhasePt) :
      fderiv ℂ (fun u => -H (x.1,u)) x.2 w = -fderiv ℂ H x (0,w) :=
    congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) ((hH.hasFDerivAt.comp x.2 hIncl).neg.fderiv)
  rw [inverseVertexBasisEval]
  unfold f1Poisson f1DP f1DY
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  change fderiv ℂ (fun w => -H (x.1,w)) x.2 (vertexBasisP r) *
      fderiv ℂ (fun w => A (x.1,w)) x.2 (vertexBasisY r) -
    fderiv ℂ (fun w => -H (x.1,w)) x.2 (vertexBasisY r) *
      fderiv ℂ (fun w => A (x.1,w)) x.2 (vertexBasisP r) = _
  rw [hN,hN,hF A hA,hF A hA]
  dsimp only [X,D]
  ring

set_option maxHeartbeats 1000000 in
theorem S_9_7_finite_vertex_inverse_poisson_equation_v1_v1
    (hSign : T_9_7_inverse_pullback_velocity_sign_v1)
    (hComp : T_6_jet_multivariate_comp_outer) (hCoeff : T_6_jet_coeff_trunc_formula)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_finite_vertex_inverse_poisson_equation_v1 := by
  intro N Φ I H P q V X A hΦ₀ hI₀ hΦ hI hH hP hIL hIR hLaw
  let W := fun ε => I (ε,q)
  let path := fun ε : ℂ => (ε,W ε)
  have hW : AnalyticAt ℂ W 0 := hI.comp (f := fun ε : ℂ => (ε,q)) (analyticAt_id.prod analyticAt_const)
  have hPath : AnalyticAt ℂ path 0 := analyticAt_id.prod hW
  have hW₀ : W 0 = q := hI₀
  have hPath₀ : path 0 = (0,q) := Prod.ext rfl hW₀
  have hSlice : AnalyticAt ℂ (fun ε : ℂ => (ε,q)) 0 := analyticAt_id.prod analyticAt_const
  have hImage : (fun x : ℂ × F1PhasePt => (x.1,Φ x)) (0,q) = (0,q) :=
    Prod.ext rfl hΦ₀
  obtain ⟨hAa,hD⟩ := hSign Φ I q P hΦ (by rw [hImage]; exact hI) hP hIL
  have hA : AnalyticAt ℂ A (0,q) := by
    simpa only [hImage] using hAa
  refine ⟨hA,congrArg P hI₀,?_⟩
  have hR : ∀ᶠ ε in 𝓝 (0 : ℂ), Φ (ε,W ε) = q :=
    hSlice.continuousAt.eventually hIR
  have hSD : ∀ᶠ ε in 𝓝 (0 : ℂ),
      fderiv ℂ A (ε,q) (1,0) = -fderiv ℂ A (ε,q) (0,V (ε,W ε)) := by
    have hDP := hPath.continuousAt.tendsto.eventually (by
      rw [hPath₀]
      exact hD)
    filter_upwards [hDP,hR] with ε hd he
    change fderiv ℂ A (ε,Φ (ε,W ε)) (1,0) =
      -fderiv ℂ A (ε,Φ (ε,W ε)) (0,V (ε,W ε)) at hd
    simpa only [he] using hd
  let Vscaled := fun ε => ε • V (ε,W ε)
  let Xscaled := fun ε => ε • X (ε,q)
  have hV : AnalyticAt ℂ V (0,q) :=
    ((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp hΦ.fderiv
  have hX : AnalyticAt ℂ X (0,q) := by
    apply AnalyticAt.prod
    · exact AnalyticAt.pi fun i =>
        ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),vertexBasisP i)).analyticAt _).comp hH.fderiv
    · exact AnalyticAt.pi fun i =>
        (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),vertexBasisY i)).analyticAt _).comp hH.fderiv).neg
  have hSame (r : Fin 3) :
      jetTrunc N (fun ε => (Vscaled ε).1 r) = jetTrunc N (fun ε => (Xscaled ε).1 r) ∧
      jetTrunc N (fun ε => (Vscaled ε).2 r) = jetTrunc N (fun ε => (Xscaled ε).2 r) := by
    let C := fun w : ℂ × F1PhasePt => (w.1,Φ w)
    have hCX : AnalyticAt ℂ (X ∘ C) (0,q) :=
      hX.comp_of_eq (analyticAt_fst.prod hΦ) (Prod.ext rfl hΦ₀)
    let py : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    let pp : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have hMove (pr : F1PhasePt →L[ℂ] ℂ)
        (hField : ∀ᶠ w in 𝓝 q,
          jetTrunc N (fun ε => ε * pr (V (ε,w))) =
            jetTrunc N (fun ε => ε * pr (X (ε,Φ (ε,w))))) :
        jetTrunc N (fun ε => ε * pr (V (ε,W ε))) =
          jetTrunc N (fun ε => ε * pr (X (ε,q))) := by
      have hh := hComp F1PhasePt N (fun x => x.1 * pr (V x))
        (fun x => x.1 * pr (X (C x))) W hW
        (by rw [hW₀]; exact analyticAt_fst.fun_mul ((pr.analyticAt _).comp hV))
        (by rw [hW₀]; exact analyticAt_fst.fun_mul ((pr.analyticAt _).comp hCX))
        (by rw [hW₀]; filter_upwards [hField] with w hw
            intro n hn
            have h := congrArg (fun J => jetCoeff N J n) hw
            change jetCoeff N (jetTrunc N (fun ε => ε * pr (V (ε,w)))) n =
              jetCoeff N (jetTrunc N (fun ε => ε * pr (X (ε,Φ (ε,w))))) n at h
            rw [hCoeff N _ n,hCoeff N _ n,ite_eq_left hn,ite_eq_left hn] at h
            exact h)
      refine hh.trans (hCal.1.2.1 N ?_)
      filter_upwards [hR] with ε hq'
      change ε * pr (X (ε,Φ (ε,W ε))) = ε * pr (X (ε,q))
      rw [hq']
    exact ⟨hMove py (hLaw.mono fun _ hw => (hw r).1),
      hMove pp (hLaw.mono fun _ hw => (hw r).2)⟩
  have hScale (ε : ℂ) (v : F1PhasePt) :
      ((0,ε • v) : ℂ × F1PhasePt) = ε • ((0,v) : ℂ × F1PhasePt) :=
    Prod.ext (smul_zero ε).symm rfl
  have hD₁ :
      (fun ε => ε * deriv (fun a => A (a,q)) ε) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -fderiv ℂ A (ε,q) (0,Vscaled ε) := by
    filter_upwards [hSD, hSlice.continuousAt.eventually hA.eventually_analyticAt] with ε he ha
    have hL : HasDerivAt (fun a : ℂ => (a,q)) ((1 : ℂ),(0 : F1PhasePt)) ε :=
      (hasDerivAt_id ε).prodMk (hasDerivAt_const ε q)
    have hAna : AnalyticAt ℂ A (ε,q) := ha
    have hDer : HasFDerivAt A (fderiv ℂ A (ε,q)) (ε,q) := hAna.differentiableAt.hasFDerivAt
    have hAt : HasDerivAt (A ∘ fun a : ℂ => (a,q)) (fderiv ℂ A (ε,q) (1,0)) ε :=
      hDer.comp_hasDerivAt ε hL
    have hTime : deriv (fun a => A (a,q)) ε = fderiv ℂ A (ε,q) (1,0) := hAt.deriv
    rw [hTime, he]
    change ε * -fderiv ℂ A (ε,q) (0,V (ε,W ε)) =
      -fderiv ℂ A (ε,q) (0,ε • V (ε,W ε))
    rw [hScale, map_smul, smul_eq_mul, mul_neg]
  have hD₂ :
      (fun ε => -fderiv ℂ A (ε,q) (0,Xscaled ε)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ε * f1Poisson (fun w => -H (ε,w)) (fun w => A (ε,w)) q := by
    filter_upwards [hSlice.continuousAt.eventually hA.eventually_analyticAt,
      hSlice.continuousAt.eventually hH.eventually_analyticAt] with ε ha hh
    rw [inverseVertexPoisson H A (ε,q) hh.differentiableAt ha.differentiableAt]
    change -fderiv ℂ A (ε,q) (0,ε • X (ε,q)) =
      ε * -fderiv ℂ A (ε,q) (0,X (ε,q))
    rw [hScale, map_smul, smul_eq_mul, mul_neg]
  have hVs : AnalyticAt ℂ Vscaled 0 := analyticAt_id.smul (hV.comp_of_eq hPath hPath₀)
  have hXs : AnalyticAt ℂ Xscaled 0 := analyticAt_id.smul (hX.comp (f := fun ε : ℂ => (ε,q)) hSlice)
  let D := fun ε : ℂ => fderiv ℂ A (ε,q)
  have hDA : AnalyticAt ℂ D 0 := hA.fderiv.comp (f := fun ε : ℂ => (ε,q)) hSlice
  let y (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  let p (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hDy (r : Fin 3) : AnalyticAt ℂ (fun ε => D ε (0,vertexBasisY r)) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),vertexBasisY r)).analyticAt _).comp hDA
  have hDp (r : Fin 3) : AnalyticAt ℂ (fun ε => D ε (0,vertexBasisP r)) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),vertexBasisP r)).analyticAt _).comp hDA
  let s := fun (Y : ℂ → F1PhasePt) (r : Fin 3) ε =>
    (Y ε).1 r * D ε (0,vertexBasisY r) + (Y ε).2 r * D ε (0,vertexBasisP r)
  have hFun (Y : ℂ → F1PhasePt) :
      (fun ε => fderiv ℂ A (ε,q) (0,Y ε)) = fun ε => ∑ r : Fin 3, s Y r ε :=
    funext fun ε => inverseVertexBasisEval (D ε) (Y ε)
  obtain ⟨_,hCong,_,_,_,hAdd,hMul,hNeg,_,hSum,_⟩ := hCal.1
  have hFirst (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0) (r : Fin 3) :
      AnalyticAt ℂ (fun ε => (Y ε).1 r * D ε (0,vertexBasisY r)) 0 :=
    (((y r).analyticAt _).comp hY).fun_mul (hDy r)
  have hSecond (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0) (r : Fin 3) :
      AnalyticAt ℂ (fun ε => (Y ε).2 r * D ε (0,vertexBasisP r)) 0 :=
    (((p r).analyticAt _).comp hY).fun_mul (hDp r)
  have hS (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0) (r : Fin 3) : AnalyticAt ℂ (s Y r) 0 :=
    (hFirst Y hY r).fun_add (hSecond Y hY r)
  have hAneg (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0) :
      AnalyticAt ℂ (fun ε => fderiv ℂ A (ε,q) (0,Y ε)) 0 := by
    rw [hFun Y]
    exact Finset.analyticAt_fun_sum Finset.univ fun r _ => hS Y hY r
  have hLink :
      jetTrunc N (fun ε => fderiv ℂ A (ε,q) (0,Vscaled ε)) =
        jetTrunc N (fun ε => fderiv ℂ A (ε,q) (0,Xscaled ε)) := by
    rw [hFun Vscaled, hFun Xscaled, hSum N Finset.univ _ (fun r _ => hS Vscaled hVs r),
      hSum N Finset.univ _ (fun r _ => hS Xscaled hXs r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold s
    rw [hAdd N (hFirst Vscaled hVs r) (hSecond Vscaled hVs r),
      hAdd N (hFirst Xscaled hXs r) (hSecond Xscaled hXs r)]
    exact congrArg₂ (· + ·)
      ((hMul N (((y r).analyticAt _).comp hVs) (hDy r)).trans
        ((congrArg (· * jetTrunc N (fun ε => D ε (0,vertexBasisY r))) (hSame r).1).trans
          (hMul N (((y r).analyticAt _).comp hXs) (hDy r)).symm))
      ((hMul N (((p r).analyticAt _).comp hVs) (hDp r)).trans
        ((congrArg (· * jetTrunc N (fun ε => D ε (0,vertexBasisP r))) (hSame r).2).trans
          (hMul N (((p r).analyticAt _).comp hXs) (hDp r)).symm))
  exact (hCong N hD₁).trans ((hNeg N (hAneg Vscaled hVs)).trans
    ((congrArg Neg.neg hLink).trans ((hNeg N (hAneg Xscaled hXs)).symm.trans (hCong N hD₂))))

end ProjectiveTwistorEinsteinGerms.Cards

end
