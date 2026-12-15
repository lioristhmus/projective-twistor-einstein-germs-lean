module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_liouville_time_poisson_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped BigOperators Topology

private abbrev TimePhase := ℂ × F1PhasePt

private def baseCoord (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def momCoord (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def liouvillePair (x v : F1PhasePt) : ℂ := ∑ i : Fin 3, x.2 i * v.1 i

private def liouvilleTwoForm (u v : F1PhasePt) : ℂ := liouvillePair u v - liouvillePair v u

private theorem liouville_separates {u v : F1PhasePt}
    (h : ∀ w, liouvilleTwoForm u w = liouvilleTwoForm v w) : u = v := by
  apply Prod.ext
  · funext i
    have hi := h (0, Pi.single i 1)
    simpa [liouvilleTwoForm, liouvillePair, Pi.single_apply] using hi
  · funext i
    have hi := h (Pi.single i 1, 0)
    simpa [liouvilleTwoForm, liouvillePair, Pi.single_apply] using hi

private theorem phase_coordSum (L : F1PhasePt →L[ℂ] ℂ) (w : F1PhasePt) :
    L w = ∑ i : Fin 3,
      (w.1 i * L (Pi.single i 1, 0) + w.2 i * L (0, Pi.single i 1)) := by
  let b (i : Fin 3) : F1PhasePt := w.1 i • (Pi.single i 1, 0) + w.2 i • (0, Pi.single i 1)
  have hw : (∑ i : Fin 3, b i) = w := by
    apply Prod.ext
    · funext i
      change baseCoord i (∑ j : Fin 3, b j) = w.1 i
      rw [map_sum]
      simp [b, baseCoord, Pi.single_apply, mul_ite]
    · funext i
      change momCoord i (∑ j : Fin 3, b j) = w.2 i
      rw [map_sum]
      simp [b, momCoord, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change L (w.1 j • (Pi.single j 1, 0) + w.2 j • (0, Pi.single j 1)) = _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem liouville_time_analytic {Φ : TimePhase → F1PhasePt} {x : TimePhase}
    (hΦ : AnalyticAt ℂ Φ x) (v : TimePhase) :
    AnalyticAt ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x := by
  have hv : AnalyticAt ℂ (fun z => fderiv ℂ Φ z v) x :=
    ((ContinuousLinearMap.apply ℂ F1PhasePt v).analyticAt _).comp hΦ.fderiv
  unfold liouvillePair
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    (((momCoord i).analyticAt _).comp hΦ).fun_mul (((baseCoord i).analyticAt _).comp hv)

private theorem liouville_pullback_exterior {Φ : TimePhase → F1PhasePt} {x : TimePhase}
    (hΦ : AnalyticAt ℂ Φ x) (u v : TimePhase) :
    fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x u -
        fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z u)) x v =
      liouvilleTwoForm (fderiv ℂ Φ x u) (fderiv ℂ Φ x v) := by
  let D := fderiv ℂ Φ x
  let D₂ := fderiv ℂ (fderiv ℂ Φ) x
  have hpair (w v : TimePhase) :
      fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x w =
        liouvillePair (D w) (D v) + liouvillePair (Φ x) (D₂ w v) := by
    have hD := hΦ.differentiableAt.hasFDerivAt
    have hv := (ContinuousLinearMap.apply ℂ F1PhasePt v).hasFDerivAt.comp x
      hΦ.fderiv.differentiableAt.hasFDerivAt
    have hterms (i : Fin 3) := ((momCoord i).hasFDerivAt.comp x hD).mul
      ((baseCoord i).hasFDerivAt.comp x hv)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterms i)
    change HasFDerivAt (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) _ x at hsum
    rw [hsum.fderiv, liouvillePair, liouvillePair, ← Finset.sum_add_distrib]
    simp only [sum_apply, _root_.add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Φ x).2 i * (D₂ w v).1 i + (D v).1 i * (D w).2 i =
      (D w).2 i * (D v).1 i + (Φ x).2 i * (D₂ w v).1 i
    ring
  have hs : D₂ u v = D₂ v u :=
    hΦ.contDiffAt.isSymmSndFDerivAt_of_omega u v
  rw [hpair u v, hpair v u, hs, liouvilleTwoForm]
  ring

private theorem liouville_input_deriv (x u : TimePhase) (v : F1PhasePt) :
    fderiv ℂ (fun z : TimePhase => liouvillePair z.2 v) x u = liouvillePair u.2 v := by
  have hterms (i : Fin 3) := (((momCoord i).comp
    (ContinuousLinearMap.snd ℂ ℂ F1PhasePt)).hasFDerivAt (x := x)).mul_const (v.1 i)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterms i)
  change HasFDerivAt (fun z : TimePhase => liouvillePair z.2 v) _ x at hsum
  rw [hsum.fderiv, liouvillePair]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change (∑ i : Fin 3, v.1 i * u.2.2 i) = ∑ i : Fin 3, u.2.2 i * v.1 i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem S_9_7_liouville_time_poisson_v1_v1 : T_9_7_liouville_time_poisson_v1 := by
  intro D Φ hOpen hΦ hExact H
  have hH : AnalyticOnNhd ℂ H D := fun x hx => liouville_time_analytic (hΦ x hx) (1, 0)
  refine ⟨hH, ?_⟩
  intro s q hq i
  let x : TimePhase := (s, q)
  let e : TimePhase := (1, 0)
  let J := ContinuousLinearMap.inr ℂ ℂ F1PhasePt
  let L := (fderiv ℂ Φ x).comp J
  let T := fderiv ℂ Φ x e
  let K := (fderiv ℂ H x).comp J
  let X : F1PhasePt := (fun a => K (0, Pi.single a 1), fun a => -K (Pi.single a 1, 0))
  have hA : AnalyticAt ℂ Φ x := hΦ x hq
  have hExactD (u : TimePhase) (v : F1PhasePt) :
      fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z (0, v))) x u =
        liouvillePair u.2 v := by
    have hEq : (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z (0, v))) =ᶠ[𝓝 x]
        (fun z : TimePhase => liouvillePair z.2 v) :=
      Filter.eventually_of_mem (hOpen.mem_nhds hq) (fun z hz => hExact z hz v)
    rw [hEq.fderiv_eq, liouville_input_deriv]
  have hSymp (u v : F1PhasePt) : liouvilleTwoForm (L u) (L v) = liouvilleTwoForm u v := by
    change liouvilleTwoForm (fderiv ℂ Φ x (0, u)) (fderiv ℂ Φ x (0, v)) = _
    rw [← liouville_pullback_exterior hA (0, u) (0, v), hExactD, hExactD]
    rfl
  have hHam (v : F1PhasePt) : liouvilleTwoForm T (L v) = -K v := by
    change liouvilleTwoForm (fderiv ℂ Φ x e) (fderiv ℂ Φ x (0, v)) = -K v
    rw [← liouville_pullback_exterior hA e (0, v), hExactD e v]
    change liouvillePair 0 v - K v = -K v
    simp [liouvillePair]
  have hCanonical (v : F1PhasePt) : liouvilleTwoForm X v = -K v := by
    rw [phase_coordSum K v, liouvilleTwoForm, liouvillePair, liouvillePair,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change -(K (Pi.single j 1, 0)) * v.1 j - v.2 j * K (0, Pi.single j 1) = _
    ring
  have hInj : Function.Injective L := by
    intro u v huv
    apply liouville_separates
    intro w
    rw [← hSymp u w, ← hSymp v w, huv]
  have hSurj : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hInj
  have hTime : T = L X := by
    apply liouville_separates
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    rw [hHam, hSymp, hCanonical]
  have hS : HasFDerivAt (fun w : F1PhasePt => (s, w)) J q := by
    exact (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
  have hSpace := hA.differentiableAt.hasFDerivAt.comp q hS
  have hEnergy := (hH x hq).differentiableAt.hasFDerivAt.comp q hS
  change HasFDerivAt (fun w => H (s, w)) K q at hEnergy
  have ht : HasDerivAt (fun t : ℂ => (t, q)) e s := by
    exact ((hasFDerivAt_id s).prodMk (hasFDerivAt_const q s)).hasDerivAt
  have hFlow := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt s ht
  have hCoord (C : F1PhasePt →L[ℂ] ℂ) :
      HasDerivAt (fun τ => C (Φ (τ, q)))
        (f1Poisson (fun w => H (s, w)) (fun w => C (Φ (s, w))) q) s := by
    have hd := C.hasFDerivAt.comp_hasDerivAt s hFlow
    have hSpatial := C.hasFDerivAt.comp q hSpace
    change HasFDerivAt (fun w => C (Φ (s, w))) (C.comp L) q at hSpatial
    have heq : f1Poisson (fun w => H (s, w)) (fun w => C (Φ (s, w))) q = C T := by
      rw [hTime, show C (L X) = (C.comp L) X by rfl, phase_coordSum (C.comp L) X]
      unfold f1Poisson f1DP f1DY
      rw [hEnergy.fderiv, hSpatial.fderiv]
      refine Finset.sum_congr rfl fun j _ => ?_
      change K (0, Pi.single j 1) * C (L (Pi.single j 1, 0)) -
        K (Pi.single j 1, 0) * C (L (0, Pi.single j 1)) = _
      simp only [X, ContinuousLinearMap.comp_apply, sub_eq_add_neg, neg_mul]
    rw [heq]
    exact hd
  exact ⟨hCoord (baseCoord i), hCoord (momCoord i)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
