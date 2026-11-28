module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_canonical_transverse_hit_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude Filter FixedTangent PlaneWaves
open scoped Topology

/-- A simple transverse derivative makes the time an analytic function of amplitude
and transverse position on the local branch. -/
private theorem transverseTimeReadout (G : ℂ × ℂ → ℂ) (t₀ : ℂ)
    (hG : AnalyticAt ℂ G (0, t₀))
    (hTrans : deriv (fun t => G (0, t)) t₀ ≠ 0) :
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (0, G (0, t₀)) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), t₀), R (p.1, G p) = p.2 := by
  let l := fderiv ℂ G (0, t₀)
  let M := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod l
  have htime := hG.differentiableAt.hasFDerivAt.comp_hasDerivAt t₀
    ((hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) t₀).hasDerivAt)
  have hk : l (0, 1) ≠ 0 := htime.deriv ▸ hTrans
  have hz (s : ℂ) (hs : l (0, s) = 0) : s = 0 := by
    have he : ((0, s) : ℂ × ℂ) = s • ((0, 1) : ℂ × ℂ) := by simp
    rw [he, map_smul, smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_right hk
  have hinj : Function.Injective M := by
    intro u v huv
    have hzero : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have ha : (u - v).1 = 0 := congrArg Prod.fst hzero
    have hb : l (0, (u - v).2) = 0 := by
      have he : ((0, (u - v).2) : ℂ × ℂ) = u - v := Prod.ext ha.symm rfl
      rw [he]
      exact congrArg Prod.snd hzero
    exact sub_eq_zero.mp (Prod.ext ha (hz _ hb))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.toLinearMap) rfl).mp hinj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  let f := fun p : ℂ × ℂ => (p.1, G p)
  have hf : AnalyticAt ℂ f (0, t₀) := analyticAt_fst.prod hG
  have hd : HasFDerivAt f (el : _ →L[ℂ] _) (0, t₀) := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk hG.differentiableAt.hasFDerivAt
  have hs : HasStrictFDerivAt f (el : _ →L[ℂ] _) (0, t₀) :=
    hd.fderiv ▸ hf.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph f
  have hsrc : (0, t₀) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hinv : AnalyticAt ℂ e.symm (e (0, t₀)) := by
    apply e.analyticAt_symm (e.map_source hsrc) (i := el) <;> rw [e.left_inv hsrc]
    · exact hf
    · exact hd.fderiv
  refine ⟨fun p => (e.symm p).2, analyticAt_snd.comp hinv, ?_⟩
  filter_upwards [e.open_source.mem_nhds hsrc] with p hp
  exact congrArg Prod.snd (e.left_inv hp)

private theorem transverseTruncCongr (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  have hc (k : ℕ) : ampTaylorCoeff f k = ampTaylorCoeff g k :=
    congrArg (fun v : ℂ => ((k.factorial : ℂ))⁻¹ • v) (h.iteratedDeriv_eq k)
  unfold jetTrunc jetTruncPoly
  simp_rw [hc]

private def transverseUnitTime (F : ℂ × ℂ → ℂ) : ℂ × (Unit → ℂ) → ℂ :=
  fun p => F (p.1, p.2 ())

private theorem transverseUnitAnalytic (F : ℂ × ℂ → ℂ) (u : Unit → ℂ)
    (h : AnalyticAt ℂ F (0, u ())) : AnalyticAt ℂ (transverseUnitTime F) (0, u) := by
  let pr : (ℂ × (Unit → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).comp
      (ContinuousLinearMap.snd ℂ ℂ (Unit → ℂ))
  exact h.comp (f := fun p : ℂ × (Unit → ℂ) => (p.1, pr p))
    (analyticAt_fst.prod (pr.analyticAt (0, u)))

private theorem transversePolynomialAnalytic (p : Polynomial ℂ) :
    AnalyticAt ℂ (fun ε => p.eval ε) 0 := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.fun_add hq
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact analyticAt_const.fun_mul (analyticAt_id.pow (n + 1))

/-- Reduce the actual finite root equation, then read its time with the local
analytic inverse of the transverse coordinate. -/
theorem S_6_3_canonical_transverse_hit_jet_v1
    (compLift : T_6_jet_multivariate_comp_lift)
    (compInner : T_6_jet_multivariate_comp_inner)
    (truncLift : T_6_jet_trunc_lift) (ringHom : T_6_jet_trunc_ring_hom) :
    T_6_3_canonical_transverse_hit_jet := by
  intro N c γ γN τ τN ν G hγ hTrans hτ hτZero hResidue hCoeffs hFiniteRoot
  let Z : ℂ → ℂ := jetLift N τN
  let V : ℂ → ℂ := fun ε => G (ε, Z ε)
  let coord : Point →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) ν
  have hG : AnalyticAt ℂ G (0, τ 0) := (coord.analyticAt (γ (0, τ 0))).comp hγ
  have hZ : AnalyticAt ℂ Z 0 :=
    transversePolynomialAnalytic (coefficientPolynomial N τN)
  have hZjet : jetTrunc N Z = τN := truncLift N τN
  have hZ0 : Z 0 = τ 0 := by
    calc
      Z 0 = residue N (AdjoinRoot.mk (vanishingPolynomial N) (coefficientPolynomial N τN)) :=
        (residue_mk _ _).symm
      _ = residue N τN := congrArg (residue N) (coefficientPolynomial_represents N τN)
      _ = τ 0 := hResidue
  have hGZ : AnalyticAt ℂ G (0, Z 0) := by
    rw [hZ0]
    exact hG
  have hZT : Tendsto Z (𝓝 (0 : ℂ)) (𝓝 (τ 0)) := hZ0 ▸ hZ.continuousAt.tendsto
  have hVjet : jetTrunc N V = 0 := by
    let U : ℂ → Unit → ℂ := fun ε _ => Z ε
    have hU : AnalyticAt ℂ U 0 := analyticAt_pi_iff.mpr (fun _ => hZ)
    have hGU : AnalyticAt ℂ (transverseUnitTime G) (0, U 0) :=
      transverseUnitAnalytic G (U 0) hGZ
    have hm := compLift Unit N (transverseUnitTime G) U hU hGU
    change jetTrunc N V = jetTrunc N (fun ε =>
      jetLift N (jetTrunc N (fun δ => G (δ, jetLift N (jetTrunc N Z) ε))) ε) at hm
    rw [hZjet] at hm
    calc
      jetTrunc N V = jetTrunc N (fun ε => jetLift N (jetTrunc N (fun δ => G (δ, Z ε))) ε) := hm
      _ = jetTrunc N (fun ε => jetLift N (γN (Z ε) ν) ε) := by
        apply transverseTruncCongr
        filter_upwards [hZT.eventually hCoeffs] with ε hε
        rw [hε]
      _ = 0 := hFiniteRoot
  have hV : AnalyticAt ℂ V 0 := hGZ.comp (f := fun ε => (ε, Z ε))
    (analyticAt_id.prod hZ)
  obtain ⟨R, hR, hRead⟩ := transverseTimeReadout G (τ 0) hG hTrans
  have hc0 : G (0, τ 0) = 0 := hτZero.self_of_nhds
  rw [hc0] at hR
  have hτRead : (fun ε => R (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] τ := by
    have hτT : Tendsto (fun ε => (ε, τ ε)) (𝓝 0) (𝓝 ((0 : ℂ), τ 0)) :=
      tendsto_id.prodMk_nhds hτ.continuousAt.tendsto
    filter_upwards [hτT.eventually hRead, hτZero] with ε he hz
    change R (ε, G (ε, τ ε)) = τ ε at he
    simpa only [hz] using he
  have hZRead : (fun ε => R (ε, V ε)) =ᶠ[𝓝 (0 : ℂ)] Z := by
    have hZPair : Tendsto (fun ε => (ε, Z ε)) (𝓝 0) (𝓝 ((0 : ℂ), τ 0)) :=
      tendsto_id.prodMk_nhds hZT
    exact hZPair.eventually hRead
  let U₀ : ℂ → Unit → ℂ := fun _ _ => 0
  let UV : ℂ → Unit → ℂ := fun ε _ => V ε
  have hRunit : AnalyticAt ℂ (transverseUnitTime R) (0, U₀ 0) :=
    transverseUnitAnalytic R (U₀ 0) hR
  have hUV : AnalyticAt ℂ UV 0 := analyticAt_pi_iff.mpr (fun _ => hV)
  have hZero : jetTrunc N (fun _ => (0 : ℂ)) = 0 := by
    simpa only [map_zero] using (ringHom N (fun _ => 0) (fun _ => 0)
      analyticAt_const analyticAt_const).2.2 (0 : ℂ)
  have hUjet : jetTruncVec N U₀ = jetTruncVec N UV := by
    funext i
    exact hZero.trans hVjet.symm
  have hRjet : jetTrunc N (fun ε => R (ε, 0)) = jetTrunc N (fun ε => R (ε, V ε)) :=
    compInner Unit N (transverseUnitTime R) U₀ UV analyticAt_const hUV hRunit hUjet
  exact (transverseTruncCongr N hτRead).symm.trans
    (hRjet.trans ((transverseTruncCongr N hZRead).trans hZjet))

end ProjectiveTwistorEinsteinGerms.Cards
