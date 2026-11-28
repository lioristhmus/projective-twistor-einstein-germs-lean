module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Arr := Fin 2 → Fin 2 → ℂ

private theorem secondChain {S : ℂ → Arr} {f : ℂ → ℂ} {x : ℂ}
    (hS : AnalyticAt ℂ S (f x)) (hf : AnalyticAt ℂ f x) :
    deriv (deriv (S ∘ f)) x =
      (deriv f x)^2 • deriv (deriv S) (f x) + deriv (deriv f) x • deriv S (f x) := by
  have h : deriv (S ∘ f) =ᶠ[𝓝 x] fun t => deriv f t • deriv S (f t) := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt hS.eventually_analyticAt] with t ht hSt
    exact deriv.scomp t hSt.differentiableAt ht.differentiableAt
  rw [h.deriv_eq]
  have H := hf.deriv.differentiableAt.hasDerivAt.fun_smul
    (hS.deriv.differentiableAt.hasDerivAt.scomp x hf.differentiableAt.hasDerivAt)
  simpa only [Pi.smul_apply, Function.comp_apply, smul_smul, pow_two] using H.deriv

private theorem thirdChain {S : ℂ → Arr} {f : ℂ → ℂ} {x : ℂ}
    (hS : AnalyticAt ℂ S (f x)) (hf : AnalyticAt ℂ f x) :
    deriv (deriv (deriv (S ∘ f))) x =
      (deriv f x)^3 • deriv (deriv (deriv S)) (f x) +
      (3 * deriv f x * deriv (deriv f) x) • deriv (deriv S) (f x) +
      deriv (deriv (deriv f)) x • deriv S (f x) := by
  have h : deriv (deriv (S ∘ f)) =ᶠ[𝓝 x] fun t =>
      (deriv f t)^2 • deriv (deriv S) (f t) + deriv (deriv f) t • deriv S (f t) := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt hS.eventually_analyticAt] with t ht hSt
    exact secondChain hSt ht
  rw [h.deriv_eq]
  have H := ((hf.deriv.differentiableAt.hasDerivAt.fun_pow 2).fun_smul
    (hS.deriv.deriv.differentiableAt.hasDerivAt.scomp x hf.differentiableAt.hasDerivAt)).fun_add
    (hf.deriv.deriv.differentiableAt.hasDerivAt.fun_smul
    (hS.deriv.differentiableAt.hasDerivAt.scomp x hf.differentiableAt.hasDerivAt))
  simp only [Function.comp_def] at H
  refine H.deriv.trans ?_
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem algebra (a b c : ℂ) (A B C : Mat) (ha : a ≠ 0) (hA : IsUnit A.det) :
    let P := a • A
    let Q := a^2 • B + b • A
    let T := a^3 • C + (3*a*b) • B + c • A
    (1/2 : ℂ) • (A⁻¹ * C) - (3/4 : ℂ) • ((A⁻¹*B)*(A⁻¹*B)) =
      (a ^ 2)⁻¹ • ((1/2 : ℂ) • (P⁻¹*T) - (3/4 : ℂ) • ((P⁻¹*Q)*(P⁻¹*Q)) -
      ((1/2 : ℂ)*(c/a - (3/2 : ℂ)*(b/a)^2)) • (1 : Mat)) := by
  dsimp only
  let := invertibleOfNonzero ha
  rw [Matrix.inv_smul A a hA, invOf_eq_inv]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.nonsing_inv_mul A hA, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  field_simp
  ring

theorem S_5_3_projective_covariance_v1 : T_5_3_projective_covariance := by
  intro S f u hS hf hp hdet
  dsimp only
  have h1 : matDeriv 1 (S ∘ f) u = deriv f u • matDeriv 1 S (f u) := by
    simpa [matDeriv, iteratedDeriv_one] using deriv.scomp u hS.differentiableAt hf.differentiableAt
  have h2 : matDeriv 2 (S ∘ f) u =
      (deriv f u)^2 • matDeriv 2 S (f u) + iteratedDeriv 2 f u • matDeriv 1 S (f u) := by
    simpa [matDeriv, iteratedDeriv_succ, iteratedDeriv_zero] using secondChain hS hf
  have h3 : matDeriv 3 (S ∘ f) u =
      (deriv f u)^3 • matDeriv 3 S (f u) +
      (3 * deriv f u * iteratedDeriv 2 f u) • matDeriv 2 S (f u) +
      iteratedDeriv 3 f u • matDeriv 1 S (f u) := by
    simpa [matDeriv, iteratedDeriv_succ, iteratedDeriv_zero] using thirdChain hS hf
  constructor
  case left =>
    unfold matrixSchwarzian
    rw [h1, h2, h3]
    exact algebra _ _ _ _ _ _ hp (isUnit_iff_ne_zero.mpr hdet)
  case right =>
    have H := algebra (deriv f u) (iteratedDeriv 2 f u) (iteratedDeriv 3 f u)
      (matDeriv 1 S (f u)) (matDeriv 2 S (f u)) (matDeriv 3 S (f u)) hp
      (isUnit_iff_ne_zero.mpr hdet)
    dsimp only at H
    unfold opticalPotential matrixSchwarzian
    rw [h1, h2, h3, H]
    simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
