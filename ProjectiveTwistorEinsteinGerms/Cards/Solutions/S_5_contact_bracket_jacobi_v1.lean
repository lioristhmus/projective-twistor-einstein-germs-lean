module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_field_commutator
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.LinearCombination

/-!
Strategy: antisymmetry is a polynomial identity in first derivatives. For Jacobi, write
`J = α(X_J)` coordinatewise (`g = X_g w⁰ + ϱ X_g w¹ + s X_g ζ`), and expand each
`X_{a,{b,c}} f` with `T_5_contact_field_commutator` (used for `X_a`, `X_{b,c}`
and at nearby points, by locality and linearity of `X_a`) into iterated fields; the cyclic sum
of the twelve terms vanishes.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_contact_bracket_jacobi_v1.pd_coord (j i : Fin 5) (x : P9Pt) :
    p9D j (fun y => y i) x = if i = j then 1 else 0 := by
  show fderiv ℂ (fun y : P9Pt => y i) x (Pi.single j 1) = if i = j then 1 else 0
  rw [(hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
  simp [Pi.single_apply]

theorem S_5_contact_bracket_jacobi_v1.pd_sub (j : Fin 5) (F G : P9Pt → ℂ) (x : P9Pt) (hF : DifferentiableAt ℂ F x)
    (hG : DifferentiableAt ℂ G x) : p9D j (fun y => F y - G y) x = p9D j F x - p9D j G x := by
  show fderiv ℂ (fun y => F y - G y) x (Pi.single j 1) =
    fderiv ℂ F x (Pi.single j 1) - fderiv ℂ G x (Pi.single j 1)
  rw [fderiv_fun_sub hF hG]
  rfl

theorem S_5_contact_bracket_jacobi_v1.an_coord (i : Fin 5) (U : Set P9Pt) : AnalyticOnNhd ℂ (fun x : P9Pt => x i) U :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticOnNhd U

theorem S_5_contact_bracket_jacobi_v1.an_pd (g : P9Pt → ℂ) (i : Fin 5) (U : Set P9Pt) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (p9D i g) U :=
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).comp_analyticOnNhd hg.fderiv

theorem S_5_contact_bracket_jacobi_v1.an_X (g F : P9Pt → ℂ) (U : Set P9Pt) (ag : AnalyticOnNhd ℂ g U)
    (aF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (p9ContactField g F) U := by
  have A := fun i => S_5_contact_bracket_jacobi_v1.an_pd g i U ag
  have B := fun i => S_5_contact_bracket_jacobi_v1.an_pd F i U aF
  have c2 := S_5_contact_bracket_jacobi_v1.an_coord 2 U
  have c3 := S_5_contact_bracket_jacobi_v1.an_coord 3 U
  exact ((((((ag.fun_sub (c2.mul (A 2))).fun_sub (c3.mul (A 3))).mul (B 0)).fun_add
    ((A 2).mul (B 1))).fun_add ((A 3).mul (B 4))).fun_add
    (((c2.mul (A 0)).fun_sub (A 1)).mul (B 2))).fun_add
    (((c3.mul (A 0)).fun_sub (A 4)).mul (B 3))

theorem S_5_contact_bracket_jacobi_v1.an_B (g F : P9Pt → ℂ) (U : Set P9Pt) (ag : AnalyticOnNhd ℂ g U)
    (aF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (p9Bracket g F) U :=
  (S_5_contact_bracket_jacobi_v1.an_X g F U ag aF).fun_sub ((S_5_contact_bracket_jacobi_v1.an_pd g 0 U ag).mul aF)

theorem S_5_contact_bracket_jacobi_v1.loc (h G1 G2 : P9Pt → ℂ) (U : Set P9Pt) (hU : IsOpen U) (he : Set.EqOn G1 G2 U)
    (x : P9Pt) (hx : x ∈ U) : p9ContactField h G1 x = p9ContactField h G2 x := by
  have e : ∀ m, p9D m G1 x = p9D m G2 x := fun m => by
    show fderiv ℂ G1 x (Pi.single m 1) = fderiv ℂ G2 x (Pi.single m 1)
    rw [(he.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
  simp only [p9ContactField, e]

theorem S_5_contact_bracket_jacobi_v1.lin_sub (h F1 F2 : P9Pt → ℂ) (x : P9Pt) (h1 : DifferentiableAt ℂ F1 x)
    (h2 : DifferentiableAt ℂ F2 x) :
    p9ContactField h (fun y => F1 y - F2 y) x = p9ContactField h F1 x - p9ContactField h F2 x := by
  simp only [p9ContactField, fun j => S_5_contact_bracket_jacobi_v1.pd_sub j F1 F2 x h1 h2]
  ring

theorem S_5_contact_bracket_jacobi_v1.ident (g : P9Pt → ℂ) (y : P9Pt) :
    g y = p9ContactField g (fun z => z 0) y + y 2 * p9ContactField g (fun z => z 1) y + y 3 * p9ContactField g (fun z => z 4) y := by
  unfold p9ContactField
  simp +decide only [S_5_contact_bracket_jacobi_v1.pd_coord, ↓reduceIte]
  ring

theorem S_5_contact_bracket_jacobi_v1.expand (hcom : T_5_contact_field_commutator) (U : Set P9Pt) (hU : IsOpen U)
    (a b c f : P9Pt → ℂ) (aa : AnalyticOnNhd ℂ a U) (ab : AnalyticOnNhd ℂ b U)
    (ac : AnalyticOnNhd ℂ c U) (af : AnalyticOnNhd ℂ f U) (x : P9Pt) (hx : x ∈ U) :
    p9ContactField (p9Bracket a (p9Bracket b c)) f x =
      p9ContactField a (p9ContactField b (p9ContactField c f)) x - p9ContactField a (p9ContactField c (p9ContactField b f)) x -
        p9ContactField b (p9ContactField c (p9ContactField a f)) x + p9ContactField c (p9ContactField b (p9ContactField a f)) x := by
  unfold T_5_contact_field_commutator at hcom
  have abc := S_5_contact_bracket_jacobi_v1.an_B b c U ab ac
  have h1 := hcom U hU a (p9Bracket b c) f aa abc af x hx
  have h2 := S_5_contact_bracket_jacobi_v1.loc a (p9ContactField (p9Bracket b c) f)
    (fun y => p9ContactField b (p9ContactField c f) y - p9ContactField c (p9ContactField b f) y) U hU
    (fun y hy => (hcom U hU b c f ab ac af y hy).symm) x hx
  have d1 : DifferentiableAt ℂ (p9ContactField b (p9ContactField c f)) x :=
    (S_5_contact_bracket_jacobi_v1.an_X b _ U ab (S_5_contact_bracket_jacobi_v1.an_X c f U ac af) x hx).differentiableAt
  have d2 : DifferentiableAt ℂ (p9ContactField c (p9ContactField b f)) x :=
    (S_5_contact_bracket_jacobi_v1.an_X c _ U ac (S_5_contact_bracket_jacobi_v1.an_X b f U ab af) x hx).differentiableAt
  have h3 := S_5_contact_bracket_jacobi_v1.lin_sub a _ _ x d1 d2
  have h4 := hcom U hU b c (p9ContactField a f) ab ac (S_5_contact_bracket_jacobi_v1.an_X a f U aa af) x hx
  linear_combination -h1 + h2 + h3 + h4

theorem S_5_contact_bracket_jacobi_v1 (hcom : T_5_contact_field_commutator) : T_5_contact_bracket_jacobi := by
  unfold T_5_contact_bracket_jacobi
  intro U hU h k l ah ak al x hx
  constructor
  · simp only [p9Bracket, p9ContactField]
    ring
  · have key : ∀ f : P9Pt → ℂ, AnalyticOnNhd ℂ f U →
        p9ContactField (p9Bracket h (p9Bracket k l)) f x + p9ContactField (p9Bracket k (p9Bracket l h)) f x +
          p9ContactField (p9Bracket l (p9Bracket h k)) f x = 0 := by
      intro f af
      have e1 := S_5_contact_bracket_jacobi_v1.expand hcom U hU h k l f ah ak al af x hx
      have e2 := S_5_contact_bracket_jacobi_v1.expand hcom U hU k l h f ak al ah af x hx
      have e3 := S_5_contact_bracket_jacobi_v1.expand hcom U hU l h k f al ah ak af x hx
      linear_combination e1 + e2 + e3
    have k0 := key _ (S_5_contact_bracket_jacobi_v1.an_coord 0 U)
    have k1 := key _ (S_5_contact_bracket_jacobi_v1.an_coord 1 U)
    have k4 := key _ (S_5_contact_bracket_jacobi_v1.an_coord 4 U)
    have i1 := S_5_contact_bracket_jacobi_v1.ident (p9Bracket h (p9Bracket k l)) x
    have i2 := S_5_contact_bracket_jacobi_v1.ident (p9Bracket k (p9Bracket l h)) x
    have i3 := S_5_contact_bracket_jacobi_v1.ident (p9Bracket l (p9Bracket h k)) x
    linear_combination i1 + i2 + i3 + k0 + x 2 * k1 + x 3 * k4

end ProjectiveTwistorEinsteinGerms.Cards
