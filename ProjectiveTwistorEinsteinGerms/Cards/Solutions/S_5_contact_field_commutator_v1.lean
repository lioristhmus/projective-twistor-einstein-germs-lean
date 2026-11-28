module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_field_commutator
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
Strategy: expand both sides at a point with the Leibniz rule for the coordinate partial
derivatives (`∂_j x_i = δ_ij`), write every second derivative as `D²g(x)(e_j, e_i)`, order the
two slots by the symmetry of second derivatives of analytic functions, and close with `ring`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_contact_field_commutator_v1.pd_add (j : Fin 5) (F G : P9Pt → ℂ) (x : P9Pt) (hF : DifferentiableAt ℂ F x)
    (hG : DifferentiableAt ℂ G x) : p9D j (fun y => F y + G y) x = p9D j F x + p9D j G x := by
  show fderiv ℂ (fun y => F y + G y) x (Pi.single j 1) =
    fderiv ℂ F x (Pi.single j 1) + fderiv ℂ G x (Pi.single j 1)
  rw [fderiv_fun_add hF hG]
  rfl

theorem S_5_contact_field_commutator_v1.pd_sub (j : Fin 5) (F G : P9Pt → ℂ) (x : P9Pt) (hF : DifferentiableAt ℂ F x)
    (hG : DifferentiableAt ℂ G x) : p9D j (fun y => F y - G y) x = p9D j F x - p9D j G x := by
  show fderiv ℂ (fun y => F y - G y) x (Pi.single j 1) =
    fderiv ℂ F x (Pi.single j 1) - fderiv ℂ G x (Pi.single j 1)
  rw [fderiv_fun_sub hF hG]
  rfl

theorem S_5_contact_field_commutator_v1.pd_mul (j : Fin 5) (F G : P9Pt → ℂ) (x : P9Pt) (hF : DifferentiableAt ℂ F x)
    (hG : DifferentiableAt ℂ G x) :
    p9D j (fun y => F y * G y) x = p9D j F x * G x + F x * p9D j G x := by
  show fderiv ℂ (fun y => F y * G y) x (Pi.single j 1) =
    fderiv ℂ F x (Pi.single j 1) * G x + F x * fderiv ℂ G x (Pi.single j 1)
  rw [fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem S_5_contact_field_commutator_v1.pd_coord (j i : Fin 5) (x : P9Pt) :
    p9D j (fun y => y i) x = if i = j then 1 else 0 := by
  show fderiv ℂ (fun y : P9Pt => y i) x (Pi.single j 1) = if i = j then 1 else 0
  rw [(hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
  simp [Pi.single_apply]

theorem S_5_contact_field_commutator_v1.an_pd (g : P9Pt → ℂ) (i : Fin 5) (U : Set P9Pt) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (p9D i g) U :=
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).comp_analyticOnNhd hg.fderiv

theorem S_5_contact_field_commutator_v1.pdpd (g : P9Pt → ℂ) (x : P9Pt) (hg : AnalyticAt ℂ g x) (i j : Fin 5) :
    p9D j (p9D i g) x = fderiv ℂ (fderiv ℂ g) x (Pi.single j 1) (Pi.single i 1) := by
  have hd : DifferentiableAt ℂ (fderiv ℂ g) x := hg.fderiv.differentiableAt
  have H : HasFDerivAt (fun y => fderiv ℂ g y (Pi.single i 1))
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).comp
        (fderiv ℂ (fderiv ℂ g) x)) x :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).hasFDerivAt.comp x
      hd.hasFDerivAt
  show fderiv ℂ (fun y => fderiv ℂ g y (Pi.single i 1)) x (Pi.single j 1) = _
  rw [H.fderiv]
  rfl

theorem S_5_contact_field_commutator_v1.hsym (g : P9Pt → ℂ) (x : P9Pt) (hg : AnalyticAt ℂ g x) :
    ∀ a b : Fin 5, b < a →
      fderiv ℂ (fderiv ℂ g) x (Pi.single a 1) (Pi.single b 1) =
        fderiv ℂ (fderiv ℂ g) x (Pi.single b 1) (Pi.single a 1) :=
  fun _ _ _ => (ContDiffAt.isSymmSndFDerivAt_of_omega hg.contDiffAt) _ _

theorem S_5_contact_field_commutator_v1 : T_5_contact_field_commutator := by
  unfold T_5_contact_field_commutator
  intro U _ h k f ah ak af x hx
  have dh : DifferentiableAt ℂ h x := (ah x hx).differentiableAt
  have dh0 : DifferentiableAt ℂ (p9D 0 h) x := (S_5_contact_field_commutator_v1.an_pd h 0 U ah x hx).differentiableAt
  have dh1 : DifferentiableAt ℂ (p9D 1 h) x := (S_5_contact_field_commutator_v1.an_pd h 1 U ah x hx).differentiableAt
  have dh2 : DifferentiableAt ℂ (p9D 2 h) x := (S_5_contact_field_commutator_v1.an_pd h 2 U ah x hx).differentiableAt
  have dh3 : DifferentiableAt ℂ (p9D 3 h) x := (S_5_contact_field_commutator_v1.an_pd h 3 U ah x hx).differentiableAt
  have dh4 : DifferentiableAt ℂ (p9D 4 h) x := (S_5_contact_field_commutator_v1.an_pd h 4 U ah x hx).differentiableAt
  have dk : DifferentiableAt ℂ k x := (ak x hx).differentiableAt
  have dk0 : DifferentiableAt ℂ (p9D 0 k) x := (S_5_contact_field_commutator_v1.an_pd k 0 U ak x hx).differentiableAt
  have dk1 : DifferentiableAt ℂ (p9D 1 k) x := (S_5_contact_field_commutator_v1.an_pd k 1 U ak x hx).differentiableAt
  have dk2 : DifferentiableAt ℂ (p9D 2 k) x := (S_5_contact_field_commutator_v1.an_pd k 2 U ak x hx).differentiableAt
  have dk3 : DifferentiableAt ℂ (p9D 3 k) x := (S_5_contact_field_commutator_v1.an_pd k 3 U ak x hx).differentiableAt
  have dk4 : DifferentiableAt ℂ (p9D 4 k) x := (S_5_contact_field_commutator_v1.an_pd k 4 U ak x hx).differentiableAt
  have df0 : DifferentiableAt ℂ (p9D 0 f) x := (S_5_contact_field_commutator_v1.an_pd f 0 U af x hx).differentiableAt
  have df1 : DifferentiableAt ℂ (p9D 1 f) x := (S_5_contact_field_commutator_v1.an_pd f 1 U af x hx).differentiableAt
  have df2 : DifferentiableAt ℂ (p9D 2 f) x := (S_5_contact_field_commutator_v1.an_pd f 2 U af x hx).differentiableAt
  have df3 : DifferentiableAt ℂ (p9D 3 f) x := (S_5_contact_field_commutator_v1.an_pd f 3 U af x hx).differentiableAt
  have df4 : DifferentiableAt ℂ (p9D 4 f) x := (S_5_contact_field_commutator_v1.an_pd f 4 U af x hx).differentiableAt
  have dc2 : DifferentiableAt ℂ (fun y : P9Pt => y 2) x := (hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).differentiableAt
  have dc3 : DifferentiableAt ℂ (fun y : P9Pt => y 3) x := (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).differentiableAt
  have ph := S_5_contact_field_commutator_v1.pdpd h x (ah x hx)
  have pk := S_5_contact_field_commutator_v1.pdpd k x (ak x hx)
  have pf := S_5_contact_field_commutator_v1.pdpd f x (af x hx)
  have sh := S_5_contact_field_commutator_v1.hsym h x (ah x hx)
  have sk := S_5_contact_field_commutator_v1.hsym k x (ak x hx)
  have sf := S_5_contact_field_commutator_v1.hsym f x (af x hx)
  unfold p9Bracket p9ContactField
  set_option maxRecDepth 20000 in
  simp +decide (disch := first | fun_prop | decide) only [↓reduceIte, S_5_contact_field_commutator_v1.pd_add, S_5_contact_field_commutator_v1.pd_sub, S_5_contact_field_commutator_v1.pd_mul, S_5_contact_field_commutator_v1.pd_coord, ph, pk, pf, sh, sk, sf]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
