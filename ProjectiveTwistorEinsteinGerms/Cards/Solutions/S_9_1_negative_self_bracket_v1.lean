module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_negative_self_bracket
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_1_negative_self_bracket_v1.dco {ι : Type} [Fintype ι] (j : ι) (x v : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y : ι → ℂ => y j) L x ∧ L v = v j :=
  ⟨_, hasFDerivAt_apply j x, rfl⟩

theorem S_9_1_negative_self_bracket_v1.dleaf {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (v : E) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = fderiv ℂ f x v :=
  ⟨_, hf.hasFDerivAt, rfl⟩

theorem S_9_1_negative_self_bracket_v1.dmul {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y * g y) L x ∧ L v = a * g x + f x * b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  refine ⟨f x • L₂ + g x • L₁, h₁.fun_mul h₂, ?_⟩
  rw [add_apply, smul_apply, smul_apply, v₁, v₂, smul_eq_mul, smul_eq_mul]
  ring

theorem S_9_1_negative_self_bracket_v1.dadd {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y + g y) L x ∧ L v = a + b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  exact ⟨L₁ + L₂, h₁.fun_add h₂, by rw [add_apply, v₁, v₂]⟩

theorem S_9_1_negative_self_bracket_v1.dsub {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y - g y) L x ∧ L v = a - b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  exact ⟨L₁ - L₂, h₁.fun_sub h₂, by rw [sub_apply, v₁, v₂]⟩

theorem S_9_1_negative_self_bracket_v1.dneg {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {x v : E} {a : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => -f y) L x ∧ L v = -a := by
  obtain ⟨L, h, hv⟩ := hf
  exact ⟨-L, h.fun_neg, by rw [neg_apply, hv]⟩

/-- A linear form on the base chart, expanded in the coordinate basis. -/
theorem S_9_1_negative_self_bracket_v1.basis (ℓ : P9Base →L[ℂ] ℂ) (w : P9Base) :
    ℓ w = w 0 * ℓ (Pi.single 0 1) + w 1 * ℓ (Pi.single 1 1) + w 2 * ℓ (Pi.single 2 1) := by
  have hw : w = ∑ i : Fin 3, w i • (Pi.single i 1 : P9Base) := pi_eq_sum_univ' w
  conv_lhs => rw [hw]
  rw [map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]

/-- Chain rule through the dual chart `(e, s, r) = (-a - r b - ζ s, s, r)`. -/
theorem S_9_1_negative_self_bracket_v1.dG (x v : P9Pt) (g : P9Base → ℂ)
    (hg : DifferentiableAt ℂ g (p9NegChart x)) :
    ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y => g (p9NegChart y)) L x ∧
      L v = (-v 0 - (v 2 * x 1 + x 2 * v 1) - (v 4 * x 3 + x 4 * v 3))
          * p9BaseD 0 g (p9NegChart x)
        + v 3 * p9BaseD 1 g (p9NegChart x) + v 2 * p9BaseD 2 g (p9NegChart x) := by
  obtain ⟨L0, h0, hv0⟩ := S_9_1_negative_self_bracket_v1.dsub
    (S_9_1_negative_self_bracket_v1.dsub
      (S_9_1_negative_self_bracket_v1.dneg (S_9_1_negative_self_bracket_v1.dco 0 x v))
      (S_9_1_negative_self_bracket_v1.dmul (S_9_1_negative_self_bracket_v1.dco 2 x v)
        (S_9_1_negative_self_bracket_v1.dco 1 x v)))
    (S_9_1_negative_self_bracket_v1.dmul (S_9_1_negative_self_bracket_v1.dco 4 x v)
      (S_9_1_negative_self_bracket_v1.dco 3 x v))
  have hΦ : HasFDerivAt (fun y : P9Pt => fun i : Fin 3 => p9NegChart y i)
      (ContinuousLinearMap.pi ![L0,
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3,
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2]) x := by
    refine hasFDerivAt_pi.2 (fun i => ?_)
    fin_cases i
    · exact h0
    · exact hasFDerivAt_apply 3 x
    · exact hasFDerivAt_apply 2 x
  refine ⟨_, hg.hasFDerivAt.comp x hΦ, ?_⟩
  rw [ContinuousLinearMap.comp_apply,
    S_9_1_negative_self_bracket_v1.basis (fderiv ℂ g (p9NegChart x))]
  show L0 v * p9BaseD 0 g (p9NegChart x) + v 3 * p9BaseD 1 g (p9NegChart x)
      + v 2 * p9BaseD 2 g (p9NegChart x) = _
  rw [hv0]

/-- Directional derivative of a negative lift. -/
theorem S_9_1_negative_self_bracket_v1.NGv (x : P9Pt) (G : P9Base → ℂ)
    (hd0 : DifferentiableAt ℂ (p9BaseD 0 G) (p9NegChart x))
    (hd1 : DifferentiableAt ℂ (p9BaseD 1 G) (p9NegChart x)) (v : P9Pt) :
    fderiv ℂ (p9NegLift G) x v =
      -((-v 0 - (v 2 * x 1 + x 2 * v 1) - (v 4 * x 3 + x 4 * v 3))
            * p9BaseD 0 (p9BaseD 1 G) (p9NegChart x)
          + v 3 * p9BaseD 1 (p9BaseD 1 G) (p9NegChart x)
          + v 2 * p9BaseD 2 (p9BaseD 1 G) (p9NegChart x))
        + (v 4 * p9BaseD 0 G (p9NegChart x)
          + x 4 * ((-v 0 - (v 2 * x 1 + x 2 * v 1) - (v 4 * x 3 + x 4 * v 3))
              * p9BaseD 0 (p9BaseD 0 G) (p9NegChart x)
            + v 3 * p9BaseD 1 (p9BaseD 0 G) (p9NegChart x)
            + v 2 * p9BaseD 2 (p9BaseD 0 G) (p9NegChart x))) := by
  obtain ⟨L, hL, hv⟩ := S_9_1_negative_self_bracket_v1.dadd
    (S_9_1_negative_self_bracket_v1.dneg (S_9_1_negative_self_bracket_v1.dG x v _ hd1))
    (S_9_1_negative_self_bracket_v1.dmul (S_9_1_negative_self_bracket_v1.dco 4 x v)
      (S_9_1_negative_self_bracket_v1.dG x v _ hd0))
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T v) hL.fderiv).trans (hv.trans ?_)
  ring

theorem S_9_1_negative_self_bracket_v1.NGp (x : P9Pt) (G : P9Base → ℂ)
    (hd0 : DifferentiableAt ℂ (p9BaseD 0 G) (p9NegChart x))
    (hd1 : DifferentiableAt ℂ (p9BaseD 1 G) (p9NegChart x)) (i : Fin 5)
    (d0 d1 d2 d3 d4 : ℂ)
    (h0 : (Pi.single i (1 : ℂ) : P9Pt) 0 = d0) (h1 : (Pi.single i (1 : ℂ) : P9Pt) 1 = d1)
    (h2 : (Pi.single i (1 : ℂ) : P9Pt) 2 = d2) (h3 : (Pi.single i (1 : ℂ) : P9Pt) 3 = d3)
    (h4 : (Pi.single i (1 : ℂ) : P9Pt) 4 = d4) :
    p9D i (p9NegLift G) x =
      -((-d0 - (d2 * x 1 + x 2 * d1) - (d4 * x 3 + x 4 * d3))
            * p9BaseD 0 (p9BaseD 1 G) (p9NegChart x)
          + d3 * p9BaseD 1 (p9BaseD 1 G) (p9NegChart x)
          + d2 * p9BaseD 2 (p9BaseD 1 G) (p9NegChart x))
        + (d4 * p9BaseD 0 G (p9NegChart x)
          + x 4 * ((-d0 - (d2 * x 1 + x 2 * d1) - (d4 * x 3 + x 4 * d3))
              * p9BaseD 0 (p9BaseD 0 G) (p9NegChart x)
            + d3 * p9BaseD 1 (p9BaseD 0 G) (p9NegChart x)
            + d2 * p9BaseD 2 (p9BaseD 0 G) (p9NegChart x))) := by
  subst h0 h1 h2 h3 h4
  exact S_9_1_negative_self_bracket_v1.NGv x G hd0 hd1 _

/-- Directional derivative of `B(G, K) = G_s K_e - G_e K_s`. -/
theorem S_9_1_negative_self_bracket_v1.Bp (G K : P9Base → ℂ) (z : P9Base) (k : Fin 3)
    (hG0 : DifferentiableAt ℂ (p9BaseD 0 G) z) (hG1 : DifferentiableAt ℂ (p9BaseD 1 G) z)
    (hK0 : DifferentiableAt ℂ (p9BaseD 0 K) z) (hK1 : DifferentiableAt ℂ (p9BaseD 1 K) z) :
    p9BaseD k (p9NegSelfBracket G K) z =
      p9BaseD k (p9BaseD 1 G) z * p9BaseD 0 K z + p9BaseD 1 G z * p9BaseD k (p9BaseD 0 K) z
        - (p9BaseD k (p9BaseD 0 G) z * p9BaseD 1 K z
          + p9BaseD 0 G z * p9BaseD k (p9BaseD 1 K) z) := by
  obtain ⟨L, hL, hv⟩ := S_9_1_negative_self_bracket_v1.dsub
    (S_9_1_negative_self_bracket_v1.dmul (S_9_1_negative_self_bracket_v1.dleaf hG1
      (Pi.single k 1)) (S_9_1_negative_self_bracket_v1.dleaf hK0 (Pi.single k 1)))
    (S_9_1_negative_self_bracket_v1.dmul (S_9_1_negative_self_bracket_v1.dleaf hG0
      (Pi.single k 1)) (S_9_1_negative_self_bracket_v1.dleaf hK1 (Pi.single k 1)))
  exact (congrArg (fun T : P9Base →L[ℂ] ℂ => T (Pi.single k 1)) hL.fderiv).trans hv

/-- Symmetry of the mixed second partial derivatives of an analytic function. -/
theorem S_9_1_negative_self_bracket_v1.symm (G : P9Base → ℂ) (V : Set P9Base)
    (hG : AnalyticOnNhd ℂ G V) (z : P9Base) (hz : z ∈ V) :
    p9BaseD 0 (p9BaseD 1 G) z = p9BaseD 1 (p9BaseD 0 G) z := by
  have hdiff : DifferentiableAt ℂ (fderiv ℂ G) z := (hG.fderiv z hz).differentiableAt
  have hsym : IsSymmSndFDerivAt ℂ G z := (hG z hz).contDiffAt.isSymmSndFDerivAt_of_omega
  have key : ∀ p q : Fin 3, p9BaseD p (p9BaseD q G) z =
      fderiv ℂ (fderiv ℂ G) z (Pi.single p 1 : P9Base) (Pi.single q 1 : P9Base) := by
    intro p q
    show fderiv ℂ (fun y => fderiv ℂ G y (Pi.single q 1 : P9Base)) z (Pi.single p 1 : P9Base) = _
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [key 0 1, key 1 0]
  exact hsym _ _

/-- Coordinate partial derivatives of an analytic function are analytic. -/
theorem S_9_1_negative_self_bracket_v1.anaD (G : P9Base → ℂ) (V : Set P9Base)
    (hG : AnalyticOnNhd ℂ G V) (i : Fin 3) : AnalyticOnNhd ℂ (p9BaseD i G) V := by
  intro y hy
  have e : (⇑(ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : P9Base)) ∘ fderiv ℂ G) =
      p9BaseD i G :=
    funext fun _ => ContinuousLinearMap.apply_apply _ _
  rw [← e]
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : P9Base)).analyticAt _).comp
    (hG.fderiv y hy)

theorem S_9_1_negative_self_bracket_v1.NLval (G : P9Base → ℂ) (x : P9Pt) :
    p9NegLift G x = -p9BaseD 1 G (p9NegChart x) + x 4 * p9BaseD 0 G (p9NegChart x) := rfl

theorem S_9_1_negative_self_bracket_v1.o (i : Fin 5) : (Pi.single i (1 : ℂ) : P9Pt) i = 1 :=
  Pi.single_eq_same i 1

theorem S_9_1_negative_self_bracket_v1.z (i j : Fin 5) (h : j ≠ i) :
    (Pi.single i (1 : ℂ) : P9Pt) j = 0 :=
  Pi.single_eq_of_ne h 1

theorem S_9_1_negative_self_bracket_v1 : T_9_1_negative_self_bracket := by
  unfold T_9_1_negative_self_bracket
  intro V G K _hV hG hK
  have hAG := S_9_1_negative_self_bracket_v1.anaD G V hG
  have hAK := S_9_1_negative_self_bracket_v1.anaD K V hK
  refine ⟨fun y hy => ((hAG 1 y hy).fun_mul (hAK 0 y hy)).fun_sub
    ((hAG 0 y hy).fun_mul (hAK 1 y hy)), ?_⟩
  intro x hx
  have hG0 := (hAG 0 _ hx).differentiableAt
  have hG1 := (hAG 1 _ hx).differentiableAt
  have hK0 := (hAK 0 _ hx).differentiableAt
  have hK1 := (hAK 1 _ hx).differentiableAt
  simp only [p9Bracket, p9ContactField]
  rw [S_9_1_negative_self_bracket_v1.NGp x G hG0 hG1 0 1 0 0 0 0
      (S_9_1_negative_self_bracket_v1.o 0) (S_9_1_negative_self_bracket_v1.z 0 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x G hG0 hG1 1 0 1 0 0 0
      (S_9_1_negative_self_bracket_v1.z 1 0 (by decide)) (S_9_1_negative_self_bracket_v1.o 1)
      (S_9_1_negative_self_bracket_v1.z 1 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 1 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 1 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x G hG0 hG1 2 0 0 1 0 0
      (S_9_1_negative_self_bracket_v1.z 2 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 2 1 (by decide)) (S_9_1_negative_self_bracket_v1.o 2)
      (S_9_1_negative_self_bracket_v1.z 2 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 2 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x G hG0 hG1 3 0 0 0 1 0
      (S_9_1_negative_self_bracket_v1.z 3 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 3 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 3 2 (by decide)) (S_9_1_negative_self_bracket_v1.o 3)
      (S_9_1_negative_self_bracket_v1.z 3 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x G hG0 hG1 4 0 0 0 0 1
      (S_9_1_negative_self_bracket_v1.z 4 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 3 (by decide)) (S_9_1_negative_self_bracket_v1.o 4)]
  rw [S_9_1_negative_self_bracket_v1.NGp x K hK0 hK1 0 1 0 0 0 0
      (S_9_1_negative_self_bracket_v1.o 0) (S_9_1_negative_self_bracket_v1.z 0 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 0 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x K hK0 hK1 1 0 1 0 0 0
      (S_9_1_negative_self_bracket_v1.z 1 0 (by decide)) (S_9_1_negative_self_bracket_v1.o 1)
      (S_9_1_negative_self_bracket_v1.z 1 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 1 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 1 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x K hK0 hK1 2 0 0 1 0 0
      (S_9_1_negative_self_bracket_v1.z 2 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 2 1 (by decide)) (S_9_1_negative_self_bracket_v1.o 2)
      (S_9_1_negative_self_bracket_v1.z 2 3 (by decide))
      (S_9_1_negative_self_bracket_v1.z 2 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x K hK0 hK1 3 0 0 0 1 0
      (S_9_1_negative_self_bracket_v1.z 3 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 3 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 3 2 (by decide)) (S_9_1_negative_self_bracket_v1.o 3)
      (S_9_1_negative_self_bracket_v1.z 3 4 (by decide)),
    S_9_1_negative_self_bracket_v1.NGp x K hK0 hK1 4 0 0 0 0 1
      (S_9_1_negative_self_bracket_v1.z 4 0 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 1 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 2 (by decide))
      (S_9_1_negative_self_bracket_v1.z 4 3 (by decide)) (S_9_1_negative_self_bracket_v1.o 4)]
  rw [S_9_1_negative_self_bracket_v1.NLval G x, S_9_1_negative_self_bracket_v1.NLval K x,
    S_9_1_negative_self_bracket_v1.NLval (p9NegSelfBracket G K) x,
    S_9_1_negative_self_bracket_v1.Bp G K _ 0 hG0 hG1 hK0 hK1,
    S_9_1_negative_self_bracket_v1.Bp G K _ 1 hG0 hG1 hK0 hK1,
    S_9_1_negative_self_bracket_v1.symm G V hG _ hx,
    S_9_1_negative_self_bracket_v1.symm K V hK _ hx]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
