module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_5_fixed_source_projection_obstruction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_explicit_bracket
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 9.5 (`S_9_5_fixed_source_projection_obstruction_v1_v1`)

Proves `T_9_5_fixed_source_projection_obstruction_v1` using `T_9_1_explicit_bracket` for the
evaluated negative lift `h_- = -4 ζ A^3 / ϱ` on `p9Overlap`, direct complex Fréchet
differentiation along `e_2 = ∂_ϱ` and `e_3 = ∂_s`, and fiber-constancy along `e_3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem p95_partial_eqOn (U : Set P9Pt) (hU : IsOpen U) (f f' : P9Pt → ℂ)
    (hf : Set.EqOn f f' U) (i : Fin 5) :
    Set.EqOn (p9D i f) (p9D i f') U := by
  intro x hx
  have hev : f =ᶠ[nhds x] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  simp only [p9D, hev.fderiv_eq]

private theorem p95_isOpen_p9Overlap : IsOpen p9Overlap := by
  show IsOpen ({y : P9Pt | y 2 ≠ 0} ∩ {y : P9Pt | y 4 ≠ 0})
  exact (isOpen_ne_fun (continuous_apply 2) continuous_const).inter
    (isOpen_ne_fun (continuous_apply 4) continuous_const)

private theorem p95_continuous_A : Continuous p95A := by
  unfold p95A
  exact ((continuous_apply 0).add ((continuous_apply 2).mul (continuous_apply 1))).add
    ((continuous_apply 4).mul (continuous_apply 3))

private theorem p95_posChart_shift (y : P9Pt) (i : Fin 5) (h0 : (0 : Fin 5) ≠ i)
    (h1 : (1 : Fin 5) ≠ i) (h4 : (4 : Fin 5) ≠ i) (t : ℂ) :
    p9PosChart (y + t • (Pi.single i 1 : P9Pt)) = p9PosChart y := by
  funext k
  fin_cases k
  · simp [p9PosChart, Pi.single_eq_of_ne h0]
  · simp [p9PosChart, Pi.single_eq_of_ne h1]
  · simp [p9PosChart, Pi.single_eq_of_ne h4]

private theorem p95_hasDerivAt_line (y v : P9Pt) :
    HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
  have h := (hasDerivAt_const_add_iff (f := fun t : ℂ => t • v) y).2
    (HasDerivAt.smul_const (hasDerivAt_id' (x := (0 : ℂ))) v)
  rwa [one_smul] at h

private theorem p95_fderiv_along_line (g : P9Pt → ℂ) (y v : P9Pt) (c : ℂ)
    (hd : DifferentiableAt ℂ g y)
    (hlin : HasDerivAt (fun t : ℂ => g (y + t • v)) c 0) :
    fderiv ℂ g y v = c := by
  have h1 : HasDerivAt (fun t : ℂ => g (y + t • v)) (fderiv ℂ g y v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (p95_hasDerivAt_line y v) (by simp)
  exact h1.unique hlin

private theorem p95_posChart_differentiableAt (y : P9Pt) : DifferentiableAt ℂ p9PosChart y := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact differentiableAt_apply 0 y
  · exact differentiableAt_apply 1 y
  · exact differentiableAt_apply 4 y

private theorem p95_posLift_differentiableAt (V : Set P9Base) (F : P9Base → ℂ)
    (hF : AnalyticOnNhd ℂ F V) (y : P9Pt) (hy : p9PosChart y ∈ V) :
    DifferentiableAt ℂ (p9PosLift F) y := by
  have hDF : ∀ i : Fin 3, DifferentiableAt ℂ (p9BaseD i F) (p9PosChart y) := by
    intro i
    change DifferentiableAt ℂ ((fun L : P9Base →L[ℂ] ℂ => L (Pi.single i 1)) ∘ fderiv ℂ F)
      (p9PosChart y)
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).differentiableAt.comp (p9PosChart y)
      (hF.fderiv (p9PosChart y) hy).differentiableAt
  exact ((hDF 1).comp y (p95_posChart_differentiableAt y)).fun_sub
    ((differentiableAt_apply (𝕜 := ℂ) 2 y).fun_mul
      ((hDF 0).comp y (p95_posChart_differentiableAt y)))

private theorem p95_dco {ι : Type} [Fintype ι] (j : ι) (x v : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y : ι → ℂ => y j) L x ∧ L v = v j :=
  ⟨_, hasFDerivAt_apply j x, rfl⟩

private theorem p95_dcm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (c : ℂ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => c * f y) L x ∧ L v = c * a := by
  obtain ⟨L, hL, hv⟩ := hf
  exact ⟨c • L, hL.const_mul c, by simp [hv]⟩

private theorem p95_dadd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y + g y) L x ∧ L v = a + b := by
  obtain ⟨L1, h1, v1⟩ := hf
  obtain ⟨L2, h2, v2⟩ := hg
  exact ⟨L1 + L2, h1.fun_add h2, by simp [v1, v2]⟩

private theorem p95_dmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y * g y) L x ∧ L v = a * g x + f x * b := by
  obtain ⟨L1, h1, v1⟩ := hf
  obtain ⟨L2, h2, v2⟩ := hg
  refine ⟨f x • L2 + g x • L1, h1.fun_mul h2, ?_⟩
  change f x * L2 v + g x * L1 v = a * g x + f x * b
  rw [v1, v2]
  ring

private theorem p95_dpow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (n : ℕ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y ^ (n + 1)) L x ∧
      L v = ((n : ℂ) + 1) * f x ^ n * a := by
  obtain ⟨L, hL, hv⟩ := hf
  refine ⟨_, hL.pow (n + 1), ?_⟩
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add_one]
  change ((n : ℂ) + 1) * f x ^ n * L v = ((n : ℂ) + 1) * f x ^ n * a
  rw [hv]

private theorem p95_dinv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) (hx : f x ≠ 0) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => (f y)⁻¹) L x ∧ L v = -((f x ^ 2)⁻¹ * a) := by
  obtain ⟨L, hL, hv⟩ := hf
  refine ⟨_, (hasFDerivAt_inv hx).comp x hL, ?_⟩
  rw [ContinuousLinearMap.comp_apply, hv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem p95_d3_hMinus_formula (x : P9Pt) (hx2 : x 2 ≠ 0) :
    p9D 3 (fun y : P9Pt => -4 * y 4 * p95A y ^ 3 * (y 2)⁻¹) x =
      -12 * x 4 ^ 2 * p95A x ^ 2 / x 2 := by
  have hA : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt p95A L x ∧ L (Pi.single 3 1) = x 4 := by
    have h := p95_dadd (p95_dadd (p95_dco 0 x (Pi.single 3 1))
      (p95_dmul (p95_dco 2 x (Pi.single 3 1)) (p95_dco 1 x (Pi.single 3 1))))
      (p95_dmul (p95_dco 4 x (Pi.single 3 1)) (p95_dco 3 x (Pi.single 3 1)))
    obtain ⟨L, hL, hv⟩ := h
    refine ⟨L, hL, hv.trans ?_⟩
    rw [Pi.single_eq_of_ne (show (0 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_same]
    ring
  obtain ⟨L, hL, hv⟩ := p95_dmul
    (p95_dmul (p95_dcm (-4) (p95_dco 4 x (Pi.single 3 1))) (p95_dpow 2 hA))
    (p95_dinv (p95_dco 2 x (Pi.single 3 1)) hx2)
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T (Pi.single 3 1)) hL.fderiv).trans (hv.trans ?_)
  rw [Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide)]
  field_simp
  ring

private theorem p95_d3_zetaComp_formula (x : P9Pt) (hx2 : x 2 ≠ 0) :
    p9D 3 (fun y : P9Pt => -12 * y 4 ^ 2 * p95A y ^ 2 * (y 2)⁻¹) x =
      -24 * x 4 ^ 3 * p95A x / x 2 := by
  have hA : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt p95A L x ∧ L (Pi.single 3 1) = x 4 := by
    have h := p95_dadd (p95_dadd (p95_dco 0 x (Pi.single 3 1))
      (p95_dmul (p95_dco 2 x (Pi.single 3 1)) (p95_dco 1 x (Pi.single 3 1))))
      (p95_dmul (p95_dco 4 x (Pi.single 3 1)) (p95_dco 3 x (Pi.single 3 1)))
    obtain ⟨L, hL, hv⟩ := h
    refine ⟨L, hL, hv.trans ?_⟩
    rw [Pi.single_eq_of_ne (show (0 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_same]
    ring
  obtain ⟨L, hL, hv⟩ := p95_dmul
    (p95_dmul (p95_dcm (-12) (p95_dpow 1 (p95_dco 4 x (Pi.single 3 1)))) (p95_dpow 1 hA))
    (p95_dinv (p95_dco 2 x (Pi.single 3 1)) hx2)
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T (Pi.single 3 1)) hL.fderiv).trans (hv.trans ?_)
  rw [Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide)]
  field_simp
  ring

private theorem p95_d3_zero_of_prProjectible (U : Set P9Pt) (hU : IsOpen U) (X : P9Pt → P9Pt)
    (hproj : IsP95PrProjectible U X) (x : P9Pt) (hx : x ∈ U) :
    p9D 3 (fun y => X y 4) x = 0 := by
  obtain ⟨Y, hY⟩ := hproj
  by_cases hd : DifferentiableAt ℂ (fun y => X y 4) x
  · have hcont : ContinuousAt (fun t : ℂ => x + t • (Pi.single 3 1 : P9Pt)) 0 :=
      (p95_hasDerivAt_line x (Pi.single 3 1)).continuousAt
    have hmem : ∀ᶠ t : ℂ in nhds (0 : ℂ), x + t • (Pi.single 3 1 : P9Pt) ∈ U := by
      have h0 : x + (0 : ℂ) • (Pi.single 3 1 : P9Pt) ∈ U := by simpa using hx
      exact hcont.eventually (hU.mem_nhds h0)
    have hev : (fun t : ℂ => X (x + t • (Pi.single 3 1 : P9Pt)) 4) =ᶠ[nhds (0 : ℂ)]
        fun _ => Y (p9PosChart x) 2 := by
      filter_upwards [hmem] with t ht
      have hpr : p9PosChart (X (x + t • (Pi.single 3 1 : P9Pt))) =
          Y (p9PosChart (x + t • (Pi.single 3 1 : P9Pt))) := hY _ ht
      have hshift : p9PosChart (x + t • (Pi.single 3 1 : P9Pt)) = p9PosChart x :=
        p95_posChart_shift x 3 (by decide) (by decide) (by decide) t
      rw [hshift] at hpr
      exact congrFun hpr 2
    have hlin : HasDerivAt (fun t : ℂ => X (x + t • (Pi.single 3 1 : P9Pt)) 4) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (Y (p9PosChart x) 2)).congr_of_eventuallyEq hev
    exact p95_fderiv_along_line (fun y => X y 4) x (Pi.single 3 1) 0 hd hlin
  · simp [p9D, fderiv_zero_of_not_differentiableAt hd]

theorem S_9_5_fixed_source_projection_obstruction_v1_v1 (h91 : T_9_1_explicit_bracket) :
    T_9_5_fixed_source_projection_obstruction_v1 := by
  unfold T_9_5_fixed_source_projection_obstruction_v1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U X
    constructor
    · rintro ⟨Y, hY⟩ x y hx hy hpr
      rw [hY x hx, hY y hy, hpr]
    · intro hfib
      classical
      refine ⟨fun b => if h : ∃ x ∈ U, p9PosChart x = b then p9PosChart (X h.choose) else 0, ?_⟩
      intro x hx
      have hex : ∃ z ∈ U, p9PosChart z = p9PosChart x := ⟨x, hx, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hfib x hex.choose hx hex.choose_spec.1 hex.choose_spec.2.symm
  · intro U V F _ _ hmap hF
    have hbase : ∀ x ∈ U, p9PosChart (p81ContactVector (p9PosLift F) x) =
        ![p9BaseD 1 F (p9PosChart x), -p9BaseD 0 F (p9PosChart x), 0] := by
      intro x hx
      have hd : DifferentiableAt ℂ (p9PosLift F) x :=
        p95_posLift_differentiableAt V F hF x (hmap hx)
      have hD2 : p9D 2 (p9PosLift F) x = -p9BaseD 0 F (p9PosChart x) := by
        have heq : (fun t : ℂ => p9PosLift F (x + t • (Pi.single 2 1 : P9Pt))) =
            fun t => (p9BaseD 1 F (p9PosChart x) - x 2 * p9BaseD 0 F (p9PosChart x)) +
              t * (-p9BaseD 0 F (p9PosChart x)) := by
          funext t
          have hsh := p95_posChart_shift x 2 (by decide) (by decide) (by decide) t
          simp only [p9PosLift, hsh, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
          ring
        have hlin : HasDerivAt (fun t : ℂ => p9PosLift F (x + t • (Pi.single 2 1 : P9Pt)))
            (-p9BaseD 0 F (p9PosChart x)) 0 := by
          rw [heq]
          simpa only [one_mul] using
            ((hasDerivAt_id' (x := (0 : ℂ))).mul_const (-p9BaseD 0 F (p9PosChart x))).const_add _
        exact p95_fderiv_along_line (p9PosLift F) x (Pi.single 2 1) _ hd hlin
      have hD3 : p9D 3 (p9PosLift F) x = 0 := by
        have heq : (fun t : ℂ => p9PosLift F (x + t • (Pi.single 3 1 : P9Pt))) =
            fun _ => p9PosLift F x := by
          funext t
          have hsh := p95_posChart_shift x 3 (by decide) (by decide) (by decide) t
          have hc2 : (x + t • (Pi.single 3 1 : P9Pt)) 2 = x 2 := by
            simp
          simp only [p9PosLift, hsh, hc2]
        have hlin : HasDerivAt (fun t : ℂ => p9PosLift F (x + t • (Pi.single 3 1 : P9Pt))) 0 0 := by
          rw [heq]
          exact hasDerivAt_const (0 : ℂ) (p9PosLift F x)
        exact p95_fderiv_along_line (p9PosLift F) x (Pi.single 3 1) 0 hd hlin
      funext k
      fin_cases k
      · change p9PosLift F x - x 2 * p9D 2 (p9PosLift F) x - x 3 * p9D 3 (p9PosLift F) x =
          p9BaseD 1 F (p9PosChart x)
        rw [p9PosLift, hD2, hD3]
        ring
      · change p9D 2 (p9PosLift F) x = -p9BaseD 0 F (p9PosChart x)
        exact hD2
      · change p9D 3 (p9PosLift F) x = 0
        exact hD3
    exact ⟨hbase, ⟨fun y => ![p9BaseD 1 F y, -p9BaseD 0 F y, 0], hbase⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro n a j hns
        unfold p95NegArray
        rw [ite_eq_right_iff]
        rintro ⟨rfl, rfl, rfl⟩
        exfalso
        apply hns
        unfold CechSurvivingIndex
        omega
      · refine ⟨24, 1, by norm_num, by norm_num, fun n a j => ?_⟩
        unfold p95NegArray
        split_ifs <;> norm_num
    · intro w zeta _
      unfold cechNormalSeries
      rw [tsum_eq_single 0]
      · unfold cechNormalTerm cechJCount
        have hc : (((0 : ℕ) : ℤ) - (-6 : ℤ) - 1).toNat = 5 := by decide
        rw [hc, Finset.sum_range_one, Finset.sum_eq_single 0]
        · unfold p95NegArray cechNormalMonomial cechFiberMonomial
          simp [div_eq_mul_inv]
        · intro j _ hj
          simp [p95NegArray, hj]
        · intro h
          simp at h
      · intro n hn
        unfold cechNormalTerm
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro j _
        simp [p95NegArray, hn]
    · intro y _
      unfold derivedDualClass cechNormalSeries
      rw [tsum_eq_single 4]
      · unfold cechNormalTerm cechJCount
        have hc : (((4 : ℕ) : ℤ) - (2 : ℤ) - 1).toNat = 1 := by decide
        rw [hc, Finset.sum_eq_single 0]
        · rw [Finset.sum_range_one]
          have hmult : derivedDualMultiplier 0 0 0 * 24 = 1 := by
            unfold derivedDualMultiplier
            norm_num [Nat.factorial]
          unfold derivedDualArray p95NegArray cechNormalMonomial cechFiberMonomial p95NegWitness
          simp only [show (4 : ℕ) ≤ 4 by decide, ite_true, Nat.sub_self, and_self,
            Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Nat.sub_zero, pow_zero, mul_one]
          rw [hmult, one_mul, div_eq_mul_inv]
        · intro a _ ha
          rw [Finset.sum_range_one]
          simp [derivedDualArray, p95NegArray, ha]
        · intro h
          simp at h
      · intro n hn
        unfold cechNormalTerm
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro j _
        unfold derivedDualArray p95NegArray
        by_cases h4 : 4 ≤ n
        · have hne : n - 4 ≠ 0 := by omega
          simp [h4, hne]
        · simp [h4]
  · dsimp only
    let hMinus := p9NegLift p95NegWitness
    have hO : IsOpen p9Overlap := p95_isOpen_p9Overlap
    have hval : Set.EqOn hMinus (fun y : P9Pt => -4 * y 4 * p95A y ^ 3 * (y 2)⁻¹) p9Overlap := by
      intro x hx
      exact (h91 x hx).2.1.trans (div_eq_mul_inv _ _)
    have hD3_eq := p95_partial_eqOn p9Overlap hO hMinus _ hval 3
    have hZeta_eq : Set.EqOn (fun y => p81ContactVector hMinus y 4)
        (fun y : P9Pt => -12 * y 4 ^ 2 * p95A y ^ 2 * (y 2)⁻¹) p9Overlap := by
      intro x hx
      have hx2 : x 2 ≠ 0 := hx.1
      change p9D 3 hMinus x = _
      rw [hD3_eq hx, p95_d3_hMinus_formula x hx2, div_eq_mul_inv]
    have hD3Zeta_eq := p95_partial_eqOn p9Overlap hO (fun y => p81ContactVector hMinus y 4) _
      hZeta_eq 3
    have hMain : ∀ x ∈ p9Overlap,
        hMinus x = -4 * x 4 * p95A x ^ 3 / x 2 ∧
        p81ContactVector hMinus x 4 = -12 * x 4 ^ 2 * p95A x ^ 2 / x 2 ∧
        p9D 3 (fun y => p81ContactVector hMinus y 4) x = -24 * x 4 ^ 3 * p95A x / x 2 := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · exact (hval hx).trans (div_eq_mul_inv _ _).symm
      · exact (hZeta_eq hx).trans (div_eq_mul_inv _ _).symm
      · rw [hD3Zeta_eq hx, p95_d3_zetaComp_formula x hx.1]
    have hOpen95 : IsOpen p95Overlap := by
      show IsOpen ({y : P9Pt | y 2 ≠ 0} ∩ ({y : P9Pt | y 4 ≠ 0} ∩ {y : P9Pt | p95A y ≠ 0}))
      exact (isOpen_ne_fun (continuous_apply 2) continuous_const).inter
        ((isOpen_ne_fun (continuous_apply 4) continuous_const).inter
          (isOpen_ne_fun p95_continuous_A continuous_const))
    have hNe95 : p95Overlap.Nonempty := by
      refine ⟨![1, 0, 1, 0, 1], ?_, ?_, ?_⟩
      · simp
      · simp
      · simp [p95A]
    have hSub95 : p95Overlap ⊆ p9Overlap := fun _ hx => ⟨hx.1, hx.2.1⟩
    have hNz95 : ∀ x ∈ p95Overlap, p9D 3 (fun y => p81ContactVector hMinus y 4) x ≠ 0 := by
      intro x hx
      rw [(hMain x (hSub95 hx)).2.2]
      have h24 : (-24 : ℂ) ≠ 0 := by norm_num
      have hnum : -24 * x 4 ^ 3 * p95A x ≠ 0 :=
        mul_ne_zero (mul_ne_zero h24 (pow_ne_zero 3 hx.2.1)) hx.2.2
      exact div_ne_zero hnum hx.1
    refine ⟨hMain, hOpen95, hNe95, hSub95, hNz95, ?_⟩
    intro U hU hUne hUsub
    obtain ⟨x0, hx0U⟩ := hUne
    have hex95 : ∃ x ∈ U, x ∈ p95Overlap := by
      by_cases hA0 : p95A x0 ≠ 0
      · exact ⟨x0, hx0U, (hUsub hx0U).1, (hUsub hx0U).2, hA0⟩
      · have hAeq : p95A x0 = 0 := not_not.mp hA0
        have hcont : ContinuousAt (fun t : ℂ => x0 + t • (Pi.single 0 1 : P9Pt)) 0 :=
          (p95_hasDerivAt_line x0 (Pi.single 0 1)).continuousAt
        have hmem : ∀ᶠ t : ℂ in nhds (0 : ℂ), x0 + t • (Pi.single 0 1 : P9Pt) ∈ U := by
          have h0 : x0 + (0 : ℂ) • (Pi.single 0 1 : P9Pt) ∈ U := by simpa using hx0U
          exact hcont.eventually (hU.mem_nhds h0)
        rw [Metric.eventually_nhds_iff] at hmem
        obtain ⟨eps, heps, hball⟩ := hmem
        let t : ℂ := ((eps / 2 : ℝ) : ℂ)
        have ht_ball : dist t 0 < eps := by
          rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        have ht_ne : t ≠ 0 := by
          have hpos : (0 : ℝ) < eps / 2 := by linarith
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
        let x1 : P9Pt := x0 + t • (Pi.single 0 1 : P9Pt)
        have hx1U : x1 ∈ U := hball ht_ball
        have hx1A : p95A x1 = t := by
          simp only [p95A, x1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 0 by decide),
            Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 0 by decide),
            Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 0 by decide),
            Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 0 by decide),
            smul_eq_mul, mul_one, mul_zero, add_zero]
          have hadd : x0 0 + t + x0 2 * x0 1 + x0 4 * x0 3 = p95A x0 + t := by
            simp only [p95A]
            ring
          rw [hadd, hAeq, zero_add]
        exact ⟨x1, hx1U, (hUsub hx1U).1, (hUsub hx1U).2, hx1A ▸ ht_ne⟩
    obtain ⟨x, hxU, hx95⟩ := hex95
    constructor
    · intro hproj
      exact hNz95 x hx95 (p95_d3_zero_of_prProjectible U hU (p81ContactVector hMinus) hproj x hxU)
    · intro hproj
      have hneg_proj : IsP95PrProjectible U (p81ContactVector hMinus) := by
        obtain ⟨Y, hY⟩ := hproj
        refine ⟨fun b => -Y b, fun y hy => ?_⟩
        have hy' := hY y hy
        have hlin : p9PosChart (-p81ContactVector hMinus y) =
            -p9PosChart (p81ContactVector hMinus y) := by
          funext k
          fin_cases k <;> simp [p9PosChart]
        rw [hlin] at hy'
        have hneg := congrArg Neg.neg hy'
        simpa only [neg_neg] using hneg
      exact hNz95 x hx95
        (p95_d3_zero_of_prProjectible U hU (p81ContactVector hMinus) hneg_proj x hxU)

end ProjectiveTwistorEinsteinGerms.Cards
