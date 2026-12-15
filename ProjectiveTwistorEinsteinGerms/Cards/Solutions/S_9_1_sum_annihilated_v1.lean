module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_sum_annihilated
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_1_sum_annihilated_v1.partial_eqOn (U : Set P9Pt) (hU : IsOpen U)
    (f f' : P9Pt → ℂ) (hf : Set.EqOn f f' U) (i : Fin 5) :
    Set.EqOn (p9D i f) (p9D i f') U := by
  intro x hx
  have hev : f =ᶠ[nhds x] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  simp only [p9D, hev.fderiv_eq]

/-- A function constant along a line has zero derivative in the direction of the line
(also when it is not differentiable, where `fderiv` is `0`). -/
theorem S_9_1_sum_annihilated_v1.lineInv (g : P9Pt → ℂ) (y v : P9Pt)
    (hg : ∀ t : ℂ, g (y + t • v) = g y) : fderiv ℂ g y v = 0 := by
  by_cases hd : DifferentiableAt ℂ g y
  · have hl : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
      have h := (hasDerivAt_const_add_iff (f := fun t : ℂ => t • v) y).2
        (HasDerivAt.smul_const (hasDerivAt_id' (x := (0 : ℂ))) v)
      rwa [one_smul] at h
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    have hc : (g ∘ fun t : ℂ => y + t • v) = fun _ => g y := funext fun t => hg t
    rw [hc] at h1
    exact h1.unique (hasDerivAt_const (x := (0 : ℂ)) (c := g y))
  · simp [fderiv_zero_of_not_differentiableAt hd]

theorem S_9_1_sum_annihilated_v1.e3c (y : P9Pt) (t : ℂ) (j : Fin 5) (h : j ≠ 3) :
    (y + t • (Pi.single 3 1 : P9Pt) : P9Pt) j = y j := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]

theorem S_9_1_sum_annihilated_v1.posInv (F : P9Base → ℂ) (y : P9Pt) (t : ℂ) :
    p9PosLift F (y + t • (Pi.single 3 1 : P9Pt) : P9Pt) = p9PosLift F y := by
  have hc : p9PosChart (y + t • (Pi.single 3 1 : P9Pt) : P9Pt) = p9PosChart y := by
    unfold p9PosChart
    rw [S_9_1_sum_annihilated_v1.e3c y t 0 (by decide),
      S_9_1_sum_annihilated_v1.e3c y t 1 (by decide),
      S_9_1_sum_annihilated_v1.e3c y t 4 (by decide)]
  show p9BaseD 1 F (p9PosChart (y + t • (Pi.single 3 1 : P9Pt) : P9Pt))
      - (y + t • (Pi.single 3 1 : P9Pt) : P9Pt) 2 * p9BaseD 0 F (p9PosChart (y + t • (Pi.single 3 1 : P9Pt) : P9Pt))
      = p9BaseD 1 F (p9PosChart y) - y 2 * p9BaseD 0 F (p9PosChart y)
  rw [hc, S_9_1_sum_annihilated_v1.e3c y t 2 (by decide)]

theorem S_9_1_sum_annihilated_v1.posD3 (F : P9Base → ℂ) (y : P9Pt) :
    fderiv ℂ (p9PosLift F) y (Pi.single 3 1) = 0 :=
  S_9_1_sum_annihilated_v1.lineInv _ y _ (S_9_1_sum_annihilated_v1.posInv F y)

theorem S_9_1_sum_annihilated_v1.tauc (y : P9Pt) (t : ℂ) (j : Fin 5) :
    (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) j =
      y j + t * ((Pi.single 1 1 : P9Pt) j - y 2 * (Pi.single 0 1 : P9Pt) j) := rfl

theorem S_9_1_sum_annihilated_v1.tc0 (y : P9Pt) (t : ℂ) :
    (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) 0 = y 0 - t * y 2 := by
  rw [S_9_1_sum_annihilated_v1.tauc, Pi.single_eq_of_ne (show (0 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_same]
  ring

theorem S_9_1_sum_annihilated_v1.tc1 (y : P9Pt) (t : ℂ) :
    (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) 1 = y 1 + t := by
  rw [S_9_1_sum_annihilated_v1.tauc, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 0 by decide)]
  ring

theorem S_9_1_sum_annihilated_v1.tcn (y : P9Pt) (t : ℂ) (j : Fin 5) (h1 : j ≠ 1)
    (h0 : j ≠ 0) : (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) j = y j := by
  rw [S_9_1_sum_annihilated_v1.tauc, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h0]
  ring

theorem S_9_1_sum_annihilated_v1.negInv (G : P9Base → ℂ) (y : P9Pt) (t : ℂ) :
    p9NegLift G (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) = p9NegLift G y := by
  have hφ : p9NegChart (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) =
      p9NegChart y := by
    unfold p9NegChart
    rw [S_9_1_sum_annihilated_v1.tc0, S_9_1_sum_annihilated_v1.tc1,
      S_9_1_sum_annihilated_v1.tcn y t 2 (by decide) (by decide),
      S_9_1_sum_annihilated_v1.tcn y t 3 (by decide) (by decide),
      S_9_1_sum_annihilated_v1.tcn y t 4 (by decide) (by decide)]
    rw [show -(y 0 - t * y 2) - y 2 * (y 1 + t) - y 4 * y 3 = -y 0 - y 2 * y 1 - y 4 * y 3 by
      ring]
  show -p9BaseD 1 G (p9NegChart (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt))
      + (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) 4
        * p9BaseD 0 G (p9NegChart (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt))
      = -p9BaseD 1 G (p9NegChart y) + y 4 * p9BaseD 0 G (p9NegChart y)
  rw [hφ, S_9_1_sum_annihilated_v1.tcn y t 4 (by decide) (by decide)]

/-- The map `τ_t(z) = z + t (e_1 - z_2 e_0)` is differentiable and its derivative fixes `e_3`. -/
theorem S_9_1_sum_annihilated_v1.htau (t : ℂ) (z : P9Pt) : ∃ A : P9Pt →L[ℂ] P9Pt,
    HasFDerivAt (fun z : P9Pt => z + t • ((Pi.single 1 1 : P9Pt) - z 2 • Pi.single 0 1)) A z ∧
    A (Pi.single 3 1) = Pi.single 3 1 := by
  refine ⟨_, (hasFDerivAt_id (𝕜 := ℂ) z).fun_add
    ((((hasFDerivAt_apply (𝕜 := ℂ) 2 z).smul_const (Pi.single 0 1 : P9Pt)).const_sub
      (Pi.single 1 1 : P9Pt)).fun_const_smul t), ?_⟩
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide), zero_smul, neg_zero, smul_zero,
    add_zero]

/-- `∂_s N` is invariant under `τ_t` whenever `N` is. -/
theorem S_9_1_sum_annihilated_v1.inv3 (N : P9Pt → ℂ)
    (hN : ∀ (y : P9Pt) (t : ℂ),
      N (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) = N y)
    (y : P9Pt) (t : ℂ) :
    p9D 3 N (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) = p9D 3 N y := by
  obtain ⟨A, hA, hA3⟩ := S_9_1_sum_annihilated_v1.htau t y
  have he : (N ∘ fun z : P9Pt => z + t • ((Pi.single 1 1 : P9Pt) - z 2 • Pi.single 0 1)) = N :=
    funext fun w => hN w t
  show fderiv ℂ N (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) (Pi.single 3 1) =
    fderiv ℂ N y (Pi.single 3 1)
  by_cases hd : DifferentiableAt ℂ N (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt)
  · have hc := hd.hasFDerivAt.comp y hA
    rw [he] at hc
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hA3]
  · have hy : ¬ DifferentiableAt ℂ N y := by
      intro hdy
      apply hd
      obtain ⟨B, hB, -⟩ := S_9_1_sum_annihilated_v1.htau (-t)
        (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt)
      have hback : (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt)
          + (-t) • ((Pi.single 1 1 : P9Pt)
            - (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) 2 • Pi.single 0 1) = y := by
        rw [S_9_1_sum_annihilated_v1.tcn y t 2 (by decide) (by decide), neg_smul,
          add_neg_cancel_right]
      have hdy' : DifferentiableAt ℂ N ((y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt)
          + (-t) • ((Pi.single 1 1 : P9Pt)
            - (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) 2 • Pi.single 0 1)) := by
        rw [hback]
        exact hdy
      have hc : DifferentiableAt ℂ
          (N ∘ fun z : P9Pt => z + (-t) • ((Pi.single 1 1 : P9Pt) - z 2 • Pi.single 0 1))
          (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) :=
        DifferentiableAt.comp (g := N)
          (f := fun z : P9Pt => z + (-t) • ((Pi.single 1 1 : P9Pt) - z 2 • Pi.single 0 1))
          (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) hdy' hB.differentiableAt
      have he' : (N ∘ fun z : P9Pt => z + (-t) • ((Pi.single 1 1 : P9Pt) - z 2 • Pi.single 0 1))
          = N := funext fun w => hN w (-t)
      rw [he'] at hc
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hy]

/-- `T g = ∂_b g - r ∂_a g` vanishes for every `g` invariant under all `τ_t`. -/
theorem S_9_1_sum_annihilated_v1.tkill (g : P9Pt → ℂ)
    (hg : ∀ (y : P9Pt) (t : ℂ),
      g (y + t • ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) : P9Pt) = g y)
    (y : P9Pt) : p9D 1 g y - y 2 * p9D 0 g y = 0 := by
  have h := S_9_1_sum_annihilated_v1.lineInv g y
    ((Pi.single 1 1 : P9Pt) - y 2 • Pi.single 0 1) (hg y)
  rw [map_sub, map_smul, smul_eq_mul] at h
  exact h

theorem S_9_1_sum_annihilated_v1.posChartD (y : P9Pt) : DifferentiableAt ℂ p9PosChart y := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact differentiableAt_apply 0 y
  · exact differentiableAt_apply 1 y
  · exact differentiableAt_apply 4 y

theorem S_9_1_sum_annihilated_v1 : T_9_1_sum_annihilated := by
  unfold T_9_1_sum_annihilated
  intro U hU h hh x hx
  obtain ⟨h1, ⟨F, V, -, hmap, hF, heq1⟩, h2, ⟨G, _, _, _, _, heq2⟩, heq⟩ := hh
  have hPN : Set.EqOn h (fun y => p9PosLift F y + p9NegLift G y) U := fun y hy => by
    rw [heq hy, Pi.add_apply, heq1 hy, heq2 hy]
  have hDF : ∀ (i : Fin 3) (w : P9Base), w ∈ V → DifferentiableAt ℂ (p9BaseD i F) w :=
    fun i w hw => (hF.fderiv w hw).differentiableAt.clm_apply (differentiableAt_const _)
  have hPd : ∀ y ∈ U, DifferentiableAt ℂ (p9PosLift F) y := fun y hy =>
    ((hDF 1 _ (hmap hy)).comp y (S_9_1_sum_annihilated_v1.posChartD y)).fun_sub
      ((differentiableAt_apply (𝕜 := ℂ) 2 y).fun_mul
        ((hDF 0 _ (hmap hy)).comp y (S_9_1_sum_annihilated_v1.posChartD y)))
  have hsplit : Set.EqOn (p9D 3 (fun y => p9PosLift F y + p9NegLift G y))
      (p9D 3 (p9NegLift G)) U := by
    intro y hy
    show fderiv ℂ (fun y => p9PosLift F y + p9NegLift G y) y (Pi.single 3 1) =
      fderiv ℂ (p9NegLift G) y (Pi.single 3 1)
    by_cases hN : DifferentiableAt ℂ (p9NegLift G) y
    · rw [fderiv_fun_add (hPd y hy) hN, add_apply, S_9_1_sum_annihilated_v1.posD3 F y,
        zero_add]
    · have hS : ¬ DifferentiableAt ℂ (fun y => p9PosLift F y + p9NegLift G y) y := by
        intro hd
        apply hN
        have hd2 := hd.fun_sub (hPd y hy)
        have e : (fun z => p9PosLift F z + p9NegLift G z - p9PosLift F z) = p9NegLift G :=
          funext fun z => add_sub_cancel_left _ _
        rw [e] at hd2
        exact hd2
      rw [fderiv_zero_of_not_differentiableAt hS, fderiv_zero_of_not_differentiableAt hN]
  have d3 := S_9_1_sum_annihilated_v1.partial_eqOn U hU _ _
    (S_9_1_sum_annihilated_v1.partial_eqOn U hU _ _ hPN 3)
  have d3' := S_9_1_sum_annihilated_v1.partial_eqOn U hU _ _ hsplit
  show p9D 1 (p9D 3 h) x - x 2 * p9D 0 (p9D 3 h) x = 0
  rw [d3 1 hx, d3 0 hx, d3' 1 hx, d3' 0 hx]
  exact S_9_1_sum_annihilated_v1.tkill _
    (S_9_1_sum_annihilated_v1.inv3 _ (S_9_1_sum_annihilated_v1.negInv G)) x

end ProjectiveTwistorEinsteinGerms.Cards
