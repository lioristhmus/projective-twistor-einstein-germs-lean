module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_obstruction_nonzero

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- In an open set, every point can be moved by a nonzero multiple of any vector. -/
theorem S_9_1_obstruction_nonzero_v1.perturb (W : Set P9Pt) (hW : IsOpen W) (x : P9Pt)
    (hx : x ∈ W) (v : P9Pt) : ∃ t : ℂ, t ≠ 0 ∧ x + t • v ∈ W := by
  have hc : Continuous (fun t : ℂ => x + t • v) := by fun_prop
  have hmem : (fun t : ℂ => x + t • v) ⁻¹' W ∈ nhds (0 : ℂ) := by
    apply hc.continuousAt.preimage_mem_nhds
    show W ∈ nhds (x + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hW.mem_nhds hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨((ε / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (half_pos hε).ne', hball ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem S_9_1_obstruction_nonzero_v1.c0 (y : P9Pt) (t : ℂ) (i j : Fin 5) (h : j ≠ i) :
    (y + t • (Pi.single i 1 : P9Pt)) j = y j := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]

theorem S_9_1_obstruction_nonzero_v1.c1 (y : P9Pt) (t : ℂ) (i : Fin 5) :
    (y + t • (Pi.single i 1 : P9Pt)) i = y i + t := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

theorem S_9_1_obstruction_nonzero_v1 : T_9_1_obstruction_nonzero := by
  unfold T_9_1_obstruction_nonzero
  intro U hU hne hsub
  obtain ⟨x0, hx0⟩ := hne
  have hr : ∀ y ∈ U, y 2 ≠ 0 := fun y hy => (show y 2 ≠ 0 ∧ y 4 ≠ 0 from hsub hy).1
  have hz : ∀ y ∈ U, y 4 ≠ 0 := fun y hy => (show y 2 ≠ 0 ∧ y 4 ≠ 0 from hsub hy).2
  have hW1 : IsOpen (U ∩ {y : P9Pt | y 0 ≠ 0}) :=
    hU.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨x1, hx1⟩ : (U ∩ {y : P9Pt | y 0 ≠ 0}).Nonempty := by
    by_cases h : x0 0 = 0
    · obtain ⟨t, ht, hmem⟩ := S_9_1_obstruction_nonzero_v1.perturb U hU x0 hx0 (Pi.single 0 1)
      refine ⟨_, hmem, ?_⟩
      show (x0 + t • (Pi.single 0 1 : P9Pt)) 0 ≠ 0
      rw [S_9_1_obstruction_nonzero_v1.c1, h, zero_add]
      exact ht
    · exact ⟨x0, hx0, h⟩
  have hW2 : IsOpen (U ∩ {y : P9Pt | y 0 ≠ 0} ∩ {y : P9Pt | y 2 * y 1 + y 4 * y 3 ≠ 0}) :=
    hW1.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨x2, hx2⟩ :
      (U ∩ {y : P9Pt | y 0 ≠ 0} ∩ {y : P9Pt | y 2 * y 1 + y 4 * y 3 ≠ 0}).Nonempty := by
    by_cases h : x1 2 * x1 1 + x1 4 * x1 3 = 0
    · obtain ⟨t, ht, hmem⟩ := S_9_1_obstruction_nonzero_v1.perturb _ hW1 x1 hx1 (Pi.single 1 1)
      refine ⟨_, hmem, ?_⟩
      show (x1 + t • (Pi.single 1 1 : P9Pt)) 2 * (x1 + t • (Pi.single 1 1 : P9Pt)) 1
          + (x1 + t • (Pi.single 1 1 : P9Pt)) 4 * (x1 + t • (Pi.single 1 1 : P9Pt)) 3 ≠ 0
      rw [S_9_1_obstruction_nonzero_v1.c1,
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (2 : Fin 5) ≠ 1 by decide),
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (4 : Fin 5) ≠ 1 by decide),
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (3 : Fin 5) ≠ 1 by decide)]
      rw [show x1 2 * (x1 1 + t) + x1 4 * x1 3 = (x1 2 * x1 1 + x1 4 * x1 3) + x1 2 * t by ring,
        h, zero_add]
      exact mul_ne_zero (hr x1 hx1.1) ht
    · exact ⟨x1, hx1, h⟩
  obtain ⟨x3, hx3⟩ :
      (U ∩ {y : P9Pt | y 0 ≠ 0} ∩ {y : P9Pt | y 2 * y 1 + y 4 * y 3 ≠ 0}
        ∩ {y : P9Pt | y 0 + y 2 * y 1 + y 4 * y 3 ≠ 0}).Nonempty := by
    by_cases h : x2 0 + x2 2 * x2 1 + x2 4 * x2 3 = 0
    · obtain ⟨t, ht, hmem⟩ := S_9_1_obstruction_nonzero_v1.perturb _ hW2 x2 hx2 (Pi.single 0 1)
      refine ⟨_, hmem, ?_⟩
      show (x2 + t • (Pi.single 0 1 : P9Pt)) 0
          + (x2 + t • (Pi.single 0 1 : P9Pt)) 2 * (x2 + t • (Pi.single 0 1 : P9Pt)) 1
          + (x2 + t • (Pi.single 0 1 : P9Pt)) 4 * (x2 + t • (Pi.single 0 1 : P9Pt)) 3 ≠ 0
      rw [S_9_1_obstruction_nonzero_v1.c1,
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (2 : Fin 5) ≠ 0 by decide),
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (1 : Fin 5) ≠ 0 by decide),
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (4 : Fin 5) ≠ 0 by decide),
        S_9_1_obstruction_nonzero_v1.c0 _ _ _ _ (show (3 : Fin 5) ≠ 0 by decide)]
      rw [show x2 0 + t + x2 2 * x2 1 + x2 4 * x2 3
          = (x2 0 + x2 2 * x2 1 + x2 4 * x2 3) + t by ring, h, zero_add]
      exact ht
    · exact ⟨x2, hx2, h⟩
  have hxU : x3 ∈ U := hx3.1.1.1
  have ha : x3 0 ≠ 0 := hx3.1.1.2
  have hc : x3 2 * x3 1 + x3 4 * x3 3 ≠ 0 := hx3.1.2
  have hu : x3 0 + x3 2 * x3 1 + x3 4 * x3 3 ≠ 0 := hx3.2
  exact ⟨x3, hxU, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hr x3 hxU) (hz x3 hxU))
    ha) hc) hu⟩

end ProjectiveTwistorEinsteinGerms.Cards
