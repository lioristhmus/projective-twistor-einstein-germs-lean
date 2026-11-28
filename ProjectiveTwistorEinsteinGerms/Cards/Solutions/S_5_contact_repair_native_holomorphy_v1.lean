module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_native_holomorphy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_holo
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Set

theorem S_5_contact_repair_native_holomorphy_v1.main
    (split : T_p1p1_cech_laurent_split_holo)    (r R : ℝ) (hr : 1 < r) (hR : r < R)
    (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (hc : IsP1P1Cochain2 R c) :
    IsP1P1Cochain1 r (contactRepairNativeEdges r c) := by
  let ann := fun t : ℝ => {z : ℂ | t⁻¹ < ‖z‖ ∧ ‖z‖ < t}
  let V := ann R ×ˢ ann R
  let U := ann R ×ˢ ball (0:ℂ) r
  let F := fun x y => c contactRepairNN contactRepairNS contactRepairSS (x,y) -
                      c contactRepairNN contactRepairSN contactRepairSS (x,y)
  let N := fun z : ℂ × ℂ => p1LaurentNorth r (F z.1) z.2
  let S := fun z : ℂ × ℂ => p1LaurentSouth r (F z.1) z.2
  have rp := zero_lt_one.trans hr
  have wide {z : ℂ} (hz : z ∈ ann r) : z ∈ ann R :=
    ⟨(inv_anti₀ rp hR.le).trans_lt hz.1,hz.2.trans hR⟩
  have invert {z : ℂ} (hz : z ∈ ann r) : z⁻¹ ∈ ann r := by
    have zp := (inv_pos.mpr rp).trans hz.1
    change r⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < r
    rw [norm_inv]
    exact ⟨(inv_lt_inv₀ rp zp).mpr hz.2,(inv_lt_comm₀ zp rp).mpr hz.1⟩
  have triple (i j k : P1P1Chart) : V ⊆ p1p1Overlap3 R i j k :=
    fun _ z => ⟨⟨z.1.2,fun _ => z.1.1⟩,z.2.2,fun _ => z.2.1⟩
  have face (i j k : P1P1Chart) : DifferentiableOn ℂ (c i j k) V :=
    (hc i j k).mono (triple i j k)
  have ad : IsOpen (ann R) := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨north,south⟩ := split ℂ (ann R) F r R ad hr hR
    ((face contactRepairNN contactRepairNS contactRepairSS).fun_sub
      (face contactRepairNN contactRepairSN contactRepairSS))
  have aN : DifferentiableOn ℂ N U := north
  have aS : DifferentiableOn ℂ S U := south
  have horizontal (i j : P1P1Chart) (h : i.1 ≠ j.1) : p1p1Overlap r i j ⊆ U := by
    intro z hz
    exact ⟨wide ⟨hz.1.2 h,hz.1.1⟩,mem_ball_zero_iff.mpr hz.2.1⟩
  have diag (i j : P1P1Chart) (hx : i.1 ≠ j.1) (hy : i.2 ≠ j.2) :
      p1p1Overlap r i j ⊆ ann r ×ˢ ann r :=
    fun _ hz => ⟨⟨hz.1.2 hx,hz.1.1⟩,hz.2.2 hy,hz.2.1⟩
  have n01 : DifferentiableOn ℂ N (p1p1Overlap r contactRepairNN contactRepairSN) :=
    aN.mono (horizontal _ _ (by decide))
  have s23 : DifferentiableOn ℂ (fun z : ℂ × ℂ => z.2 ^ 2 * S z)
      (p1p1Overlap r contactRepairNS contactRepairSS) :=
    (differentiable_snd.differentiableOn.pow 2).fun_mul (aS.mono (horizontal _ _ (by decide)))
  have d03 := diag contactRepairNN contactRepairSS (by decide) (by decide)
  have n03 := (aN.mono (horizontal contactRepairNN contactRepairSS (by decide))).fun_sub
    ((face contactRepairNN contactRepairSN contactRepairSS).mono (fun z hz =>
      ⟨wide (d03 hz).1,wide (d03 hz).2⟩))
  let D := p1p1Overlap r contactRepairSN contactRepairNS
  let flip := fun z : ℂ × ℂ => (z.1⁻¹,z.2)
  have d12 := diag contactRepairSN contactRepairNS (by decide) (by decide)
  have af : DifferentiableOn ℂ flip D := (differentiable_fst.differentiableOn.inv (fun z hz =>
    norm_pos_iff.mp ((inv_pos.mpr rp).trans (d12 hz).1.1))).prodMk differentiable_snd.differentiableOn
  have fV : MapsTo flip D V := fun z hz => ⟨wide (invert (d12 hz).1),wide (d12 hz).2⟩
  have fU : MapsTo flip D U := fun z hz => ⟨wide (invert (d12 hz).1),mem_ball_zero_iff.mpr (d12 hz).2.2⟩
  have n12 := differentiable_fst.differentiableOn.fun_mul
    (((face contactRepairNN contactRepairSN contactRepairNS).comp af fV).fun_sub (aN.comp af fU))
  intro i j
  obtain ⟨i₁,i₂⟩ := i; obtain ⟨j₁,j₂⟩ := j
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂
  all_goals first | exact n01 | exact s23 | exact n12 | exact n03 | exact differentiableOn_const (0:ℂ)

theorem S_5_contact_repair_native_holomorphy_v1 (h1 : T_p1p1_cech_laurent_split_holo) : T_5_contact_repair_native_holomorphy :=
  @S_5_contact_repair_native_holomorphy_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
