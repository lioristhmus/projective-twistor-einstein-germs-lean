module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_holo_contact

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

theorem S_9_7_stored_zero_reference_v1_v1 (hFlat : T_5_flat_charts_holo_contact) :
    T_9_7_stored_zero_reference_v1 := by
  intro k P a W B hB p hp i j z hz Y₀ S₀ hFlatPoint
  have h0 : (0 : ℂ) ∈ Metric.closedBall 0 B.Tc :=
    Metric.mem_closedBall_self (zero_lt_one.trans hB.2.2.1).le
  have h := hB.2.2.2.2.2.2.2.2 p hp 0 h0
  have hGeometry := h.2.2.2.2.1
  have hCentral := h.2.2.2.2.2.2.1
  have hChart := h.2.2.1
  have hRay := h.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 S₀.1 S₀.2.1 S₀.2.2.1 := hRay.1.1.1
  have hContact : IsHoloContact S₀.1 S₀.2.1 S₀.2.2.1 S₀.2.2.2.1 S₀.2.2.2.2.1 := hRay.1.1.2.1
  have hCenter : z ∈ S₀.2.1 i j := (hCentral.2.2.2.2.2.2 i j z hz).1
  have hOpen : IsOpen (S₀.2.1 i j) := (hAtlas.2.1 i j).1
  have hFlatOpen : IsOpen (k5Overlap i j) := by
    have hNonzero (C : Prop) (d : Fin 5) : IsOpen {x : P9Pt | C → x d ≠ 0} := by
      by_cases hC : C
      · rw [show {x : P9Pt | C → x d ≠ 0} = (fun x : P9Pt => x d) ⁻¹' {v : ℂ | v ≠ 0} by
          ext x
          simp [hC]]
        exact isOpen_ne.preimage (continuous_apply d)
      · simp [hC]
    exact (hNonzero (i.1 ≠ j.1) 4).inter (hNonzero (i.2 ≠ j.2) 2)
  obtain ⟨D, hD, hDo, hzD⟩ := mem_nhds_iff.mp hFlatPoint
  let U := (D ∩ S₀.2.1 i j) ∩ k5Overlap i j
  have hUo : IsOpen U := (hDo.inter hOpen).inter hFlatOpen
  have hzU : z ∈ U := ⟨⟨hzD, hCenter⟩, hz.2.1⟩
  have hPoint : Set.EqOn (S₀.2.2.1 i j) (k5Transition i j) U := by
    intro y hy
    exact (hGeometry.2.2.2.2.2.2.2.2.2 i j y hy.1.2).1.trans (hD hy.1.1)
  have hMult : Set.EqOn (Y₀ (.multiplier i j false)) (k5Multiplier i j) U := by
    change ∀ (y : P9Pt), y ∈ U → Y₀ (.multiplier i j false) y = k5Multiplier i j y
    intro y hy
    let e : P9Pt := Pi.single 0 1
    have heval : k5AlphaCLM y e = 1 := by simp [k5AlphaCLM, e]
    have hEq : S₀.2.2.1 i j =ᶠ[𝓝 y] k5Transition i j :=
      Filter.eventually_of_mem (hUo.mem_nhds hy) fun x hx => hPoint hx
    have hIn1 : y ∈ S₀.1 i := (hAtlas.2.1 i j).2 hy.1.2
    have hIn2 : S₀.2.2.1 i j y ∈ S₀.1 j :=
      (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hy.1.2)
    have hDeriv : fderiv ℂ (S₀.2.2.1 i j) y = fderiv ℂ (k5Transition i j) y := hEq.fderiv_eq
    have pull := hContact.2.2.2.2 i j y hy.1.2 e
    rw [hChart.1 i y hIn1, hChart.1 j _ hIn2, hPoint hy, hDeriv, heval, mul_one] at pull
    have hStored := (hGeometry.2.2.2.2.2.2.2.2.2 i j y hy.1.2).2.1
    have hFlatPull := hFlat.2.2.2.2 i j y hy.2 e
    rw [heval, mul_one] at hFlatPull
    exact hStored.symm.trans (pull.symm.trans hFlatPull)
  refine ⟨U, hUo, hzU, fun _ hy => hy.1.2, inter_subset_right, hPoint, hMult, ?_⟩
  intro q hq
  unfold f1ContactSymplect
  rw [hD hq.2.1.1, hMult hq.2]

end ProjectiveTwistorEinsteinGerms.Cards

end
