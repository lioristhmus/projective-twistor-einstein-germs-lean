module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_family_local_product_gluing_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric
open scoped BigOperators

theorem S_h_4c2d_joint_family_local_product_gluing_v1_v1 :
    T_h_4c2d_joint_family_local_product_gluing_v1 := by
  classical
  intro E _ _ m Ω U P hΩ hU hCone hLocal
  refine ⟨⟨hΩ,hU,hCone,?_,?_⟩,?_⟩
  · intro p hp d hd q hq
    obtain ⟨Ω',U',hp',hq',_,_,h⟩ := hLocal p hp q hq
    exact h.1.2.2.2.1 p hp' d hd q hq'
  · intro r
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨Ω',U',hp',hq',_,_,h⟩ := hLocal x.1 hx.1 x.2 hx.2
      exact (h.1.2.2.2.2 r).1 x ⟨hp',hq'⟩
    · intro p hp q hq c hc
      obtain ⟨Ω',U',hp',hq',_,_,h⟩ := hLocal p hp q hq
      exact (h.1.2.2.2.2 r).2 p hp' q hq' c hc
  · intro S K hS hSΩ hK hKU
    have hAround : ∀ x : S ×ˢ K, ∃ (r s M A : ℝ),
        0 < r ∧ 0 < s ∧ f1DropHasUniformGevrey (S ∩ closedBall x.1.1 r)
          (K ∩ closedBall x.1.2 s) (fun p => f1ToDrop m (P p)) M A := by
      intro x
      obtain ⟨Ω',U',hp',hq',_,_,h⟩ :=
        hLocal x.1.1 (hSΩ x.2.1) x.1.2 (hKU x.2.2)
      obtain ⟨R,hR,hRB⟩ := Metric.isOpen_iff.mp h.1.1 x.1.1 hp'
      obtain ⟨L,hL,hLB⟩ := Metric.isOpen_iff.mp h.1.2.1 x.1.2 hq'
      have hr : 0 < R/2 := by linarith
      have hs : 0 < L/2 := by linarith
      have hrR : R/2 < R := by linarith
      have hsL : L/2 < L := by linarith
      obtain ⟨M,A,hB⟩ := h.2 (S ∩ closedBall x.1.1 (R/2))
        (K ∩ closedBall x.1.2 (L/2)) (hS.inter_right Metric.isClosed_closedBall)
        (inter_subset_right.trans ((closedBall_subset_ball hrR).trans hRB))
        (hK.inter_right Metric.isClosed_closedBall)
        (inter_subset_right.trans ((closedBall_subset_ball hsL).trans hLB))
      exact ⟨R/2,L/2,M,A,hr,hs,hB⟩
    choose r s M A hr hs hB using hAround
    let V : (S ×ˢ K) → Set (E × F1PhasePt) :=
      fun x => ball x.1.1 (r x) ×ˢ ball x.1.2 (s x)
    have hVo : ∀ x, IsOpen (V x) := fun _ => isOpen_ball.prod isOpen_ball
    have hCov : S ×ˢ K ⊆ ⋃ x, V x := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩),mem_ball_self (hs ⟨x,hx⟩)⟩
    obtain ⟨t,ht⟩ := (hS.prod hK).elim_finite_subcover V hVo hCov
    let M' := ∑ x ∈ t, M x
    let A' := 1 + ∑ x ∈ t, A x
    have hM' : 0 ≤ M' := Finset.sum_nonneg (fun x _ => (hB x).1)
    have hA' : 0 < A' := by
      have hSum : 0 ≤ ∑ x ∈ t, A x := Finset.sum_nonneg (fun x _ => (hB x).2.1.le)
      dsimp [A']
      linarith
    refine ⟨M',A',hM',hA',fun p hp => ⟨hM',hA',?_⟩⟩
    intro n q hq
    have hmem : (p,q) ∈ ⋃ x ∈ t, V x := ht ⟨hp,hq⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x,hxt,hx⟩ := hmem
    have hMle : M x ≤ M' := Finset.single_le_sum (fun y _ => (hB y).1) hxt
    have hA0 : A x ≤ ∑ y ∈ t, A y := Finset.single_le_sum (fun y _ => (hB y).2.1.le) hxt
    have hAle : A x ≤ A' := by dsimp [A']; linarith
    have hP := ((hB x).2.2 p ⟨hp,ball_subset_closedBall hx.1⟩).2.2 n q
      ⟨hq,ball_subset_closedBall hx.2⟩
    exact hP.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hMle (pow_le_pow_left₀ (hB x).2.1.le hAle _) (pow_nonneg (hB x).2.1.le _) hM')
      (Nat.cast_nonneg _))

end ProjectiveTwistorEinsteinGerms.Cards
end
