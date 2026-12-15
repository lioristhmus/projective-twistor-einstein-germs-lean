module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_normal_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_framed_curvature_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_jet_negative_weyl_vanishes

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- A marked normal Einstein metric on a ball is a marked Einstein germ. -/
theorem S_7_2_normal_negative_weyl_vanishes_v1.germ_of_normal (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) : IsMarkedEinsteinGerm Λ g := by
  obtain ⟨hρ, h0, hball⟩ := hg
  have hn : Metric.ball (0 : Point) ρ ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hρ
  refine ⟨(hball 0 (Metric.mem_ball_self hρ)).1, ?_, h0, ?_⟩
  · filter_upwards [hn] with y hy using (hball y hy).2.2.1
  · filter_upwards [hn] with y hy using (hball y hy).2.2.2.1

/-- The readout is linear in the tensor. -/
def S_7_2_normal_negative_weyl_vanishes_v1.readLin (A B C D : SpinIndex) :
    OrderZeroCurvature.Tensor →ₗ[ℂ] ℂ where
  toFun T := OrderZeroCurvature.readMinus T A B C D
  map_add' T T' := by
    simp only [OrderZeroCurvature.readMinus, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [OrderZeroCurvature.readMinus, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

/-- Summation commutes with the readout. -/
theorem S_7_2_normal_negative_weyl_vanishes_v1.read_hasSum {T : ℕ → OrderZeroCurvature.Tensor}
    {S : OrderZeroCurvature.Tensor} (h : ∀ a b c d, HasSum (fun n => T n a b c d) (S a b c d))
    (A B C D : SpinIndex) :
    HasSum (fun n => OrderZeroCurvature.readMinus (T n) A B C D)
      (OrderZeroCurvature.readMinus S A B C D) := by
  unfold OrderZeroCurvature.readMinus
  refine HasSum.mul_left _ ?_
  refine hasSum_sum fun a' _ => hasSum_sum fun b' _ => hasSum_sum fun c' _ =>
    hasSum_sum fun d' _ => ?_
  exact HasSum.mul_left _ (h _ _ _ _)

/-- The scalar part, written as a radial series supported in order `0`. -/
theorem S_7_2_normal_negative_weyl_vanishes_v1.scalar_hasSum (Λ : ℂ) (x : Point)
    (a b c d : Index) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * ∑ w : Fin n → Index,
        (∏ i : Fin n, x (w i)) * FiniteCurvature.scalarJet n Λ w a b c d)
      (OrderZeroCurvature.scalarPart Λ a b c d) := by
  have h0 : ((Nat.factorial 0 : ℂ))⁻¹ * ∑ w : Fin 0 → Index,
      (∏ i : Fin 0, x (w i)) * FiniteCurvature.scalarJet 0 Λ w a b c d =
      OrderZeroCurvature.scalarPart Λ a b c d := by
    simp [FiniteCurvature.scalarJet]
  rw [← h0]
  refine hasSum_single 0 fun n hn => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [FiniteCurvature.scalarJet]

theorem S_7_2_normal_negative_weyl_vanishes_v1 (h₁ : T_7_2_framed_curvature_taylor)
    (h₂ : T_7_2_jet_negative_weyl_vanishes) : T_7_2_normal_negative_weyl_vanishes := by
  have hT := h₁
  unfold T_7_2_framed_curvature_taylor at hT
  have hJ := h₂
  unfold T_7_2_jet_negative_weyl_vanishes at hJ
  unfold T_7_2_normal_negative_weyl_vanishes
  intro Λ g ρ E hg hE hU x hx A B C D
  have hgerm := S_7_2_normal_negative_weyl_vanishes_v1.germ_of_normal Λ g ρ hg
  have hsum : ∀ a b c d : Index, HasSum (fun n : ℕ => (∑ w : Fin n → Index,
      (((n.factorial : ℂ))⁻¹ * ∏ i : Fin n, x (w i)) • markJetWeyl Λ g n w) a b c d)
      (OrderZeroCurvature.weylPart Λ (framedCurvature g E x) a b c d) := by
    intro a b c d
    have h3 := (hT Λ g ρ E hg hE x hx a b c d).sub
      (S_7_2_normal_negative_weyl_vanishes_v1.scalar_hasSum Λ x a b c d)
    show HasSum _ (framedCurvature g E x a b c d - OrderZeroCurvature.scalarPart Λ a b c d)
    convert h3 using 1
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, markJetWeyl]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hR := S_7_2_normal_negative_weyl_vanishes_v1.read_hasSum hsum A B C D
  have hz : ∀ n : ℕ, OrderZeroCurvature.readMinus (∑ w : Fin n → Index,
      (((n.factorial : ℂ))⁻¹ * ∏ i : Fin n, x (w i)) • markJetWeyl Λ g n w) A B C D = 0 := by
    intro n
    show S_7_2_normal_negative_weyl_vanishes_v1.readLin A B C D _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul]
    show _ • OrderZeroCurvature.readMinus (markJetWeyl Λ g n w) A B C D = 0
    rw [hJ Λ g hgerm hU n w A B C D, smul_zero]
  simp only [hz] at hR
  exact hR.unique hasSum_zero

end ProjectiveTwistorEinsteinGerms.Cards
