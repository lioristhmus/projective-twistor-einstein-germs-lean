module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_admitted_regular_transport_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_selected_schouten_admission_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_connection_analytic_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


theorem S_j_6_admitted_regular_transport_v6_v1
    (hΛ : T_j_2_selected_schouten_admission_v6)
    (hLT : T_j_2_regular_connection_analytic_v6)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hest : T_4_2_hit_estimates) : T_j_6_admitted_regular_transport_v6 := by
  intro Λ gE ω hg hΦ F γ ρ₀ r K Tm P_LT e φ O_hit T_LT hHit hRad htr hP Φ
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp only [Matrix.mul_one]
  have he := hest gE F γ ρ₀ r K Tm hHit
  obtain ⟨ρ,hρ,hm⟩ := Metric.eventually_nhds_iff.mp ((hΛ.1 Λ gE hg).and hΦ)
  let d := min (ρ / 12) r
  have hdρ : d ≤ ρ / 12 := min_le_left _ _
  have hdr : d ≤ r := min_le_right _ _
  have hd : 0 < d := lt_min (by positivity) hHit.1
  have hdt : 2 * d ≤ Tm := by linarith only [hdr,hHit.2.1,hHit.1]
  have hc (i) (w) (hw : w ∈ canonChart d i) :
      Φ (hitBase i w) = i3InfinityCov (Λ / 6) := by
    apply (hm (show dist (hitBase i w) 0 < ρ from ?_)).2
    rw [dist_zero_right]
    linarith only [hdρ,hd,hw.1]
  refine ⟨d,hd,hdr,?_,?_⟩
  · intro i w hw x k D Γ
    have hx : ‖x‖ < r := hw.1.trans_le hdr
    have hdir := he.1 i w hx hw.2.1 hw.2.2
    have hk : ‖k‖ < K := hdir.2.2
    have htime {t : ℂ} (ht : t ∈ D) : ‖t‖ < Tm :=
      (mem_ball_zero_iff.mp ht).trans_le hdt
    have small (t : ℂ) (ht : t ∈ D) : dist (γ x k t) 0 < ρ := by
      have h₁ := he.2.1 x k t hx hk (htime ht)
      have h₂ : ‖t • k‖ ≤ ‖t‖ * (104/25) := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hdir.1 (norm_nonneg _)
      have h₃ := norm_le_norm_sub_add (γ x k t - x) (t • k)
      have h₄ := norm_le_norm_sub_add (γ x k t) x
      rw [dist_zero_right]
      linarith only [h₁,h₂,h₃,h₄,hdρ,hd,show ‖x‖ < d from hw.1,
        show ‖t‖ < 2*d from mem_ball_zero_iff.mp ht]
    have hact := hP x k hx hk
    have ho : J2IsRayMatrixODEOn D Γ (P_LT x k) := by
      refine ⟨Metric.mem_ball_self (by positivity),hact.1.2.1,?_⟩
      intro t ht a b
      unfold Γ
      rw [(hm (small t ht)).1.2 F _]
      exact hact.1.2.2 t (mem_ball_zero_iff.mpr (htime ht)) a b
    have trace (t) (ht : t ∈ D) : (Γ t).trace = 0 :=
      (hLT.2.1 (hHit.2.2.2.2.2.2.2.2.1 x k t hx hk (htime ht))
        hHit.2.2.2.2.1 hRad _).2.2.2.2
    have hh := hj2.1.2.1 D Γ (P_LT x k) Metric.isOpen_ball (convex_ball _ _) ho trace
    refine ⟨hc i w hw,ho,?_,?_⟩
    · intro H hH t ht
      have eq := hh.2.2.2.2.1 0 ho.1 H hH t ht
      simpa only [ho.2.1,h1inv,Matrix.mul_one] using eq
    · intro t ht
      refine ⟨(hh.1 t ht).1,?_⟩
      have hm₁ : Φ (γ x k t) = i3InfinityCov (Λ/6) := (hm (small t ht)).2
      have hm₂ : Φ x = i3InfinityCov (Λ/6) := hc i w hw
      rw [hm₁,hm₂]
      exact (hact.2 t (htime ht)).1.symm
  · intro i j w hw hi hj τ
    obtain ⟨s,t,hh,_⟩ := (htr i j w hw).2
    have hτ : ∃ s' : ℂ, canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) s' τ :=
      Classical.epsilon_spec (p := fun t' => ∃ s' : ℂ,
        canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) s' t') ⟨t,s,hh⟩
    obtain ⟨s',ht⟩ := hτ
    have hx := hi.1.trans_le hdr
    have hk := (he.1 i w hx hi.2.1 hi.2.2).2.2
    have hm := (he.2.2 d Tm hdr le_rfl i j w _ _ _ hi hj ht).1
    have hmat : T_LT i j w = P_LT (hitBase i w) (canonDir F i w) τ := by
      unfold T_LT j2RayLTTransition
      rw [h1inv,Matrix.one_mul,Matrix.mul_one]
      rfl
    refine ⟨mem_ball_zero_iff.mpr (by linarith only [hm,hd]),hmat,?_⟩
    rw [hc j _ hj, hc i _ hi,hmat]
    exact ((hP _ _ hx hk).2 τ ht.1).1.symm

end ProjectiveTwistorEinsteinGerms.Cards

end
