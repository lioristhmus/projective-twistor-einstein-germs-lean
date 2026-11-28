module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_geodesic_frame_identities

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A function continuous at `0` that vanishes on a punctured neighborhood vanishes at `0`. -/
theorem S_4_1_ray_geodesic_frame_identities_v1.zero_of_punctured (φ : ℂ → ℂ)
    (hc : ContinuousAt φ 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), φ s = 0) : φ 0 = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ hs => hs.symm))

/-- Points `s • v` near `s = 0`, `s ≠ 0`, stay in the ball. -/
theorem S_4_1_ray_geodesic_frame_identities_v1.eventually_ball (v : Point) (ρ : ℝ)
    (h0 : ‖(0 : ℂ) • v‖ < ρ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s • v‖ < ρ := by
  have hU : IsOpen {s : ℂ | ‖s • v‖ < ρ} :=
    isOpen_lt (continuous_norm.comp (continuous_id.smul continuous_const)) continuous_const
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds h0), self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

/-- `s ↦ s • v` is analytic. -/
theorem S_4_1_ray_geodesic_frame_identities_v1.smul_analytic (v : Point) (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => s • v) s :=
  analyticAt_id.smul analyticAt_const

theorem S_4_1_ray_geodesic_frame_identities_v1.geodesic_ne (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (v : Point) (t : ℂ) (ht : ‖t • v‖ < ρ)
    (h : t ≠ 0) (m : Index) :
    ∑ a : Index, ∑ b : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v) a b m *
        v a * v b = 0 := by
  obtain ⟨-, -, -, -, hrad⟩ := hg.2.2 _ (mem_ball_zero_iff.2 ht)
  have hm := hrad m
  have e : ∑ a : Index, ∑ b : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v) a b m *
        (t • v) a * (t • v) b =
      t ^ 2 * ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v)
          a b m * v a * v b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e] at hm
  exact (mul_eq_zero.1 hm).resolve_left (pow_ne_zero 2 h)

theorem S_4_1_ray_geodesic_frame_identities_v1.frame_ne (g : MetricField) (ρ : ℝ)
    (F : Point → Matrix Index Index ℂ) (hF : IsRadialFrameOn g ρ F) (v : Point) (t : ℂ)
    (ht : ‖t • v‖ < ρ) (h : t ≠ 0) (m k : Index) :
    fderiv ℂ (fun y => F y m k) (t • v) v +
      ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v)
          a b m * v a * F (t • v) b k = 0 := by
  obtain ⟨-, -, hpar⟩ := hF.2 _ (mem_ball_zero_iff.2 ht)
  have hm := hpar m k
  have e : fderiv ℂ (fun y => F y m k) (t • v) (t • v) +
      ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v)
          a b m * (t • v) a * F (t • v) b k =
      t * (fderiv ℂ (fun y => F y m k) (t • v) v +
        ∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v)
            a b m * v a * F (t • v) b k) := by
    rw [map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e] at hm
  exact (mul_eq_zero.1 hm).resolve_left h

theorem S_4_1_ray_geodesic_frame_identities_v1 : T_4_1_ray_geodesic_frame_identities := by
  unfold T_4_1_ray_geodesic_frame_identities
  intro Λ g ρ F hg hF v t ht
  by_cases h : t = 0
  · subst h
    have hx : (0 : ℂ) • v ∈ Metric.ball (0 : Point) ρ := mem_ball_zero_iff.2 ht
    obtain ⟨hga, hdet, -, -, -⟩ := hg.2.2 _ hx
    obtain ⟨hFa, -, -⟩ := hF.2 _ hx
    have hev := S_4_1_ray_geodesic_frame_identities_v1.eventually_ball v ρ ht
    have hsm := S_4_1_ray_geodesic_frame_identities_v1.smul_analytic v 0
    have hΓ : ∀ a b m : Index, AnalyticAt ℂ (fun s : ℂ =>
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (s • v)
          a b m) 0 := fun a b m =>
      AnalyticAt.comp (f := fun s : ℂ => s • v) (x := 0)
        (ActualMetricCovariantSlotCommutator.analyticAt_connection g _ hga hdet a b m) hsm
    refine ⟨fun m => ?_, fun m k => ?_⟩
    · refine S_4_1_ray_geodesic_frame_identities_v1.zero_of_punctured (fun s : ℂ =>
        ∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (s • v)
            a b m * v a * v b) ?_ ?_
      · refine AnalyticAt.continuousAt (𝕜 := ℂ) ?_
        apply Finset.analyticAt_fun_sum
        intro a _
        apply Finset.analyticAt_fun_sum
        intro b _
        exact ((hΓ a b m).fun_mul analyticAt_const).fun_mul analyticAt_const
      · exact hev.mono fun s hs =>
          S_4_1_ray_geodesic_frame_identities_v1.geodesic_ne Λ g ρ hg v s hs.2 hs.1 m
    · refine S_4_1_ray_geodesic_frame_identities_v1.zero_of_punctured (fun s : ℂ =>
        fderiv ℂ (fun y => F y m k) (s • v) v +
          ∑ a : Index, ∑ b : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (s • v)
              a b m * v a * F (s • v) b k) ?_ ?_
      · have hFan : AnalyticOnNhd ℂ (fun y => F y m k) (Metric.ball (0 : Point) ρ) :=
          fun y hy => (hF.2 y hy).1 m k
        have hfd : AnalyticAt ℂ (fderiv ℂ (fun y => F y m k)) ((0 : ℂ) • v) := hFan.fderiv _ hx
        have hc1 : ContinuousAt (fun s : ℂ => fderiv ℂ (fun y => F y m k) (s • v) v) 0 :=
          (ContinuousAt.comp (f := fun s : ℂ => s • v) (x := 0) hfd.continuousAt
            hsm.continuousAt).clm_apply continuousAt_const
        refine hc1.add (AnalyticAt.continuousAt (𝕜 := ℂ) ?_)
        apply Finset.analyticAt_fun_sum
        intro a _
        apply Finset.analyticAt_fun_sum
        intro b _
        exact ((hΓ a b m).fun_mul analyticAt_const).fun_mul (AnalyticAt.comp (f := fun s : ℂ => s • v) (x := 0) (hFa b k) hsm)
      · exact hev.mono fun s hs =>
          S_4_1_ray_geodesic_frame_identities_v1.frame_ne g ρ F hF v s hs.2 hs.1 m k
  · exact ⟨S_4_1_ray_geodesic_frame_identities_v1.geodesic_ne Λ g ρ hg v t ht h,
      S_4_1_ray_geodesic_frame_identities_v1.frame_ne g ρ F hF v t ht h⟩

end ProjectiveTwistorEinsteinGerms.Cards
