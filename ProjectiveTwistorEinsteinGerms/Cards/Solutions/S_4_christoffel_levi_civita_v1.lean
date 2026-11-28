module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_christoffel_levi_civita

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Filter Topology

theorem S_4_christoffel_levi_civita_v1.first_symm (g : MetricField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) (i b c : Index) :
    metricFirst g x i b c = metricFirst g x i c b := by
  unfold metricFirst coordPartial
  apply Filter.EventuallyEq.deriv_eq
  have ht : Tendsto (shift x i) (𝓝 0) (𝓝 x) := by
    have h := (continuous_shift x i).tendsto 0
    rwa [shift_zero] at h
  filter_upwards [ht.eventually hsym] with t ht using ht b c

theorem S_4_christoffel_levi_civita_v1 : T_4_christoffel_levi_civita := by
  intro g inv x hgi hsym
  have hsx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  have hfirst := S_4_christoffel_levi_civita_v1.first_symm g x hsym
  have hlowsym : ∀ a b d, lowerConnection (metricFirst g x) a b d =
      lowerConnection (metricFirst g x) b a d := by
    intro a b d
    unfold lowerConnection
    rw [hfirst d a b]
    ring
  refine ⟨?_, ?_⟩
  · intro a b m
    simp only [connection, hlowsym a b]
  · intro a b c
    have hl := lower_connection g inv x hgi
    have e1 : ∑ m, connection g inv x a b m * g x m c =
        lowerConnection (metricFirst g x) a b c := by
      rw [← hl a b c]
      exact Finset.sum_congr rfl (fun m _ => by rw [hsx m c, mul_comm])
    have e2 : ∑ m, connection g inv x a c m * g x b m =
        lowerConnection (metricFirst g x) a c b := by
      rw [← hl a c b]
      exact Finset.sum_congr rfl (fun m _ => by rw [mul_comm])
    rw [Finset.sum_add_distrib, e1, e2]
    unfold lowerConnection
    rw [hfirst a c b]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
