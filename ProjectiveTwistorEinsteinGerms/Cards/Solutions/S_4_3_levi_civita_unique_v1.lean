module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_levi_civita_unique

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature

/-- Koszul: the lowered coefficients `L a b d = Σ_n Γ a b n g_{nd}` are the lowered
Christoffel symbols. -/
theorem S_4_3_levi_civita_unique_v1.lower (g : MetricField) (x : Point)
    (Γ : Index → Index → Index → ℂ) (hsym : ∀ a b, g x a b = g x b a)
    (htor : ∀ a b m, Γ a b m = Γ b a m)
    (hmet : ∀ a b c, metricFirst g x a b c = ∑ m, (Γ a b m * g x m c + Γ a c m * g x b m))
    (a b d : Index) :
    lowerConnection (metricFirst g x) a b d = ∑ n, Γ a b n * g x n d := by
  have hm : ∀ a b c, metricFirst g x a b c =
      (∑ n, Γ a b n * g x n c) + ∑ n, Γ a c n * g x n b := by
    intro a b c
    rw [hmet a b c, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by rw [hsym b n])
  have hL : ∀ a b d, (∑ n, Γ a b n * g x n d) = ∑ n, Γ b a n * g x n d := by
    intro a b d
    exact Finset.sum_congr rfl (fun n _ => by rw [htor a b n])
  unfold lowerConnection
  rw [hm a b d, hm b a d, hm d a b, hL a d b, hL b d a, hL b a d]
  ring

theorem S_4_3_levi_civita_unique_v1 : T_4_3_levi_civita_unique := by
  intro g inv x Γ hgi hsym htor hmet a b m
  have hig : inv x * g x = 1 := mul_eq_one_comm.mp hgi
  have hfun : (fun n => lowerConnection (metricFirst g x) a b n) = (g x).mulVec (Γ a b) := by
    funext n
    rw [S_4_3_levi_civita_unique_v1.lower g x Γ hsym htor hmet a b n]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun k _ => by rw [hsym n k, mul_comm])
  show Γ a b m = ((inv x).mulVec (fun n => lowerConnection (metricFirst g x) a b n)) m
  rw [hfun, Matrix.mulVec_mulVec, hig, Matrix.one_mulVec]

end ProjectiveTwistorEinsteinGerms.Cards
