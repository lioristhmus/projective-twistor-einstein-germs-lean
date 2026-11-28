module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_span

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The relation, read entrywise. -/
theorem S_4_3_frame_change_span_v1.entry (M : MPt → Matrix (Fin 6) (Fin 6) ℂ)
    (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (x v : MPt) :
    (M x * Matrix.of (fun m k => A' x m k v) =
      Matrix.of (fun l m => A x l m v) * M x +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v)) ↔
    ∀ m k, ∑ l, M x m l * A' x l k v =
      ∑ l, A x m l v * M x l k + fderiv ℂ (fun y => M y m k) x v := by
  constructor
  · intro h m k
    have := congrFun (congrFun h m) k
    simpa [Matrix.mul_apply] using this
  · intro h
    refine Matrix.ext fun m k => ?_
    simpa [Matrix.mul_apply] using h m k

/-- Span induction: both sides are linear in `v`. -/
theorem S_4_3_frame_change_span_v1 : T_4_3_frame_change_span := by
  intro M A A' x S hS hP v
  rw [S_4_3_frame_change_span_v1.entry]
  have hv : v ∈ Submodule.span ℂ S := by
    rw [hS]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv => exact (S_4_3_frame_change_span_v1.entry M A A' x v).1 (hP v hv)
  | zero => intro m k; simp
  | add v w _ _ hv hw =>
    intro m k
    rw [(fderiv ℂ (fun y => M y m k) x).map_add]
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
    linear_combination hv m k + hw m k
  | smul c v _ hv =>
    intro m k
    rw [(fderiv ℂ (fun y => M y m k) x).map_smul]
    simp only [map_smul, smul_eq_mul]
    have e1 : ∑ l, M x m l * (c * A' x l k v) = c * ∑ l, M x m l * A' x l k v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    have e2 : ∑ l, c * A x m l v * M x l k = c * ∑ l, A x m l v * M x l k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e1, e2]
    linear_combination c * hv m k

end ProjectiveTwistorEinsteinGerms.Cards
