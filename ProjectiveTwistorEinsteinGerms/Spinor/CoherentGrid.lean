module

public import ProjectiveTwistorEinsteinGerms.Algebra.CoherentGrid
public import ProjectiveTwistorEinsteinGerms.Spinor.CoherentSpan

/-!
# The source's exact common finite coherent grid
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open Submodule

theorem span_coherentGrid (n m D : ℕ) (hD : n + m ≤ D) :
    span ℂ (Set.range (fun a : CoherentGrid.GridIndex D =>
      coherentRealMixed n m (CoherentGrid.point D a))) = ⊤ := by
  have h := (span_flip_eq_top_iff_linearIndependent
    (f := CoherentGrid.gridValue n m D)).mpr (CoherentGrid.linearIndependent_gridValue n m D hD)
  rw [← Submodule.map_eq_top_iff (e := mixedRecordLinearEquiv ℂ n m), Submodule.map_span]
  rw [← Set.range_comp]
  change span ℂ (Set.range (fun a : CoherentGrid.GridIndex D =>
    mixedRecordLinearEquiv ℂ n m (coherentRealMixed n m (CoherentGrid.point D a)))) = ⊤
  have he : (fun a : CoherentGrid.GridIndex D =>
      mixedRecordLinearEquiv ℂ n m (coherentRealMixed n m (CoherentGrid.point D a))) =
        flip (CoherentGrid.gridValue n m D) := by
    funext a k
    exact congrFun (mixedRecord_coherentRealMixed n m (CoherentGrid.point D a)) k
  rw [he]
  exact h

/-- A single source grid works for every target order r at most N. -/
theorem span_commonPositiveGrid (N r : ℕ) (hr : r ≤ N) :
    span ℂ (Set.range (fun a : CoherentGrid.GridIndex (2 * N + 4) =>
      coherentPlus r (CoherentGrid.point (2 * N + 4) a))) = ⊤ := by
  exact span_coherentGrid (r + 4) r (2 * N + 4) (by omega)

end ProjectiveTwistorEinsteinGerms.Spinor
