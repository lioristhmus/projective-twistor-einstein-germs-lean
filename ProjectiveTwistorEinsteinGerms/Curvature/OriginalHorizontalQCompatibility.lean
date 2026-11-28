module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQChainRule
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalQCompatibility

open FixedTangent Spinor PlaneWaves FiniteCurvature OriginalRecordHorizontal
open OriginalHorizontalHighestInsertion OriginalRecordHorizontalBracket
open OriginalRecordPointHorizontal OriginalHorizontalQChainRule
open scoped BigOperators

theorem insertCount_comm {n : ℕ} (a b : SpinIndex) (k : Fin (n + 1)) :
    insertCount a (insertCount b k) = insertCount b (insertCount a k) := by
  apply Fin.ext
  simp only [insertCount]
  omega

/-- The actual coefficient-one insertion, with the original reversed factor
order in the negative chirality. This is an index map, not a replacement Q. -/
def nextProjection (h : Index) (r : ℕ) (p : ProjectionRow r) : ProjectionRow (r + 1) :=
  if p.1 != 0 then
    (p.1, (insertCount h.2 p.2.1, insertCount h.1 p.2.2))
  else
    (p.1, (insertCount h.1 p.2.1, insertCount h.2 p.2.2))

theorem nextProjection_comm (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    nextProjection a (r + 1) (nextProjection b r p) =
      nextProjection b (r + 1) (nextProjection a r p) := by
  rcases p with ⟨t, u, v⟩
  by_cases ht : t != 0 <;> simp [nextProjection, ht, insertCount_comm]
  all_goals exact insertCount_comm _ _ _

theorem leadingRecord_eq_originalVariable (h : Index) (r : ℕ) (p : ProjectionRow r) :
    leadingRecord h r p = originalRecordVariable (r + 1) (nextProjection h r p) := by
  unfold leadingRecord nextProjection
  split_ifs <;> rfl

theorem leadingRecord_comm (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    leadingRecord a (r + 1) (nextProjection b r p) =
      leadingRecord b (r + 1) (nextProjection a r p) := by
  rw [leadingRecord_eq_originalVariable, leadingRecord_eq_originalVariable, nextProjection_comm]

theorem HRecord_leadingRecord (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    HRecord a (leadingRecord b r p) =
      leadingRecord a (r + 1) (nextProjection b r p) +
        QRecord a (r + 1) (nextProjection b r p) := by
  rw [leadingRecord_eq_originalVariable, HRecord_eq_leading_add_Q]

/-- Components of (1-tau)J applied to the SAME original Q at rank r+1.
No factor 1/2 or symmetrization is inserted. -/
def deltaQ (a b : Index) (r : ℕ) (p : ProjectionRow r) : RecordPolynomial :=
  QRecord a (r + 1) (nextProjection b r p) -
    QRecord b (r + 1) (nextProjection a r p)

theorem deltaQ_recursion (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    deltaQ a b r p =
      -VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r p) -
        HRecord a (QRecord b r p) + HRecord b (QRecord a r p) := by
  have h := HRecord_HRecord a b (originalRecordVariable r p)
  rw [HRecord_eq_leading_add_Q, HRecord_eq_leading_add_Q] at h
  simp only [map_add] at h
  rw [HRecord_leadingRecord, HRecord_leadingRecord, leadingRecord_comm] at h
  unfold deltaQ
  linear_combination h

theorem deltaQ_rank_one (a b : Index) (p : ProjectionRow 0) :
    deltaQ a b 0 p =
      -VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable 0 p) := by
  simpa only [QRecord_zero, map_zero, sub_zero, add_zero] using deltaQ_recursion a b 0 p

private theorem QPoint_basis (a : Index) (r : ℕ) (p : ProjectionRow r) :
    QPoint (Pi.single a (1 : ℂ)) r p = QRecord a r p := by
  classical
  simp [QPoint, Pi.single_apply]

private theorem leadingPoint_basis (a : Index) (r : ℕ) (p : ProjectionRow r) :
    leadingPoint (Pi.single a (1 : ℂ)) r p = leadingRecord a r p := by
  classical
  simp [leadingPoint, Pi.single_apply]

theorem HRecord_QRecord_chain (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    HRecord a (QRecord b r p) =
      ∑ j : Fin r, ∑ q : ProjectionRow j.val,
        MvPolynomial.pderiv (.inr ⟨j.val, q⟩ : RecordVariable) (QRecord b r p) *
          (leadingRecord a j.val q + QRecord a j.val q) := by
  have h := HPoint_QPoint_chain (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) r p
  simpa only [(HPoint_laws (Pi.single a (1 : ℂ))).2.1 a, QPoint_basis,
    leadingPoint_basis] using h

theorem deltaQ_finite_lower_recursion (a b : Index) (r : ℕ) (p : ProjectionRow r) :
    deltaQ a b r p =
      -VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r p) -
        (∑ j : Fin r, ∑ q : ProjectionRow j.val,
          MvPolynomial.pderiv (.inr ⟨j.val, q⟩ : RecordVariable) (QRecord b r p) *
            (leadingRecord a j.val q + QRecord a j.val q)) +
        (∑ j : Fin r, ∑ q : ProjectionRow j.val,
          MvPolynomial.pderiv (.inr ⟨j.val, q⟩ : RecordVariable) (QRecord a r p) *
            (leadingRecord b j.val q + QRecord b j.val q)) := by
  rw [deltaQ_recursion, HRecord_QRecord_chain, HRecord_QRecord_chain]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalQCompatibility
end
