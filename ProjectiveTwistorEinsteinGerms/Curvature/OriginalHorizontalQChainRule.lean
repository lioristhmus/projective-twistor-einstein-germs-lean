module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalQChainRule

open FixedTangent PlaneWaves FiniteCurvature OriginalRecordHorizontal
open OriginalHorizontalHighestInsertion OriginalHorizontalLowerPolynomial
open OriginalRecordPointHorizontal
open scoped BigOperators

theorem lowerEmbedding_injective (r : ℕ) : Function.Injective (lowerEmbedding r) := by
  rintro (u | ⟨i, p⟩) (v | ⟨j, q⟩) h
  · cases u
    cases v
    rfl
  · cases h
  · cases h
  · change (Sum.inr ⟨i.val, p⟩ : RecordVariable) = Sum.inr ⟨j.val, q⟩ at h
    have hij : i = j := Fin.ext (congrArg Sigma.fst (Sum.inr.inj h))
    subst j
    have hp : p = q := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    subst q
    rfl

/-- A finite set of actual independent record coordinates suffices. There is
no evaluation, finite-input experiment or chosen polynomial preimage here. -/
theorem derivation_finite_chain {σ : Type*} [Fintype σ]
    (e : σ → RecordVariable) (he : Function.Injective e)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (P : RecordPolynomial)
    (hvars : ∀ z ∈ P.vars, z ∈ Set.range e) :
    D P = ∑ v : σ, MvPolynomial.pderiv (e v) P * D (MvPolynomial.X (e v)) := by
  classical
  let E : Derivation ℂ RecordPolynomial RecordPolynomial :=
    ∑ v : σ, D (MvPolynomial.X (e v)) • MvPolynomial.pderiv (e v)
  have hE (v : σ) : E (MvPolynomial.X (e v)) = D (MvPolynomial.X (e v)) := by
    simp [E, _root_.sum_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
      Pi.single_apply, he.eq_iff, smul_eq_mul]
  have h : D P = E P := MvPolynomial.derivation_eq_of_forall_mem_vars (fun z hz => by
    obtain ⟨v, rfl⟩ := hvars z hz
    exact (hE v).symm)
  rw [h]
  simp only [E, _root_.sum_apply, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem HPoint_X (a : Point) (z : RecordVariable) :
    HPoint a (MvPolynomial.X z) =
      match z with
      | .inl _ => 0
      | .inr ⟨j, p⟩ => leadingPoint a j p + QPoint a j p := by
  rcases z with u | ⟨j, p⟩
  · cases u
    exact (HPoint_laws a).1
  · exact (HPoint_generator a j p).1

theorem QPoint_vars_lower (b : Point) (r : ℕ) (p : ProjectionRow r)
    (z : RecordVariable) (hz : z ∈ (QPoint b r p).vars) :
    z ∈ Set.range (lowerEmbedding r) := by
  rw [(QPoint_properties b r p).1] at hz
  obtain ⟨v, _hv, he⟩ := MvPolynomial.mem_vars_rename
    (lowerEmbedding r) (lowerQPoint b r p) hz
  exact ⟨v, he⟩

/-- The actual last line of Appendix B.1, at rank r. At the paper's
preceding rank r-1 the sum ranges over j=0,...,r-2. Lambda contributes zero;
both chiralities and every original independent projection coordinate remain. -/
theorem HPoint_QPoint_chain (a b : Point) (r : ℕ) (p : ProjectionRow r) :
    HPoint a (QPoint b r p) =
      ∑ j : Fin r, ∑ q : ProjectionRow j.val,
        MvPolynomial.pderiv (.inr ⟨j.val, q⟩ : RecordVariable) (QPoint b r p) *
          (leadingPoint a j.val q + QPoint a j.val q) := by
  have h := derivation_finite_chain (lowerEmbedding r) (lowerEmbedding_injective r)
    (HPoint a) (QPoint b r p) (QPoint_vars_lower b r p)
  simpa [Fintype.sum_sum_type, Fintype.sum_sigma, lowerEmbedding, HPoint_X] using h

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalQChainRule
end
