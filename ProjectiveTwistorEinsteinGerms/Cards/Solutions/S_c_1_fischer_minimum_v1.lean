module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fischer_minimum
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem S_c_1_fischer_minimum_v1.appendixCLeastNormRepresentativeSpec (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (c : E ⧸ S) :
    let b := appendixCLeastNormRepresentative S c
    Submodule.Quotient.mk b = c ∧ b ∈ S.orthogonal ∧
      ∀ v : E, (Submodule.Quotient.mk v : E ⧸ S) = c →
        ‖b‖ ≤ ‖v‖ ∧ (‖b‖ = ‖v‖ → b = v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S c
  rw [appendixCLeastNormRepresentativeAt]
  refine ⟨?_, S.sub_starProjection_mem_orthogonal x, ?_⟩
  · rw [Submodule.Quotient.eq]
    rw [show x - S.starProjection x - x = -S.starProjection x from by abel]
    exact S.neg_mem (S.starProjection_apply_mem x)
  · intro v hv
    let y := x - v
    have hy : y ∈ S := (Submodule.Quotient.eq S).mp hv.symm
    have diff : x - y = v := sub_sub_cancel x v
    refine ⟨?_, ?_⟩
    · rw [← diff, ← dist_eq_norm, S.dist_starProjection_eq_infDist, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    · intro h
      have min : ‖x - y‖ = ⨅ z : S, ‖x - z‖ := by
        rw [diff, ← S.starProjection_minimal x, h]
      have eq := S.eq_starProjection_of_mem_of_inner_eq_zero hy
        ((S.norm_eq_iInf_iff_inner_eq_zero hy).mp min)
      rw [eq, diff]

end

theorem S_c_1_fischer_minimum_v1.appendixCFischerClassSectionCoordinates (m : ℕ) (c : D5C m) :
    appendixCFischerCoordinates m (appendixCFischerClassSection m c) = appendixCFischerSelection m c := by
  unfold appendixCFischerClassSection
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply]
  rfl

theorem S_c_1_fischer_minimum_v1.appendixCFischerClassSectionSpec (m : ℕ) (c : D5C m) :
    let u := appendixCFischerClassSection m c
    (Submodule.Quotient.mk u : D5C m) = c ∧
    ∀ h : d5SymTF m, (Submodule.Quotient.mk h : D5C m) = c →
      ‖appendixCFischerCoordinates m u‖ ≤ ‖appendixCFischerCoordinates m h‖ ∧
      (‖appendixCFischerCoordinates m u‖ = ‖appendixCFischerCoordinates m h‖ → u = h) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (appendixCKillingOnTensor m) c
  intro u
  let F := appendixCFischerCoordinates m
  let S := appendixCKillingOnFischer m
  let b := appendixCLeastNormRepresentative (E := AppendixCFischerAmbient m) S (Submodule.Quotient.mk (F x))
  have Eu : F u = b := by
    change appendixCFischerCoordinates m (appendixCFischerClassSection m (Submodule.Quotient.mk x)) = b
    rw [S_c_1_fischer_minimum_v1.appendixCFischerClassSectionCoordinates, appendixCFischerSelectionAt]
  have min := S_c_1_fischer_minimum_v1.appendixCLeastNormRepresentativeSpec (E := AppendixCFischerAmbient m) S (Submodule.Quotient.mk (F x))
  refine ⟨?_, ?_⟩
  · apply (Submodule.Quotient.eq (appendixCKillingOnTensor m)).mpr
    have difference : F (u - x) ∈ S := by
      rw [map_sub, Eu]
      exact (Submodule.Quotient.eq S).mp min.1
    obtain ⟨y, hy, eq⟩ : ∃ y ∈ appendixCKillingOnTensor m, F y = F (u - x) := difference
    exact (appendixCFischerCoordinatesInjective m eq) ▸ hy
  · intro h same
    have eClass : (Submodule.Quotient.mk (F h) : AppendixCFischerAmbient m ⧸ S) = Submodule.Quotient.mk (F x) := by
      apply (Submodule.Quotient.eq S).mpr
      rw [← map_sub]
      exact ⟨h - x, (Submodule.Quotient.eq (appendixCKillingOnTensor m)).mp same, rfl⟩
    have minimal := min.2.2 (F h) eClass
    change ‖F u‖ ≤ ‖F h‖ ∧ (‖F u‖ = ‖F h‖ → u = h)
    rw [Eu]
    exact ⟨minimal.1, fun eq => appendixCFischerCoordinatesInjective m (Eu.trans (minimal.2 eq))⟩

theorem S_c_1_fischer_minimum_v1 : T_c_1_fischer_minimum :=
  S_c_1_fischer_minimum_v1.appendixCFischerClassSectionSpec

end ProjectiveTwistorEinsteinGerms.Cards
