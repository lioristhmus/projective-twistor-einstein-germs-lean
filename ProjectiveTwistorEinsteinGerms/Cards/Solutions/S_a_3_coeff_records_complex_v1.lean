module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_records_complex

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

/-- Over `ℂ` the base-changed matrix is the original constant matrix. -/
theorem S_a_3_coeff_records_complex_v1.over_complex (r : ℕ) (J : HighestCurvature.Jet r)
    (row : Row r) : coefficientMapOver r J row = coefficientMap r J row := by
  have hJ : J = ∑ w : CoeffJetSlot r,
      (J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) • unitJet r w := by
    funext v a b c d
    simp [unitJet, Finset.sum_apply]
  conv_rhs => rw [hJ]
  rw [map_sum, Finset.sum_apply, coefficientMapOver]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Algebra.algebraMap_self_apply]

/-- The two readings of the origin jets of `g` at order `r` agree. -/
theorem S_a_3_coeff_records_complex_v1.jet_eq (g : FormalNormalMetric.Metric ℂ) (r : ℕ) :
    atOrderJetOver r (originRawOver g) =
      atOrderJet r (TensorCurvature.rawOfFamily (fun s => TensorCurvature.tensor (r := s)
        (fun (v : Fin s → Index) (a b c d : Index) =>
          MvPowerSeries.constantCoeff
            (FormalOrderedCovariantJets.curvatureJet g s (Sum.elim v ![a, b, c, d]))))) := by
  funext u a b c d
  have key : ∀ (w : List Index) (h : w.length = r),
      originRawOver g w a b c d = MvPowerSeries.constantCoeff
        (FormalOrderedCovariantJets.curvatureJet g r
          (Sum.elim (fun i => w.get (Fin.cast h.symm i)) ![a, b, c, d])) := by
    intro w h
    subst h
    rfl
  have hu : (fun i : Fin r => (List.ofFn u).get (Fin.cast List.length_ofFn.symm i)) = u := by
    funext i
    simp
  simp only [atOrderJetOver, atOrderJet, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor]
  rw [key (List.ofFn u) List.length_ofFn, hu]

/-- The record coordinate is the projection row of the jet minus its scalar part. -/
theorem S_a_3_coeff_records_complex_v1.record_eq (g : FormalNormalMetric.Metric ℂ) (Λ : ℂ)
    (r : ℕ) (p : ProjectionRow r) :
    recordOver g Λ r p = coefficientMap r
      (atOrderJet r (TensorCurvature.rawOfFamily (fun s => TensorCurvature.tensor (r := s)
        (fun (v : Fin s → Index) (a b c d : Index) =>
          MvPowerSeries.constantCoeff
            (FormalOrderedCovariantJets.curvatureJet g s (Sum.elim v ![a, b, c, d]))))) -
        scalarJet r Λ) (.inr (.inr (.inr (.inr p)))) := by
  rw [recordOver, S_a_3_coeff_records_complex_v1.over_complex,
    S_a_3_coeff_records_complex_v1.jet_eq, map_sub,
    scalarJet_smul r Λ, map_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Algebra.algebraMap_self_apply]

theorem S_a_3_coeff_records_complex_v1 : T_a_3_coeff_records_complex := by
  unfold T_a_3_coeff_records_complex
  intro g Λ U
  constructor
  · intro hrec r
    rw [sourceProjection]
    refine Prod.ext ?_ ?_
    · apply (mixedRecordLinearEquiv ℂ (r + 4) r).injective
      funext q
      obtain ⟨a, j⟩ := q
      rw [mixedRecordLinearEquiv_apply, mixedRecordLinearEquiv_apply]
      have h := hrec r (0, (a, j))
      rw [S_a_3_coeff_records_complex_v1.record_eq, coefficientMap_projection_plus] at h
      exact h
    · apply (mixedRecordLinearEquiv ℂ r (r + 4)).injective
      funext q
      obtain ⟨a, j⟩ := q
      rw [mixedRecordLinearEquiv_apply, mixedRecordLinearEquiv_apply]
      have h := hrec r (1, (j, a))
      rw [S_a_3_coeff_records_complex_v1.record_eq, coefficientMap_projection_minus] at h
      exact h
  · intro hsrc r p
    rcases p with ⟨t, k⟩
    have hs := hsrc r
    rw [sourceProjection] at hs
    obtain ⟨hp, hm⟩ := Prod.ext_iff.mp hs
    dsimp only at hp hm
    rw [S_a_3_coeff_records_complex_v1.record_eq]
    match t with
    | 0 =>
      rw [coefficientMap_projection_plus, hp]
      rfl
    | 1 =>
      rw [coefficientMap_projection_minus, hm]
      rfl

end ProjectiveTwistorEinsteinGerms.Cards
