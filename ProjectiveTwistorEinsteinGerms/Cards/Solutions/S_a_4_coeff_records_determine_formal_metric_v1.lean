module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_coeff_records_determine_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_native_system_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_candidate_native_system
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_metric_structural_rows
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_metric_ricci_rows

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

/-- A word-indexed family read from slot functions, evaluated at a word `List.ofFn u`. -/
theorem S_a_4_coeff_records_determine_formal_metric_v1.ofFn_eval {R : Type}
    (Φ : (r : ℕ) → (FormalOrderedTensorSlots.Slots r → Index) → R) (r : ℕ) (u : Fin r → Index)
    (a b c d : Index) :
    Φ (List.ofFn u).length (Sum.elim (List.ofFn u).get ![a, b, c, d]) =
      Φ r (Sum.elim u ![a, b, c, d]) := by
  have key : ∀ (w : List Index) (h : w.length = r),
      Φ w.length (Sum.elim w.get ![a, b, c, d]) =
        Φ r (Sum.elim (fun i => w.get (Fin.cast h.symm i)) ![a, b, c, d]) := by
    intro w h
    subst h
    rfl
  rw [key (List.ofFn u) List.length_ofFn]
  have hu : (fun i : Fin r => (List.ofFn u).get (Fin.cast List.length_ofFn.symm i)) = u := by
    funext i
    simp
  rw [hu]

/-- Slot functions are recovered from their derivative part and four tensor slots. -/
theorem S_a_4_coeff_records_determine_formal_metric_v1.slots_eq (r : ℕ)
    (v : FormalOrderedTensorSlots.Slots r → Index) :
    Sum.elim (fun i => v (Sum.inl i)) ![v (Sum.inr 0), v (Sum.inr 1), v (Sum.inr 2),
      v (Sum.inr 3)] = v := by
  funext s
  rcases s with i | j
  · rfl
  · fin_cases j <;> rfl

/-- Equal word families give `HasCompletedCurvature`. -/
theorem S_a_4_coeff_records_determine_formal_metric_v1.completed_of_raw {R : Type}
    [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R) (U : FreeLists R) (Λ : R)
    (h : originRawOver g = completedRawOver U Λ) :
    FormalOriginalCompletedCurvature.HasCompletedCurvature g U Λ := by
  intro r v
  have he := congrFun (congrFun (congrFun (congrFun (congrFun h
    (List.ofFn (fun i => v (Sum.inl i)))) (v (Sum.inr 0))) (v (Sum.inr 1))) (v (Sum.inr 2)))
    (v (Sum.inr 3))
  have hl := S_a_4_coeff_records_determine_formal_metric_v1.ofFn_eval
    (fun s w => MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet g s w))
    r (fun i => v (Sum.inl i)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3))
  have hr := S_a_4_coeff_records_determine_formal_metric_v1.ofFn_eval
    (fun s w => FormalOriginalCompletedCurvature.completedC U Λ s w)
    r (fun i => v (Sum.inl i)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3))
  rw [S_a_4_coeff_records_determine_formal_metric_v1.slots_eq] at hl hr
  exact hl.symm.trans (he.trans hr)

/-- The candidate's word family is the completed family. -/
theorem S_a_4_coeff_records_determine_formal_metric_v1.raw_of_completed {R : Type}
    [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R) (U : FreeLists R) (Λ : R)
    (h : FormalOriginalCompletedCurvature.HasCompletedCurvature g U Λ) :
    originRawOver g = completedRawOver U Λ := by
  funext w a b c d
  exact h w.length (Sum.elim w.get ![a, b, c, d])

/-- The projection row of the system is the record equation. -/
theorem S_a_4_coeff_records_determine_formal_metric_v1.projection_row {R : Type}
    [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R) (Λ : R) (U : FreeLists R)
    (r : ℕ) (p : ProjectionRow r) :
    coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inr (.inr (.inr p)))) =
        rightHandSideOver r Λ (originRawOver g) U (.inr (.inr (.inr (.inr p)))) ↔
      recordOver g Λ r p =
        FormalOriginalCompletedCurvature.originalAssignment U Λ (.inr ⟨r, p⟩) := by
  change _ = FormalOriginalCompletedCurvature.originalAssignment U Λ (.inr ⟨r, p⟩) +
      Λ * algebraMap ℂ R (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr p))))) ↔ _
  rw [recordOver, sub_eq_iff_eq_add]

theorem S_a_4_coeff_records_determine_formal_metric_v1
    (h₁ : T_a_3_coeff_native_system_unique) (h₂ : T_a_3_coeff_candidate_native_system)
    (h₃ : T_a_3_coeff_metric_structural_rows) (h₄ : T_a_3_coeff_metric_ricci_rows) :
    T_a_4_coeff_records_determine_formal_metric := by
  unfold T_a_3_coeff_native_system_unique at h₁
  unfold T_a_3_coeff_candidate_native_system at h₂
  unfold T_a_3_coeff_metric_structural_rows at h₃
  unfold T_a_3_coeff_metric_ricci_rows at h₄
  unfold T_a_4_coeff_records_determine_formal_metric
  intro R _ _ U Λ
  have hcompleted : ∀ g : FormalNormalMetric.Metric R,
      FormalNormalMetric.IsMarkedMetric g →
      (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c) →
      FreeRecordsOver g Λ U → FormalOriginalCompletedCurvature.HasCompletedCurvature g U Λ := by
    intro g hm hE hrec
    have hsys : NativeSystemOver Λ U (originRawOver g) := by
      intro r
      funext row
      rcases row with x | x | x | x | p
      · exact (h₃ R g hm Λ U r).1 x
      · exact h₄ R g Λ hm hE U r x
      · exact (h₃ R g hm Λ U r).2.1 x
      · exact (h₃ R g hm Λ U r).2.2 x
      · exact (S_a_4_coeff_records_determine_formal_metric_v1.projection_row g Λ U r p).mpr
          (hrec r p)
    exact S_a_4_coeff_records_determine_formal_metric_v1.completed_of_raw g U Λ
      (h₁ R Λ U _ _ hsys (h₂ R U Λ))
  have hC := OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ
  have hcm := FormalPrescribedMetric.candidate_isMarkedMetric U Λ
  have hcg := FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ
  refine ⟨⟨FormalPrescribedMetric.candidateMetric U Λ,
    ⟨hcm, hcg, OriginalFormalEinstein.candidate_Einstein U Λ, ?_⟩, ?_⟩, ?_⟩
  · intro r p
    have hraw := S_a_4_coeff_records_determine_formal_metric_v1.raw_of_completed _ U Λ hC
    have hrow := congrFun (h₂ R U Λ r) (.inr (.inr (.inr (.inr p))))
    rw [← hraw] at hrow
    exact (S_a_4_coeff_records_determine_formal_metric_v1.projection_row _ Λ U r p).mp hrow
  · rintro g ⟨hm, hgeo, hE, hrec⟩
    exact FormalOriginalCompletedCurvature.metric_unique_of_completed_curvature g
      (FormalPrescribedMetric.candidateMetric U Λ) hm hcm hgeo hcg U Λ
      (hcompleted g hm hE hrec) hC
  · intro g hm _ hE hrec
    exact hcompleted g hm hE hrec

end ProjectiveTwistorEinsteinGerms.Cards
