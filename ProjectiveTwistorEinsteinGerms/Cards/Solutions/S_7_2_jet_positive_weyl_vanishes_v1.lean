module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_jet_positive_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_completed_positive_weyl_vanishes

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The ordered jet at the mark of a marked Einstein germ is the polynomial completion of its own
complete record (existing `framed_completed_origin`, identity frame). -/
theorem S_7_2_jet_positive_weyl_vanishes_v1.jet_eq (Λ : ℂ) (g : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) (r : ℕ) (w : Fin r → Index) :
    markJetWeyl Λ g r w =
      FiniteCurvature.candidateJet (fun n => germRecordPair Λ g n) Λ r w -
        FiniteCurvature.scalarJet r Λ w := by
  obtain ⟨ha, hs, h0, hE⟩ := hg
  have h1 : ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = _
    exact LinearMap.toMatrix'_id
  have hGram : (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, h0]
  funext a b c d
  have hc := OriginalNormalGermUniqueness.framed_completed_origin g (LinearEquiv.refl ℂ Point)
    (fun n => germRecordPair Λ g n) Λ ha hs hE hGram (fun _ => rfl) r (Sum.elim w ![a, b, c, d])
  have hc' : ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) =
      FormalOriginalCompletedCurvature.completedC (fun n => germRecordPair Λ g n) Λ r
        (Sum.elim w ![a, b, c, d]) :=
    (FrameContraction.transform_identity (ActualFullRiemannJets.riemannJet g r 0)
      (Sum.elim w ![a, b, c, d])).symm.trans hc
  rw [FormalOriginalCompletedCurvature.completedC_complex] at hc'
  show ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) -
      FiniteCurvature.scalarJet r Λ w a b c d =
    FiniteCurvature.candidateJet (fun n => germRecordPair Λ g n) Λ r w a b c d -
      FiniteCurvature.scalarJet r Λ w a b c d
  rw [hc']
  rfl

theorem S_7_2_jet_positive_weyl_vanishes_v1 (h₁ : T_7_2_completed_positive_weyl_vanishes) :
    T_7_2_jet_positive_weyl_vanishes := by
  have hC := h₁
  unfold T_7_2_completed_positive_weyl_vanishes at hC
  unfold T_7_2_jet_positive_weyl_vanishes
  intro Λ g hg hU r w A B C D
  rw [S_7_2_jet_positive_weyl_vanishes_v1.jet_eq Λ g hg r w]
  exact hC (fun n => germRecordPair Λ g n) Λ hU r w A B C D

end ProjectiveTwistorEinsteinGerms.Cards
