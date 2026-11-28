module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_inverse_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private def matrixAmplitudeJet {ι : Type} (N : ℕ) (f : ℂ → Matrix ι ι ℂ) :
    Matrix ι ι (JetAlgebra N) := fun i j => jetTrunc N (fun ε => f ε i j)

private theorem matrixAmplitudeJet_mul (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (hRing : T_6_jet_trunc_ring_hom)
    {ι : Type} [Fintype ι] (N : ℕ) (f g : ℂ → Matrix ι ι ℂ)
    (hf : ∀ i j, AnalyticAt ℂ (fun ε => f ε i j) 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0) :
    matrixAmplitudeJet N (fun ε => f ε * g ε) =
      matrixAmplitudeJet N f * matrixAmplitudeJet N g := by
  ext i j
  change jetTrunc N (fun ε => ∑ k, f ε i k * g ε k j) =
    ∑ k, jetTrunc N (fun ε => f ε i k) * jetTrunc N (fun ε => g ε k j)
  rw [jetTrunc_finset_sum hRing N Finset.univ
    (fun k ε => f ε i k * g ε k j) (fun k _ => (hf i k).fun_mul (hg k j))]
  exact Finset.sum_congr rfl fun k _ => (hRing N _ _ (hf i k) (hg k j)).2.1

private theorem matrixAmplitudeJet_one (hRing : T_6_jet_trunc_ring_hom)
    {ι : Type} [DecidableEq ι] (N : ℕ) :
    matrixAmplitudeJet N (fun _ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext i j
  change jetTrunc N (fun _ => (1 : Matrix ι ι ℂ) i j) = (1 : Matrix ι ι _) i j
  rw [(hRing N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Equal truncated entries of analytic matrices give equal truncated
entries of their ordinary inverses. -/
private theorem actualMatrixInverseJets_eq (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (hRing : T_6_jet_trunc_ring_hom)
    (N : ℕ) (g h : ℂ → Matrix Index Index ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun ε => h ε i j) 0)
    (hgd : (g 0).det ≠ 0) (hhd : (h 0).det ≠ 0)
    (same : ∀ i j, jetTrunc N (fun ε => g ε i j) = jetTrunc N (fun ε => h ε i j)) :
    ∀ i j, jetTrunc N (fun ε => (g ε)⁻¹ i j) = jetTrunc N (fun ε => (h ε)⁻¹ i j) := by
  have mat : matrixAmplitudeJet N g = matrixAmplitudeJet N h := by
    ext i j
    exact same i j
  have hgInv := AnalyticMatrixInverse.analyticAt_inverse_component g hg hgd
  have hhInv := AnalyticMatrixInverse.analyticAt_inverse_component h hh hhd
  have gDet : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hgd
  have hDet : ∀ᶠ ε in 𝓝 (0 : ℂ), (h ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det h hh).continuousAt.eventually_ne hhd
  have left : matrixAmplitudeJet N (fun ε => (g ε)⁻¹) * matrixAmplitudeJet N g = 1 := by
    rw [← (matrixAmplitudeJet_mul jetTrunc_finset_sum) hRing N _ _ hgInv hg, ← matrixAmplitudeJet_one hRing N]
    ext i j
    apply jetTrunc_congr_germ N
    filter_upwards [gDet] with ε hd
    exact congrArg (fun M : Matrix Index Index ℂ => M i j)
      (Matrix.nonsing_inv_mul (g ε) (isUnit_iff_ne_zero.mpr hd))
  have right : matrixAmplitudeJet N h * matrixAmplitudeJet N (fun ε => (h ε)⁻¹) = 1 := by
    rw [← (matrixAmplitudeJet_mul jetTrunc_finset_sum) hRing N _ _ hh hhInv, ← matrixAmplitudeJet_one hRing N]
    ext i j
    apply jetTrunc_congr_germ N
    filter_upwards [hDet] with ε hd
    exact congrArg (fun M : Matrix Index Index ℂ => M i j)
      (Matrix.mul_nonsing_inv (h ε) (isUnit_iff_ne_zero.mpr hd))
  have inv : matrixAmplitudeJet N (fun ε => (g ε)⁻¹) =
      matrixAmplitudeJet N (fun ε => (h ε)⁻¹) := by
    calc
      _ = _ * (matrixAmplitudeJet N h * matrixAmplitudeJet N (fun ε => (h ε)⁻¹)) := by
        rw [right, mul_one]
      _ = _ := by rw [← mat, ← mul_assoc, left, one_mul]
  exact fun i j => congrArg (fun M : Matrix Index Index (JetAlgebra N) => M i j) inv

/-- The card `T_6_3_actual_matrix_inverse_jets_eq`. -/
theorem S_6_3_actual_matrix_inverse_jets_eq_v1
    (h1 : T_6_3_jet_trunc_congr_germ)
    (h2 : T_6_3_jet_trunc_finset_sum)
    (h3 : T_6_jet_trunc_ring_hom) :
    T_6_3_actual_matrix_inverse_jets_eq := by
  unfold T_6_3_actual_matrix_inverse_jets_eq
  intro N g h hg hh hgd hhd same
  exact @actualMatrixInverseJets_eq h1 (fun _ => h2) h3 N g h hg hh hgd hhd same

end ProjectiveTwistorEinsteinGerms.Cards
