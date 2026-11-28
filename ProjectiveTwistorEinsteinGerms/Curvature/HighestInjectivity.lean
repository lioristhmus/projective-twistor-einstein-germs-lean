module

public import ProjectiveTwistorEinsteinGerms.Curvature.HighestJet

/-!
# The homogeneous ordered curvature tensor is determined by its free readouts

This is injectivity on the actual covariant tensor components, not merely
injectivity of the proxy spinor records. Surjectivity onto the full homogeneous
ordered system and its connection to nonlinear lower jets are separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestCurvature

open FixedTangent Spinor OrderZeroCurvature

private theorem plus_values_equal {r : ℕ} (J K : Jet r)
    (h : plusArray J = plusArray K) (v : Fin r → Index) (a b c d : SpinIndex) :
    readPlus (J v) a b c d = readPlus (K v) a b c d := by
  have hv := congrArg (fun T => T
    (Sum.elim (fun i => (v i).1) ![a, b, c, d]) (fun i => (v i).2)) h
  simpa [plusArray] using hv

private theorem minus_values_equal {r : ℕ} (J K : Jet r)
    (h : minusArray J = minusArray K) (v : Fin r → Index) (a b c d : SpinIndex) :
    readMinus (J v) a b c d = readMinus (K v) a b c d := by
  have hv := congrArg (fun T => T
    (Sum.elim (fun i => (v i).2) ![a, b, c, d]) (fun i => (v i).1)) h
  simpa [minusArray] using hv

theorem ext_of_arrays {r : ℕ} {J K : Jet r} (hJ : Compatible J) (hK : Compatible K)
    (hp : plusArray J = plusArray K) (hm : minusArray J = minusArray K) : J = K := by
  funext v
  apply ext_of_ricci_and_records (hJ.algebraic v) (hK.algebraic v)
  · funext b c
    rw [hJ.ricci_zero, hK.ricci_zero]
  · funext k
    fin_cases k <;> simp [plusRecord, plus_values_equal J K hp]
  · funext k
    fin_cases k <;> simp [minusRecord, minus_values_equal J K hm]

theorem inputs_injective {r : ℕ} {J K : Jet r} (hJ : Compatible J) (hK : Compatible K)
    (hp : plusInput J = plusInput K) (hm : minusInput J = minusInput K) : J = K := by
  apply ext_of_arrays hJ hK
  · exact (plusInput_reconstruction hJ).symm.trans
      ((congrArg HighestSpinor.ofInput hp).trans (plusInput_reconstruction hK))
  · exact (minusInput_reconstruction hJ).symm.trans
      ((congrArg HighestSpinor.ofNegative hm).trans (minusInput_reconstruction hK))

end ProjectiveTwistorEinsteinGerms.HighestCurvature
