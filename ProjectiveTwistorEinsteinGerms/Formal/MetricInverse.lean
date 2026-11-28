module

public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Actual inverse of the constructed formal metric

The determinant has the prescribed tangent determinant as constant term.
Consequently a unit tangent determinant gives an actual two-sided formal
matrix inverse. The source's fixed spin metric supplies that unit explicitly.
Prescribed Einstein curvature and normal-coordinate residuals remain open.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]

/-- The already defined formal metric, viewed in its literal square-matrix ring. -/
abbrev metricMatrix (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R) :
    Matrix ι ι (MvPowerSeries ι R) := formalMetric η ηInv C

theorem constantCoeff_metricMatrix (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R) :
    (MvPowerSeries.constantCoeff : MvPowerSeries ι R →+* R).mapMatrix
      (metricMatrix η ηInv C) = η := by
  ext a b
  exact constantCoeff_formalMetric η ηInv C a b

theorem constantCoeff_metric_det (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R) :
    MvPowerSeries.constantCoeff (metricMatrix η ηInv C).det = η.det := by
  rw [RingHom.map_det, constantCoeff_metricMatrix]

theorem metric_det_isUnit (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) : IsUnit (metricMatrix η ηInv C).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [constantCoeff_metric_det]
  exact hη

theorem metricMatrix_isUnit (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) : IsUnit (metricMatrix η ηInv C) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (metric_det_isUnit η ηInv C hη)

def metricInverse (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R) :
    Matrix ι ι (MvPowerSeries ι R) := (metricMatrix η ηInv C)⁻¹

theorem metric_mul_inverse (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) : metricMatrix η ηInv C * metricInverse η ηInv C = 1 :=
  Matrix.mul_nonsing_inv _ (metric_det_isUnit η ηInv C hη)

theorem inverse_mul_metric (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) : metricInverse η ηInv C * metricMatrix η ηInv C = 1 :=
  Matrix.nonsing_inv_mul _ (metric_det_isUnit η ηInv C hη)

theorem metricInverse_unique (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) (B : Matrix ι ι (MvPowerSeries ι R))
    (hB : B * metricMatrix η ηInv C = 1) : B = metricInverse η ηInv C :=
  left_inv_eq_right_inv hB (metric_mul_inverse η ηInv C hη)

theorem constantCoeff_metricInverse (η ηInv : Matrix ι ι R) (C : CurvatureComponents ι R)
    (hη : IsUnit η.det) :
    (MvPowerSeries.constantCoeff : MvPowerSeries ι R →+* R).mapMatrix
      (metricInverse η ηInv C) = η⁻¹ := by
  have hm := congrArg
    (MvPowerSeries.constantCoeff : MvPowerSeries ι R →+* R).mapMatrix
    (inverse_mul_metric η ηInv C hη)
  rw [map_mul, map_one, constantCoeff_metricMatrix] at hm
  exact left_inv_eq_right_inv hm (Matrix.mul_nonsing_inv η hη)

theorem fixed_metric_has_inverse
    (C : CurvatureComponents FixedTangent.Index R) :
    metricMatrix (FixedTangent.metricOver R) (FixedTangent.metricInverseOver R) C *
        metricInverse (FixedTangent.metricOver R) (FixedTangent.metricInverseOver R) C = 1 ∧
      metricInverse (FixedTangent.metricOver R) (FixedTangent.metricInverseOver R) C *
        metricMatrix (FixedTangent.metricOver R) (FixedTangent.metricInverseOver R) C = 1 :=
  ⟨metric_mul_inverse _ _ C (FixedTangent.metricOver_isUnit_det R),
    inverse_mul_metric _ _ C (FixedTangent.metricOver_isUnit_det R)⟩

end ProjectiveTwistorEinsteinGerms.FormalJacobi
