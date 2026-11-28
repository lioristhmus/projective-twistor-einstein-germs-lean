module

public import ProjectiveTwistorEinsteinGerms.Formal.Radialization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalSpatialDiagonal

open FixedTangent FormalNormalMetric FormalRadialization
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem homogeneous_iff_coeff_zero (f : Series R) (n : ℕ) :
    MvPowerSeries.IsHomogeneous f n ↔
      ∀ d : Index →₀ ℕ, d.degree ≠ n → MvPowerSeries.coeff d f = 0 := by
  constructor
  · intro hf d hd
    exact hf.coeff_eq_zero hd
  · intro hf
    apply MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent.mpr
    apply MvPowerSeries.ext
    intro d
    rw [MvPowerSeries.coeff_homogeneousComponent]
    by_cases hd : d.degree = n
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd,hf d hd]

theorem homogeneous_zero (n : ℕ) : MvPowerSeries.IsHomogeneous (0 : Series R) n := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d _
  exact map_zero _

theorem homogeneous_monomial (d : Index →₀ ℕ) (c : R) :
    MvPowerSeries.IsHomogeneous (MvPowerSeries.monomial d c) d.degree := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro e he
  rw [MvPowerSeries.coeff_monomial,ite_eq_right]
  intro h
  exact he (congrArg Finsupp.degree h)

theorem homogeneous_C (c : R) : MvPowerSeries.IsHomogeneous (MvPowerSeries.C c : Series R) 0 := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  rw [MvPowerSeries.coeff_C,ite_eq_right]
  intro h
  apply hd
  subst d
  exact map_zero _

theorem homogeneous_X (i : Index) :
    MvPowerSeries.IsHomogeneous (MvPowerSeries.X i : Series R) 1 := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  rw [MvPowerSeries.X_def,MvPowerSeries.coeff_monomial,ite_eq_right]
  intro h
  apply hd
  rw [h,Finsupp.degree_single]

theorem homogeneous_neg {f : Series R} {n : ℕ}
    (hf : MvPowerSeries.IsHomogeneous f n) : MvPowerSeries.IsHomogeneous (-f) n := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  rw [map_neg,hf.coeff_eq_zero hd,neg_zero]

theorem homogeneous_sum {ι : Type*} (s : Finset ι) (f : ι → Series R) (n : ℕ)
    (hf : ∀ i ∈ s, MvPowerSeries.IsHomogeneous (f i) n) :
    MvPowerSeries.IsHomogeneous (∑ i ∈ s, f i) n := by
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi => MvPowerSeries.IsHomogeneous.coeff_eq_zero (hf i hi) hd)

/-- Matching time degree and original spatial homogeneous degree. -/
def IsDiagonal (f : PowerSeries (Series R)) : Prop :=
  ∀ n : ℕ, MvPowerSeries.IsHomogeneous (PowerSeries.coeff n f) n

/-- Coefficientwise reconstruction, with exactly ONE time coefficient per spatial index.
This is not an evaluation operation on arbitrary time power series. -/
def reconstruct (f : PowerSeries (Series R)) : Series R :=
  fun d => MvPowerSeries.coeff d (PowerSeries.coeff d.degree f)

theorem reconstruct_coeff (f : PowerSeries (Series R)) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (reconstruct f) =
      MvPowerSeries.coeff d (PowerSeries.coeff d.degree f) := rfl

theorem radial_isDiagonal (f : Series R) : IsDiagonal (radial f) := by
  intro n
  rw [time_coeff]
  exact MvPowerSeries.isHomogeneous_homogeneousComponent f n

theorem reconstruct_radial (f : Series R) : reconstruct (radial f) = f := by
  apply MvPowerSeries.ext
  intro d
  rw [reconstruct_coeff,spatial_time_coeff,ite_eq_left rfl]

theorem radial_reconstruct (f : PowerSeries (Series R)) (hf : IsDiagonal f) :
    radial (reconstruct f) = f := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro d
  rw [spatial_time_coeff,reconstruct_coeff]
  by_cases hd : d.degree = n
  · rw [ite_eq_left hd,hd]
  · rw [ite_eq_right hd,MvPowerSeries.IsHomogeneous.coeff_eq_zero (hf n) hd]

theorem isDiagonal_iff_exists_radial (f : PowerSeries (Series R)) :
    IsDiagonal f ↔ ∃ g : Series R, radial g = f := by
  constructor
  · intro hf
    exact ⟨reconstruct f,radial_reconstruct f hf⟩
  · rintro ⟨g,rfl⟩
    exact radial_isDiagonal g

theorem spatial_support_singleton (f : PowerSeries (Series R)) (hf : IsDiagonal f)
    (d : Index →₀ ℕ) :
    Function.support (fun n : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff n f)) ⊆
      {d.degree} := by
  intro n hn
  change n = d.degree
  by_contra h
  exact hn (MvPowerSeries.IsHomogeneous.coeff_eq_zero (hf n) (Ne.symm h))

theorem spatial_coefficients_finite (f : PowerSeries (Series R)) (hf : IsDiagonal f)
    (d : Index →₀ ℕ) :
    (fun n : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff n f)).HasFiniteSupport :=
  (Set.finite_singleton d.degree).subset (spatial_support_singleton f hf d)

theorem diagonal_mul (f g : PowerSeries (Series R)) (hf : IsDiagonal f) (hg : IsDiagonal g) :
    IsDiagonal (f * g) := by
  rw [← radial_reconstruct f hf,← radial_reconstruct g hg,← map_mul]
  exact radial_isDiagonal _

theorem reconstruct_mul (f g : PowerSeries (Series R)) (hf : IsDiagonal f) (hg : IsDiagonal g) :
    reconstruct (f * g) = reconstruct f * reconstruct g := by
  have h : f * g = radial (reconstruct f * reconstruct g) := by
    rw [map_mul,radial_reconstruct f hf,radial_reconstruct g hg]
  rw [h,reconstruct_radial]

theorem reconstruct_add (f g : PowerSeries (Series R)) :
    reconstruct (f + g) = reconstruct f + reconstruct g := by
  apply MvPowerSeries.ext
  intro d
  rw [reconstruct_coeff,map_add,map_add,map_add,reconstruct_coeff,reconstruct_coeff]

end ProjectiveTwistorEinsteinGerms.FormalSpatialDiagonal
