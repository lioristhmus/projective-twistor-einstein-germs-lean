module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

theorem S_4_coord_partial_fderiv_v1.shift_eq (x : Point) (i : Index) :
    shift x i = fun t : ℂ => x + t • (Pi.single i 1 : Point) := by
  funext t j
  by_cases h : j = i
  · subst h
    simp [shift]
  · simp [shift, h]

theorem S_4_coord_partial_fderiv_v1 : T_4_coord_partial_fderiv := by
  intro f x hf
  have hpart : ∀ i, coordPartial i f x = fderiv ℂ f x (Pi.single i 1) := by
    intro i
    have hline : HasDerivAt (fun t : ℂ => x + t • (Pi.single i 1 : Point))
        ((1 : ℂ) • (Pi.single i 1 : Point)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1 : Point)).const_add x
    have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    unfold coordPartial
    rw [S_4_coord_partial_fderiv_v1.shift_eq]
    rw [one_smul] at hc
    exact hc.deriv
  refine ⟨hpart, fun v => ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : Point) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, hpart i]

end ProjectiveTwistorEinsteinGerms.Cards
