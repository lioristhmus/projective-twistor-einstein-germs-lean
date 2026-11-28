module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_jet_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

/-!
Induction on `r`. Degree `0`: `P` is a constant with zero constant term. Step: each `∂_i P` is
homogeneous of degree `r` with vanishing `r`-th jet (put `i` in front of the derivative list and
commute it inside), hence zero; Euler's identity `Σ x^i ∂_i P = (r+1) P` then gives `P = 0`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_jet_vanish_v1.iter_cons (b : Index) (l : List Index) (P : D5Poly) :
    d5IterPD (b :: l) P = pderiv b (d5IterPD l P) := rfl

theorem S_5_poly_jet_vanish_v1.iter_comm (a : Index) (l : List Index) (P : D5Poly) :
    d5IterPD l (pderiv a P) = pderiv a (d5IterPD l P) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [S_5_poly_jet_vanish_v1.iter_cons, S_5_poly_jet_vanish_v1.iter_cons, ih, pderiv_comm]

theorem S_5_poly_jet_vanish_v1.main (hPD : T_5_poly_pderiv_hom) (hEul : T_5_poly_euler)
    (r : ℕ) : ∀ P : D5Poly, P ∈ d5Hom r →
      (∀ v : Fin r → Index, constantCoeff (d5IterPD (List.ofFn v) P) = 0) → P = 0 := by
  induction r with
  | zero =>
    intro P hP h0
    have h := h0 Fin.elim0
    rw [List.ofFn_zero] at h
    have h' : constantCoeff P = 0 := h
    have hcoef : P.coeff 0 = 0 := (constantCoeff_eq P).symm.trans h'
    have hP' : P.IsHomogeneous 0 := hP
    have hc : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous Index).mpr hP')
    rw [hc, hcoef, map_zero]
  | succ r ih =>
    intro P hP h0
    have hd : ∀ i, d5PD i P = 0 := by
      intro i
      refine ih (d5PD i P) ?_ ?_
      · have hmem := (hPD (r + 1) i P hP).1
        rw [Nat.add_sub_cancel] at hmem
        exact hmem
      · intro v
        have h := h0 (Fin.cons i v : Fin (r + 1) → Index)
        rw [List.ofFn_succ] at h
        simp only [Fin.cons_zero, Fin.cons_succ] at h
        rw [S_5_poly_jet_vanish_v1.iter_cons, ← S_5_poly_jet_vanish_v1.iter_comm] at h
        exact h
    have hE := hEul (r + 1) P hP
    simp only [hd, mul_zero, Finset.sum_const_zero] at hE
    have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    calc P = (((r + 1 : ℕ) : ℂ))⁻¹ • (((r + 1 : ℕ) : ℂ) • P) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = 0 := by rw [← hE, smul_zero]

theorem S_5_poly_jet_vanish_v1 (hPD : T_5_poly_pderiv_hom) (hEul : T_5_poly_euler) :
    T_5_poly_jet_vanish :=
  S_5_poly_jet_vanish_v1.main hPD hEul

end ProjectiveTwistorEinsteinGerms.Cards
