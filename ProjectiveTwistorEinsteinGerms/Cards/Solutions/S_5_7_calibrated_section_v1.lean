module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_projective_coordinate_law
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_7_calibrated_section_v1 (h : T_5_7_projective_coordinate_law) :
    T_5_7_calibrated_section := by
  intro R Zi Zj _ _ _ φ si sj B c z T hB hfix hcal hmark
  let Gi := p57Frame (si (φ z))
  let Gj := p57Frame (sj z)
  let e : Fin 2 → R := ![1, 0]
  have hdet (s : P57State R) : (p57Frame s).det = 1 := by
    simp [p57Frame, Matrix.det_fin_two_of]
  have hi : Gi.det = 1 := hdet _
  have hj : Gj.det = 1 := hdet _
  have hui : IsUnit Gi.det := hi ▸ isUnit_one
  have hid : Gi⁻¹.det = 1 := by
    simpa only [hi, mul_one] using Gi.det_nonsing_inv_mul_det hui
  have ht : T.det = (c : R) := by
    change (Gi⁻¹ * B z * Gj).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hid, hj, hB, one_mul, mul_one]
  have hlaw := h R T c ht
  have hz : T 1 0 = 0 := hlaw.2.2.1.mp hfix
  have hsq : T 0 0 ^ 2 = 1 := hlaw.2.2.2.2 hfix hcal
  have htwo : IsUnit (2 : R) := by
    have hC : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hC.map (algebraMap ℂ R)
  have hres : IsLocalRing.residue R (T 0 0 + 1) = IsLocalRing.residue R (2 : R) := by
    rw [map_add, hmark, map_one, map_ofNat]
    norm_num
  have hplus : IsUnit (T 0 0 + 1) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hx
    have heq : IsLocalRing.residue R (T 0 0 + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact (htwo.map (IsLocalRing.residue R)).ne_zero (hres.symm.trans heq)
  have hfac : (T 0 0 - 1) * (T 0 0 + 1) = 0 := by
    calc
      _ = T 0 0 ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq, sub_self]
  have ha : T 0 0 = 1 := sub_eq_zero.mp (hplus.mul_right_cancel (by simpa only [zero_mul] using hfac))
  have hd : T 1 1 = (c : R) := by
    simpa only [Matrix.det_fin_two, ha, hz, one_mul, mul_zero, sub_zero] using ht
  have htri : T = p57Triangle (T 0 1) c := by
    calc
      T = !![T 0 0, T 0 1; T 1 0, T 1 1] := Matrix.eta_fin_two T
      _ = _ := by rw [ha, hz, hd]; rfl
  have he : T.mulVec e = e := by
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, ha, hz]
  refine ⟨hplus, ha, htri, he, ?_⟩
  have hprod : B z * Gj = Gi * T := by
    change B z * Gj = Gi * (Gi⁻¹ * B z * Gj)
    simp only [← Matrix.mul_assoc, Gi.mul_nonsing_inv hui, one_mul]
  have hcol (s : P57State R) : (p57Frame s).mulVec e = p57Column s := by
    funext k
    fin_cases k <;> simp [p57Frame, p57Column, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (B z).mulVec (p57Column (sj z)) = p57Column (si (φ z))
  rw [← hcol (sj z)]
  change (B z).mulVec (Gj.mulVec e) = _
  rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec, he]
  exact hcol _

end ProjectiveTwistorEinsteinGerms.Cards
