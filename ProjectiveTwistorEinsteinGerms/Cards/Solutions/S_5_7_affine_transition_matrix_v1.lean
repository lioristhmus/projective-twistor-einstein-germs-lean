module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_7_affine_transition_matrix_v1 : T_5_7_affine_transition_matrix := by
  intro R Zi Zj _ φ si sj B z
  let Gi := p57Frame (si (φ z))
  let Gj := p57Frame (sj z)
  let T := p57Adapt φ si sj B z
  let e : Fin 2 → R := ![1, 0]
  let r := p57Column (si (φ z)) - (B z).mulVec (p57Column (sj z))
  have hdet (s : P57State R) : (p57Frame s).det = 1 := by
    simp [p57Frame, Matrix.det_fin_two_of]
  have hi : Gi.det = 1 := hdet _
  have hj : Gj.det = 1 := hdet _
  have hui : IsUnit Gi.det := hi ▸ isUnit_one
  have huj : IsUnit Gj.det := hj ▸ isUnit_one
  have hrec : Gi * T * Gj⁻¹ = B z := by
    change Gi * (Gi⁻¹ * B z * Gj) * Gj⁻¹ = B z
    calc
      _ = (Gi * Gi⁻¹) * B z * (Gj * Gj⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Gi.mul_nonsing_inv hui, Gj.mul_nonsing_inv huj, one_mul, mul_one]
  have hcol (s : P57State R) : (p57Frame s).mulVec e = p57Column s := by
    funext k
    fin_cases k <;> simp [p57Frame, p57Column, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdefect : (Gi⁻¹).mulVec r = e - T.mulVec e := by
    change (Gi⁻¹).mulVec (p57Column (si (φ z)) - (B z).mulVec (p57Column (sj z))) = _
    rw [Matrix.mulVec_sub, ← hcol, ← hcol]
    change (Gi⁻¹).mulVec (Gi.mulVec e) - (Gi⁻¹).mulVec ((B z).mulVec (Gj.mulVec e)) =
      e - (Gi⁻¹ * B z * Gj).mulVec e
    rw [Matrix.mulVec_mulVec, Gi.nonsing_inv_mul hui, Matrix.one_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hentries : e - T.mulVec e = ![1 - T 0 0, -T 1 0] := by
    funext k
    fin_cases k <;> simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hi, hj, hrec, hdefect, hdefect.trans hentries, ?_⟩
  intro c hsec hc
  have hr : r = 0 := sub_eq_zero.mpr hsec.symm
  have hz : (![1 - T 0 0, -T 1 0] : Fin 2 → R) = 0 := by
    rw [← hentries, ← hdefect, hr, Matrix.mulVec_zero]
  have h00 : T 0 0 = 1 := by
    have h : 1 - T 0 0 = 0 := congrFun hz 0
    exact (sub_eq_zero.mp h).symm
  have h10 : T 1 0 = 0 := by
    have h : -T 1 0 = 0 := congrFun hz 1
    exact neg_eq_zero.mp h
  have hid : Gi⁻¹.det = 1 := by
    simpa only [hi, mul_one] using Gi.det_nonsing_inv_mul_det hui
  have ht : T.det = (c : R) := by
    change (Gi⁻¹ * B z * Gj).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hid, hj, hc, one_mul, mul_one]
  have h11 : T 1 1 = (c : R) := by
    simpa only [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] using ht
  have htri : T = p57Triangle (T 0 1) c := by
    calc
      T = !![T 0 0, T 0 1; T 1 0, T 1 1] := Matrix.eta_fin_two T
      _ = _ := by rw [h00, h10, h11]; rfl
  refine ⟨htri, ?_, ?_⟩
  · have hb : -((c : R) * p57Translation (T 0 1) c) = T 0 1 := by
      simp [p57Translation]
    rw [hb, ← htri]
    exact hrec
  · intro τi τj
    constructor
    · intro h
      rw [h]
      simp [p57Translation, mul_add]
    · intro h
      rw [h]
      simp [p57Translation, mul_add]

end ProjectiveTwistorEinsteinGerms.Cards
