module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_7_affine_transition_inverse_v1 (h : T_5_7_affine_transition_matrix) :
    T_5_7_affine_transition_inverse := by
  intro R Zi Zj _ φ si sj B c hs hd
  let T := p57Adapt φ si sj B
  let a := fun z => p57Translation (T z 0 1) (c z)
  let Bi := fun w => (B (φ.symm w))⁻¹
  let Ti := p57Adapt φ.symm sj si Bi
  let ci := fun w => (c (φ.symm w))⁻¹
  let ai := fun w => -((c (φ.symm w) : R) * a (φ.symm w))
  refine ⟨?_, ?_, ?_⟩
  · intro w
    let z := φ.symm w
    let Gj := p57Frame (sj z)
    let Gi := p57Frame (si w)
    have hew : φ z = w := φ.apply_symm_apply w
    have hf := h R Zi Zj φ si sj B z
    have hr := h R Zj Zi φ.symm sj si Bi w
    have hgj : IsUnit Gj.det := hr.1 ▸ isUnit_one
    have hgi : IsUnit Gi.det := hr.2.1 ▸ isUnit_one
    have hB : IsUnit (B z).det := hd z ▸ (c z).isUnit
    have hT : T z = p57Triangle (T z 0 1) (c z) := (hf.2.2.2.2.2 (c z) (hs z) (hd z)).1
    have hopt : Ti w * T z = 1 := by
      change (Gj⁻¹ * (B z)⁻¹ * Gi) * ((p57Frame (si (φ z)))⁻¹ * B z * Gj) = 1
      rw [hew]
      change (Gj⁻¹ * (B z)⁻¹ * Gi) * (Gi⁻¹ * B z * Gj) = 1
      calc
        _ = Gj⁻¹ * ((B z)⁻¹ * (Gi * Gi⁻¹) * B z) * Gj := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Gi.mul_nonsing_inv hgi, mul_one, (B z).nonsing_inv_mul hB, mul_one,
          Gj.nonsing_inv_mul hgj]
    have hb : a z * (c z : R) = -(T z 0 1) := by
      rw [mul_comm]
      simp [a, p57Translation]
    have hlin : p57Triangle (a z) (ci w) * T z = 1 := by
      calc
        _ = p57Triangle (a z) (ci w) * p57Triangle (T z 0 1) (c z) :=
          congrArg (p57Triangle (a z) (ci w) * ·) hT
        _ = 1 := by
          change p57Triangle (a z) (c z)⁻¹ * p57Triangle (T z 0 1) (c z) = 1
          simp [p57Triangle, hb, Matrix.one_fin_two]
    have ht : Ti w = p57Triangle (a z) (ci w) := Matrix.left_inv_eq_left_inv hopt hlin
    have ha : p57Translation (Ti w 0 1) (ci w) = ai w := by
      rw [ht]
      simp [p57Triangle, p57Translation, ci, ai, z]
    have hb' : -((ci w : R) * ai w) = a z := by
      simp [ci, ai, z]
    refine ⟨(Matrix.inv_eq_left_inv hopt).symm, ht, ha, ?_⟩
    rw [hb', ← ht]
    exact hr.2.2.1
  · rintro ⟨z, t⟩
    apply Prod.ext
    · exact φ.symm_apply_apply z
    · change (↑(ci (φ z))⁻¹ : R) * ((↑(c z)⁻¹ : R) * t + a z) + ai (φ z) = t
      simp [ci, ai, mul_add]
  · rintro ⟨w, t⟩
    apply Prod.ext
    · exact φ.apply_symm_apply w
    · change (↑(c (φ.symm w))⁻¹ : R) * ((↑(ci w)⁻¹ : R) * t + ai w) + a (φ.symm w) = t
      simp [ci, ai, mul_add]

end ProjectiveTwistorEinsteinGerms.Cards
