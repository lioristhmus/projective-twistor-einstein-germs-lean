module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_ruling_lines

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

private theorem spin_inverse (z w : ℂ) : z * w = 1 ↔ z ≠ 0 ∧ w = z⁻¹ := by
  constructor
  · intro h
    have nz : z ≠ 0 := by
      intro hz
      simp [hz] at h
    refine ⟨nz,?_⟩
    calc
      w = z⁻¹ * (z * w) := by rw [← mul_assoc, inv_mul_cancel₀ nz, one_mul]
      _ = z⁻¹ := by rw [h, mul_one]
  · rintro ⟨hz,rfl⟩
    exact mul_inv_cancel₀ hz

private theorem spin_cross (a b : Bool) (z w : ℂ) :
    p1Spinor a z 0 * p1Spinor b w 1 - p1Spinor a z 1 * p1Spinor b w 0 = 0 ↔
      P1Same a z b w := by
  cases a <;> cases b
  · change 1 * w - z * 1 = 0 ↔ P1Same false z false w
    simp only [one_mul, mul_one, sub_eq_zero, P1Same, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact eq_comm
  · change 1 * 1 - z * w = 0 ↔ P1Same false z true w
    rw [one_mul, sub_eq_zero]
    calc
      1 = z * w ↔ z * w = 1 := eq_comm
      _ ↔ _ := by simpa [P1Same] using spin_inverse z w
  · change z * w - 1 * 1 = 0 ↔ P1Same true z false w
    simpa [P1Same, sub_eq_zero] using spin_inverse z w
  · change z * 1 - 1 * w = 0 ↔ P1Same true z true w
    simp [P1Same, sub_eq_zero]

theorem S_4_3_segre_ruling_lines_v1 : T_4_3_segre_ruling_lines := by
  refine ⟨spin_cross,?_⟩
  intro c d z w s t hs ht u
  have factor :
      u (0,0) * u (1,1) - u (0,1) * u (1,0) =
        (s * t) * (p1Spinor c.1 z.1 0 * p1Spinor d.1 w.1 1 - p1Spinor c.1 z.1 1 * p1Spinor d.1 w.1 0) *
        (p1Spinor c.2 z.2 0 * p1Spinor d.2 w.2 1 - p1Spinor c.2 z.2 1 * p1Spinor d.2 w.2 0) := by
    simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,nullDir]
    ring
  rw [factor, mul_eq_zero, mul_eq_zero, spin_cross, spin_cross]
  simp [mul_ne_zero hs ht]

end ProjectiveTwistorEinsteinGerms.Cards
