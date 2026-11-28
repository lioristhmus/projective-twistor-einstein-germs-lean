module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_normalized_spinor_scale
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_normalized_spinor_scale_v1 : T_4_3_normalized_spinor_scale := by
  have hf (a : Bool) (z : ℂ) : ‖(p1Normal a z).2‖ ≤ 1 ∧
      ∃ s : ℂ, 1 ≤ ‖s‖ ∧ ∀ i, p1Spinor a z i = s * p1Spinor (p1Normal a z).1 (p1Normal a z).2 i := by
    by_cases hz : ‖z‖ ≤ 1
    · refine ⟨by simp [p1Normal,hz],1,by simp,?_⟩
      simp [p1Normal,hz]
    · have hn : z ≠ 0 := by intro he; simp [he] at hz
      have hlarge : 1 < ‖z‖ := lt_of_not_ge hz
      refine ⟨?_,z,hlarge.le,?_⟩
      · simpa [p1Normal,hz,norm_inv] using inv_le_one_of_one_le₀ hlarge.le
      · intro i
        cases a <;> fin_cases i <;> simp [p1Spinor,p1Hat,p1Normal,hz,hn]
  intro c z
  obtain ⟨ha,s,hs,hs'⟩ := hf c.1 z.1
  obtain ⟨hb,t,ht,ht'⟩ := hf c.2 z.2
  refine ⟨ha,hb,s*t,?_,?_⟩
  · simpa only [norm_mul,one_mul] using mul_le_mul hs ht (by positivity) (norm_nonneg s)
  · funext i
    change p1Spinor c.1 z.1 i.1 * p1Spinor c.2 z.2 i.2 = (s*t) *
      (p1Spinor (p1Normal c.1 z.1).1 (p1Normal c.1 z.1).2 i.1 *
        p1Spinor (p1Normal c.2 z.2).1 (p1Normal c.2 z.2).2 i.2)
    rw [hs',ht']
    ring

end ProjectiveTwistorEinsteinGerms.Cards
