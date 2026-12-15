module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_kodaira_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

private theorem projective_kod_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

private theorem projective_kod_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  cases a <;> simp [p1Spinor,p1Hat,p1Other]

private theorem projective_kod_spin (a b : Bool) (z w c : ℂ)
    (h : ∀ s, p1Spinor a z s = c * p1Spinor b w s) : P1Same a z b w := by
  have he : b = a ∨ b = !a := by cases a <;> cases b <;> simp
  rcases he with rfl | rfl
  · have h1 := h (p1Hat b)
    have h2 := h (p1Other b)
    rw [projective_kod_hat,projective_kod_hat,mul_one] at h1
    rw [projective_kod_other,projective_kod_other,← h1,one_mul] at h2
    exact Or.inl ⟨rfl,h2⟩
  · have h1 := h (p1Hat a)
    have h2 := h (p1Other a)
    have hh : p1Hat (!a) = p1Other a := by cases a <;> rfl
    have ho : p1Other (!a) = p1Hat a := by cases a <;> rfl
    rw [projective_kod_hat,← ho,projective_kod_other] at h1
    rw [projective_kod_other,← hh,projective_kod_hat,mul_one] at h2
    have hz : z * w = 1 := by rw [h2,← h1]
    exact Or.inr ⟨by cases a <;> decide,left_ne_zero_of_mul_eq_one hz,
      (inv_eq_of_mul_eq_one_right hz).symm⟩

private theorem projective_kod_pair (a b a' b' : Bool) (z w : ℂ × ℂ) (c : ℂ)
    (h : nullDir (a,b) z = c • nullDir (a',b') w) : P1P1Same a b z a' b' w := by
  refine ⟨projective_kod_spin _ _ _ _ (c * p1Spinor b' w.2 (p1Hat b)) fun s => ?_,
    projective_kod_spin _ _ _ _ (c * p1Spinor a' w.1 (p1Hat a)) fun s => ?_⟩
  · have e := congrFun h (s,p1Hat b)
    simp only [nullDir,Pi.smul_apply,smul_eq_mul,projective_kod_hat,mul_one] at e
    rw [e]
    ring
  · have e := congrFun h (p1Hat a,s)
    simp only [nullDir,Pi.smul_apply,smul_eq_mul,projective_kod_hat,one_mul] at e
    rw [e]
    ring

private theorem projective_kod_eval (F : MPt) (p : Index) :
    ∑ k, F k * (Pi.single p 1 : MPt) k = F p := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem S_4_3_projective_kodaira_injective_v1 (hSegre : T_4_3_sky_segre_frame) :
    T_4_3_projective_kodaira_injective := by
  intro ι O φ α c Q x hSky a b z a' b' z' j j' hj hj' μ he
  obtain ⟨L,s,_,hNZ,hK⟩ := hSegre ι O φ α c Q x hSky
  apply hSky.1 a b z a' b' z'
  apply projective_kod_pair a b a' b' z z' (μ * s a' b' z' j' / s a b z j)
  funext p
  have hk := he (L (Pi.single p 1))
  rw [hK _ a b z j hj,hK _ a' b' z' j' hj',projective_kod_eval,projective_kod_eval] at hk
  have hs0 := hNZ a b z j hj
  rw [Pi.smul_apply,smul_eq_mul]
  apply (mul_right_inj' hs0).mp
  calc
    s a b z j * nullDir (a,b) z p = μ * (s a' b' z' j' * nullDir (a',b') z' p) := hk
    _ = s a b z j * ((μ * s a' b' z' j' / s a b z j) * nullDir (a',b') z' p) := by
      rw [← mul_assoc (s a b z j),mul_comm (s a b z j),div_mul_cancel₀ _ hs0,mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
