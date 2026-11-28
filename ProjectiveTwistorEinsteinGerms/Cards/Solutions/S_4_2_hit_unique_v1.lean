module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

theorem S_4_2_hit_unique_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

theorem S_4_2_hit_unique_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

theorem S_4_2_hit_unique_v1.hitBase_0 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 := by
  have h1 := S_4_2_hit_unique_v1.other_ne_hat c.1
  simp [hitBase, h1]

theorem S_4_2_hit_unique_v1.hitBase_1 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 := by
  have h1 := S_4_2_hit_unique_v1.other_ne_hat c.1
  have h2 := S_4_2_hit_unique_v1.other_ne_hat c.2
  simp [hitBase, h2, Ne.symm h1]

theorem S_4_2_hit_unique_v1.hitBase_2 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  have h1 := S_4_2_hit_unique_v1.other_ne_hat c.1
  have h2 := S_4_2_hit_unique_v1.other_ne_hat c.2
  simp [hitBase, h1, h2]

theorem S_4_2_hit_unique_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

theorem S_4_2_hit_unique_v1.nullDir_1 (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
  have h1 := S_4_2_hit_unique_v1.other_ne_hat c.1
  simp [nullDir, p1Spinor, h1]

theorem S_4_2_hit_unique_v1.nullDir_2 (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  have h2 := S_4_2_hit_unique_v1.other_ne_hat c.2
  simp [nullDir, p1Spinor, h2]

theorem S_4_2_hit_unique_v1.det_ne (A M : Matrix Index Index ℂ) (h : Aᵀ * M * A = metric) :
    A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_hit_unique_v1 (hE : T_4_2_hit_estimates) : T_4_2_hit_unique := by
  unfold T_4_2_hit_unique
  intro g F γ ρ₀ R K T r Tm hD hrR hTm c d w w₁ w₂ s₁ s₂ τ₁ τ₂ hw hw₁ hw₂ h₁ h₂
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, -, hE3⟩ := hE' g F γ ρ₀ R K T hD
  obtain ⟨-, -, -, -, -, hF, -, -, -, -, -, -, hinj⟩ := hD
  have hwc := hw
  obtain ⟨hwx, hw3, hw4⟩ := hwc
  have hw₁c := hw₁
  obtain ⟨hw₁x, -, -⟩ := hw₁c
  have hxR : ‖hitBase c w‖ < R := lt_of_lt_of_le hwx hrR
  have hkK := (hE1 c w hxR hw3 hw4).2.2
  obtain ⟨-, -, -, hkd⟩ := hE3 r Tm hrR hTm c d w w₁ s₁ τ₁ hw hw₁ h₁
  obtain ⟨-, hs₂, -, -⟩ := hE3 r Tm hrR hTm c d w w₂ s₂ τ₂ hw hw₂ h₂
  obtain ⟨hτ₁', hp₁, hv₁⟩ := h₁
  obtain ⟨hτ₂', hp₂, hv₂⟩ := h₂
  -- the times
  have hττ : τ₁ = τ₂ := by
    refine hinj (p1Hat d.1, p1Hat d.2) _ _ hxR hkK (by linarith) τ₁ τ₂
      (lt_of_lt_of_le hτ₁' hTm) (lt_of_lt_of_le hτ₂' hTm) ?_
    rw [hp₁, hp₂, S_4_2_hit_unique_v1.hitBase_hat, S_4_2_hit_unique_v1.hitBase_hat]
  subst hττ
  -- the base points
  have hbb : hitBase d w₁ = hitBase d w₂ := hp₁.symm.trans hp₂
  have e0 : w₁ 0 = w₂ 0 := by
    rw [← S_4_2_hit_unique_v1.hitBase_0 d w₁, ← S_4_2_hit_unique_v1.hitBase_0 d w₂, hbb]
  have e1 : w₁ 1 = w₂ 1 := by
    rw [← S_4_2_hit_unique_v1.hitBase_1 d w₁, ← S_4_2_hit_unique_v1.hitBase_1 d w₂, hbb]
  have e2 : w₁ 2 = w₂ 2 := by
    rw [← S_4_2_hit_unique_v1.hitBase_2 d w₁, ← S_4_2_hit_unique_v1.hitBase_2 d w₂, hbb]
  -- the directions
  have hyR : ‖hitBase d w₁‖ < R := lt_of_lt_of_le hw₁x hrR
  have hdet : (F (hitBase d w₁)).det ≠ 0 :=
    S_4_2_hit_unique_v1.det_ne _ _ (hF.2 _ (mem_ball_zero_iff.mpr hyR)).2.1
  have hvv : s₁ • canonDir F d w₁ = s₂ • canonDir F d w₂ := hv₁.symm.trans hv₂
  have hnn : s₁ • nullDir d (w₁ 3, w₁ 4) = s₂ • nullDir d (w₂ 3, w₂ 4) := by
    have hm : (F (hitBase d w₁)).mulVec (s₁ • nullDir d (w₁ 3, w₁ 4)) =
        (F (hitBase d w₁)).mulVec (s₂ • nullDir d (w₂ 3, w₂ 4)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      have h1 : canonDir F d w₂ = (F (hitBase d w₁)).mulVec (nullDir d (w₂ 3, w₂ 4)) := by
        unfold canonDir hitDir
        rw [hbb]
      rw [← h1]
      exact hvv
    have hinv := congrArg (fun v => ((F (hitBase d w₁))⁻¹).mulVec v) hm
    simp only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec] at hinv
    exact hinv
  have hss : s₁ = s₂ := by
    have h := congrFun hnn (p1Hat d.1, p1Hat d.2)
    simpa [S_4_2_hit_unique_v1.nullDir_hat] using h
  subst hss
  have hs0 : s₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs₂
    norm_num at hs₂
  have hn : nullDir d (w₁ 3, w₁ 4) = nullDir d (w₂ 3, w₂ 4) :=
    smul_right_injective Point hs0 hnn
  have e3 : w₁ 3 = w₂ 3 := by
    have h := congrFun hn (p1Other d.1, p1Hat d.2)
    rwa [S_4_2_hit_unique_v1.nullDir_1, S_4_2_hit_unique_v1.nullDir_1] at h
  have e4 : w₁ 4 = w₂ 4 := by
    have h := congrFun hn (p1Hat d.1, p1Other d.2)
    rwa [S_4_2_hit_unique_v1.nullDir_2, S_4_2_hit_unique_v1.nullDir_2] at h
  refine ⟨?_, rfl, rfl⟩
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

end ProjectiveTwistorEinsteinGerms.Cards
