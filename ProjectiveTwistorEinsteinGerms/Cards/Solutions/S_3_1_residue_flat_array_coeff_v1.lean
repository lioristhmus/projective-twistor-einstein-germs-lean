module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_array_coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_derivatives
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_polydisc_cauchy_coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_overlap_description
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_flat_array_coeff_v1.incU (A A' : Fin 2) (z : ℂ) :
    residueFlatIncidence (residueFlatUnit A A') z =
      residueNorthSpinor z A' • (Pi.single A (1 : ℂ) : CechFiber) := by
  funext B
  fin_cases A <;> fin_cases A' <;> fin_cases B <;>
    simp [residueFlatIncidence, residueFlatUnit, residueNorthSpinor]

theorem S_3_1_residue_flat_array_coeff_v1.inc0 (z : ℂ) :
    residueFlatIncidence 0 z = 0 := by
  funext A
  simp [residueFlatIncidence]

theorem S_3_1_residue_flat_array_coeff_v1.prodPi {n : ℕ} (q : Fin n → Fin 2) (z : ℂ) :
    ∏ k, residueNorthSpinor z (q k) = z ^ (Spinor.onesCount q : ℕ) := by
  have h : ∀ b : Fin 2, residueNorthSpinor z b = z ^ (b : ℕ) := by
    intro b
    fin_cases b <;> simp [residueNorthSpinor]
  simp only [h]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem S_3_1_residue_flat_array_coeff_v1.zfix (z : ℂ) (j : ℕ) :
    z ^ (-(-(j : ℤ) - 1) - 1) = z ^ j := by
  rw [show -(-(j : ℤ) - 1) - 1 = (j : ℤ) by ring, zpow_natCast]

theorem S_3_1_residue_flat_array_coeff_v1.pullP {r : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin (r + 4) => CechFiber) ℂ) (c : Fin r → ℂ)
    (x : Fin r → CechFiber) (y : Fin 4 → CechFiber) :
    M (Fin.append (fun k => c k • x k) y) = (∏ k, c k) * M (Fin.append x y) := by
  have hv : Fin.append (fun k => c k • x k) y =
      fun i => Fin.append c (fun _ : Fin 4 => (1 : ℂ)) i • Fin.append x y i := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [hv, M.map_smul_univ, Fin.prod_univ_add]
  simp

theorem S_3_1_residue_flat_array_coeff_v1.pullN {r : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin r => CechFiber) ℂ) (c : Fin r → ℂ)
    (x : Fin r → CechFiber) :
    M (fun k => c k • x k) = (∏ k, c k) * M x := by
  rw [M.map_smul_univ, smul_eq_mul]

theorem S_3_1_residue_flat_array_coeff_v1.vecP {r : ℕ} (u : HighestSpinor.Slots r → Fin 2) :
    Fin.append (fun k : Fin r => (Pi.single (u (Sum.inl k)) (1 : ℂ) : CechFiber))
        (fun i : Fin 4 => (Pi.single (u (Sum.inr i)) (1 : ℂ) : CechFiber)) =
      fun k => (Pi.single ((u ∘ finSumFinEquiv.symm) k) (1 : ℂ) : CechFiber) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem S_3_1_residue_flat_array_coeff_v1.pullz (F : CechPt → ℂ) (z : ℂ) (s : ℝ) (hs : 0 ≤ s)
    (c : ℂ) (n a : ℕ) :
    circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
        w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * c * F (![w0, w1], z)) 0 s) 0 s =
      c * circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
        w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * F (![w0, w1], z)) 0 s) 0 s := by
  rw [← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hs (fun w1 _ => ?_)
  show circleIntegral (fun w0 : ℂ =>
      w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * c * F (![w0, w1], z)) 0 s =
    c * circleIntegral (fun w0 : ℂ =>
      w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * F (![w0, w1], z)) 0 s
  rw [← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hs (fun w0 _ => ?_)
  show w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * c * F (![w0, w1], z) =
    c * (w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * F (![w0, w1], z))
  ring

theorem S_3_1_residue_flat_array_coeff_v1 (h₁ : T_3_1_residue_flat_contour_derivatives)
    (h₂ : T_holo_polydisc_cauchy_coeff) (h₃ : T_3_1_cech_overlap_description) :
    T_3_1_residue_flat_array_coeff := by
  unfold T_3_1_residue_flat_array_coeff
  unfold T_3_1_residue_flat_contour_derivatives at h₁
  unfold T_holo_polydisc_cauchy_coeff at h₂
  unfold T_3_1_cech_overlap_description at h₃
  intro δ ρ F hF s hs hsδ
  have hder := h₁ δ ρ F hF
  obtain ⟨hδ, hρ, hdiff⟩ := hF
  have h0 : (0 : ResidueFlatPoint) ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2) :=
    Metric.mem_ball_self (half_pos hδ)
  -- the fiber slices are holomorphic on the bidisc of radius `δ`
  have hGd : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      DifferentiableOn ℂ (fun w : CechFiber => F (w, z)) (Metric.ball 0 δ) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz1
    have hzρ : ‖z‖ < ρ := by rw [hz1]; exact hρ
    have hzρ' : ‖z‖⁻¹ < ρ := by rw [hz1, inv_one]; exact hρ
    refine hdiff.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
      (fun w hw => ?_)
    have hwδ : ‖w‖ < δ := mem_ball_zero_iff.mp hw
    have hwδ' : ‖w‖ < δ * ‖z‖ := by rw [hz1, mul_one]; exact hwδ
    exact (h₃ δ ρ (w, z)).2 ⟨hz0, hzρ, hzρ', hwδ, hwδ'⟩
  refine ⟨fun r u p => ?_, fun r u p => ?_⟩
  · have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        iteratedFDeriv ℂ (r + 4) (fun w : CechFiber => F (w, z)) (residueFlatIncidence 0 z)
          (Fin.append (fun k => residueFlatIncidence (residueFlatUnit (u (Sum.inl k)) (p k)) z)
            (fun i => (Pi.single (u (Sum.inr i)) (1 : ℂ) : CechFiber))) =
        ((((Nat.factorial (r + 4 - (HighestSpinor.count u : ℕ)) *
            Nat.factorial (HighestSpinor.count u : ℕ) : ℕ)) : ℂ) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 2) *
          circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
            w0 ^ (-((r + 4 - (HighestSpinor.count u : ℕ) : ℕ) : ℤ) - 1) *
              w1 ^ (-((HighestSpinor.count u : ℕ) : ℤ) - 1) *
              z ^ (-(-((Spinor.onesCount p : ℕ) : ℤ) - 1) - 1) * F (![w0, w1], z)) 0 s) 0 s := by
      intro z hz
      rw [S_3_1_residue_flat_array_coeff_v1.inc0]
      simp only [S_3_1_residue_flat_array_coeff_v1.incU]
      rw [S_3_1_residue_flat_array_coeff_v1.pullP, S_3_1_residue_flat_array_coeff_v1.vecP,
        h₂ (fun w : CechFiber => F (w, z)) δ s (hGd z hz) hs hsδ (r + 4)
          (u ∘ finSumFinEquiv.symm) (HighestSpinor.count u : ℕ) rfl,
        S_3_1_residue_flat_array_coeff_v1.prodPi,
        S_3_1_residue_flat_array_coeff_v1.pullz F z s hs.le _ (r + 4) _,
        S_3_1_residue_flat_array_coeff_v1.zfix]
      ring
    show iteratedFDeriv ℂ r (fun x => residueFlatContourPlus F x (fun i => u (Sum.inr i))) 0
      (fun k => residueFlatUnit (u (Sum.inl k)) (p k)) = _
    rw [hder.1 0 h0 _ r _, cechCoeff, circleIntegral.integral_congr zero_le_one hpt,
      circleIntegral.integral_const_mul]
    ring
  · have hcount : ∀ z : ℂ, ∀ X : ℂ,
        (∏ i : Fin 4, residueNorthSpinor z (u (Sum.inr i))) *
          ((∏ k : Fin r, residueNorthSpinor z (u (Sum.inl k))) * X) =
        z ^ (HighestSpinor.count u : ℕ) * X := by
      intro z X
      have e : (∏ k : Fin r, residueNorthSpinor z (u (Sum.inl k))) *
          (∏ i : Fin 4, residueNorthSpinor z (u (Sum.inr i))) =
          z ^ (HighestSpinor.count u : ℕ) := by
        rw [show (HighestSpinor.count u : ℕ) =
            (Spinor.onesCount (u ∘ finSumFinEquiv.symm) : ℕ) from rfl,
          ← S_3_1_residue_flat_array_coeff_v1.prodPi, Fin.prod_univ_add (a := r) (b := 4)]
        simp
      rw [← e]
      ring
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        (∏ i : Fin 4, residueNorthSpinor z (u (Sum.inr i))) *
          iteratedFDeriv ℂ r (fun w : CechFiber => F (w, z)) (residueFlatIncidence 0 z)
            (fun k => residueFlatIncidence (residueFlatUnit (p k) (u (Sum.inl k))) z) =
        ((((Nat.factorial (r - (Spinor.onesCount p : ℕ)) *
            Nat.factorial (Spinor.onesCount p : ℕ) : ℕ)) : ℂ) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 2) *
          circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
            w0 ^ (-((r - (Spinor.onesCount p : ℕ) : ℕ) : ℤ) - 1) *
              w1 ^ (-((Spinor.onesCount p : ℕ) : ℤ) - 1) *
              z ^ (-(-((HighestSpinor.count u : ℕ) : ℤ) - 1) - 1) * F (![w0, w1], z)) 0 s) 0 s := by
      intro z hz
      rw [S_3_1_residue_flat_array_coeff_v1.inc0]
      simp only [S_3_1_residue_flat_array_coeff_v1.incU]
      rw [S_3_1_residue_flat_array_coeff_v1.pullN,
        h₂ (fun w : CechFiber => F (w, z)) δ s (hGd z hz) hs hsδ r p
          (Spinor.onesCount p : ℕ) rfl,
        hcount, S_3_1_residue_flat_array_coeff_v1.pullz F z s hs.le _ r _,
        S_3_1_residue_flat_array_coeff_v1.zfix]
      ring
    show iteratedFDeriv ℂ r (fun x => residueFlatContourMinus F x (fun i => u (Sum.inr i))) 0
      (fun k => residueFlatUnit (p k) (u (Sum.inl k))) = _
    rw [hder.2 0 h0 _ r _, cechCoeff, circleIntegral.integral_congr zero_le_one hpt,
      circleIntegral.integral_const_mul]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
