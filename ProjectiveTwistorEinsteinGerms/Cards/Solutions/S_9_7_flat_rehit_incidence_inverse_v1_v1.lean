module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_rehit_incidence_inverse_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

private theorem ft2Coord_hh (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Hat i.2, p1Hat i.1) = a := by
  simp [ft2Coord]


private theorem ft2Coord_oh (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Other i.2, p1Hat i.1) = b := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_ho (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Hat i.2, p1Other i.1) = c := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_oo (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Other i.2, p1Other i.1) = d := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_eta (i : K5Chart) (x : MPt) :
    ft2Coord i (x (p1Hat i.2, p1Hat i.1)) (x (p1Other i.2, p1Hat i.1))
      (x (p1Hat i.2, p1Other i.1)) (x (p1Other i.2, p1Other i.1)) = x := by
  funext u
  obtain ⟨α, β⟩ := u
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases α <;> fin_cases β <;> simp [ft2Coord, p1Hat, p1Other]

private theorem c1b_flat_k5Jet1_eq (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1),
        q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)),
        q 1] := by
  let L : K5Dir →L[ℂ] ℂ :=
    x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
    x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
    x (p1Other i.2, p1Other i.1) •
      (q 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
       q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2))
  have h1 : HasFDerivAt (ft2FlatScalar i x) L q := by
    have ha : HasFDerivAt (fun _ : K5Dir => x (p1Hat i.2, p1Hat i.1)) (0 : K5Dir →L[ℂ] ℂ) q :=
      hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat i.2, p1Hat i.1)) q
    have hb : HasFDerivAt (fun u : K5Dir => u 0 * x (p1Other i.2, p1Hat i.1))
        (x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) q := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt (x := q)).mul_const
        (x (p1Other i.2, p1Hat i.1))
      convert h using 1; ext v; simp
    have hc : HasFDerivAt (fun u : K5Dir => u 1 * x (p1Hat i.2, p1Other i.1))
        (x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt (x := q)).mul_const
        (x (p1Hat i.2, p1Other i.1))
      convert h using 1; ext v; simp
    have hd : HasFDerivAt (fun u : K5Dir => u 0 * u 1 * x (p1Other i.2, p1Other i.1))
        (x (p1Other i.2, p1Other i.1) •
          (q 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
           q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2))) q := by
      have hp := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt (x := q)).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt (x := q))).const_mul
        (x (p1Other i.2, p1Other i.1))
      convert hp using 1
      · funext u; simp only [ContinuousLinearMap.proj_apply]; ring
      · simp only [ContinuousLinearMap.proj_apply]
    have htot := ((ha.add hb).add hc).add hd
    convert htot using 1
    · funext u; simp [ft2FlatScalar]
    · ext v; simp [L]
  have hd0 : fderiv ℂ (ft2FlatScalar i x) q (Pi.single 0 1) =
      x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1) := by
    rw [h1.fderiv]; simp [L]; ring
  have hd1 : fderiv ℂ (ft2FlatScalar i x) q (Pi.single 1 1) =
      x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1) := by
    rw [h1.fderiv]; simp [L]; ring
  funext m; fin_cases m
  · simp [k5Jet1, hd0, ft2FlatScalar]; ring
  · simp [k5Jet1, hd0]
  · rfl
  · simp [k5Jet1, hd1]
  · rfl

theorem S_9_7_flat_rehit_incidence_inverse_v1_v1 :
    T_9_7_flat_rehit_incidence_inverse_v1 := by
  intro P hP i z q
  let a : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (p1Hat i.2, p1Hat i.1)
  let b : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (p1Other i.2, p1Hat i.1)
  let c : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (p1Hat i.2, p1Other i.1)
  let d : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (p1Other i.2, p1Other i.1)
  let L : MPt →L[ℂ] (Fin 4 → ℂ) := ContinuousLinearMap.pi
    ![a + z 4 • c, b + z 4 • d, -(c + z 2 • d), d]
  let I := fun w : Fin 4 → ℂ =>
    ft2Coord i (w 0 + z 4 * (w 2 + z 2 * w 3)) (w 1 - z 4 * w 3) (-(w 2 + z 2 * w 3)) (w 3)
  have hL (x : MPt) : L x =
      ![a x + z 4 * c x, b x + z 4 * d x, -(c x + z 2 * d x), d x] := by
    funext k
    fin_cases k <;> simp [L]
  have hIa (w : Fin 4 → ℂ) : a (I w) = w 0 + z 4 * (w 2 + z 2 * w 3) := ft2Coord_hh _ _ _ _ _
  have hIb (w : Fin 4 → ℂ) : b (I w) = w 1 - z 4 * w 3 := ft2Coord_oh _ _ _ _ _
  have hIc (w : Fin 4 → ℂ) : c (I w) = -(w 2 + z 2 * w 3) := ft2Coord_ho _ _ _ _ _
  have hId (w : Fin 4 → ℂ) : d (I w) = w 3 := ft2Coord_oo _ _ _ _ _
  have hRight : Function.RightInverse I L := by
    intro w
    rw [hL, hIa, hIb, hIc, hId]
    funext k
    fin_cases k <;> simp
    ring
  have hLeft : Function.LeftInverse I L := by
    intro x
    have h₀ : L x 0 + z 4 * (L x 2 + z 2 * L x 3) = a x := by
      rw [hL]
      change a x + z 4 * c x + z 4 * (-(c x + z 2 * d x) + z 2 * d x) = a x
      ring
    have h₁ : L x 1 - z 4 * L x 3 = b x := by
      rw [hL]
      change b x + z 4 * d x - z 4 * d x = b x
      ring
    have h₂ : -(L x 2 + z 2 * L x 3) = c x := by
      rw [hL]
      change -(-(c x + z 2 * d x) + z 2 * d x) = c x
      ring
    have h₃ : L x 3 = d x := by
      rw [hL]
      rfl
    change ft2Coord i (L x 0 + z 4 * (L x 2 + z 2 * L x 3)) (L x 1 - z 4 * L x 3)
      (-(L x 2 + z 2 * L x 3)) (L x 3) = x
    rw [h₀, h₁, h₂, h₃]
    exact ft2Coord_eta _ _
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLeft.injective)
    (LinearMap.range_eq_top.mpr hRight.surjective)
  have he (x : MPt) : e x = L x := rfl
  refine ⟨e, ?_, ?_⟩
  · intro x
    dsimp only
    have hPchart : P.physicalChart i = (!i.2, !i.1) := hP.2.2.2.1 i
    have hBits (ε : Bool) : p1Hat (!ε) = p1Other ε := by cases ε <;> rfl
    rw [he, hL, c1b_flat_k5Jet1_eq, hPchart]
    simp only [hBits]
    funext k
    fin_cases k <;> rfl
  · rw [he, hL]
    have ha0 : a (ft2RayBase i z) = z 0 + z 4 * z 3 := ft2Coord_hh _ _ _ _ _
    have hb0 : b (ft2RayBase i z) = z 1 := ft2Coord_oh _ _ _ _ _
    have hc0 : c (ft2RayBase i z) = -z 3 := ft2Coord_ho _ _ _ _ _
    have hd0 : d (ft2RayBase i z) = 0 := ft2Coord_oo _ _ _ _ _
    rw [ha0, hb0, hc0, hd0]
    funext k
    fin_cases k <;> simp

end ProjectiveTwistorEinsteinGerms.Cards

end
