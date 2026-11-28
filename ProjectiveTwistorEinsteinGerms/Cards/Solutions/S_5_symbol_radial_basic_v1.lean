module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_radial_basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_radial_basic_v1.curv_hom (r : ℕ) (J : HighestCurvature.Jet r)
    (a b c d : Index) : (d5CurvPoly r J a b c d).IsHomogeneous r := by
  show (((Nat.factorial r : ℂ))⁻¹ •
    ∑ v : Fin r → Index, J v a b c d • ∏ i, (X (v i) : D5Poly)) ∈ d5Hom r
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_)
  have h := IsHomogeneous.prod (Finset.univ : Finset (Fin r)) (fun i => (X (v i) : D5Poly))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℂ (v i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

theorem S_5_symbol_radial_basic_v1.curv_add (r : ℕ) (J K : HighestCurvature.Jet r)
    (a b c d : Index) :
    d5CurvPoly r (J + K) a b c d = d5CurvPoly r J a b c d + d5CurvPoly r K a b c d := by
  simp only [d5CurvPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

theorem S_5_symbol_radial_basic_v1.curv_smul (r : ℕ) (z : ℂ) (J : HighestCurvature.Jet r)
    (a b c d : Index) : d5CurvPoly r (z • J) a b c d = z • d5CurvPoly r J a b c d := by
  simp only [d5CurvPoly, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem S_5_symbol_radial_basic_v1.radial_hom (r : ℕ)
    (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (a b : Index) :
    d5RadialMetric r U a b ∈ d5Hom (r + 2) := by
  show ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ • ∑ p, ∑ q, (X p * X q : D5Poly) *
    (d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q b p a +
      d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q a p b) ∈ d5Hom (r + 2)
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_)
  have h1 : (X p * X q : D5Poly).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X ℂ p).mul (isHomogeneous_X ℂ q)
  have h2 := (S_5_symbol_radial_basic_v1.curv_hom r (HighestCurvature.ofInputs U.1 U.2)
    q b p a).add (S_5_symbol_radial_basic_v1.curv_hom r (HighestCurvature.ofInputs U.1 U.2)
    q a p b)
  have h3 := h1.mul h2
  rw [show 1 + 1 + r = r + 2 by omega] at h3
  exact h3

theorem S_5_symbol_radial_basic_v1.radial_sym (r : ℕ)
    (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (a b : Index) :
    d5RadialMetric r U a b = d5RadialMetric r U b a := by
  show ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ • ∑ p, ∑ q, (X p * X q : D5Poly) *
      (d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q b p a +
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q a p b) =
    ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ • ∑ p, ∑ q, (X p * X q : D5Poly) *
      (d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q a p b +
        d5CurvPoly r (HighestCurvature.ofInputs U.1 U.2) q b p a)
  exact congrArg (fun S => ((((r + 2) * (r + 3) : ℕ) : ℂ))⁻¹ • S)
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [add_comm])

theorem S_5_symbol_radial_basic_v1.radial_add (r : ℕ)
    (U U' : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) :
    d5RadialMetric r (U + U') = d5RadialMetric r U + d5RadialMetric r U' := by
  funext a b
  simp only [d5RadialMetric, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    HighestCurvature.ofInputs_add, S_5_symbol_radial_basic_v1.curv_add, mul_add,
    Finset.sum_add_distrib, smul_add]
  abel

theorem S_5_symbol_radial_basic_v1.radial_smul (r : ℕ) (z : ℂ)
    (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) :
    d5RadialMetric r (z • U) = z • d5RadialMetric r U := by
  funext a b
  simp only [d5RadialMetric, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    HighestCurvature.ofInputs_smul, S_5_symbol_radial_basic_v1.curv_smul, ← smul_add,
    mul_smul_comm, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem S_5_symbol_radial_basic_v1 : T_5_symbol_radial_basic :=
  ⟨fun r U a b => ⟨S_5_symbol_radial_basic_v1.radial_hom r U a b,
    S_5_symbol_radial_basic_v1.radial_sym r U a b⟩,
    fun r => ⟨S_5_symbol_radial_basic_v1.radial_add r, S_5_symbol_radial_basic_v1.radial_smul r⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
