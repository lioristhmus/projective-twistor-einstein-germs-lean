module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_dm_surjective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_closed_two_exact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_div_onto

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_dm_surjective_v1 (hCE : T_5_poly_closed_two_exact)
    (hDO : T_5_poly_div_onto) : T_5_symbol_dm_surjective := by
  intro m hm ω hω
  have hhom : ∀ a b, ω a b ∈ d5Hom (m - 4) := by
    intro a b
    have h : ω ∈ ⨅ a, ⨅ b, (d5Hom (m - 4)).comap (d5Ev2 a b) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hω).1).1
    exact Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h a) b)
  set α : D5Vec := fun b => (((m - 4 : ℕ) : ℂ) + 2)⁻¹ • ∑ c, (X c : D5Poly) * ω c b with hαdef
  have hα : ∀ b, α b ∈ d5Hom (m - 3) := by
    intro b
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => ?_)
    have h := (isHomogeneous_X ℂ c).mul (show (ω c b).IsHomogeneous (m - 4) from hhom c b)
    rwa [show 1 + (m - 4) = m - 3 by omega] at h
  obtain ⟨A, hA, hdiv⟩ := hDO (m - 3) α hα
  rw [show m - 3 + 1 = m - 2 by omega] at hA
  exact ⟨A, hA, by rw [hdiv, hαdef]; exact hCE (m - 4) ω hω⟩

end ProjectiveTwistorEinsteinGerms.Cards
