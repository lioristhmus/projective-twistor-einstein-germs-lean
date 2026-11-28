module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_ray_transition
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

private theorem spin_change (s t : Bool) (z : ℂ) (h : s ≠ t → z ≠ 0) (i : Fin 2) :
    wSpin s z i = p1FactorMult 1 s t z * wSpin t (p1FactorCoord s t z) i := by
  cases s <;> cases t <;> by_cases hi : i = 0 <;>
    simp_all [wSpin, p1FactorMult, p1FactorCoord]

private theorem ray_scale (c : ℂ) (k : Index → ℂ) :
    wRayD (c • k) = c • wRayD k := by
  simp [wRayD, Finset.smul_sum, smul_smul]

theorem S_5_weighted_ray_transition_v1 : T_5_weighted_ray_transition := by
  constructor
  · rintro ⟨s,t⟩ ⟨u,v⟩
    cases s <;> cases t <;> simp [wPivot, wNullFrame, wSpin]
  · intro s t p h₁ h₂ f
    have hk : wNullFrame s p = p1p1Mult 1 1 s t p • wNullFrame t (p1p1Coord s t p) := by
      funext i
      change wSpin s.1 p.1 i.1 * wSpin s.2 p.2 i.2 = _
      rw [spin_change s.1 t.1 p.1 h₁ i.1, spin_change s.2 t.2 p.2 h₂ i.2]
      dsimp [p1p1Mult, p1p1Coord, wNullFrame]
      ring
    have hm : p1p1Mult 1 1 s t p * p1p1Mult 1 1 s t p = p1p1Mult 2 2 s t p := by
      unfold p1p1Mult p1FactorMult
      split <;> split <;> simp <;> ring
    rw [hk, ray_scale]
    simp only [Derivation.smul_apply, Derivation.map_smul, smul_smul, hm]

end ProjectiveTwistorEinsteinGerms.Cards
