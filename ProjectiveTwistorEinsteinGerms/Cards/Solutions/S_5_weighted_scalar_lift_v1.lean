module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_scalar_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_weighted_scalar_lift_v1 (hH : T_p1p1_cech_H1_vanish) : T_5_weighted_scalar_lift := by
  classical
  intro R R' m r hR' hRR hr
  let E := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have memE (e : Index →₀ ℕ) : e ∈ E ↔ e.degree = m := Set.Finite.mem_toFinset _
  have lift (e : Index →₀ ℕ) := hH 0 0 R R' (fun s t z => (r s t z).coeff e)
      (by decide) (by decide) hR' hRR (hr.1 e).1 (hr.1 e).2
  choose f hhol hdelta using lift
  let u : WChart0 := fun s z => ∑ e ∈ E, monomial e (f e s z)
  have hu (e : Index →₀ ℕ) (s : P1P1Chart) (z : ℂ × ℂ) :
      (u s z).coeff e = if e ∈ E then f e s z else 0 := by
    simp [u, coeff_monomial]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro e s
    by_cases he : e ∈ E
    · simpa [hu,he] using (hhol e s)
    · simp [hu, he]
  · intro s z _
    apply (d5Hom m).sum_mem
    intro e he
    exact isHomogeneous_monomial _ ((memE e).mp he)
  · intro s t z hz
    apply MvPolynomial.ext
    intro e
    by_cases he : e ∈ E
    · have hd := (hdelta e s t z hz).symm
      simpa [wDelta, hu, he, p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult] using hd
    · have hzR : z ∈ p1p1Overlap R s t := by
        obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
        have hi : R⁻¹ < R'⁻¹ := inv_lt_inv₀ (lt_trans zero_lt_one (hR'.trans hRR)) (lt_trans zero_lt_one hR') |>.mpr hRR
        exact ⟨⟨hx.trans hRR, fun h => hi.trans (hx' h)⟩,hy.trans hRR,fun h => hi.trans (hy' h)⟩
      have h := (show (r s t z).IsHomogeneous m from (hr.2 s t z hzR).1).coeff_eq_zero
        (fun h => he ((memE e).mpr h))
      simp [wDelta, hu, he, h]

end ProjectiveTwistorEinsteinGerms.Cards
