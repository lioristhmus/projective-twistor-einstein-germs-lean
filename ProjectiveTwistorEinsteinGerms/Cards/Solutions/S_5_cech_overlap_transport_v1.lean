module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem fac (R : ℝ) (s t u : Bool) (z : ℂ) (hR : 0 < R) (hz : ‖z‖ < R)
    (ht : s ≠ t → R⁻¹ < ‖z‖) (hu : s ≠ u → R⁻¹ < ‖z‖) :
    (‖p1FactorCoord s t z‖ < R ∧ (t ≠ u → R⁻¹ < ‖p1FactorCoord s t z‖)) ∧
      p1FactorCoord t u (p1FactorCoord s t z) = p1FactorCoord s u z := by
  by_cases eq : s = t
  · subst t
    simpa [p1FactorCoord,hz] using hu
  · have lo := ht eq
    have pos := (inv_pos.mpr hR).trans lo
    have up := (inv_lt_comm₀ pos hR).mpr lo
    have down := (inv_lt_inv₀ hR pos).mpr hz
    exact ⟨by simpa [p1FactorCoord,eq,norm_inv] using And.intro up (fun _ : t ≠ u => down),
      by cases s <;> cases t <;> cases u <;> simp_all [p1FactorCoord]⟩

theorem S_5_cech_overlap_transport_v1 : T_5_cech_overlap_transport := by
  intro R s t u p hR ht hu
  obtain ⟨hx,ex⟩ := fac R s.1 t.1 u.1 p.1 (zero_lt_one.trans hR) ht.1.1 ht.1.2 hu.1.2
  obtain ⟨hy,ey⟩ := fac R s.2 t.2 u.2 p.2 (zero_lt_one.trans hR) ht.2.1 ht.2.2 hu.2.2
  exact ⟨⟨hx,hy⟩,Prod.ext ex ey⟩

end ProjectiveTwistorEinsteinGerms.Cards
