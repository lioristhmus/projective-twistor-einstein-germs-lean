module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem factor {R : ℝ} {s t : Bool} {z : ℂ} (hR : 0 < R) (hz : ‖z‖ < R)
    (hcut : s ≠ t → R⁻¹ < ‖z‖) : ‖p1FactorCoord s t z‖ < R ∧ (s ≠ t → z ≠ 0) := by
  by_cases h : s = t
  · simp [p1FactorCoord,h,hz]
  · have hpos := (inv_pos.mpr hR).trans (hcut h)
    exact ⟨by simpa [p1FactorCoord,h] using (inv_lt_comm₀ hpos hR).mpr (hcut h),
      fun _ => norm_pos_iff.mp hpos⟩

theorem S_5_weighted_overlap_v1 : T_5_weighted_overlap := by
  intro R s t z hR hz
  have hr := zero_lt_one.trans hR
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
  have x := factor hr hx hx'
  have y := factor hr hy hy'
  have h1 : max (max 1 ‖z.1‖) (max ‖z.2‖
      (max ‖p1FactorCoord s.1 t.1 z.1‖ ‖p1FactorCoord s.2 t.2 z.2‖)) < R := by
    simpa using And.intro (And.intro hR hx) (And.intro hy (And.intro x.1 y.1))
  obtain ⟨b,hb,hbR⟩ := exists_between h1
  rw [max_lt_iff, max_lt_iff, max_lt_iff, max_lt_iff] at hb
  have hb0 := zero_lt_one.trans hb.1.1
  have cut (s t : Bool) (z : ℂ) (hn : s ≠ t → z ≠ 0) (h : ‖p1FactorCoord s t z‖ < b)
      (hne : s ≠ t) : b⁻¹ < ‖z‖ := by
    apply (inv_lt_comm₀ (norm_pos_iff.mpr (hn hne)) hb0).mp
    simpa [p1FactorCoord,hne] using h
  exact ⟨⟨⟨hx,False.elim⟩,hy,False.elim⟩,⟨⟨x.1,False.elim⟩,y.1,False.elim⟩,
    x.2,y.2,b,hb.1.1,hbR,⟨⟨hb.1.2,cut _ _ _ x.2 hb.2.2.1⟩,hb.2.1,cut _ _ _ y.2 hb.2.2.2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
