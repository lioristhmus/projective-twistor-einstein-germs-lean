module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_subunit_sky_match
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_canonical_subunit_hit_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_4_3_moving_subunit_sky_match_v1 (hr : T_4_2_flow_reparam)
    (hsub : T_4_3_canonical_subunit_hit_transport) : T_4_3_moving_subunit_sky_match := by
  intro g F γ ρ R K Tm hg hflow hstay κ U O φ lab ha hU hB hover
    i j l w v v' x k a b s τ σ σ' y h t hw hv hv' hτ hx hk hy hh ha₀ hb₀ ht hmargin hcut hsky
  have wChart : w ∈ canonChart R (lab i) := hU i ▸ hw
  have vChart : v ∈ canonChart R (lab j) := hU j ▸ hv
  have normW : ‖h‖ < K := hB _ _ _ wChart.1 wChart.2.1 wChart.2.2
  have normV : ‖canonDir F (lab j) v‖ < K := hB _ _ _ vChart.1 vChart.2.1 vChart.2.2
  have hclock : τ + a*t = σ := by
    change τ + a*((σ-τ)/a) = σ
    field_simp
    ring
  have re := hr g γ ρ R K Tm hg hflow hstay y h τ a wChart.1 normW hτ
    (by rw [hy]; exact hx) (by rw [hh]; exact hk) t ht (by rw [hclock]; exact hcut.1)
  rw [hclock,hy,hh] at re
  have anchor : canonHitAt F γ Tm x k (lab j) v (a*b) t := by
    refine ⟨ht,re.1.trans hcut.2.1,?_⟩
    rw [re.2,hcut.2.2,smul_smul]
  have newHit := hsub g F γ ρ R K Tm hg hflow hstay x k (lab j) (lab l) v v' (a*b) s t σ'
    hx hk vChart.1 normV (mul_ne_zero ha₀ hb₀) hmargin anchor hsky
  have a₁ := hover i j w v hw hv ⟨b,σ,hcut⟩
  have a₂ := hover j l v v' hv hv' ⟨_,_,newHit⟩
  have next : φ i j w ∈ O j l := a₁.2.symm ▸ a₂.1
  obtain ⟨ho,hcomp⟩ := ha.2.2.2.2.2.2.1 i j l w a₁.1 next
  exact ⟨ho,hcomp.symm.trans (a₁.2.symm ▸ a₂.2)⟩

end ProjectiveTwistorEinsteinGerms.Cards
