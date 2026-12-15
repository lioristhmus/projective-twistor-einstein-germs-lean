module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_section_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_projective_coordinate_law
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_7_calibrated_section_germ_v1 (hl : T_5_7_projective_coordinate_law)
    (hs : T_5_7_calibrated_section) : T_5_7_calibrated_section_germ := by
  intro Zi Zj _ o φ si sj B c T hcont ho hloc
  have hp : ContinuousAt (fun z => T z 0 0 + 1) o := hcont.add continuousAt_const
  have hn : ∀ᶠ z in 𝓝 o, T z 0 0 + 1 ≠ 0 := hp.eventually_ne (by
    rw [ho]; norm_num)
  filter_upwards [hloc, hn] with z hh hnz
  rcases hh with ⟨hB, hfix, hcal⟩
  have hdet (s : P57State ℂ) : (p57Frame s).det = 1 := by
    simp [p57Frame, Matrix.det_fin_two_of]
  have ht : (T z).det = (c z : ℂ) := by
    change ((p57Frame (si (φ z)))⁻¹ * B z * p57Frame (sj z)).det = _
    simp only [Matrix.det_mul, Matrix.det_nonsing_inv, hdet, hB, Ring.inverse_one, one_mul, mul_one]
  have hsq := (hl ℂ (T z) (c z) ht).2.2.2.2 hfix hcal
  have hz : (T z 0 0 - 1) * (T z 0 0 + 1) = 0 := by
    calc
      _ = T z 0 0 ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq, sub_self]
  have ha : T z 0 0 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hnz)
  have hres : IsLocalRing.residue ℂ (T z 0 0) = 1 := by rw [ha, map_one]
  have hg := hs ℂ Zi Zj φ si sj B (c z) z hB hfix hcal hres
  exact ⟨ha, hg.2.2.1, hg.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
