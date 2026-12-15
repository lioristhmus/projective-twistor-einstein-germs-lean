module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_incidence_plaque
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_null_pregeodesic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_fixed_incidence_plaque_v1 (hbox : T_4_3_box_normalized_velocity)
    (hpre : T_4_3_qfiber_null_pregeodesic) : T_4_3_fixed_incidence_plaque := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec a b z₀ i p e q y₀ X Z hs he hc hin
  let u₀ := ((0 : MPt),z₀)
  let w₀ := (y₀,(0 : ℂ))
  have e₀ : e u₀ = w₀ := he _
  have ht : w₀ ∈ e.target := e₀ ▸ e.map_source hs
  have eb : e.symm w₀ = u₀ := by rw [← e₀,e.left_inv hs]
  have et : Tendsto e.symm (𝓝 w₀) (𝓝 u₀) := eb ▸ hc.continuousAt.tendsto
  have ex := (continuous_fst.continuousAt (x := u₀)).tendsto.comp et
  have hd := hbox q p e y₀ 0 ht he hc
  have hp := hpre Λ ι U O φ α c Q G H I Y T hobj g hrec
  filter_upwards [hd,et.eventually hin,ex.eventually hp] with u hu hmem hpt
  obtain ⟨_,hv,hX,hZ,hlocal⟩ := hu
  have here := hlocal.self_of_nhds
  have hreg : (deriv (X u.1) u.2,deriv (Z u.1) u.2) ≠ 0 := by
    intro h0
    exact one_ne_zero (hv.symm.trans (congrArg (fun v : MPt × (ℂ × ℂ) => v.1 p) h0))
  have hsame : ∀ᶠ t in 𝓝 u.2, q (X u.1 t,Z u.1 t) = q (X u.1 u.2,Z u.1 u.2) := by
    filter_upwards [hlocal] with t ht'
    exact ht'.1.trans here.1.symm
  have hphys := hpt a b i (X u.1) (Z u.1) u.2 rfl hmem hX hZ hreg hsame
  exact ⟨hX,here.2,⟨hmem,here.1⟩,hv,hphys.2.1,hphys.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

