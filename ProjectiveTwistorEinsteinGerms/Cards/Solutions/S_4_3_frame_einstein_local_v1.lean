module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_einstein_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_metric_christoffel_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_connection_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_middle_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_metric_nondegenerate

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The chain of block TR at every point near the mark: nondegeneracy and symmetry of the
recovered metric; at each nearby point the connection formula with the Levi-Civita term
(`frame_connection_formula` + `frame_levi_civita`, with `H(θ w, θ u)` rewritten as the metric
pairing); then the middle curvature and the Einstein equation at the point. Regularity comes
from `T_4_3_frame_regularity` and `T_metric_christoffel_differentiable`. -/
theorem S_4_3_frame_einstein_local_v1 (hR : T_4_3_frame_regularity)
    (hG : T_metric_christoffel_differentiable) (hMP : T_4_3_metric_pair_theta)
    (hCF : T_4_3_frame_connection_formula) (hLC : T_4_3_frame_levi_civita)
    (hMC : T_4_3_frame_middle_curvature) (hFE : T_4_3_frame_einstein)
    (hND : T_4_3_ray_metric_nondegenerate) : T_4_3_frame_einstein_local := by
  intro Λ A ιI ξ Hm h
  obtain ⟨hreg, hanal⟩ := hR A ξ Hm (h.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)
  have hnd : ∀ᶠ x in nhds (0 : MPt),
      (∀ a b, rayMetric A ξ Hm x a b = rayMetric A ξ Hm x b a) ∧
        (rayMetric A ξ Hm x).det ≠ 0 := by
    filter_upwards [h] with x hx
    obtain ⟨-, -, -, -, hT, hdet, hII, hXX, hIX, hXI, -, hrn⟩ := hx
    exact hND Λ A ιI ξ Hm x hT hdet hII hXX hIX hXI hrn.1 hrn.2.1
  have hchr := hG (rayMetric A ξ Hm) (by
    filter_upwards [hreg, hnd] with x h1 h2
    exact ⟨h1.2.2.1, h2.2⟩)
  have hnear : ∀ᶠ y in nhds (0 : MPt), ∀ w u : MPt,
      (fderiv ℂ (fun y' => rayTheta A ξ y' u) y w +
          fun l => ∑ k, A y l k w * rayTheta A ξ y u k) =
        rayTheta A ξ y (fun m => ∑ a, ∑ b, w a * u b *
          connection (rayMetric A ξ Hm)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
            y a b m) -
          metricPair (rayMetric A ξ Hm y) w u • ιI y -
          ((Λ / 3) * metricPair (rayMetric A ξ Hm y) w u) • ξ y := by
    filter_upwards [h, h.eventually_nhds, hreg] with y hy hyn hry
    obtain ⟨hξd, hAd, hHd, hId, hT, hdet, hII, hXX, hIX, hXI, hpar, hrn⟩ := hy
    have hN1 : ∀ᶠ y' in nhds y, ∀ w, bundleForm (Hm y') (ιI y') (rayTheta A ξ y' w) = 0 ∧
        bundleForm (Hm y') (ξ y') (rayTheta A ξ y' w) = 0 :=
      hyn.mono fun y' hy' => hy'.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro w u
    have hcf := hCF Λ A ιI ξ Hm y hHd hId hξd hry.2.2.2 (fun v => (hpar v).1)
      (fun v => (hpar v).2) hN1 w u
    have hlc := hLC Λ A ιI ξ Hm y hry.1 hAd hHd hId (fun v => (hpar v).1)
      (fun v => (hpar v).2) hN1 hT hdet hII hXX hIX hXI hrn w u
    rw [hlc, ← hMP A ξ Hm y w u] at hcf
    exact hcf
  refine ⟨hanal, hnd.mono fun x hx => hx.1, ?_⟩
  filter_upwards [h, hreg, hchr, hnd, hnear.eventually_nhds] with x hx hrx hcx hndx hnx
  obtain ⟨hξd, hAd, -, hId, -, -, hII, hXX, hIX, hXI, hpar, hrn⟩ := hx
  have hmc := hMC Λ A ιI ξ Hm x hrx.2.1 hAd hcx hrx.2.2.1 hId hξd (fun v => (hpar v).2) hnx
    hII hXX hIX hXI hrn.2.1
  exact hFE Λ A ιI ξ Hm x hndx.2 hmc hrn

end ProjectiveTwistorEinsteinGerms.Cards
