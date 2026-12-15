module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_supplied_short_affine_rays_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- D.7 and H.1, construction of the actual short ray in a joint incidence parent.
The specified clock is read in the original affine chart. The ray is unique in a
common local incidence window and the same clock has uniform first and second derivative margins. The second clause reads the two differential tests
directly from a centred calibrated affine object. -/
def T_h_1_supplied_short_affine_rays_v1 : Prop :=
  (∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (C : E → CalibratedAffineTuple ι) (a b : Bool) (i : ι) (p : E)
    (seed : E → MPt × (ℂ × ℂ)) (clock : E × ℂ → ℂ),
    let q := h1RayIncidenceCoord C a b i
    let tau := h1RayAffineCoord C a b i
    AnalyticAt ℂ (fun v : E × (MPt × (ℂ × ℂ)) => (q v.1 v.2, tau v.1 v.2)) (p, seed p) →
    (∀ᶠ v in 𝓝 (p, seed p), AtlasInChart (C v.1).O ((C v.1).Q v.2.1 a b v.2.2) i) →
    AnalyticAt ℂ seed p → AnalyticAt ℂ clock (p, 0) →
    (∀ᶠ s in 𝓝 p, clock (s, 0) = tau s (seed s)) →
    deriv (fun u => clock (p, u)) 0 ≠ 0 →
    (∀ v, fderiv ℂ (q p) (seed p) v = 0 → v ≠ 0 →
      fderiv ℂ (tau p) (seed p) v ≠ 0) →
    ∃ (r m M2 : ℝ) (V : Set (E × (MPt × (ℂ × ℂ))))
      (ray : E × ℂ → MPt × (ℂ × ℂ)),
      0 < r ∧ 0 < m ∧ 0 ≤ M2 ∧ IsOpen V ∧ (p, seed p) ∈ V ∧
      AnalyticOnNhd ℂ ray (Metric.ball p r ×ˢ Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball p r, ray (s, 0) = seed s ∧
        ∀ u ∈ Metric.ball (0 : ℂ) r,
          (s, ray (s, u)) ∈ V ∧
          AtlasInChart (C s).O ((C s).Q (ray (s, u)).1 a b (ray (s, u)).2) i ∧
          q s (ray (s, u)) = q s (seed s) ∧
          tau s (ray (s, u)) = clock (s, u) ∧
          deriv (fun t => tau s (ray (s, t))) u = deriv (fun t => clock (s, t)) u ∧
          iteratedDeriv 2 (fun t => tau s (ray (s, t))) u =
            iteratedDeriv 2 (fun t => clock (s, t)) u ∧
          m ≤ ‖deriv (fun t => tau s (ray (s, t))) u‖ ∧
          ‖iteratedDeriv 2 (fun t => tau s (ray (s, t))) u‖ ≤ M2 ∧
          ∀ v : MPt × (ℂ × ℂ), (s, v) ∈ V →
            q s v = q s (seed s) → tau s v = clock (s, u) → v = ray (s, u)) ∧
  (∀ {ι : Type} (C : CalibratedAffineTuple ι) (L : ℂ)
      (a b : Bool) (i : ι) (z : ℂ × ℂ),
    IsCalibratedAffineObject L C → AtlasInChart C.O (C.Q 0 a b z) i →
    let q := h1RayIncidenceCoord (fun _ : Unit => C) a b i ()
    let tau := h1RayAffineCoord (fun _ : Unit => C) a b i ()
    Function.Surjective (fderiv ℂ q (0, z)) ∧
    ∀ v, fderiv ℂ q (0, z) v = 0 → v ≠ 0 → fderiv ℂ tau (0, z) v ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
