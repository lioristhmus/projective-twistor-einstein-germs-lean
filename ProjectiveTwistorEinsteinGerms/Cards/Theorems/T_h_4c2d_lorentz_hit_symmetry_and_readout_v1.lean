module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b1: Paired Schwarz Symmetry of Hit Flows, Five-Point Null Polarization Readout, and Radial-Segment Hit-Overlap Preservation
(`T_h_4c2d_lorentz_hit_symmetry_and_readout_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
packaging the three analytic/geometric engines consumed by `S3.1b2` (`J_aff_orig`):

1. **Radial-frame uniqueness & paired Schwarz symmetry of frames, geodesics, and hit overlaps**:
   Given paired metrics `gbar (σ y) = σ_mat (g y)` on `‖y‖ < ρ`, radially parallel frames are unique,
   satisfy `Fbar (σ y) = σ_mat (F y)`, geodesic flows satisfy `γbar (σ x) (σ k) (star t) = σ (γ x k t)`,
   and hit overlaps/transitions intertwine `h4LorentzRayInvV1` with chart swap `c ↦ c.swap`.
2. **Five-point null rank-1 polarization readout & global quadratic matrix identity**:
   Given a 5-point sky polarization `(corner, ref)` at `x`, `R = skyKodCorners` is invertible,
   `d = ell ᵥ* R⁻¹` is nowhere zero, `Qmat = diag(d) * (R * G⁻¹ * Rᵀ) * diag(d)` is proportional to
   `FixedTangent.metric` wherever `hRec` holds, and conversely wherever `Qmat` is proportional to
   `FixedTangent.metric`, every `G`-null `k ≠ 0` produces a nonzero rank-1 vector `ξ` whose
   projective chart readout is independent of the nonvanishing corner and recovers the unique
   `skyKod` angle whenever `hRec` holds.
3. **Radial-segment hit-overlap preservation**:
   For a compactly bounded family of hit flows on `Ω_cov`, there is a uniform cut radius `r_cut > 0`
   such that every point `w` with `‖hitBase c w‖ < r_cut`, `‖w 3‖, ‖w 4‖ < 3/2` whose hit lands in
   the same window of chart `d` stays inside `hitOverlap r_N c d` along the entire radial disc
   `‖t‖ ≤ 1` (`![t * w 0, t * w 1, t * w 2, w 3, w 4]`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b1: paired Schwarz symmetry of radial frames, geodesics, and hit overlaps;
five-point null rank-1 polarization readout and global quadratic matrix identity; and
radial-segment hit-overlap preservation. -/
def T_h_4c2d_lorentz_hit_symmetry_and_readout_v1 : Prop :=
  -- (1) Radial-frame uniqueness & paired Schwarz symmetry of frames, geodesics, and hit overlaps
  ((∀ {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ} {ρ : ℝ},
      (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
      IsRadialFrameOn g ρ F₁ → IsRadialFrameOn g ρ F₂ →
      ∀ y : Point, ‖y‖ < ρ → F₁ y = F₂ y) ∧
   (∀ {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ} {ρ : ℝ},
      (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
      (∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y)) →
      IsRadialFrameOn g ρ F → IsRadialFrameOn gbar ρ Fbar →
      ∀ y : Point, ‖y‖ < ρ → Fbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y)) ∧
   (∀ {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ}
      {γ γbar : Point → Point → ℂ → Point} {ρ r K Tm : ℝ},
      IsHitFlowData g F γ ρ r K Tm → IsHitFlowData gbar Fbar γbar ρ r K Tm →
      (∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y)) →
      ∀ {x k : Point}, ‖x‖ < r → ‖k‖ < K → ∀ t : ℂ, ‖t‖ < Tm →
        γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
          LorentzWavePair.sigma (γ x k t) ∧
        deriv (γbar (LorentzWavePair.sigma x) (LorentzWavePair.sigma k)) (star t) =
          LorentzWavePair.sigma (deriv (γ x k) t)) ∧
   (∀ {g gbar : MetricField} {F Fbar : Point → Matrix Index Index ℂ}
      {γ γbar : Point → Point → ℂ → Point} {ρ r K Tm r' Tm' : ℝ},
      IsHitFlowData g F γ ρ r K Tm → IsHitFlowData gbar Fbar γbar ρ r K Tm →
      r' ≤ r → Tm' ≤ Tm →
      (∀ y : Point, ‖y‖ < ρ → gbar (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y)) →
      ∀ (c d : Bool × Bool) (w : Fin 5 → ℂ), w ∈ hitOverlap F γ Tm' r' c d →
        h4LorentzRayInvV1 w ∈ hitOverlap Fbar γbar Tm' r' c.swap d.swap ∧
        hitTransition Fbar γbar Tm' r' (Equiv.refl _) c.swap d.swap (h4LorentzRayInvV1 w) =
          h4LorentzRayInvV1 (hitTransition F γ Tm' r' (Equiv.refl _) c d w))) ∧
  -- (2) Five-point null rank-1 polarization readout & global quadratic matrix identity
  ((∀ {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt} {Gmat : Matrix Index Index ℂ}
      {corner : Index → ι} {ref : ι},
      IsSkyAt C.O C.phi C.alpha C.c C.Q x →
      (∀ j : Index, AtlasInChart C.O (C.Q x (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)) (corner j)) →
      AtlasInChart C.O (C.Q x false false (1, 1)) ref →
      (∀ a b, Gmat a b = Gmat b a) → Gmat.det ≠ 0 →
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
        ∃ c : ℂ, c ≠ 0 ∧ ∃ v : MPt, metricPair Gmat v v = 0 ∧
          ∀ u : MPt, metricPair Gmat v u = c * skyKod C.phi C.alpha C.Q x u a b z i) →
      let R : Matrix Index Index ℂ := fun j k =>
        skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0) (corner j)
      let ell : Index → ℂ := fun k =>
        skyKod C.phi C.alpha C.Q x (Pi.single k (1 : ℂ)) false false (1, 1) ref
      let d : Index → ℂ := ell ᵥ* R⁻¹
      let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
      R.det ≠ 0 ∧ (∀ q : Index, d q ≠ 0) ∧
      (∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
        ∃ lam : ℂ, lam ≠ 0 ∧ ∀ q : Index,
          ((fun u => skyKod C.phi C.alpha C.Q x (Pi.single u 1) a b z i) ᵥ* R⁻¹) q / d q =
            lam * nullDir (a, b) z q) ∧
      (∀ k : MPt, k ≠ 0 → metricPair Gmat k k = 0 →
        let ξ : Index → ℂ := fun q => ((fun u => metricPair Gmat k (Pi.single u 1)) ᵥ* R⁻¹) q / d q
        ξ ≠ 0 ∧ ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1) ∧
        ∀ (a b : Bool), ξ (p1Hat a, p1Hat b) ≠ 0 →
          let z : ℂ × ℂ :=
            (ξ (p1Other a, p1Hat b) / ξ (p1Hat a, p1Hat b),
             ξ (p1Hat a, p1Other b) / ξ (p1Hat a, p1Hat b))
          ∀ i : ι, AtlasInChart C.O (C.Q x a b z) i →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
              metricPair Gmat k u = μ * skyKod C.phi C.alpha C.Q x u a b z i)) ∧
   (∀ {Gmat R : Matrix Index Index ℂ} {d : Index → ℂ},
      (∀ a b, Gmat a b = Gmat b a) → Gmat.det ≠ 0 → R.det ≠ 0 → (∀ q : Index, d q ≠ 0) →
      (let Qmat : Matrix Index Index ℂ := Matrix.diagonal d * (R * Gmat⁻¹ * Rᵀ) * Matrix.diagonal d
       ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b) →
      ∀ k : MPt, k ≠ 0 → metricPair Gmat k k = 0 →
        let ξ : Index → ℂ := fun q => ((fun u => metricPair Gmat k (Pi.single u 1)) ᵥ* R⁻¹) q / d q
        ξ ≠ 0 ∧ ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1))) ∧
  -- (3) Radial-segment hit-overlap preservation
  (∀ {k : ℕ} {Ω_cov K_loc : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N : ℝ}
      {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
      {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point},
      IsOpen Ω_cov → 0 < r_N → 3 * r_N ≤ Tm_N → IsCompact K_loc → K_loc ⊆ Ω_cov →
      (∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N)) →
      AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N) →
      (∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) →
      ∃ r_cut : ℝ, 0 < r_cut ∧ r_cut < r_N / 200 ∧ 20 * r_cut < Tm_N ∧
        ∀ p ∈ K_loc, ∀ c d : Bool × Bool, ∀ w : Fin 5 → ℂ,
          (‖hitBase c w‖ < r_cut ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          w ∈ hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N c d →
          let w' := hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
            (Equiv.refl _) c d w
          (‖hitBase d w'‖ < r_cut ∧ ‖w' 3‖ < 3 / 2 ∧ ‖w' 4‖ < 3 / 2) →
          ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
            (![t * w 0, t * w 1, t * w 2, w 3, w 4] : Fin 5 → ℂ) ∈
              hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N c d)

end ProjectiveTwistorEinsteinGerms.Cards

end
