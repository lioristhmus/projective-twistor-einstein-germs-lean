module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2a0b: Joint Analyticity of Hit Transitions, Disc Clopen Atlas Equality, Rank-1 Sky Independence, and Compared Contact-Kodaira Law
(`T_h_4c2d_lorentz_hit_joint_holo_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
packaging the second half of the analytic/contact helpers consumed by `S3.1b2a`:

1. **Joint openness of `hitOverlap` & joint analyticity of `hitTransition`**: at every parameter-point
   pair `(p₀, w₀)` with `w₀ ∈ hitOverlap (F_N p₀) (γ_N p₀) Tm_N r_t c d`, `hitOverlap` holds on a
   joint neighborhood of `(p₀, w₀)` and `(p, w) ↦ hitTransition ... w` is jointly `AnalyticAt ℂ`.
2. **Complex-disc clopen propagation of `AtlasSame`**: two locally holomorphic atlas curves on
   `Metric.ball (0 : ℂ) R` that agree in `AtlasSame` near `0` agree on the entire disc.
3. **Rank-1 projective sky-chart independence**: two nonvanishing corners of a rank-1 `ξ : Index → ℂ`
   produce `AtlasSame` sky points in `C.Q x` and identical `H1ActualAffineSkyLiftAtV1` values `τ`.
4. **Compared contact-Kodaira chain law**: any `IsCalibratedAffineComparison C₁ C₂ h` satisfies
   `skyKod C₂ ... (fderiv ℂ h.base x v) = h.unit i j y * skyKod C₁ ... v` on a neighborhood of `0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2a0b: joint analyticity of hit transitions, complex-disc clopen `AtlasSame`
propagation, rank-1 projective sky-chart independence, and compared contact-Kodaira chain law. -/
def T_h_4c2d_lorentz_hit_joint_holo_v1 : Prop :=
  -- (1) Joint openness of hitOverlap & joint analyticity of hitTransition
  (∀ {k : ℕ} {Ω_cov : Set (H1PassiveParameterV1 k)} {ρ_N r_N r_t Tm_N : ℝ}
      {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
      {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point},
    IsOpen Ω_cov → 0 < r_t → r_t ≤ r_N →
    (∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N)) →
    AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N) →
    (∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) →
    ∀ {p₀ : H1PassiveParameterV1 k}, p₀ ∈ Ω_cov →
    ∀ {c d : Bool × Bool} {w₀ : Fin 5 → ℂ},
      w₀ ∈ hitOverlap (fun x => F_N (p₀, x)) (fun x k t => γ_N (p₀, x, k, t)) Tm_N r_t c d →
      (∀ᶠ q : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (p₀, w₀),
        q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d) ∧
      AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
        hitTransition (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t
          (Equiv.refl _) c d q.2) (p₀, w₀)) ∧
  -- (2) Complex-disc clopen propagation of AtlasSame
  (∀ {ι : Type} {C : CalibratedAffineTuple ι} {R : ℝ},
    IsHoloAtlas 5 C.U C.O C.phi → 0 < R →
    ∀ {f₁ f₂ : ℂ → ι × P9Pt},
      (∀ t ∈ Metric.ball (0 : ℂ) R, ∃ i, (∀ᶠ s in 𝓝 t, AtlasInChart C.O (f₁ s) i) ∧
        AnalyticAt ℂ (fun s => atlasCoord C.phi (f₁ s) i) t) →
      (∀ t ∈ Metric.ball (0 : ℂ) R, ∃ j, (∀ᶠ s in 𝓝 t, AtlasInChart C.O (f₂ s) j) ∧
        AnalyticAt ℂ (fun s => atlasCoord C.phi (f₂ s) j) t) →
      (∀ᶠ t in 𝓝 (0 : ℂ), AtlasSame C.O C.phi (f₁ t) (f₂ t)) →
      ∀ t ∈ Metric.ball (0 : ℂ) R, AtlasSame C.O C.phi (f₁ t) (f₂ t)) ∧
  -- (3) Rank-1 projective sky-chart independence (AtlasSame and affine sky lift equality)
  (∀ {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt},
    IsHoloAtlas 5 C.U C.O C.phi →
    IsSkyAt C.O C.phi C.alpha C.c C.Q x →
    ∀ {ξ : Index → ℂ}, ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1) →
    ∀ {a₁ b₁ a₂ b₂ : Bool}, ξ (p1Hat a₁, p1Hat b₁) ≠ 0 → ξ (p1Hat a₂, p1Hat b₂) ≠ 0 →
      let z₁ : ℂ × ℂ := (ξ (p1Other a₁, p1Hat b₁) / ξ (p1Hat a₁, p1Hat b₁),
        ξ (p1Hat a₁, p1Other b₁) / ξ (p1Hat a₁, p1Hat b₁))
      let z₂ : ℂ × ℂ := (ξ (p1Other a₂, p1Hat b₂) / ξ (p1Hat a₂, p1Hat b₂),
        ξ (p1Hat a₂, p1Other b₂) / ξ (p1Hat a₂, p1Hat b₂))
      AtlasSame C.O C.phi (C.Q x a₁ b₁ z₁) (C.Q x a₂ b₂ z₂) ∧
      (∀ τ : Bool → Bool → (ℂ × ℂ) → ι → ℂ, H1ActualAffineSkyLiftAtV1 C x τ →
        ∀ i : ι, AtlasInChart C.O (C.Q x a₁ b₁ z₁) i → τ a₁ b₁ z₁ i = τ a₂ b₂ z₂ i)) ∧
  -- (4) Compared contact-Kodaira chain law
  (∀ {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ},
    IsSkyIncidence C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q →
    IsSkyIncidence C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q →
    ∀ (h : CalibratedAffineHom ι κ), IsCalibratedAffineComparison C₁ C₂ h →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ),
        AtlasInChart C₁.O (C₁.Q x a b z) i →
        let y := atlasCoord C₁.phi (C₁.Q x a b z) i
        y ∈ h.Vsrc i → AtlasInChart C₂.O (h.f (i, y)) j →
        ∀ (a' b' : Bool) (w : ℂ × ℂ),
          AtlasSame C₂.O C₂.phi (h.f (i, y)) (C₂.Q (h.base x) a' b' w) →
          AtlasInChart C₂.O (C₂.Q (h.base x) a' b' w) j →
          ∀ v : MPt,
            skyKod C₂.phi C₂.alpha C₂.Q (h.base x) (fderiv ℂ h.base x v) a' b' w j =
              h.unit i j y * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i)

end ProjectiveTwistorEinsteinGerms.Cards

end
