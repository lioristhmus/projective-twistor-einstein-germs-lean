module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix BigOperators

/-- H.1, H.4 and J.6. Fix one mixed patch, its two quantizations
and the moving chart of its specified original root. On smaller
pointed products, keep the angular reading, height and frame change
together with the strict exchange. Both directions of the resulting
three-edge operator word and its standard module comparison use
these data. Retain a positive width for the same two module domains
and the mixed jets of the principal scalar, sections and composites. -/
def T_9_12_mixed_join_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D Λ O sites)
    (s₀ : H1PassiveParameterV1 k) (z₀ : P9Pt) (a₁ : α) (r₀ : H3ModQ)
    {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F a₁ (s₀,0) r₀ B₀ U₀)
    (Δ₀ : Set (H1PassiveParameterV1 k)) (V₀ : Set H3ModQ)
    (angle : H1PassiveParameterV1 k × H3ModQ → H3ModQ)
    (f g : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ) (ρ width : ℝ)
    (Δ : Set (H1PassiveParameterV1 k)) (a₀ : ℝ) (L Tgt V W' : Set F1PhasePt)
    (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let B := H1PassiveParameterV1 k
    let Q := fun s : B => O s.1 s.2
    let j₀ := F.base.rootAtlas.index a₁
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let Z := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let q₀ := u z₀
    let ray := fun (s : B) (r : H3ModQ) => h912LegCoordV1 (Q s) j₀ (r 0,r 1)
    let χ := fun (s : B) (q : H3ModQ) => angle (s,q)
    let η := fun (s : B) (r : H3ModQ) => u (g s (ray s r))
    let j := fun s : B => I.phi (s,0)
    let h := fun s q => (j s (h1ChosenStraighteningAxisV1 q 1)).2 0
    let Φ := fun s => f1ContactSymplect (f s) (c s)
    let lam := fun s q => (c s (Z q) * h s (χ s q))⁻¹
    let e := fun s => (Q s).coneFrame 0
    let sky := fun p : B × H3ModQ => (Q p.1).skyFrame 0 j₀ (angle p 0,angle p 1)
    let line := fun p : B × H3ModQ =>
      (F.base.rootAtlas.line a₁).frame.line ((p.1,0),angle p) 1
    let old := fun s => e s * sky (s,q₀) / line (s,q₀)
    let m := fun s => c s z₀ * line (s,q₀) / (e s * sky (s,q₀))
    let Ψ := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
    let site := fun s : B => (s,(0 : MPt))
    let jInv := fun s => I.phiInv (site s)
    let kj := fun s => I.straight (site s)
    let kjInv := fun s => I.straightInv (site s)
    let Vj := ball r₀ I.rV
    let S₀ := h3Tube Vj I.rZ I.rTh
    let exchange := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let undo := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let i := fun _ : B => f1ContactSymplect exchange (fun _ => 1)
    let iInv := fun _ : B => f1ContactSymplect undo (fun _ => 1)
    CompactModelSky z₀ → ((s₀,0),r₀) ∈ F.base.rootCore a₁ →
    IsOpen Δ₀ → s₀ ∈ Δ₀ → IsOpen V₀ → q₀ ∈ V₀ →
    χ s₀ q₀ = r₀ → AnalyticOnNhd ℂ angle (Δ₀ ×ˢ V₀) →
    AnalyticOnNhd ℂ sky (Δ₀ ×ˢ V₀) → AnalyticOnNhd ℂ line (Δ₀ ×ˢ V₀) →
    (∀ p ∈ Δ₀ ×ˢ V₀, sky p ≠ 0 ∧ line p ≠ 0) →
    0 < ρ →
    AnalyticOnNhd ℂ (fun p : B × P9Pt => f p.1 p.2) (ball s₀ ρ ×ˢ ball z₀ ρ) →
    AnalyticOnNhd ℂ (fun p : B × P9Pt => g p.1 p.2) (ball s₀ ρ ×ˢ ball (f s₀ z₀) ρ) →
    AnalyticOnNhd ℂ (fun p : B × P9Pt => c p.1 p.2) (ball s₀ ρ ×ˢ ball z₀ ρ) →
    (∀ s ∈ ball s₀ ρ, ∀ z ∈ ball z₀ ρ, g s (f s z) = z ∧ c s z ≠ 0 ∧ ∀ v : P9Pt,
      p81ContactForm (f s z) (fderiv ℂ (f s) z v) = c s z * p81ContactForm z v) →
    IsOpen Δ → s₀ ∈ Δ → Δ ⊆ ball s₀ ρ → 0 < a₀ → a₀ ≤ ρ →
    h912InverseEdgeV1 Δ L Tgt V W' Φ Ψ kQ kInv →
    AnalyticOnNhd ℂ (fun x : B × F1PhasePt => Φ x.1 x.2) (Δ ×ˢ Tgt) →
    AnalyticOnNhd ℂ (fun x : B × F1PhasePt => Ψ x.1 x.2) (Δ ×ˢ V) →
    (∀ x ∈ Tgt, x.2 0 ≠ 0 ∧ f1PhaseToContact x ∈ ball z₀ ρ) →
    (∀ s ∈ Δ, ∀ z ∈ ball z₀ a₀, ∀ t : ℂ, t ≠ 0 →
      f1ContactToPhase z t ∈ W' ∧
      Φ s (f1ContactToPhase z t) = f1ContactToPhase (f s z) ((c s z)⁻¹ * t)) →
    0 < width →
    (∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, CompactModelSky z →
      ray s (χ s (u z)) = f s z) →
    ∃ (Bi : Set B) (ρi ai bi : ℝ) (Ni Li Wi : Set F1PhasePt)
      (ki kiInv : B → F1ZSym → F1ZSym) (Bj : Set B) (Lj Wj : Set F1PhasePt)
      (Ωχ : Set B) (Yt Ys : Set H3ModQ) (R : B → H3ModQ → ℂ)
      (Ω₀ : Set B) (Xt Xs : Set H3ModQ),
      let Vi := ball q₀ ρi
      let T₀ := h3Tube Vi ai bi
      let G := h912RechartPhaseV1 i Φ jInv
      let H := h912RechartPhaseV1 j Ψ iInv
      let K := h912RechartOpV1 ki kQ kjInv
      let K' := h912RechartOpV1 kj kInv kiInv
      (∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (Φ s) Tgt) ∧
      (IsOpen Bi ∧ s₀ ∈ Bi ∧
      0 < ρi ∧ IsOpen Vi ∧ IsPreconnected Vi ∧ q₀ ∈ Vi ∧ 0 < ai ∧ 0 < bi ∧ Ni ⊆ W' ∧
      h912InverseEdgeV1 Bi Ni T₀ Li Wi i iInv ki kiInv ∧
      AnalyticOnNhd ℂ (fun u : B × F1PhasePt => i u.1 u.2) (Bi ×ˢ T₀) ∧
      AnalyticOnNhd ℂ (fun u : B × F1PhasePt => iInv u.1 u.2) (Bi ×ˢ Ni) ∧
      (∀ p ∈ Bi, ∀ x ∈ Ni, i p (iInv p x) = x) ∧
      h1ChosenStraighteningAxisV1 q₀ 1 ∈ Wi ∧
      (∃ (D : Set B) (r : ℝ), IsOpen D ∧ s₀ ∈ D ∧ 0 < r ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (i p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q₀ 0,0,0,q₀ 1] : P9Pt) r}) ∧
      Wi = T₀ ∧ (∀ p ∈ Bi, Li = i p '' T₀) ∧
      (∀ p ∈ Bi, h1ChosenStraighteningLiouvilleV1 (i p) T₀ ∧
        h1ChosenStraighteningLiouvilleV1 (iInv p) Ni) ∧
      ∀ q ∈ Vi, ∀ t : ℂ, t ≠ 0 →
        h1ChosenStraighteningAxisV1 q t ∈ Wi ∧ f1ContactToPhase (Z q) t ∈ Li ∧
        ∀ p ∈ Bi, i p (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (Z q) t ∧
          iInv p (f1ContactToPhase (Z q) t) = h1ChosenStraighteningAxisV1 q t) ∧
      (IsOpen Bj ∧ s₀ ∈ Bj ∧ MapsTo site Bj I.Ω ∧
      h912InverseEdgeV1 Bj I.U_rev S₀ Lj Wj j jInv kj kjInv ∧
      AnalyticOnNhd ℂ (fun u : B × F1PhasePt => j u.1 u.2) (Bj ×ˢ S₀) ∧
      AnalyticOnNhd ℂ (fun u : B × F1PhasePt => jInv u.1 u.2) (Bj ×ˢ I.U_rev) ∧
      (∀ s ∈ Bj, ∀ x ∈ I.U_rev, j s (jInv s x) = x) ∧
      h1ChosenStraighteningAxisV1 r₀ 1 ∈ Wj ∧
      j s₀ (h1ChosenStraighteningAxisV1 r₀ 1) ∈ Lj ∧
      (∃ (Δ : Set B) (ρ : ℝ), IsOpen Δ ∧ s₀ ∈ Δ ∧ 0 < ρ ∧
        ∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (j s)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,r₀ 0,0,0,r₀ 1] : P9Pt) ρ}) ∧
      AnalyticOnNhd ℂ (fun u : B × H3ModQ => h u.1 u.2) (Bj ×ˢ Vj) ∧
      (∀ s ∈ Bj, ∀ q ∈ Vj, h s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        j s (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (ray s q) (h s q * t)) ∧
      (∀ s ∈ Bj, ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (ray s r₀) t ∈ Lj)) ∧
      (IsOpen Ωχ ∧ s₀ ∈ Ωχ ∧ IsOpen Yt ∧ q₀ ∈ Yt ∧ IsOpen Ys ∧ χ s₀ q₀ ∈ Ys ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ωχ ×ˢ Yt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ωχ ×ˢ Ys) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ωχ ×ˢ Yt) ∧
      (∀ s ∈ Ωχ, LeftInvOn (η s) (χ s) Yt) ∧
      (∀ s ∈ Ωχ, ∀ q ∈ Yt, R s q ≠ 0 ∧ (R s q) ^ 2 =
        (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
         fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
      Ωχ ⊆ Δ₀ ∧ Ωχ ⊆ ball s₀ ρ ∧ Ωχ ⊆ ball s₀ width ∧
      Yt ⊆ V₀ ∧ MapsTo Z Yt (ball z₀ ρ) ∧ MapsTo Z Yt (ball z₀ width) ∧
      (∀ s ∈ Ωχ, MapsTo (χ s) Yt Ys) ∧
      (∀ s ∈ Ωχ, ∀ q ∈ Yt, f s (Z q) = ray s (χ s q)) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => ray p.1 p.2) (Ωχ ×ˢ Ys) ∧
      (∀ s ∈ Ωχ, MapsTo (ray s) Ys (ball (f s₀ z₀) ρ)) ∧
      (∀ s ∈ Ωχ, (s,0) ∈ F.base.rootAtlas.X a₁) ∧ Ys ⊆ F.base.rootAtlas.V a₁) ∧
      (IsOpen Ω₀ ∧ s₀ ∈ Ω₀ ∧ IsOpen Xt ∧ q₀ ∈ Xt ∧ IsOpen Xs ∧ χ s₀ q₀ ∈ Xs ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω₀ ×ˢ Xt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω₀ ×ˢ Xs) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ω₀ ×ˢ Xt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω₀ ×ˢ Xt) ∧
      (∀ s ∈ Ω₀, LeftInvOn (η s) (χ s) Xt) ∧
      (∀ s ∈ Ω₀, ∀ q ∈ Xt, R s q ≠ 0 ∧ (R s q) ^ 2 =
        (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
         fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
      i s₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W' ∧
      (∀ q ∈ Xt, ∀ s ∈ Ω₀, lam s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        Φ s (i s (h1ChosenStraighteningAxisV1 q t)) =
          j s (h1ChosenStraighteningAxisV1 (χ s q) (lam s q * t))) ∧
      Ω₀ ⊆ Ωχ ∧ Ω₀ ⊆ Bj ∧ Ω₀ ⊆ Bi ∧ Ω₀ ⊆ Δ ∧
      Xt ⊆ Yt ∧ Xt ⊆ Vi ∧ Xs ⊆ Ys ∧ Xs ⊆ ball r₀ I.rV ∧
      MapsTo Z Xt (ball z₀ a₀) ∧ (∀ s ∈ Ω₀, MapsTo (χ s) Xt Xs) ∧
      (∀ s ∈ Ω₀, ∀ q ∈ Xt, f s (Z q) = ray s (χ s q) ∧
        ∀ t : ℂ, t ≠ 0 → i s (h1ChosenStraighteningAxisV1 q t) ∈ W') ∧
      AnalyticOnNhd ℂ old Ω₀ ∧ AnalyticOnNhd ℂ m Ω₀ ∧ (∀ s ∈ Ω₀, m s ≠ 0) ∧
      ∀ s ∈ Ω₀, e s ≠ 0 ∧ sky (s,q₀) ≠ 0 ∧ line (s,q₀) ≠ 0 ∧
        old s ≠ 0 ∧ m s = c s z₀ / old s ∧ m s * old s = c s z₀ ∧
        ∀ b : ℂ, b ≠ 0 →
          b⁻¹ * b = 1 ∧ (b⁻¹)^2 * b^2 = 1 ∧
          ∀ d : ℂ, (d = m s * b ↔ d * old s = c s z₀ * b) ∧
            (d = m s * b → d ≠ 0 ∧ b⁻¹ * d = m s ∧ (b⁻¹)^2 * d^2 = (m s)^2 ∧
            (b⁻¹ * d)^2 * (old s)^2 = (c s z₀)^2 ∧
            d⁻¹ * b = (m s)⁻¹ ∧ (d⁻¹)^2 * b^2 = ((m s)⁻¹)^2 ∧
            b * (b⁻¹ * d) = d ∧ (b⁻¹ * d) * (d⁻¹ * b) = 1)) ∧
    ∃ (Ω : Set B) (ρt ρs zt ht zs hs : ℝ) (X Y M N : Set F1PhasePt),
      let Vt := ball q₀ ρt
      let Vs := ball (χ s₀ q₀) ρs
      let T := h3Tube Vt zt ht
      let S := h3Tube Vs zs hs
      let J := R
      (Ω ⊆ Ω₀ ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ Δ ∧
      0 < ρt ∧ Vt ⊆ Xt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Xs ∧ Vs ⊆ Vj ∧
      zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ I.rZ ∧ hs ≤ I.rTh ∧
      T ⊆ Wi ∧ S ⊆ Wj ∧
      h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W' V i iInv j jInv Φ Ψ ∧
      (∀ p ∈ Ω, MapsTo (H p) S T₀) ∧
      IsOpen Ω ∧ s₀ ∈ Ω ∧
      IsOpen Vs ∧ IsPreconnected Vs ∧
      IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
      0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
      AnalyticOnNhd ℂ (fun p : B × F1PhasePt => G p.1 p.2)
        (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun p : B × F1PhasePt => H p.1 p.2)
        (Ω ×ˢ S) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω ×ˢ Vs) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => J p.1 p.2) (Ω ×ˢ Vt) ∧
      (∀ μ ∈ Ω, ∀ q ∈ Vt,
        χ μ q ∈ Vs ∧ η μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
        (J μ q) ^ 2 =
          (fderiv ℂ (fun w => χ μ w 0) q ![1, 0] * fderiv ℂ (fun w => χ μ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ μ w 0) q ![0, 1] * fderiv ℂ (fun w => χ μ w 1) q ![1, 0])) ∧
      (∀ μ ∈ Ω,
        Set.MapsTo (G μ) T S ∧
        (∀ pt ∈ T, H μ (G μ pt) = pt) ∧
        (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
          G μ (pt.1, c • pt.2) = ((G μ pt).1, c • (G μ pt).2)) ∧
        (∀ pt ∈ T, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (G μ pt).2 a * (fderiv ℂ (G μ) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
          G μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (K μ) (G μ)) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (K' μ) (H μ)) ∧
      (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        Set.MapsTo (G μ) V2 V1 → Set.MapsTo (H μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' μ (K μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K μ (K' μ Q)) Q)) ∧
      (∀ (Δ : Set B) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : B → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (G μ) V2 V1) →
        h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => K μ (P μ))) ∧
      (∀ (Δ : Set B) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : B → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (H μ) V1 V2) →
        h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => K' μ (Q μ)))) ∧
      ∃ (Ω' : Set B) (St Rs Ss : Set H3ModQ) (z t : ℝ)
        (Bmod Cmod : B → OpModSec → OpModSec),
        let jets := fun (Δ : Set B) (Z : Set H3ModQ) (u v : B → OpModSec) =>
          ∀ (a : ℤ) (n : ℕ) (p : B × H3ModPt), p ∈ Δ ×ˢ h3ConeDom Z →
            h5JetEq n p (fun x => u x.1 a (x.2.1 0,x.2.1 1) x.2.2)
              (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        let readJets := fun (Δ : Set B) (Z : Set H3ModQ) (v : B → OpModSec) =>
          ∀ u : B → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Z) (u μ) (v μ)) → jets Δ Z u v
        (∃ w > 0, w ≤ width ∧ ball s₀ w ⊆ Ω' ∧ MapsTo u (ball z₀ w) St ∧
          ∀ s ∈ ball s₀ w, ∀ z ∈ ball z₀ w, angle (s,u z) ∈ Ss) ∧
        (IsOpen Ω' ∧ s₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
        IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
        IsOpen Rs ∧ IsPreconnected Rs ∧ Rs ⊆ Vs ∧ IsOpen Ss ∧ χ s₀ q₀ ∈ Ss ∧
        0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
        (∀ μ ∈ Ω',
          let X := χ μ '' St
          IsOpen X ∧ IsPreconnected X ∧ χ μ q₀ ∈ Ss ∧ Ss ⊆ X ∧ X ⊆ Rs ∧
          MapsTo (η μ) X St ∧
          opModPrincipal 0 (Bmod μ opModGen0) (q₀ 0,q₀ 1) 1 = m μ ∧
          (∀ p ∈ h1SymbolCone St, opModPrincipal 0 (Bmod μ opModGen0) p.1 p.2 =
            (m μ / J μ q₀) * J μ ![p.1.1,p.1.2]) ∧
          h4IsOpModSemiOn (h3Tube X zs hs) (h1SymbolCone X) (h1SymbolCone St)
            h4GermStdModAct h4GermStdModAct (K μ) (Bmod μ) ∧
          h4IsOpModSemiOn (h3Tube St z t) (h1SymbolCone St) (h1SymbolCone X)
            h4GermStdModAct h4GermStdModAct (K' μ) (Cmod μ) ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone X) (Cmod μ (Bmod μ v)) v) ∧
          ∀ d w, opModIsAnalytic d (h1SymbolCone St) w →
            opModEqOn (h1SymbolCone St) (Bmod μ (Cmod μ w)) w) ∧
        h4JointModuleFamilyV1 Ω' St 0 (fun μ => Bmod μ opModGen0) ∧
        h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => Cmod μ opModGen0) ∧
        (∀ (Δ : Set B), IsOpen Δ → Δ ⊆ Ω' →
          (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
            h4JointModuleFamilyV1 Δ St d (fun μ => Bmod μ (v μ))) ∧
          ∀ d w, h4JointModuleFamilyV1 Δ St d w →
            h4JointModuleFamilyV1 Δ Ss d (fun μ => Cmod μ (w μ))) ∧
        (∀ (Δ : Set B) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
          IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
            h4JointModuleFamilyV1 Δ Y d (fun μ => Bmod μ (v μ))) ∧
          ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
            h4JointModuleFamilyV1 Δ X d (fun μ => Cmod μ (w μ)))) ∧
        ∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          (MapsTo (χ μ) Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
            h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
              h4GermStdModAct h4GermStdModAct (K μ) (Bmod μ)) ∧
          (X ⊆ χ μ '' Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
            h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
              h4GermStdModAct h4GermStdModAct (K' μ) (Cmod μ)) ∧
          (χ μ '' Y = X →
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone X) (Cmod μ (Bmod μ v)) v) ∧
            ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModEqOn (h1SymbolCone Y) (Bmod μ (Cmod μ w)) w)) ∧
        (∀ n, ∀ p ∈ Ω' ×ˢ h3ConeDom St,
          h5JetEq n p (fun x => opModPrincipal 0 (Bmod x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
            (fun x => (m x.1 / J x.1 q₀) * J x.1 x.2.1)) ∧
        (∀ (Δ : Set B) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
          IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
            readJets Δ Y (fun μ => Bmod μ (v μ))) ∧
          ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
            readJets Δ X (fun μ => Cmod μ (w μ)))) ∧
        ∀ (Δ : Set B), IsOpen Δ → Δ ⊆ Ω' →
          (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
            jets Δ Ss (fun μ => Cmod μ (Bmod μ (v μ))) v) ∧
          ∀ d w, h4JointModuleFamilyV1 Δ St d w →
            jets Δ St (fun μ => Bmod μ (Cmod μ (w μ))) w

end ProjectiveTwistorEinsteinGerms.Cards
end
