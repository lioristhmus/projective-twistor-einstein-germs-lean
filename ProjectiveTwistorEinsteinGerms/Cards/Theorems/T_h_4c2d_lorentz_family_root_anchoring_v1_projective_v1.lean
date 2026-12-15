module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3a0: Whole-Parameter Cone Flat `f₁`, Open-Neighborhood Root Endpoints
`K_ep`, and One-Sided Anchored Refined Root Slices `C_p` (`T_h_4c2d_lorentz_family_root_anchoring_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) factoring the one-sided root-atlas anchoring layer of
S3 Helper S3.3:

1. **Whole-parameter normalized cone flat `f₁`**: unique analytic trivialization on
   `S₁ = h4ConeFrameParentV1 F.base.pointParent e₁ ⊇ F.base.pointCore` matching
   `F.base.rootAtlas.flat` up to its exact normalizing factor.
2. **Open-neighborhood endpoint root builder `K_ep`**: around any `p₀ ∈ Ω_m` with
   `(p₀, 0) ∈ F.base.pointCore`, produces an open subchart `Ω_ep ⊆ Ω_m` containing `p₀` on which
   every `p ∈ Ω_ep` admits `K_ep : H4OriginalRootAtEndpointV1 (O p.1 p.2) 0` satisfying
   `h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) K_ep`, explicit root-atlas `keep`, and
   `K_ep.atlas.flat 0 I z = f₁ (p, 0) I z` on `f1SkyConeSlitDom I`.
3. **One-sided anchored refined root slice `C_p`**: restricts `K_ep.atlas` onto any finite
   refinement `R` satisfying `(R-root)`, giving `h4RootSliceStandardAtV1`,
   `h4SameOriginalRootSliceV1`, exact `frame.line`, and `C_p.flat s = K_ep.atlas.flat 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3a0: whole-parameter normalized cone flat `f₁`, open-neighborhood endpoint root
builder `K_ep`, and one-sided anchored refined root slice `C_p`. -/
def T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1 : Prop :=
  -- (1) Whole-parameter normalized cone flat `f₁` matching `F.base.rootAtlas.flat`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
      let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
        fun w => (O w.1.1 w.1.2).coneLocSys w.2
      let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
      let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
      IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧
      ∃ f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ,
        h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
        (∀ w ∈ S₁, ∀ v : F1ConeCoverIdx → F1QuadricPt → ℂ,
          f1IsConeLocalSystemIso (g₁ w) f1TrivialConeLocalSystem v →
          v ((false, false), false) f1CalibratedConePt = e₁ w →
          ∀ I z, z ∈ f1SkyConeSlitDom I → v I z = f₁ w I z) ∧
        (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
          ∀ I z, z ∈ f1SkyConeSlitDom I →
            (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
              F.base.rootAtlas.flat w I z = f₁ w I z)) ∧
  -- (2) Open-neighborhood endpoint root builder `K_ep` matching `f₁` on `Ω_ep ⊆ Ω_m`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω_m : Set (H1PassiveParameterV1 k)) (p₀ : H1PassiveParameterV1 k),
      let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
        fun w => (O w.1.1 w.1.2).coneLocSys w.2
      let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
      let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
      h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ →
      IsOpen Ω_m → Ω_m ⊆ F.param → p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore →
      ∃ Ω_ep : Set (H1PassiveParameterV1 k),
        IsOpen Ω_ep ∧ p₀ ∈ Ω_ep ∧ Ω_ep ⊆ Ω_m ∧
        ∀ p ∈ Ω_ep,
          (p, (0 : MPt)) ∈ S₁ ∧
          ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0,
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
            K_ep.keep = (fun (_ : MPt) (i : ι) (q : H3ModQ) =>
              ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
                q ∈ F.base.rootAtlas.V c) ∧
            ∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
              K_ep.atlas.flat 0 I z = f₁ (p, (0 : MPt)) I z) ∧
  -- (3) One-sided anchored refined root slice `C_p` on `R` from `K_ep` + `(R-root)`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (p : H1PassiveParameterV1 k) (n : ℕ) (ref : Fin n → ι)
      (R : IndependentOperatorTuple (Fin n))
      (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0),
      p ∈ F.param →
      IsIndependentOperatorObjectV2 (L p.1 p.2) R →
      IsOpFiniteRefinementV2 (O p.1 p.2) R ref →
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep →
      K_ep.keep = (fun (_ : MPt) (i : ι) (q : H3ModQ) =>
        ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
          q ∈ F.base.rootAtlas.V c) →
      (∀ (j : Fin n) (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 j →
        ∃ c : α, F.base.rootAtlas.index c = ref j ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
          q ∈ F.base.rootAtlas.V c) →
      let keepP : MPt → Fin n → H3ModQ → Prop :=
        fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c
      ∃ (γ : Type) (fγ : Fintype γ),
        letI := fγ
        ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
            (fun _ : MPt => (0 : MPt)) keepP)
          (old_p : γ → α),
          h4RootSliceStandardAtV1 C_p ∧
          (∀ c : γ, C_p.X c = Set.univ ∧
            F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
            (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
          h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
          (∀ (c : γ) (s : MPt) (q : H3ModQ),
            (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
          (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
          C_p.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
