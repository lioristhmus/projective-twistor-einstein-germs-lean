module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joint_beta_window_v1
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- One linear identification per parameter dimension, shared by all roots.
The first component recovers the full old parameter, including amplitude.
The second component records the level of the transverse slice. -/
def thm912UnpackV1 (k : ℕ) :
    H1PassiveParameterV1 (k+1) ≃L[ℂ] H1PassiveParameterV1 k × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [H1PassiveParameterV1,GenerationParam])

/-- H.1, H.4 and J.6. A joint chart on a labelled old root with a variable
slice level. The moving point and angle determine both the old ray and
the level, so the same section recovers the entire moving incidence.
The old generator and clock are read on the joint parent. The three
preselected comparison germs are read there for each admissible marking
and root, with no uniformity assumed of the individual choices. -/
def Thm912VaryingBetaWindowAtV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ F.base.rootCore c →
    let B := H1PassiveParameterV1 k
    let M := H1PassiveParameterV1 (k+1)
    let d := thm912UnpackV1 k
    let N := MPt × (ℂ × ℂ)
    let i := F.base.rootAtlas.index c
    let σ := (O s.1.1 s.1.2).modPatch i
    let Z := fun p : B => O p.1 p.2
    let Y := fun p : B => fun n : N =>
      atlasCoord (Z p).phiY ((Z p).Q n.1 σ.1 σ.2 n.2) i
    let n₀ : N := (s.2,q 0,q 1)
    let y₀ := Y s.1 n₀
    ∃ (e : Fin 4 ≃ Index) (S : M × P9Pt → N)
        (T : Bool → Bool → ι → (B × MPt) × (ℂ × ℂ) → ℂ)
        (Ψ : M → P9Pt → P9Pt) (Ω : Set M) (r : ℝ),
      let μ₀ := d.symm (s.1,s.2 (e 3))
      let X := fun u => (S u).1
      let K := fun (u : M × P9Pt) (l : Index) =>
        let A := Z (d u.1).1
        skyKod A.phiY A.alphaY A.Q (X u) (Pi.single l 1) σ.1 σ.2 (S u).2 i
      let m := fun u => (K u (e 0))⁻¹
      let Φ := fun (p : M) (y : P9Pt) =>
        (![X (p,y) (e 0), X (p,y) (e 1), K (p,y) (e 1) / K (p,y) (e 0),
          K (p,y) (e 2) / K (p,y) (e 0), X (p,y) (e 2)] : P9Pt)
      let W := Ω ×ˢ Metric.ball y₀ r
      let W' := Ω ×ˢ Metric.ball (Φ μ₀ y₀) r
      IsOpen Ω ∧ μ₀ ∈ Ω ∧ MapsTo (fun p => (d p).1) Ω F.param ∧ 0 < r ∧
      AnalyticAt ℂ (fun t : B × N => Y t.1 t.2) (s.1,n₀) ∧ S (μ₀,y₀) = n₀ ∧
      AnalyticOnNhd ℂ S W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => Φ u.1 u.2) W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => Ψ u.1 u.2) W' ∧
      AnalyticOnNhd ℂ m W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => T σ.1 σ.2 i (((d u.1).1,X u),(S u).2)) W ∧
      (∀ u ∈ W, m u ≠ 0 ∧ ∀ v, p81ContactForm (Φ u.1 u.2) (fderiv ℂ (Φ u.1) u.2 v) =
        m u * p81ContactForm u.2 v) ∧
      (∀ᶠ u : M × P9Pt in 𝓝 (μ₀,y₀), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
      (∀ᶠ u : M × P9Pt in 𝓝 (μ₀,Φ μ₀ y₀), Φ u.1 (Ψ u.1 u.2) = u.2) ∧
      (∀ u ∈ W,
        let n := S u
        let t := ((d u.1).1,n.1)
        let v := (![n.2.1,n.2.2] : H3ModQ)
        let o := Z (d u.1).1
        let den := opModPrincipal 0
          (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
        n.1 (e 3) = (d u.1).2 ∧ Y (d u.1).1 n = u.2 ∧
        t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
        o.modPatch i = σ ∧ AtlasInChart o.OY (o.Q n.1 σ.1 σ.2 n.2) i ∧
        den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV1 F.base c l (t,v) / den = u.2 l) ∧
        (∀ b : ℂ, b ≠ 0 → (n.2,b) ∈ o.modDom n.1 i ∧ f1ContactToPhase u.2 b ∈ o.UOp i) ∧
        H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
          (fun a b z m => T a b m (t,z)) ∧
        (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
          T σ.1 σ.2 i (t,n.2) = o.tau n.1 σ.1 σ.2 n.2 i)) ∧
      ∀ᶠ t : B × N in 𝓝 (s.1,n₀),
        let p := t.1
        let n := t.2
        let μ := d.symm (p,n.1 (e 3))
        let y := Y p n
        let A := Z p
        let Λ := L p.1 p.2
        let J := fun w => S (μ,w)
        let τ := fun w => T σ.1 σ.2 i ((p,(J w).1),(J w).2)
        (μ,y) ∈ W ∧ (μ,Φ μ y) ∈ W' ∧ J y = n ∧
        (∀ᶠ w in 𝓝 y, Ψ μ (Φ μ w) = w) ∧
        (∀ᶠ w in 𝓝 (Φ μ y), Φ μ (Ψ μ w) = w) ∧
        ∀ (P R' : MPt → MPt), P 0 = n.1 → R' n.1 = 0 → AnalyticAt ℂ R' n.1 →
          (∀ᶠ x in 𝓝 n.1, P (R' x) = x) →
          ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) (h4ReindexPointV1 A P) 0)
            (hA : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 A P)),
            Thm912BetaInWindowV1 Can β Λ A P R' K₀ hA σ i e J (Φ μ) (fun w => m (μ,w)) τ y

end ProjectiveTwistorEinsteinGerms.Cards
end
