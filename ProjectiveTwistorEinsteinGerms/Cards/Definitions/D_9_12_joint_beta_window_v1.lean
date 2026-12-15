module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Read an actual J.6 comparison in the coordinates of a single H.1
section. R is the return map from original to marked coordinates. Target
components use dR, so the original frame is used even for moving marks.
The old chart label i and the old angle chart σ are kept. The functions
Φ, m, T on the right are those supplied on the joint open window. -/
def Thm912LegInWindowV1 {ι κ : Type}
    (O : IndependentOperatorTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (R : MPt → MPt) (σ : Bool × Bool) (i : ι)
    (e : Fin 4 ≃ Index) (S : P9Pt → MPt × (ℂ × ℂ))
    (Φ : P9Pt → P9Pt) (m T : P9Pt → ℂ) (y₀ : P9Pt) : Prop :=
  h.base = id ∧
  ∃ (l : ι) (j : κ), ∀ᶠ y in 𝓝 y₀,
    let x := (S y).1
    let z := (S y).2
    let q := O.Q x σ.1 σ.2 z
    let w := atlasCoord O.phiY q l
    let μ := h.unit l j w * O.cY i l y
    AtlasInChart O.OY q i ∧ atlasCoord O.phiY q i = y ∧
    T y = O.tau x σ.1 σ.2 z i ∧
    AtlasSame O.OY O.phiY (i,y) (l,w) ∧ w ∈ h.Vsrc l ∧
    AtlasInChart D.O (h.f (l,w)) j ∧ μ ≠ 0 ∧
    ∃ (a' b' : Bool) (z' : ℂ × ℂ),
      let q' := D.Q (R x) a' b' z'
      let k' := fun v => skyKod D.phi D.alpha D.Q (R x)
        (fderiv ℂ R x v) a' b' z' j
      AtlasSame D.O D.phi (h.f (l,w)) q' ∧ AtlasInChart D.O q' j ∧
      AtlasMapsTo O.OY O.phiY D.O D.phi h.Vsrc h.f q q' ∧
      AtlasMapsTo D.O D.phi O.OY O.phiY h.Vtgt h.fInv q' q ∧
      D.tau (R x) a' b' z' j =
        (h.unit l j w)⁻¹ * ((O.cY i l y)⁻¹ * T y + O.u1Shift i l y) + h.shift l j w ∧
      (∀ v, k' v = μ * skyKod O.phiY O.alphaY O.Q x v σ.1 σ.2 z i) ∧
      thm912SliceCodeV1 e x (fun t => k' (Pi.single t 1)) = Φ y ∧
      (k' (Pi.single (e 0) 1))⁻¹ * μ = m y

/-- The actual object entry on the given root of the reindexed input.
Rho, theta and beta have the same original coordinates, multiplier and
clock. The validity conjunct includes the operator comparison with the
composite and the inverse legs. -/
def Thm912BetaInWindowV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) {ι α : Type} [Fintype α]
    (Λ : ℂ) (O : IndependentOperatorTuple ι) (P R : MPt → MPt)
    (root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0)
    (hO : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O P))
    (σ : Bool × Bool) (i : ι) (e : Fin 4 ≃ Index)
    (S : P9Pt → MPt × (ℂ × ℂ)) (Φ : P9Pt → P9Pt) (m T : P9Pt → ℂ) (y₀ : P9Pt) : Prop :=
  let B := β Λ (h4ReindexPointV1 O P) root hO
  let M := Can Λ B.gE B.hgE
  IsValidJ6eObjectBetaEntry Λ (h4ReindexPointV1 O P) root Can B ∧
  Thm912LegInWindowV1 O (opToCalibratedAffine B.data.Q_FO)
    B.data.h_FO_to R σ i e S Φ m T y₀ ∧
  Thm912LegInWindowV1 O M.C_can B.data.h_theta R σ i e S Φ m T y₀ ∧
  Thm912LegInWindowV1 O (opToCalibratedAffine M.Q_can)
    B.data.h_beta R σ i e S Φ m T y₀

/-- H.1, H.4 and J.6. Over a whole neighborhood of each retained
labelled incidence the same analytic Darboux window reads the actual
old generator. Over each parameter it represents the prechosen rooted
comparisons for every admissible re-marking, including the unchanged
mark. The germs for these comparisons may depend on that fibre and
the root. The open windows defining the joint representatives do not. -/
def Thm912JointBetaWindowAtV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ F.base.rootCore c →
    let B := H1PassiveParameterV1 k
    let N := MPt × (ℂ × ℂ)
    let i := F.base.rootAtlas.index c
    let σ := (O s.1.1 s.1.2).modPatch i
    let Z := fun p : B => O p.1 p.2
    let Y := fun p : B => fun n : N =>
      atlasCoord (Z p).phiY ((Z p).Q n.1 σ.1 σ.2 n.2) i
    let n₀ : N := (s.2,q 0,q 1)
    let y₀ := Y s.1 n₀
    ∃ (e : Fin 4 ≃ Index) (S : B × P9Pt → N)
        (T : Bool → Bool → ι → (B × MPt) × (ℂ × ℂ) → ℂ)
        (Ψ : B → P9Pt → P9Pt) (Ω : Set B) (r : ℝ),
      let X := fun u => (S u).1
      let K := fun (u : B × P9Pt) (l : Index) =>
        skyKod (Z u.1).phiY (Z u.1).alphaY (Z u.1).Q (X u) (Pi.single l 1)
          σ.1 σ.2 (S u).2 i
      let m := fun u => (K u (e 0))⁻¹
      let Φ := fun (p : B) (y : P9Pt) =>
        (![X (p,y) (e 0), X (p,y) (e 1), K (p,y) (e 1) / K (p,y) (e 0),
          K (p,y) (e 2) / K (p,y) (e 0), X (p,y) (e 2)] : P9Pt)
      let W := Ω ×ˢ Metric.ball y₀ r
      let W' := Ω ×ˢ Metric.ball (Φ s.1 y₀) r
      IsOpen Ω ∧ s.1 ∈ Ω ∧ Ω ⊆ F.param ∧ 0 < r ∧
      S (s.1,y₀) = n₀ ∧
      (∀ᶠ z : B × N in 𝓝 (s.1,n₀), z.2.1 (e 3) = s.2 (e 3) →
        S (z.1,Y z.1 z.2) = z.2) ∧
      AnalyticOnNhd ℂ S W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => Φ u.1 u.2) W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => Ψ u.1 u.2) W' ∧
      AnalyticOnNhd ℂ m W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => T σ.1 σ.2 i ((u.1,X u),(S u).2)) W ∧
      (∀ u ∈ W, m u ≠ 0 ∧ ∀ v, p81ContactForm (Φ u.1 u.2) (fderiv ℂ (Φ u.1) u.2 v) =
        m u * p81ContactForm u.2 v) ∧
      (∀ᶠ u : B × P9Pt in 𝓝 (s.1,y₀), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
      (∀ᶠ u : B × P9Pt in 𝓝 (s.1,Φ s.1 y₀), Φ u.1 (Ψ u.1 u.2) = u.2) ∧
      (∀ u ∈ W,
        let n := S u
        let t := (u.1,n.1)
        let v := (![n.2.1,n.2.2] : H3ModQ)
        let o := Z u.1
        let den := opModPrincipal 0
          (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
        n.1 (e 3) = s.2 (e 3) ∧ Y u.1 n = u.2 ∧
        t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
        o.modPatch i = σ ∧ AtlasInChart o.OY (o.Q n.1 σ.1 σ.2 n.2) i ∧
        den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV1 F.base c l (t,v) / den = u.2 l) ∧
        (∀ d : ℂ, d ≠ 0 → (n.2,d) ∈ o.modDom n.1 i ∧ f1ContactToPhase u.2 d ∈ o.UOp i) ∧
        H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
          (fun a b z m => T a b m (t,z)) ∧
        (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
          T σ.1 σ.2 i (t,n.2) = o.tau n.1 σ.1 σ.2 n.2 i)) ∧
      ∀ᶠ p in 𝓝 s.1,
        let y := Y p n₀
        let A := Z p
        let Λ := L p.1 p.2
        let J := fun w => S (p,w)
        let τ := fun w => T σ.1 σ.2 i ((p,(J w).1),(J w).2)
        (p,y) ∈ W ∧ J y = n₀ ∧
        (∀ᶠ w in 𝓝 y, Ψ p (Φ p w) = w) ∧
        (∀ᶠ w in 𝓝 (Φ p y), Φ p (Ψ p w) = w) ∧
        (∀ (P R' : MPt → MPt), P 0 = s.2 → R' s.2 = 0 → AnalyticAt ℂ R' s.2 →
          (∀ᶠ x in 𝓝 s.2, P (R' x) = x) →
          ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) (h4ReindexPointV1 A P) 0)
            (hA : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 A P)),
            Thm912BetaInWindowV1 Can β Λ A P R' K₀ hA σ i e J (Φ p) (fun w => m (p,w)) τ y) ∧
        (s.2 = 0 →
          ∃ hA : IsIndependentOperatorObjectV2 Λ A,
            (p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
              ∃ K₀ : H4OriginalRootAtEndpointV1 (α := α) A 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,0) K₀) ∧
            ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) A 0),
              Thm912BetaInWindowV1 Can β Λ A id id K₀ hA σ i e J (Φ p) (fun w => m (p,w)) τ y)

end ProjectiveTwistorEinsteinGerms.Cards
end
