module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_raw_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_sky_module_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

/-- H.1 and H.4. The original operator and incidence parents suffice
at every point of the retained core. One recovered metric per parameter
works for every such point, every original parent and every normalized
frame. Every old slit root can be retained. Any given quantized cover
then has a finite closed-star refinement with standard module charts
and both transport directions, on the full retained sky. -/
def T_9_12_retained_core_supply_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites),
    let Parent := fun (B : IndependentOperatorTuple ι) (x : MPt) (Z : Set MPt) =>
      IsOpen Z ∧ 0 ∈ Z ∧ x ∈ Z ∧ IsPreconnected Z ∧
      (∀ a b, IsAtlasHolOn B.OY B.phiY (Z ×ˢ Set.univ)
        (fun q : MPt × (ℂ × ℂ) => B.Q q.1 a b q.2)) ∧
      (∀ y ∈ Z, IsSkyAt B.OY B.phiY B.alphaY B.cY B.Q y) ∧
      (∀ y ∈ Z, Thm912LiftAtV1 (opToCalibratedAffine B) y) ∧
      h1ProjectiveExtensionOn (opToCalibratedAffine B) Z
    (∀ s ∈ F.base.pointCore, ∃ W, s.2 ∈ W ∧ Thm912OperatorParentV1 (O s.1.1 s.1.2) W) →
    (∀ s ∈ F.base.pointCore, ∃ Z, Parent (O s.1.1 s.1.2) s.2 Z) →
    (∀ s ∈ F.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
      let P := thm912MarkInV1 s.2 e
      P 0 = s.2 ∧ IsIndependentOperatorObjectV2 (L s.1.1 s.1.2)
        (h4ReindexPointV1 (O s.1.1 s.1.2) P)) ∧
    (∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      let B := O p.1 p.2
      let Λ := L p.1 p.2
      ∃ g : MetricField, ∀ x : MPt, (p,x) ∈ F.base.pointCore →
        (∃ old : H4OriginalRootAtEndpointV1 (α := α) B x,
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,x) old) ∧
        (∀ Z, Parent B x Z → ∃ e : MPt ≃L[ℂ] MPt,
          Thm912RawParentV1 B x Z e ∧ (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt)) ∧
        ∀ Z e, Thm912RawParentV1 B x Z e →
          let P := thm912MarkInV1 x e
          let Q := h4ReindexPointV1 B P
          Thm912LocalParentV1 B x Z g e ∧
          (∀ (Z' : Set MPt) (g' : MetricField),
            (∀ y ∈ Z', Thm912PairingInFrameV1 (opToCalibratedAffine B) y 1 (g' y)) →
            EqOn g g' (Z ∩ Z')) ∧
          Thm912LocalReadingV1 Λ B x Z g e ∧ IsIndependentOperatorObjectV2 Λ Q ∧
          ∀ old : H4OriginalRootAtEndpointV1 (α := α) B x,
            ∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0, (P = id → HEq old root) ∧
              ∃ o : H4OriginalRootAtEndpointV1 (α := α) B (P 0),
                HEq old o ∧ Thm912ReindexedRootV1 P o root) ∧
    ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
      (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι),
      Thm912QuantizedBetaCoverV1Projective Can β F n W →
    let Y := H1PassivePointV1 k × H3ModQ
    let X := H1PassivePointV1 k × SkySpinPoint
    let K : Set X := F.base.pointCore ×ˢ univ
    ∃ (N : α → ℕ) (j : ∀ c, Fin (N c) → Fin (n c))
      (z : (Σ c, Fin (N c)) → Y) (G H : (Σ c, Fin (N c)) → Set Y),
      let Tag := Σ c, Fin (N c)
      let w := fun t : Tag => W t.1 (j t.1 t.2)
      let e := fun (t : Tag) (y : Y) =>
        (y.1, skySpinChart (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1))
      let A := fun t => e t '' H t
      ∃ (Bi : Tag → Set (H1PassivePointV1 k))
        (I : ∀ t : Tag, Thm912MovingModuleChartV1Projective F t.1 (z t).1 (z t).2 (Bi t) (w t).tgt),
      T2Space SkySpinPoint ∧ IsCompact K ∧
      (∀ t : Tag, z t ∈ H t ∧ IsCompact (H t) ∧ H t ⊆ F.base.rootCore t.1 ∧
        H t ⊆ G t ∧ IsOpen (G t) ∧
        G t ⊆ thm912WindowDomainV1 (w t) ∩ ((I t).Ω ×ˢ Metric.ball (z t).2 (I t).rV) ∧
        IsOpen (Bi t) ∧ (z t).1 ∈ Bi t ∧ Bi t ⊆ F.skyParent ∧
        Bi t ×ˢ Metric.ball (z t).2 (I t).rV ⊆ thm912WindowDomainV1 (w t) ∧
        IsOpenEmbedding (e t) ∧ IsClosedEmbedding (fun y : ↥(H t) => e t y.val) ∧
        IsCompact (A t) ∧ IsClosed (A t) ∧
        ∀ y ∈ G t, Thm912QuantizedAtV1 Can β L O (w t) y.1 y.2) ∧
      (∀ c, ∀ y ∈ F.base.rootCore c, ∃ l, y ∈ H ⟨c,l⟩) ∧
      (∀ t u y v, e t y = e u v ↔ y.1 = v.1 ∧
        P1P1Same (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1)
          (w u).patch.1 (w u).patch.2 (v.2 0, v.2 1)) ∧
      (⋃ t, A t) = K ∧
      (∀ s ∈ F.base.pointCore, ∀ a b r, ∃ (t : Tag) (q : H3ModQ),
        (s,q) ∈ H t ∧ (w t).i = F.base.rootAtlas.index t.1 ∧
        (s,q) ∈ F.base.labelledCore (w t).i ∧
        P1P1Same a b r (w t).patch.1 (w t).patch.2 (q 0,q 1) ∧
        e t (s,q) = (s,skySpinChart a b r)) ∧
      ∃ (Ω : ↥K → Tag → Tag → Set (H1PassivePointV1 k))
        (St Ss : ↥K → Tag → Tag → Set H3ModQ)
        (Rv : ↥K → Tag → Tag → H1PassivePointV1 k → OpModSec → OpModSec),
      (∀ (x : ↥K) t u y v, y ∈ H t → v ∈ H u → e t y = x.val → e u v = x.val →
        Thm912SkyModuleTransportV1Projective F (w t) (w u) (I t) (I u)
          y.1 y.2 v.2 (Ω x t u) (St x t u) (Ss x t u) (Rv x t u)) ∧
      ∀ (P : ↥K → Set X) (Q : ↥K → Tag → Set Y)
        (R : ↥K → ∀ l : Fin 3, (Fin (l.val + 2) → Tag) → Fin (l.val + 2) → Set Y),
        (∀ x, P x ∈ 𝓝 x.val) →
        (∀ x t, ∀ y ∈ H t, e t y = x.val → Q x t ∈ 𝓝 y) →
        (∀ (x : ↥K) (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
          (∀ a, x.val ∈ A (f a)) → ∀ y ∈ H (f i), e (f i) y = x.val → R x l f i ∈ 𝓝 y) →
        ∃ (m : ℕ) (V : Fin m → Set X) (tag : Fin m → Tag) (pt center : Fin m → ↥K),
          K ⊆ ⋃ b, V b ∧
          ∀ b, IsOpen (V b) ∧ (pt b).val ∈ V b ∩ A (tag b) ∧
            IsCompact (h4ClosedStar V b) ∧ h4ClosedStar V b ⊆ P (center b) ∧
            (∀ t, (h4ClosedStar V b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
            (∀ t, (center b).val ∈ A t →
              h4ClosedStar V b ⊆ e t '' (G t ∩ Q (center b) t)) ∧
            (∀ t u, (center b).val ∈ A t → (center b).val ∈ A u →
              h4ClosedStar V b ⊆ e t '' (G t ∩ (Ω (center b) t u ×ˢ St (center b) t u)) ∧
              h4ClosedStar V b ⊆ e u '' (G u ∩ (Ω (center b) t u ×ˢ Ss (center b) t u))) ∧
            (∀ (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
              (∀ a, (center b).val ∈ A (f a)) →
              h4ClosedStar V b ⊆ e (f i) '' (G (f i) ∩ R (center b) l f i)) ∧
            ∀ d, (closure (V b) ∩ closure (V d)).Nonempty →
              (center b).val ∈ A (tag d) ∧ closure (V d) ⊆ h4ClosedStar V b

end ProjectiveTwistorEinsteinGerms.Cards
end
