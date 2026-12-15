module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_schwarzian_ricci_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_normal_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_cover_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_mixed_leg_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- Theorem 9.12, H.4 and J.6. Keep a given generated output and both
original roots. Transport the chosen beta along equality of canonical
models. For every fully calibrated source factorization, realize the
mixed comparison and its reverse, with normalized comparisons of both
orders and both squares on common refinements. Such a factorization is
provided on this very output. This is a fixed-mark assertion. -/
private def T_9_12_mixed_leg_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
    ∀ (Λ : ℂ) {ι γ : Type} [Fintype γ] (Q : IndependentOperatorTuple ι)
      (R : H4OriginalRootAtEndpointV1 (α := γ) Q 0)
      (hQ : IsIndependentOperatorObjectV2 Λ Q)
      (out : SameRootedGeneratedOperator)
      (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0)
      (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
      (G : MetricField) (hG : IsMarkedEinsteinGerm Λ G),
    let O := out.tuple
    let B := β Λ Q R hQ
    let A := β Λ O root hInd
    let M := Can Λ B.gE B.hgE
    let N := Can Λ G hG
    let D := Can Λ A.gE A.hgE
    G =ᶠ[𝓝 (0 : Point)] B.gE →
    thm912AlphaAtV2 Can β Λ out hInd root G hG →
    ∃ hM : M = N,
    let b := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => CalibratedAffineHom ι (Fin X.n_can)) B.data.h_beta hM
    let bi := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => CalibratedAffineHom (Fin X.n_can) ι) B.data.h_betaInv hM
    let Lb := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => J6eFixedMarkLegData Λ Q X.Q_can) B.data.betaLeg hM
    let C := opToCalibratedAffine O
    let CQ := opToCalibratedAffine Q
    let CN := opToCalibratedAffine N.Q_can
    let CD := opToCalibratedAffine D.Q_can
    let eligible := fun (η : MPt → MPt)
        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
        (E : J6eFixedMarkLegData Λ D.Q_can N.Q_can)
        (L : J6eFixedMarkLegData Λ O N.Q_can)
        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
      IsFixedMarkIsometryVia η A.gE G ∧
      IsCalibratedAffineComparison CD CN e ∧ IsCalibratedAffineComparison CN CD ei ∧
      e.base =ᶠ[𝓝 (0 : MPt)] η ∧
      a = h4CompAffHom CD A.data.h_beta e ∧
      IsCalibratedAffineComparison C CN a ∧ IsCalibratedAffineComparison CN C ai ∧
      a.base =ᶠ[𝓝 (0 : MPt)] η ∧
      IsValidJ6eFixedMarkLegData Λ D.Q_can N.Q_can e ei (D.oldQ_can 0 r) (N.oldQ_can 0 s) E ∧
      IsValidJ6eFixedMarkLegData Λ O N.Q_can a ai root (N.oldQ_can 0 s) L ∧
      J6eFixedMarkLegComp Λ O D.Q_can N.Q_can root (N.oldQ_can 0 s) A.data.betaLeg E L
    let mixed := fun (η : MPt → MPt)
        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
        (E : J6eFixedMarkLegData Λ D.Q_can N.Q_can)
        (L : J6eFixedMarkLegData Λ O N.Q_can)
        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
      let h := h4CompAffHom CN a bi
      let g := h4CompAffHom CN b ai
      let X := N.oldQ_can 0 s
      let Y := D.oldQ_can 0 r
      IsValidJ6eFixedMarkLegData Λ Q N.Q_can b bi R X Lb ∧
      Thm912RealizedLegAtV1 Λ Q N.Q_can b bi R X Lb ∧
      Thm912RealizedLegAtV1 Λ O D.Q_can A.data.h_beta A.data.h_betaInv root Y A.data.betaLeg ∧
      Thm912RealizedLegAtV1 Λ D.Q_can N.Q_can e ei Y X E ∧
      Thm912RealizedLegAtV1 Λ O N.Q_can a ai root X L ∧
      IsCalibratedAffineComparison C CQ h ∧ IsCalibratedAffineComparison CQ C g ∧
      h.base = a.base ∧ g.base = ai.base ∧
      h.base =ᶠ[𝓝 (0 : MPt)] η ∧ g.base =ᶠ[𝓝 (0 : MPt)] ei.base ∧
      (g.base ∘ η) =ᶠ[𝓝 (0 : MPt)] id ∧ (η ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
      ∃ U : J6eFixedMarkLegData Λ O Q,
        IsValidJ6eFixedMarkLegData Λ O Q h g root R U ∧
        IsValidJ6eFixedMarkLegData Λ Q O g h R root U.symm ∧
        Thm912RealizedLegAtV1 Λ O Q h g root R U ∧
        J6eFixedMarkLegComp Λ O N.Q_can Q root R L Lb.symm U ∧
        J6eFixedMarkLegComp Λ Q N.Q_can O R root Lb L.symm U.symm ∧
        J6eFixedMarkLegComp Λ O Q N.Q_can root X U Lb L ∧
        J6eFixedMarkLegComp Λ Q O N.Q_can R X U.symm L Lb ∧
        J6eFixedMarkLegSquare Λ O Q D.Q_can N.Q_can root X U E A.data.betaLeg Lb ∧
        J6eFixedMarkLegSquare Λ Q O N.Q_can D.Q_can R Y U.symm E.symm Lb A.data.betaLeg
    (∀ η e ei a ai E L r s, eligible η e ei a ai E L r s → mixed η e ei a ai E L r s) ∧
    ∃ η e ei a ai E L r s, eligible η e ei a ai E L r s ∧ mixed η e ei a ai E L r s
end

-- Proof adapted from S_9_12_mixed_leg_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

private theorem mixedCal {Λ : ℂ} {ι : Type} {Q : IndependentOperatorTuple ι}
    (hQ : IsIndependentOperatorObjectV2 Λ Q) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine Q) :=
  hQ.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Relabel the whole beta entry at once, including its actual leg.
private theorem mixedBeta {Can : J6eCanonicalModelAssignment}
    {Λ : ℂ} {ι γ : Type} [Fintype γ] {Q : IndependentOperatorTuple ι}
    {R : H4OriginalRootAtEndpointV1 (α := γ) Q 0}
    {B : J6eObjectBetaEntry Λ Q R Can}
    (hB : IsValidJ6eObjectBetaEntry Λ Q R Can B)
    {N : J6eCanonicalModelData Λ} (hM : Can Λ B.gE B.hgE = N) :
    let b := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => CalibratedAffineHom ι (Fin X.n_can)) B.data.h_beta hM
    let bi := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => CalibratedAffineHom (Fin X.n_can) ι) B.data.h_betaInv hM
    let Lb := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ => J6eFixedMarkLegData Λ Q X.Q_can) B.data.betaLeg hM
    IsCalibratedAffineComparison (opToCalibratedAffine Q) (opToCalibratedAffine N.Q_can) b ∧
    b.base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine N.Q_can) (opToCalibratedAffine Q) bi ∧
    bi.base = id ∧
    ∀ s : (0 : MPt) ∈ N.W_can,
      IsValidJ6eFixedMarkLegData Λ Q N.Q_can b bi R (N.oldQ_can 0 s) Lb := by
  subst N
  have p := hB.2.2.2.2.2.2.2.2.2.2
  have q := p.2.2.2.2.2.2.2.2.2.2
  have d := q.2.2.2.2.2.2.2.2.2.2
  refine ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, ?_⟩
  intro s
  obtain ⟨_, _, leg, _⟩ := d.2.2.2.2.2.2.2.2.2.2.2.1
  exact leg

-- The bases of the two refined maps are literally the original bases.
private theorem mixedInverse {Λ : ℂ} {ι κ γ δ : Type} [Fintype γ] [Fintype δ]
    {Q : IndependentOperatorTuple ι} {N : IndependentOperatorTuple κ}
    {R : H4OriginalRootAtEndpointV1 (α := γ) Q 0}
    {X : H4OriginalRootAtEndpointV1 (α := δ) N 0}
    {a : CalibratedAffineHom ι κ} {ai : CalibratedAffineHom κ ι}
    {L : J6eFixedMarkLegData Λ Q N}
    (valid : IsValidJ6eFixedMarkLegData Λ Q N a ai R X L) :
    (ai.base ∘ a.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (a.base ∘ ai.base) =ᶠ[𝓝 (0 : MPt)] id := by
  have p := valid.2.2.2.2.2.2.2.2.2.2
  have q := p.2.2.2.2.2.2.2.2.2
  have t := q.2.2.2.2.2.2.2.2.2
  have b := t.2.2.2.2.2.2
  have rt := b.2.2.2.2.2.2
  rw [← b.1, ← b.2.1]
  exact ⟨rt.1.1, rt.2.1.1⟩

set_option maxHeartbeats 2400000 in
/-- Compose on the specified canonical model. The round trips of the
given legs identify the inverse base germs. Use them to compare both
bridged composites and both paths in each naturality square. Finally
take the fully calibrated factorization from the shared assignments. -/
private theorem S_9_12_mixed_leg_v1_projective_v1_v1
    (compose : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (lift : T_j_6e_h2a2_fixed_mark_leg_v1)
    (coherence : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    (realize : T_9_12_realized_leg_at_v1) :
    T_9_12_mixed_leg_v1_projective_v1 := by
  intro Can β shared Λ ι γ _ Q R hQ out root hInd G hG O B A M N D same source
  have hM : M = N := (shared.1.2.1 Λ G B.gE hG B.hgE same).symm
  refine ⟨hM, ?_⟩
  intro b bi Lb C CQ CN CD eligible mixed
  have hN : IsIndependentOperatorObjectV2 Λ N.Q_can :=
    (shared.1.1 Λ G hG).2.2.1.2.2.2.2.2.2.1
  have hD : IsIndependentOperatorObjectV2 Λ D.Q_can :=
    (shared.1.1 Λ A.gE A.hgE).2.2.1.2.2.2.2.2.2.1
  obtain ⟨hb,b0,hbi,bi0,hLb⟩ := mixedBeta (shared.1.2.2 Λ Q R hQ) hM
  obtain ⟨hd,d0,hdi,_,hLd⟩ := mixedBeta (shared.1.2.2 Λ O root hInd) (N := D) rfl
  have extend : ∀ η e ei a ai E L r s, eligible η e ei a ai E L r s → mixed η e ei a ai E L r s := by
    intro η e ei a ai E L r s fact
    obtain ⟨_,he,hei,eb,_,ha,hai,ab,hE,hL,_⟩ := fact
    let h := h4CompAffHom CN a bi
    let g := h4CompAffHom CN b ai
    let X := N.oldQ_can 0 s
    let Y := D.oldQ_can 0 r
    have hh : IsCalibratedAffineComparison C CQ h :=
      compose Λ _ _ _ C CN CQ a bi (mixedCal hInd) (mixedCal hN) (mixedCal hQ) ha hbi
    have hg : IsCalibratedAffineComparison CQ C g :=
      compose Λ _ _ _ CQ CN C b ai (mixedCal hQ) (mixedCal hN) (mixedCal hInd) hb hai
    have hh0 : h.base = a.base := by
      exact congrArg (fun k : MPt → MPt => k ∘ a.base) (show bi.base = id from bi0)
    have hg0 : g.base = ai.base := by
      exact congrArg (fun k : MPt → MPt => ai.base ∘ k) (show b.base = id from b0)
    have ht : Tendsto ai.base (𝓝 (0 : MPt)) (𝓝 0) := by
      simpa only [hai.2.1] using hai.1.continuousAt.tendsto
    have ar := mixedInverse hL
    have er := mixedInverse hE
    have left : (g.base ∘ η) =ᶠ[𝓝 (0 : MPt)] id := by
      rw [hg0]
      filter_upwards [ab, ar.1] with x hx hrt
      exact (congrArg ai.base hx.symm).trans hrt
    have right : (η ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id := by
      rw [hg0]
      exact (ab.comp_tendsto ht).symm.trans ar.2
    have inv : g.base =ᶠ[𝓝 (0 : MPt)] ei.base := by
      rw [hg0]
      filter_upwards [er.1.comp_tendsto ht, (eb.trans ab.symm).comp_tendsto ht, ar.2] with x hx hy hz
      change ei.base (e.base (ai.base x)) = ai.base x at hx
      change e.base (ai.base x) = a.base (ai.base x) at hy
      change a.base (ai.base x) = x at hz
      exact hx.symm.trans (congrArg ei.base (hy.trans hz))
    have rt : (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id := by
      rw [hh0,hg0]
      exact ar
    obtain ⟨U,hU,_,_⟩ := lift.1 Λ O Q h g root R hInd hQ hh hg rt.1 rt.2
    have rev := lift.2 Λ O Q h g root R U hU
    have revE := lift.2 Λ D.Q_can N.Q_can e ei Y X E hE
    have revL := lift.2 Λ O N.Q_can a ai root X L hL
    have revB := lift.2 Λ Q N.Q_can b bi R X Lb (hLb s)
    refine ⟨hLb s, realize Lb hQ hN (hLb s), realize A.data.betaLeg hInd hD (hLd r),
      realize E hD hN hE, realize L hInd hN hL, hh, hg, hh0, hg0, ?_, inv, left, right,
      rt.1, rt.2, U, hU, rev, realize U hInd hQ hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hh0]
      exact ab
    · exact coherence.1 Λ O N.Q_can Q a ai bi b h g root X R L Lb.symm U
        hInd hN hQ ha hai hbi hb hh hg (Eventually.of_forall fun _ => rfl) hL revB hU
    · exact coherence.1 Λ Q N.Q_can O b bi ai a g h R X root Lb L.symm U.symm
        hQ hN hInd hb hbi hai ha hg hh (Eventually.of_forall fun _ => rfl) (hLb s) revL rev
    · refine coherence.1 Λ O Q N.Q_can h g b bi a ai root R X U Lb L
        hInd hQ hN hh hg hb hbi ha hai ?_ hU (hLb s) hL
      rw [show b.base = id from b0, hh0]
      exact Eventually.of_forall fun _ => rfl
    · refine coherence.1 Λ Q O N.Q_can g h a ai b bi R root X U.symm L Lb
        hQ hInd hN hg hh ha hai hb hbi ?_ rev hL (hLb s)
      rw [show b.base = id from b0, hg0]
      exact ar.2
    · refine coherence.2 Λ O Q D.Q_can N.Q_can h g e ei A.data.h_beta A.data.h_betaInv b bi
        root R Y X U E A.data.betaLeg Lb hInd hQ hD hN hh hg he hei hd hdi hb hbi
        ?_ hU hE (hLd r) (hLb s)
      rw [show b.base = id from b0, show A.data.h_beta.base = id from d0, hh0]
      exact ab.trans eb.symm
    · refine coherence.2 Λ Q O N.Q_can D.Q_can g h ei e b bi A.data.h_beta A.data.h_betaInv
        R root X Y U.symm E.symm Lb A.data.betaLeg hQ hInd hN hD hg hh hei he hb hbi hd hdi
        ?_ rev revE (hLb s) (hLd r)
      rw [show b.base = id from b0, show A.data.h_beta.base = id from d0]
      exact inv
  refine ⟨extend, ?_⟩
  obtain ⟨η,e,ei,a,ai,E,L,r,s,iso,_,he,eb,hei,_,_,_,_,factor,ha,ab,hai,_,_,_,_,hE,hL,hcomp⟩ :=
    shared.2.2.2.2.1.1 Λ O root hInd G hG source.1 source.2.1
  have h : eligible η e ei a ai E L r s := ⟨iso,he,hei,eb,factor,ha,hai,ab,hE,hL,hcomp⟩
  exact ⟨η,e,ei,a,ai,E,L,r,s,h,extend η e ei a ai E L r s h⟩


end ProjectiveStep0
end

-- Local proposition from T_9_12_mixed_base_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- Theorem 9.12 and J.6. At amplitude one the chosen evaluation
followed by the normal chart gives the base of every fixed-mark
affine comparison, with all point jets. At the selected generated
output retain the original Darboux sky with its stored affine
translation, the two refinements and the two
actual comparison maps through them. Every forward or backward
mixed leg over this output can be composed with these maps. Neither
the existence of an endpoint root nor a choice of such legs is
required for the affine comparison. -/
private def T_9_12_mixed_base_v1_projective_v1 : Prop :=
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
      {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
      {ℓ ℓMax K Cc : ℝ},
    IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ p ∈ B.nearby, ∀ {ι κ : Type}
      (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
      (g G : MetricField) (φ : MPt → MPt),
    IsCalibratedAffineObject (a.label p) C →
    IsCalibratedAffineObject (a.label p) D →
    CalibratedAffineRecovers C g → RayRecoversT (B.ray p 1) g →
    CalibratedAffineRecovers D G → IsFixedMarkIsometryVia φ (W.metric p 1) G →
    let X := storedEval (B.Y p 1) true
    let η := φ ∘ X
    IsFixedMarkIsometryVia X g (W.metric p 1) ∧
    IsFixedMarkIsometryVia η g G ∧
    (∀ f, IsFixedMarkIsometryVia f g G → Thm912MarkedGermJetsV1 f η) ∧
    (∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C D h ∧
      Thm912MarkedGermJetsV1 h.base η ∧
      ∀ l : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C D l →
        Thm912MarkedGermJetsV1 l.base η ∧ CalibratedAffineComparisonGermEq C D l h) ∧
    (∀ r : CalibratedAffineHom κ ι, IsCalibratedAffineComparison D C r →
      Thm912MarkedGermJetsV1 (r.base ∘ η) id ∧ Thm912MarkedGermJetsV1 (η ∘ r.base) id)) ∧
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    ∀ p, ∀ hp : p ∈ pick.domain a ha u v,
    let out := pick.operator a ha u v p hp
    let O := out.tuple
    let CO := opToCalibratedAffine O
    let Λ := a.label p
    let S := B.ray p 1
    let Y := B.Y p 1
    p ∈ B.nearby ∧ IsIndependentOperatorObjectV2 Λ O ∧ IsCalibratedAffineObject Λ CO ∧
    ∃ (C : CalibratedAffineTuple K5Chart) (g : MetricField)
      (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
      (ref' : Fin out.n → Fin n)
      (to₁ : CalibratedAffineHom K5Chart (Fin n)) (from₁ : CalibratedAffineHom (Fin n) K5Chart)
      (to₂ : CalibratedAffineHom (Fin n) (Fin out.n))
      (from₂ : CalibratedAffineHom (Fin out.n) (Fin n)),
      let there := h4CompAffHom C' to₁ to₂
      let back := h4CompAffHom C' from₂ from₁
      IsCalibratedAffineObject Λ C ∧ IsCalibratedAffineObject Λ C' ∧
      IsMarkedEinsteinGerm Λ g ∧
      CalibratedAffineRecovers C g ∧ RayRecoversT S g ∧ CalibratedAffineRecovers CO g ∧
      HasH5StoredSkyRestriction C S ∧
      (∀ i, C.U i ⊆ B.D.chart i) ∧ (∀ i j, C.O i j ⊆ S.2.1 i j) ∧
      (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint Y i j z ∧
        C.c i j z = Y (.multiplier i j false) z) ∧
      C.e0 = 1 ∧ C.beta0 = 1 ∧
      h4IsCalibratedAffineFiniteRefinement C C' ref ∧
      h4IsCalibratedAffineFiniteRefinement C' CO ref' ∧
      IsCalibratedAffineComparison C C' to₁ ∧ IsCalibratedAffineComparison C' C from₁ ∧
      IsCalibratedAffineComparison C' CO to₂ ∧ IsCalibratedAffineComparison CO C' from₂ ∧
      there.base = id ∧ back.base = id ∧
      IsCalibratedAffineComparison C CO there ∧ IsCalibratedAffineComparison CO C back ∧
      CalibratedAffineComparisonGermEq C C (h4CompAffHom CO there back) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq CO CO (h4CompAffHom C back there) (idCalibratedAffineHom CO) ∧
      h4IsDarbouxCalibratedAffine C ∧
      (∀ i j, ∀ z ∈ C.O i j, C.a i j z = h1StoredAffineShiftV1 Y i j z) ∧
      ∀ {κ : Type} (D : CalibratedAffineTuple κ) (G : MetricField) (φ : MPt → MPt),
        IsCalibratedAffineObject Λ D → CalibratedAffineRecovers D G →
        IsFixedMarkIsometryVia φ (u.W.metric p 1) G →
        let η := φ ∘ storedEval Y true
        IsFixedMarkIsometryVia η g G ∧
        (∃ h : CalibratedAffineHom (Fin out.n) κ, IsCalibratedAffineComparison CO D h ∧
          Thm912MarkedGermJetsV1 h.base η) ∧
        (∃ f : CalibratedAffineHom K5Chart κ, IsCalibratedAffineComparison C D f ∧
          Thm912MarkedGermJetsV1 f.base η ∧
          ∀ h : CalibratedAffineHom (Fin out.n) κ, IsCalibratedAffineComparison CO D h →
            let H := h4CompAffHom CO there h
            IsCalibratedAffineComparison C D H ∧ H.base = h.base ∧
            Thm912MarkedGermJetsV1 h.base η ∧ CalibratedAffineComparisonGermEq C D H f) ∧
        (∀ r : CalibratedAffineHom κ (Fin out.n), IsCalibratedAffineComparison D CO r →
          let R := h4CompAffHom CO r back
          IsCalibratedAffineComparison D C R ∧ R.base = r.base ∧
          Thm912MarkedGermJetsV1 (r.base ∘ η) id ∧ Thm912MarkedGermJetsV1 (η ∘ r.base) id)
end

-- Proof adapted from S_9_12_mixed_base_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology

private lemma mbJets {f h : Point → Point} (e : f =ᶠ[𝓝 (0 : Point)] h) :
    Thm912MarkedGermJetsV1 f h :=
  ⟨e, fun n => (e.iteratedFDeriv ℂ n).eq_of_nhds⟩

private lemma mbVia {f X : Point → Point} {g h : MetricField}
    (hf : IsFixedMarkIsometryVia f g h) (e : f =ᶠ[𝓝 (0 : Point)] X) :
    IsFixedMarkIsometryVia X g h := by
  refine ⟨hf.1.congr e, e.eq_of_nhds.symm.trans hf.2.1,
    hf.2.2.1.congr_of_eventuallyEq e.symm, ?_⟩
  filter_upwards [e, e.eventually_nhds, hf.2.2.2] with x hx hd hp
  have he : f =ᶠ[𝓝 x] X := hd
  have hj : jacobian f x = jacobian X x := by
    unfold jacobian
    rw [he.fderiv_eq]
  unfold pullback at hp ⊢
  rw [hx, hj] at hp
  exact hp

private lemma mbComp {f h : Point → Point} {g G H : MetricField}
    (hf : IsFixedMarkIsometryVia f g G) (hh : IsFixedMarkIsometryVia h G H) :
    IsFixedMarkIsometryVia (h ∘ f) g H := by
  have hd : HasFDerivAt h (ContinuousLinearMap.id ℂ Point) (f 0) := by
    rw [hf.2.1]
    exact hh.2.2.1
  have hc := hd.comp (0 : Point) hf.2.2.1
  rw [ContinuousLinearMap.id_comp] at hc
  refine ⟨hh.1.comp_of_eq hf.1 hf.2.1, (congrArg h hf.2.1).trans hh.2.1, hc, ?_⟩
  have h₁ := OriginalAnalyticFormalRealization.pullback_comp_germ f h H hf.1 hf.2.1 hh.1
  have h₂ := OriginalAnalyticFormalRealization.pullback_congr_germ f
    (pullback h H) G hf.1 hf.2.1 hh.2.2.2
  exact h₁.trans (h₂.trans hf.2.2.2)

private lemma mbId (g : MetricField) : IsFixedMarkIsometryVia id g g :=
  ⟨analyticAt_id, rfl, hasFDerivAt_id (0 : Point),
    OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id id g
      (Eventually.of_forall fun _ => rfl)⟩

/-- Read the identity spin label of both maps in the same general
target chart. The instruction belonging to the first map suffices
for the uniqueness clause of the physical Hom correspondence. -/
private lemma mbUnique (hom : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {g G : MetricField} (hg : IsMarkedEinsteinGerm Λ g)
    (hG : IsMarkedEinsteinGerm Λ G) {f h : Point → Point}
    (hf : IsFixedMarkIsometryVia f g G) (hh : IsFixedMarkIsometryVia h g G) :
    Thm912MarkedGermJetsV1 f h := by
  obtain ⟨N, ρ, E, φ, ψ, hN, hE, hφ, hφ0, dφ, hψ, hψ0, dψ, hl, hr, hloc, _⟩ :=
    (hom.1 Λ G hG).1
  have law := hom.2.1 Λ g G hg hG N ρ E φ ψ hN hE hφ hφ0 dφ hψ hψ0 dψ hl hr hloc
  have init := (hom.2.2.1 Λ G hG N ρ E φ ψ hN hE hφ hφ0 dφ hψ hψ0 dψ).1
  have mark (F : Point → Point) (a : IsFixedMarkIsometryVia F g G) :
      ψ (F 0) ∈ ball (0 : Point) ρ ∧ φ (ψ (F 0)) = F 0 ∧
      HasFDerivAt F (Matrix.toLin' ((jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
    rw [a.2.1]
    refine ⟨init.2.1, init.2.2.1, ?_⟩
    have hd := init.2.2.2.1.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : Point))
    change (Matrix.toLin' ((jacobian φ (ψ 0) * E (ψ 0)) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = _ at hd
    rw [hd]
    exact a.2.2.1
  obtain ⟨fu, fv, fd⟩ := mark f hf
  obtain ⟨hu, hv, hd⟩ := mark h hh
  obtain ⟨p, ⟨hp, hsrc, hp0, he⟩, _⟩ := law.2.1 f 1 hf.1 fu fv fd hf.2.2.2
  obtain ⟨F, _, _, huniq⟩ := law.1 p hp hsrc
  have hfd := huniq f hf.1 fu fv (by rw [he]; exact fd) hf.2.2.2 hp0
  have hhd := huniq h hh.1 hu hv (by rw [he]; exact hd) hh.2.2.2
    (hh.2.1.trans (hf.2.1.symm.trans hp0))
  exact mbJets (hfd.1.trans hhd.1.symm)

private theorem mbAffine (ray : T_4_3_ray_comparison_induced_isometry)
    (ein : T_5_7_d78_schwarzian_ricci_einstein_v1) (aff : T_5_7_affine_recognition_v1)
    (hom : T_8_3_general_germ_physical_hom_v1) :
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
      {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
      {ℓ ℓMax K Cc : ℝ},
    IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ p ∈ B.nearby, ∀ {ι κ : Type}
      (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
      (g G : MetricField) (φ : MPt → MPt),
    IsCalibratedAffineObject (a.label p) C →
    IsCalibratedAffineObject (a.label p) D →
    CalibratedAffineRecovers C g → RayRecoversT (B.ray p 1) g →
    CalibratedAffineRecovers D G → IsFixedMarkIsometryVia φ (W.metric p 1) G →
    let X := storedEval (B.Y p 1) true
    let η := φ ∘ X
    IsFixedMarkIsometryVia X g (W.metric p 1) ∧
    IsFixedMarkIsometryVia η g G ∧
    (∀ f, IsFixedMarkIsometryVia f g G → Thm912MarkedGermJetsV1 f η) ∧
    (∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C D h ∧
      Thm912MarkedGermJetsV1 h.base η ∧
      ∀ l : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C D l →
        Thm912MarkedGermJetsV1 l.base η ∧ CalibratedAffineComparisonGermEq C D l h) ∧
    (∀ r : CalibratedAffineHom κ ι, IsCalibratedAffineComparison D C r →
      Thm912MarkedGermJetsV1 (r.base ∘ η) id ∧ Thm912MarkedGermJetsV1 (η ∘ r.base) id) := by
  intro k P a W B ℓ ℓMax K Cc hW hB p hp ι κ C D g G φ hC hD hCg hS hDG hφ X η
  have hTc : (1 : ℂ) ∈ closedBall 0 B.Tc := by
    rw [mem_closedBall, dist_zero_right, norm_one]
    exact hB.1.2.2.1.le
  have hTb : (1 : ℂ) ∈ closedBall 0 W.Tb := by
    rw [mem_closedBall, dist_zero_right, norm_one]
    exact hW.1.le
  have hCartan := hW.2.2.2.2.2 p (hB.1.1.2.2 hp) 1 hTb
  have hLaunch := hB.1.2.2.2.2.2.2.2.2 p hp 1 hTc
  have hRayW := hCartan.2.2.2.2.2.2.2.2
  have hRayB := hLaunch.2.2.2.2.2.2.2.2
  have hx := ray (1 * a.label p) K5Chart inferInstance _ hRayB.1
    K5Chart inferInstance _ hRayW.1 g (W.metric p 1) hS hRayW.2.1
    (B.comparison p 1) hRayB.2.1
  have hX : IsFixedMarkIsometryVia X g (W.metric p 1) := mbVia hx hRayB.2.2.1
  have hη : IsFixedMarkIsometryVia η g G := mbComp hX hφ
  have hg := (ein.2 _ _ _ hC).2 g hCg
  have hG := (ein.2 _ _ _ hD).2 G hDG
  have uniq (f) (hf : IsFixedMarkIsometryVia f g G) := mbUnique hom hg hG hf hη
  have lift := aff.2.2.1 _ _ _ C D hC hD g G hCg hDG
  obtain ⟨h, hh, he⟩ := lift.2.1 η hη
  refine ⟨hX, hη, uniq, ⟨h, hh, mbJets he, ?_⟩, ?_⟩
  · intro l hl
    have el := uniq _ (lift.1 l hl)
    exact ⟨el, lift.2.2 l h hl hh (el.1.trans he.symm)⟩
  · intro r hr
    have hr' := (aff.2.2.1 _ _ _ D C hD hC G g hDG hCg).1 r hr
    exact ⟨mbUnique hom hg hg (mbComp hη hr') (mbId g),
      mbUnique hom hG hG (mbComp hr' hη) (mbId G)⟩

/-- Project from the actual selected overlap packet before composing.
The picked operator is the first witness of that packet, so the
following comparison works with its original labels and root. -/
private theorem S_9_12_mixed_base_v1_projective_v1_v1 (ray : T_4_3_ray_comparison_induced_isometry)
    (ein : T_5_7_d78_schwarzian_ricci_einstein_v1) (aff : T_5_7_affine_recognition_v1)
    (hom : T_8_3_general_germ_physical_hom_v1)
    (comp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    T_9_12_mixed_base_v1_projective_v1 := by
  refine ⟨mbAffine ray ein aff hom, ?_⟩
  intro P src k a ha u v pick B p hp out O CO Λ S Y
  obtain ⟨_, _, _, _, _, hW, _, _, hB, _⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have pack := tracedRootedSourceOverlapSpec src a ha u v
  have hpB : p ∈ B.nearby := pack.2.2.1 hp
  have atPoint := (pack.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp).choose_spec
  obtain ⟨C, g, h⟩ := atPoint
  have hChart := h.2.2.2.2.2.2.2
  have hSky := hChart.2.2.2.2.2.2.2
  obtain ⟨n, C', ref, _, _, _, to₁, from₁, hF⟩ := hSky.2
  have hFine := hF.2.2.2.2.2
  have hEdge := hFine.2.2.2.2.2.2.2.2.2
  obtain ⟨ref', to₂, from₂, hM⟩ := hEdge.2.2.2.2.2.2.2
  have hMove := hM.2.2.2.2.2
  have hInd := hMove.2.2.2.2.2.2.2.2.2.2.2
  have hPair := hInd.2.2.2.2
  have hCO : IsCalibratedAffineObject Λ CO := hM.1
  have hre : CalibratedAffineRecovers CO g := hPair.2.2.2.2.2.2
  have hC : IsCalibratedAffineObject Λ C := h.1
  have hCg : CalibratedAffineRecovers C g := h.2.2.1
  have hS : RayRecoversT S g := h.2.2.2.1
  refine ⟨hpB, hInd.1, hCO, C, g, n, C', ref, ref', to₁, from₁, to₂, from₂, ?_⟩
  intro there back
  have ht : there.base = id := hPair.1
  have hb : back.base = id := hPair.2.1
  have hto : IsCalibratedAffineComparison C CO there := hPair.2.2.1
  have hfrom : IsCalibratedAffineComparison CO C back := hPair.2.2.2.1
  have shift (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.O i j) :
      C.a i j z = h1StoredAffineShiftV1 Y i j z := by
    have h0 : (0 : ℂ) ∈ ball 0 B.D.affineRadius := mem_ball_self hB.1.2.1.2.2.1
    have hs := congrArg Prod.snd (hChart.2.2.2.1 i j z hz 0 h0)
    change h1StoredAffineShiftV1 Y i j z = (C.c i j z)⁻¹ * 0 + C.a i j z at hs
    rw [mul_zero, zero_add] at hs
    exact hs.symm
  refine ⟨hC, hF.1, h.2.2.2.2.1, hCg, hS, hre, hSky.1,
    hChart.1, hChart.2.1, hChart.2.2.1, hChart.2.2.2.2.1, hChart.2.2.2.2.2.1,
    hF.2.2.1, hM.2.2.1, hFine.1, hFine.2.1, hMove.1, hMove.2.1,
    ht, hb, hto, hfrom, hPair.2.2.2.2.1, hPair.2.2.2.2.2.1, h.2.1, shift, ?_⟩
  intro κ D G φ hD hG hφ η
  have hBase := mbAffine ray ein aff hom hW hB p hpB C D g G φ hC hD hCg hS hG hφ
  have hη : IsFixedMarkIsometryVia η g G := hBase.2.1
  obtain ⟨f, hf, hfη, uniq⟩ := hBase.2.2.2.1
  obtain ⟨l, hl, hlη⟩ := (aff.2.2.1 Λ _ _ CO D hCO hD g G hre hG).2.1 η hη
  refine ⟨hη, ⟨l, hl, mbJets hlη⟩, ⟨f, hf, hfη, ?_⟩, ?_⟩
  · intro h hh H
    have hH : IsCalibratedAffineComparison C D H :=
      comp Λ _ _ _ C CO D there h hC hCO hD hto hh
    have he : H.base = h.base := by
      change h.base ∘ there.base = h.base
      rw [ht, Function.comp_id]
    have e := uniq H hH
    exact ⟨hH, he, he ▸ e.1, e.2⟩
  · intro r hr R
    have hR : IsCalibratedAffineComparison D C R :=
      comp Λ _ _ _ D CO C r back hD hCO hC hr hfrom
    have he : R.base = r.base := by
      change back.base ∘ r.base = r.base
      rw [hb, Function.id_comp]
    have e := hBase.2.2.2.2 R hR
    rw [he] at e
    exact ⟨hR, he, e⟩


end ProjectiveStep1
end

-- Local proposition from T_9_12_mixed_source_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Theorem 9.12 and J.6. Regenerate the recovered independent family on
one bounded source with its two records. Every admissible request gives
the normal metric and radial frame with joint jets at amplitude one.
On the whole parameter window the two refinements of the generated sky
carry affine comparisons with the original family over the normal chart
composed with the stored evaluation. At every available original root,
in particular at the retained ones, the two chosen beta legs and every
eligible source factorization give realized mixed legs and normalized
squares for this very output. The comparisons here are fibrewise. -/
private def T_9_12_mixed_source_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (src : TracedRootedClockSkySource P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    let pick := tracedRootedSourceSelection src
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β →
    IsGenerationPresentation P ∧
    ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites),
      HasH1FaithfulSeparatedGermAtV3Projective F →
      let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
      let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
        (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ ψ : H1PassiveParameterV1 k × Point → Point),
        IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ Ω ⊆ F.param ∧ 0 < r ∧
        Ω ×ˢ Metric.ball (0 : Point) r ⊆ F.skyParent ∧
        Thm912ParameterTaylorOnV1 Ω Λ ∧
        (∀ i j, Thm912PointTaylorOnV1 Ω r (fun q => G q i j)) ∧
        (∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r,
          (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i ∧ ‖G q i j‖ ≤ B ∧ ‖(G q)⁻¹ i j‖ ≤ B) ∧
        Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E₀ φ ψ ∧
        Thm912ComplexSkyChartsOnV1Projective F Ω r d s w G N E₀ φ ψ ∧
        (∀ p ∈ Ω,
          let Q := O p.1 p.2
          let g : MetricField := fun x => G (p, x)
          CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧
          (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g' →
            Thm912MatrixGermJetsV1 g g') ∧
          ∃ (hQ : IsIndependentOperatorObjectV2 (Λ p) Q) (hg : IsMarkedEinsteinGerm (Λ p) g),
            let M := Can (Λ p) g hg
            Thm912SameCanonicalFieldsV1 M g (fun x => N (p, x)) (fun x => E₀ (p, x))
              (fun x => φ (p, x)) (fun x => ψ (p, x)) ∧
            (∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
              let B := β (Λ p) Q root hQ
              Thm912MatrixGermJetsV1 g B.gE ∧ M = Can (Λ p) B.gE B.hgE) ∧
            (p ∈ K →
              (∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root) ∧
              ∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root →
                thm912RetainedAtV2 P pick Can β (Λ p) Q root hQ g hg)) ∧
        ∃ (e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k)
          (U : Set (H1PassiveParameterV1 k)) (δ ρ : ℝ),
          let a_gen := thm912CommonInputV1 e K U Λ G δ ρ
          let Up := fun p => germPlusRecord (Λ (e p)) (fun x => G (e p, x))
          let Um := fun p => germMinusRecord (Λ (e p)) (fun x => G (e p, x))
          IsOpen U ∧ K ⊆ U ∧ closure U ⊆ Ω ∧ IsCompact (closure U) ∧
          a_gen.retained = e ⁻¹' K ∧ e '' a_gen.retained = K ∧
          IsBoundedGenerationInput a_gen ∧
          IsResidueHoloPlusFamily (k + 1) a_gen.base Up ∧
          IsResidueHoloMinusFamily (k + 1) a_gen.base Um ∧
          IsCechBoundedFamily (k + 1) a_gen.base δ ρ (fun p => (a_gen.input p).1.2.2) ∧
          IsCechBoundedFamily (k + 1) a_gen.base δ ρ (fun p => (a_gen.input p).2.2.2) ∧
          (∀ p ∈ a_gen.base, generationPlus (a_gen.input p) = Up p ∧ generationMinus (a_gen.input p) = Um p ∧
            ∀ z ∈ cechOverlapDomain δ ρ,
              HasSum (fun n => cechNormalTerm 2 (residuePlusArray (Up p)) n z) ((a_gen.input p).1.2.2 z) ∧
              HasSum (fun n => cechNormalTerm (-6) (residueMinusArray (Um p)) n z) ((a_gen.input p).2.2.2 z)) ∧
          ∃ ha : IsGenerationInput a_gen,
            HasSameRootedOriginalUnit P pick a_gen ha ∧
            (∃ u : SameSourceAnalyticRequest P a_gen, Nonempty (SameSourceOverlapRequest u.Tc)) ∧
            ∀ (u : SameSourceAnalyticRequest P a_gen) (v : SameSourceOverlapRequest u.Tc),
              let V := pick.domain a_gen ha u v
              IsOpen V ∧ e ⁻¹' K ⊆ V ∧ V ⊆ a_gen.base ∧
              let W := u.W
              let B := pick.analytic a_gen ha u
              IsCartanGenerationWitness P a_gen W ∧ B.Tc = u.Tc ∧
              (∃ ℓ ℓMax K' Cc, IsUniformAnalyticNormalization P a_gen W B ℓ ℓMax K' Cc) ∧
              let b := min W.radius d
              0 < b ∧ (∀ p ∈ a_gen.base,
                let g : MetricField := fun x => G (e p, x)
                let h : MetricField := fun x => N (e p, x)
                let frame : MetricField := fun x => E₀ (e p, x)
                let f := fun x => φ (e p, x)
                let invChart := fun x => ψ (e p, x)
                EqOn (W.metric p 1) h (Metric.ball 0 b) ∧
                EqOn (W.frame p 1) frame (Metric.ball 0 b) ∧
                Thm912MatrixGermJetsV1 (W.metric p 1) h ∧
                Thm912MatrixGermJetsV1 (W.frame p 1) frame ∧
                IsFixedMarkIsometryVia f (W.metric p 1) g ∧
                IsFixedMarkIsometryVia invChart g (W.metric p 1) ∧
                (∀ η, IsFixedMarkIsometryVia η (W.metric p 1) g → Thm912MarkedGermJetsV1 η f) ∧
                (∀ ξ, IsFixedMarkIsometryVia ξ g (W.metric p 1) → Thm912MarkedGermJetsV1 ξ invChart) ∧
                ∀ x ∈ Metric.ball (0 : Point) b, ∀ i j n,
                  h5JetEq n (p, x) (fun z => W.metric z.1 1 z.2 i j)
                    (fun z => N (e z.1, z.2) i j) ∧
                  h5JetEq n (p, x) (fun z => W.frame z.1 1 z.2 i j)
                    (fun z => E₀ (e z.1, z.2) i j)) ∧
              ∀ p, ∀ hp : p ∈ V,
                let out := pick.operator a_gen ha u v p hp
                let q := e p
                let Λ₀ := Λ q
                let Q := O q.1 q.2
                let D₀ := opToCalibratedAffine Q
                let G₀ : MetricField := fun x => G (q, x)
                let φ₀ := fun x => φ (q, x)
                let CO := opToCalibratedAffine out.tuple
                let S := B.ray p 1
                let Y := B.Y p 1
                p ∈ B.nearby ∧ q ∈ Ω ∧ a_gen.label p = Λ₀ ∧
                IsCalibratedAffineObject Λ₀ D₀ ∧ h4IsDarbouxCalibratedAffine D₀ ∧
                CalibratedAffineRecovers D₀ G₀ ∧ IsCalibratedAffineObject Λ₀ CO ∧
                ∃ (hQ : IsIndependentOperatorObjectV2 Λ₀ Q) (hG : IsMarkedEinsteinGerm Λ₀ G₀)
                  (hInd : IsIndependentOperatorObjectV2 Λ₀ out.tuple)
                  (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
                  (∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root) ∧
                  thm912AlphaAtV2 Can β Λ₀ out hInd root G₀ hG ∧
                  (∀ root' : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0,
                    (∃ hk : root'.keep = sameSourceKeep out.tuple, hk ▸ root'.atlas = out.root) →
                    root' = root) ∧
                  (q ∈ K → ∃ R : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (q, 0) R) ∧
                  (∃ (C : CalibratedAffineTuple K5Chart) (g : MetricField)
                    (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
                    (ref' : Fin out.n → Fin n)
                    (to₁ : CalibratedAffineHom K5Chart (Fin n)) (from₁ : CalibratedAffineHom (Fin n) K5Chart)
                    (to₂ : CalibratedAffineHom (Fin n) (Fin out.n))
                    (from₂ : CalibratedAffineHom (Fin out.n) (Fin n)),
                    let there := h4CompAffHom C' to₁ to₂
                    let back := h4CompAffHom C' from₂ from₁
                    IsCalibratedAffineObject Λ₀ C ∧ IsCalibratedAffineObject Λ₀ C' ∧
                    IsMarkedEinsteinGerm Λ₀ g ∧
                    CalibratedAffineRecovers C g ∧ RayRecoversT S g ∧ CalibratedAffineRecovers CO g ∧
                    HasH5StoredSkyRestriction C S ∧
                    (∀ i, C.U i ⊆ B.D.chart i) ∧ (∀ i j, C.O i j ⊆ S.2.1 i j) ∧
                    (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint Y i j z ∧
                      C.c i j z = Y (.multiplier i j false) z) ∧
                    C.e0 = 1 ∧ C.beta0 = 1 ∧
                    h4IsCalibratedAffineFiniteRefinement C C' ref ∧
                    h4IsCalibratedAffineFiniteRefinement C' CO ref' ∧
                    IsCalibratedAffineComparison C C' to₁ ∧ IsCalibratedAffineComparison C' C from₁ ∧
                    IsCalibratedAffineComparison C' CO to₂ ∧ IsCalibratedAffineComparison CO C' from₂ ∧
                    there.base = id ∧ back.base = id ∧
                    IsCalibratedAffineComparison C CO there ∧ IsCalibratedAffineComparison CO C back ∧
                    CalibratedAffineComparisonGermEq C C (h4CompAffHom CO there back) (idCalibratedAffineHom C) ∧
                    CalibratedAffineComparisonGermEq CO CO (h4CompAffHom C back there) (idCalibratedAffineHom CO) ∧
                    h4IsDarbouxCalibratedAffine C ∧
                    (∀ i j, ∀ z ∈ C.O i j, C.a i j z = h1StoredAffineShiftV1 Y i j z) ∧
                    let η := φ₀ ∘ storedEval Y true
                    IsFixedMarkIsometryVia η g G₀ ∧
                    (∃ h : CalibratedAffineHom (Fin out.n) ι, IsCalibratedAffineComparison CO D₀ h ∧
                      Thm912MarkedGermJetsV1 h.base η) ∧
                    (∃ f : CalibratedAffineHom K5Chart ι, IsCalibratedAffineComparison C D₀ f ∧
                      Thm912MarkedGermJetsV1 f.base η ∧
                      ∀ h : CalibratedAffineHom (Fin out.n) ι, IsCalibratedAffineComparison CO D₀ h →
                        let H := h4CompAffHom CO there h
                        IsCalibratedAffineComparison C D₀ H ∧ H.base = h.base ∧
                        Thm912MarkedGermJetsV1 h.base η ∧ CalibratedAffineComparisonGermEq C D₀ H f) ∧
                    (∀ r : CalibratedAffineHom ι (Fin out.n), IsCalibratedAffineComparison D₀ CO r →
                      let R := h4CompAffHom CO r back
                      IsCalibratedAffineComparison D₀ C R ∧ R.base = r.base ∧
                      Thm912MarkedGermJetsV1 (r.base ∘ η) id ∧ Thm912MarkedGermJetsV1 (η ∘ r.base) id)) ∧
                  ∀ R : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                    let O := out.tuple
                    let B := β Λ₀ Q R hQ
                    let A := β Λ₀ O root hInd
                    let M := Can Λ₀ B.gE B.hgE
                    let N := Can Λ₀ G₀ hG
                    let D := Can Λ₀ A.gE A.hgE
                    ∃ hM : M = N,
                    let b := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => CalibratedAffineHom ι (Fin X.n_can)) B.data.h_beta hM
                    let bi := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => CalibratedAffineHom (Fin X.n_can) ι) B.data.h_betaInv hM
                    let Lb := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => J6eFixedMarkLegData Λ₀ Q X.Q_can) B.data.betaLeg hM
                    let C := opToCalibratedAffine O
                    let CQ := opToCalibratedAffine Q
                    let CN := opToCalibratedAffine N.Q_can
                    let CD := opToCalibratedAffine D.Q_can
                    let eligible := fun (η : MPt → MPt)
                        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
                        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
                        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
                        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
                        (E : J6eFixedMarkLegData Λ₀ D.Q_can N.Q_can)
                        (L : J6eFixedMarkLegData Λ₀ O N.Q_can)
                        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
                      IsFixedMarkIsometryVia η A.gE G₀ ∧
                      IsCalibratedAffineComparison CD CN e ∧ IsCalibratedAffineComparison CN CD ei ∧
                      e.base =ᶠ[𝓝 (0 : MPt)] η ∧
                      a = h4CompAffHom CD A.data.h_beta e ∧
                      IsCalibratedAffineComparison C CN a ∧ IsCalibratedAffineComparison CN C ai ∧
                      a.base =ᶠ[𝓝 (0 : MPt)] η ∧
                      IsValidJ6eFixedMarkLegData Λ₀ D.Q_can N.Q_can e ei (D.oldQ_can 0 r) (N.oldQ_can 0 s) E ∧
                      IsValidJ6eFixedMarkLegData Λ₀ O N.Q_can a ai root (N.oldQ_can 0 s) L ∧
                      J6eFixedMarkLegComp Λ₀ O D.Q_can N.Q_can root (N.oldQ_can 0 s) A.data.betaLeg E L
                    let mixed := fun (η : MPt → MPt)
                        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
                        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
                        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
                        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
                        (E : J6eFixedMarkLegData Λ₀ D.Q_can N.Q_can)
                        (L : J6eFixedMarkLegData Λ₀ O N.Q_can)
                        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
                      let h := h4CompAffHom CN a bi
                      let g := h4CompAffHom CN b ai
                      let X := N.oldQ_can 0 s
                      let Y := D.oldQ_can 0 r
                      IsValidJ6eFixedMarkLegData Λ₀ Q N.Q_can b bi R X Lb ∧
                      Thm912RealizedLegAtV1 Λ₀ Q N.Q_can b bi R X Lb ∧
                      Thm912RealizedLegAtV1 Λ₀ O D.Q_can A.data.h_beta A.data.h_betaInv root Y A.data.betaLeg ∧
                      Thm912RealizedLegAtV1 Λ₀ D.Q_can N.Q_can e ei Y X E ∧
                      Thm912RealizedLegAtV1 Λ₀ O N.Q_can a ai root X L ∧
                      IsCalibratedAffineComparison C CQ h ∧ IsCalibratedAffineComparison CQ C g ∧
                      h.base = a.base ∧ g.base = ai.base ∧
                      h.base =ᶠ[𝓝 (0 : MPt)] η ∧ g.base =ᶠ[𝓝 (0 : MPt)] ei.base ∧
                      (g.base ∘ η) =ᶠ[𝓝 (0 : MPt)] id ∧ (η ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                      (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                      ∃ U : J6eFixedMarkLegData Λ₀ O Q,
                        IsValidJ6eFixedMarkLegData Λ₀ O Q h g root R U ∧
                        IsValidJ6eFixedMarkLegData Λ₀ Q O g h R root U.symm ∧
                        Thm912RealizedLegAtV1 Λ₀ O Q h g root R U ∧
                        J6eFixedMarkLegComp Λ₀ O N.Q_can Q root R L Lb.symm U ∧
                        J6eFixedMarkLegComp Λ₀ Q N.Q_can O R root Lb L.symm U.symm ∧
                        J6eFixedMarkLegComp Λ₀ O Q N.Q_can root X U Lb L ∧
                        J6eFixedMarkLegComp Λ₀ Q O N.Q_can R X U.symm L Lb ∧
                        J6eFixedMarkLegSquare Λ₀ O Q D.Q_can N.Q_can root X U E A.data.betaLeg Lb ∧
                        J6eFixedMarkLegSquare Λ₀ Q O N.Q_can D.Q_can R Y U.symm E.symm Lb A.data.betaLeg
                    (∀ η e ei a ai E L r s, eligible η e ei a ai E L r s → mixed η e ei a ai E L r s) ∧
                    ∃ η e ei a ai E L r s, eligible η e ei a ai E L r s ∧ mixed η e ei a ai E L r s
end

-- Proof adapted from S_9_12_mixed_source_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace ProjectiveStep2

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Use the full parameter chart from the common regeneration. Apply the
normal comparison before restricting to the overlap window, then compare
the actual output first over every parameter and finally at each root. -/
private theorem S_9_12_mixed_source_v1_projective_v1_v1 (normal : T_9_12_mixed_normal_window_v1)
    (base : T_9_12_mixed_base_v1_projective_v1) (leg : T_9_12_mixed_leg_v1_projective_v1) :
    T_9_12_mixed_source_v1_projective_v1 := by
  intro P src Can β pick hv
  refine ⟨hv.1.1.1, ?_⟩
  intro k ι V₁ E U₁ C₁ α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F hsep K Λ
  have h := hv.2.2.2.2.2.2.2.2.2.2.2.2 F
  obtain ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, win⟩ := h.2.2
  have bounds := win.2.2.2.2.2.2
  have geom := bounds.2.2.2
  have recover := geom.2.2.2
  refine ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, win.1, win.2.1, win.2.2.1,
    win.2.2.2.1, win.2.2.2.2.1, win.2.2.2.2.2.1, bounds.1, bounds.2.1,
    bounds.2.2.1, geom.1, geom.2.2.1 hsep, recover, ?_⟩
  obtain ⟨e, U, δ, ρ, common⟩ := geom.2.1
  refine ⟨e, U, δ, ρ, ?_⟩
  intro a_gen Up Um
  have families := common.2.2.2.2.2.2
  have records := families.2.2.2.2.2
  obtain ⟨ha, unit⟩ := records.2
  refine ⟨common.1, common.2.1, common.2.2.1, common.2.2.2.1, common.2.2.2.2.1,
    common.2.2.2.2.2.1, families.1, families.2.1, families.2.2.1, families.2.2.2.1,
    families.2.2.2.2.1, records.1, ha, unit.1, unit.2.1, ?_⟩
  intro u v V
  have dom := unit.2.2 u v
  refine ⟨dom.1, dom.2.1, dom.2.2.1, ?_⟩
  intro W B
  obtain ⟨_, ℓ, ℓMax, K', Cc, spec⟩ := tracedRootedSourceNormalizationSpec src a_gen ha u
  have hW : IsCartanGenerationWitness P a_gen W := spec.1
  have hΩ (p) (hp : p ∈ a_gen.base) : e p ∈ Ω := common.2.2.1 (subset_closure hp)
  have ein (q) (hq : q ∈ Ω) : IsMarkedEinsteinGerm (Λ q) (fun x => G (q, x)) :=
    (recover q hq).2.2.choose_spec.choose
  have eqs := normal (fun p => e p) ha hW geom.1 ein
    (fun p _ => e.toContinuousLinearMap.analyticAt p)
    (fun p hp => ⟨hΩ p hp, rfl, (records.1 p hp).1, (records.1 p hp).2.1⟩)
  refine ⟨hW, spec.2.2.1, ⟨ℓ, ℓMax, K', Cc, spec.2.2.2.1⟩, ?_⟩
  intro b
  refine ⟨eqs.1, eqs.2, ?_⟩
  intro p hp out q Λ₀ Q D₀ G₀ φ₀ CO S Y
  have hp' : p ∈ a_gen.base := dom.2.2.1 hp
  have hq : q ∈ Ω := hΩ p hp'
  have original := recover q hq
  obtain ⟨hQ, hG, can⟩ := original.2.2
  have hD : IsCalibratedAffineObject Λ₀ D₀ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDar : h4IsDarbouxCalibratedAffine D₀ := hQ.2.2.2.1
  obtain ⟨_, hInd, root, pin⟩ := dom.2.2.2 p hp
  have packet := base.2 src a_gen ha u v p hp
  refine ⟨packet.1, hq, rfl, hD, hDar, original.1, packet.2.2.1, hQ, hG, hInd, root,
    pin.1, pin.2.1, pin.2.2, fun hK => (can.2.2 hK).1, ?_, ?_⟩
  · obtain ⟨C, g, n, C', ref, ref', to₁, from₁, to₂, from₂, sky⟩ := packet.2.2.2
    have atlas := sky.2.2.2.2.2.2
    have fine := atlas.2.2.2.2.2.2
    have edges := fine.2.2.2.2.2.2
    have pairs := edges.2.2.2.2.2.2
    have hφ : IsFixedMarkIsometryVia φ₀ (W.metric p 1) G₀ := (eqs.2 p hp').2.2.2.2.1
    refine ⟨C, g, n, C', ref, ref', to₁, from₁, to₂, from₂, ?_⟩
    intro there back
    exact ⟨sky.1, sky.2.1, sky.2.2.1, sky.2.2.2.1, sky.2.2.2.2.1, sky.2.2.2.2.2.1,
      atlas.1, atlas.2.1, atlas.2.2.1, atlas.2.2.2.1, atlas.2.2.2.2.1, atlas.2.2.2.2.2.1,
      fine.1, fine.2.1, fine.2.2.1, fine.2.2.2.1, fine.2.2.2.2.1, fine.2.2.2.2.2.1,
      edges.1, edges.2.1, edges.2.2.1, edges.2.2.2.1, edges.2.2.2.2.1, edges.2.2.2.2.2.1,
      pairs.1, pairs.2.1, pairs.2.2 D₀ G₀ φ₀ hD original.1 hφ⟩
  · intro R
    exact leg Can β hv.2.2.1 Λ₀ Q R hQ out root hInd G₀ hG (can.2.1 R).1.1 pin.2.1


end ProjectiveStep2
end

-- Proof adapted from S_9_12_mixed_family_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
namespace ProjectiveStep3

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Read the normal comparison and the stored affine comparison from
the same regeneration, using the inverse parameter chart only to
recover the given source point. Use its own normalization and
overlap window to cover every retained parameter and angle. -/
private theorem S_9_12_mixed_family_v1_projective_v1_v1 (source : T_9_12_mixed_source_v1_projective_v1)
    (cover : T_9_12_mixed_cover_v1_projective_v1) :
    T_9_12_mixed_family_v1_projective_v1 := by
  intro P src Can β pick hv
  have original := source P src Can β hv
  refine ⟨original.1, ?_⟩
  intro k ι V₁ E U₁ C₁ α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F hsep K Λ
  obtain ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, win⟩ := original.2 F hsep
  have bounds := win.2.2.2.2.2.2
  have geom := bounds.2.2.2
  refine ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, win.1, win.2.1, win.2.2.1,
    win.2.2.2.1, win.2.2.2.2.1, win.2.2.2.2.2.1, bounds.1, bounds.2.1,
    bounds.2.2.1, geom.1, geom.2.1, geom.2.2.1, ?_⟩
  obtain ⟨e, U, δ, ρ, common⟩ := geom.2.2.2
  refine ⟨e, U, δ, ρ, ?_⟩
  intro a_gen Up Um
  have families := common.2.2.2.2.2.2
  have records := families.2.2.2.2.2
  obtain ⟨ha, unit⟩ := records.2
  refine ⟨common.1, common.2.1, common.2.2.1, common.2.2.2.1, common.2.2.2.2.1,
    common.2.2.2.2.2.1, families.1, families.2.1, families.2.2.1, families.2.2.2.1,
    families.2.2.2.2.1, records.1, ha, unit.1, unit.2.1, ?_⟩
  intro u v V
  have dom := unit.2.2 u v
  refine ⟨dom.1, dom.2.1, dom.2.2.1, ?_⟩
  intro W B
  have gen := dom.2.2.2
  refine ⟨gen.1, gen.2.1, gen.2.2.1, ?_, gen.2.2.2⟩
  intro Param Q J₀ p D₀ S Y E₁ φ₀ agrees ready₀ domain
  have ready : ∀ t ∈ domain, ready₀ (e t) := by
    intro t ht
    have hsym : p (e t) = t := e.symm_apply_apply t
    simp only [ready₀, agrees, S, E₁, Y, hsym]
    have normal := gen.2.2.2.2.1 t (dom.2.2.1 ht)
    have point := gen.2.2.2.2.2 t ht
    have object := point.2.2.2.1
    obtain ⟨_, _, _, _, roots⟩ := point.2.2.2.2.2.2.2
    obtain ⟨C, _, _, _, _, _, _, _, _, _, sky⟩ := roots.2.2.2.2.1
    have atlas := sky.2.2.2.2.2.2
    have fine := atlas.2.2.2.2.2.2
    have edges := fine.2.2.2.2.2.2
    have affine := edges.2.2.2.2.2.2.2.2
    obtain ⟨f, hf, fj, _⟩ := affine.2.2.1
    exact ⟨point.1, object.1, point.2.2.2.2.1, object.2.2.2.2.1,
      normal.2.2.2.2.1, normal.2.2.2.1.1, C, f, sky.1, atlas.2.2.1, atlas.1, hf, fj.1⟩
  obtain ⟨ℓ, ℓMax, K', Cc, norm⟩ := gen.2.2.1
  exact ⟨ready, cover F hsep geom.2.1 e ha original.1 u.witness gen.1 norm
    domain dom.1 dom.2.1 ready⟩


end ProjectiveStep3
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_mixed_family_v1_projective_v1_v1
    (arg0 : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (arg1 : T_j_6e_h2a2_fixed_mark_leg_v1)
    (arg2 : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    (arg3 : T_9_12_realized_leg_at_v1)
    (arg4 : T_4_3_ray_comparison_induced_isometry)
    (arg5 : T_5_7_d78_schwarzian_ricci_einstein_v1)
    (arg6 : T_5_7_affine_recognition_v1)
    (arg7 : T_8_3_general_germ_physical_hom_v1)
    (arg8 : T_9_12_mixed_normal_window_v1)
    (arg9 : T_9_12_mixed_cover_v1_projective_v1) :
    T_9_12_mixed_family_v1_projective_v1 := by
  have aux0 : T_9_12_mixed_leg_v1_projective_v1 := @ProjectiveStep0.S_9_12_mixed_leg_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  have aux1 : T_9_12_mixed_base_v1_projective_v1 := @ProjectiveStep1.S_9_12_mixed_base_v1_projective_v1_v1 (@arg4) (@arg5) (@arg6) (@arg7) (@arg0)
  have aux2 : T_9_12_mixed_source_v1_projective_v1 := @ProjectiveStep2.S_9_12_mixed_source_v1_projective_v1_v1 (@arg8) (@aux1) (@aux0)
  exact @ProjectiveStep3.S_9_12_mixed_family_v1_projective_v1_v1 (@aux2) (@arg9)

end ProjectiveTwistorEinsteinGerms.Cards
end
