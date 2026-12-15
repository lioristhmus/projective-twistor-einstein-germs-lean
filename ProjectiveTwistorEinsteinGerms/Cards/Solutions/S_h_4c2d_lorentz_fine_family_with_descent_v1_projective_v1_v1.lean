module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_compact_fine_cover_gluing_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_independent_fine_real_descent_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_lorentz_original_fine_lifts_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- H.1, H.4, G.5 and J.7. From separation at the retained incidences
and either form of compatibility, fix the cone frame, recovered metric,
normal family and duality transport before choosing the precision. For
every positive precision the paired lift covers the whole retained set.
In the real case the complex neighborhood is derived, and the real
analytic assertions hold on the very same charts. -/
private def T_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F →
    (∀ (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
      ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        ∀ ε : ℝ, 0 < ε →
          ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
            (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
            (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
            (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
            (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
            IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
              ε M paramSwap Ω n A W_gl P_gl) ∧
    ∀ (realBase realRetained : Set (Fin k → ℝ)),
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R := h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∃ Ω₀ : Set (H1PassiveParameterV1 k), IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
        ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
          (r_G ρ_N r_N K_N Tm_N : ℝ)
          (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
          (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
          (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
          (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
          ∀ ε : ℝ, 0 < ε →
            ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
              (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
              IsH4OriginalFineLiftV1Projective F K_R Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
                ε M paramSwap Ω n A W_gl P_gl ∧
              IsH4OriginalFineRealCompatV1Projective D L realBase realRetained Rrad ρ_N r_N K_N Tm_N
                gN F_N γ_N P_LT M paramSwap Ω n A
end

-- Proof adapted from S_h_4c2d_lorentz_original_fine_lifts_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem fineLiftConjConj {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (funext fun i => star_star (p.1 i)) (star_star p.2)

set_option maxHeartbeats 1200000 in
private theorem S_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1_v1
    (hFull : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (hGerm : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1)
    (h31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1)
    (hProd : T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1)
    (h34 : T_h_4c2d_lorentz_family_compact_fine_cover_gluing_v1_projective_v1)
    (h35 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1) :
    T_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F hSep
  -- Only the separated representative and its literal graph condition
  -- are used here. The two existential lifts of hFull are not reused.
  obtain ⟨r, q, _, _, hr, _, _, _, hLit, W, hWo, keep, hT, H, _, _, _, _, _, _, _, hB2, _⟩ :=
    hFull F hSep
  obtain ⟨r', _, hr', hOpen⟩ := hGerm F H.sky F.param F.param_open (Set.Subset.refl _)
  have he : r' = r := by
    apply Setoid.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    exact (hr' i j x y).trans (hr i j x y).symm
  subst r'
  have hAt (p : H1PassiveParameterV1 k) (hp : p ∈ F.param) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset hp)).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  -- Keep the exact old label, including angles outside the closed bidisk.
  have hKeep (p : H1PassiveParameterV1 k) (hp : p ∈ F.param)
      (hCore : (p, (0 : MPt)) ∈ F.base.pointCore) (i : ι) (b c : Bool) (z : ℂ × ℂ) :
      let P := O p.1 p.2
      let t := P.Q 0 b c z
      AtlasInChart P.OY t i →
      (p,atlasCoord P.phiY t i) ∈ h4c2dActualGermCapV1 O F.param r W i := by
    intro P t hi
    let u : ↥(h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)) :=
      ⟨((p,(0 : MPt)),b,c,z), Or.inl hCore⟩
    obtain ⟨ht,heq⟩ := hLit u
    have hy : atlasCoord P.phiY t i ∈ P.UY i :=
      ((hAt p hp).2.1 i t.1).2 ((hAt p hp).2.2.2.2.1 t.1 i hi)
    let x : ↥(h4c2dActualGermChartV1 O F.param i) := ⟨(p,atlasCoord P.phiY t i),hp,hy⟩
    have hq : q u = h4c2dGermQuotientChartV1 r i x :=
      heq.trans (Quotient.sound ((hr t.1 i ⟨(p,t.2),ht⟩ x).mpr ⟨rfl,hi,rfl⟩))
    refine ⟨x.property,?_⟩
    exact hq ▸ keep u
  -- At any retained labelled center the old coordinates therefore lie in
  -- the two caps where hFull supplies B2, even for sequences outside them.
  have hLabel (i : ι) (p : H1PassiveParameterV1 k) (hp : p ∈ F.param) (v : H3ModQ)
      (hv : ((p, (0 : MPt)), v) ∈ F.base.labelledCore i) :
      let P := O p.1 p.2
      let σ := P.modPatch i
      (p,atlasCoord P.phiY (P.Q 0 σ.1 σ.2 (v 0,v 1)) i) ∈
        h4c2dActualGermCapV1 O F.param r W i := by
    intro P σ
    obtain ⟨hc,hm⟩ := F.base.labelledCore_actual i _ hv
    exact hKeep p hp hc i σ.1 σ.2 (v 0,v 1)
      (((F.base.locally_standard (p,0) (F.base.pointCore_subset hc)).2.1 i
        (v 0,v 1) 1).mp hm).2
  obtain ⟨hUpgrade, h31b, _⟩ := h31
  obtain ⟨_, h35b, h35c, h35d, hReal⟩ := h35
  have hPair : ∀ (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
      ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        ∀ ε : ℝ, 0 < ε →
          ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
            (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
            (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
            (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
            (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
            IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
              ε M paramSwap Ω n A W_gl P_gl := by
    intro K Ω₀ hP
    obtain ⟨hKc, hKne, hKRet, hKsym, hΩ₀o, hKΩ₀, hΩF, _, hΩL⟩ := id hP
    -- Restrict the same quotient. The restricted caps are exactly the
    -- parameter preimage intersected with the caps used above.
    let B := fun i => ↥(h4c2dActualGermChartV1 O Ω₀ i)
    let read : Sigma B → Quotient r := fun x =>
      h4c2dGermQuotientChartV1 r x.1 ⟨x.2.val, hΩF x.2.property.1, x.2.property.2⟩
    let r₀ := Setoid.ker read
    let incl : Quotient r₀ → Quotient r := Quotient.lift read (fun _ _ h => h)
    let W₀ := incl ⁻¹' W
    have hCut (i : ι) (x : H1PassiveParameterV1 k × P9Pt) :
        x ∈ h4c2dActualGermCapV1 O Ω₀ r₀ W₀ i ↔
        x.1 ∈ Ω₀ ∧ x ∈ h4c2dActualGermCapV1 O F.param r W i := by
      constructor
      · rintro ⟨hx,hxW⟩
        exact ⟨hx.1, ⟨hΩF hx.1,hx.2⟩,hxW⟩
      · rintro ⟨hp,hx,hxW⟩
        exact ⟨⟨hp,hx.2⟩,hxW⟩
    have hCapOpen (i : ι) : IsOpen (h4c2dActualGermCapV1 O Ω₀ r₀ W₀ i) := by
      have hEq : h4c2dActualGermCapV1 O Ω₀ r₀ W₀ i =
          (Prod.fst ⁻¹' Ω₀) ∩ h4c2dActualGermCapV1 O F.param r W i := Set.ext (hCut i)
      rw [hEq]
      exact (hΩ₀o.preimage continuous_fst).inter (((hOpen W hWo hT).1 i).1)
    have hReadCap (p : H1PassiveParameterV1 k) (hp : p ∈ F.param)
        (hCore : (p, (0 : MPt)) ∈ F.base.pointCore) (i : ι) (y : P9Pt)
        (hy : ∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i,y) ((O p.1 p.2).Q 0 b c w)) :
        (p,y) ∈ h4c2dActualGermCapV1 O F.param r W i := by
      obtain ⟨b, c, w, hy⟩ := hy
      let P := O p.1 p.2
      let q₀ := P.Q 0 b c w
      have hStep : P.phiY i q₀.1 y = q₀.2 := hy.2
      have hIn : AtlasInChart P.OY q₀ i := by
        change q₀.2 ∈ P.OY q₀.1 i
        rw [← hStep]
        exact (hAt p hp).2.2.2.2.1 i q₀.1 hy.1
      have hRead : atlasCoord P.phiY q₀ i = y := by
        change P.phiY q₀.1 i q₀.2 = y
        rw [← hStep]
        exact (hAt p hp).2.2.2.2.2.1 i q₀.1 y hy.1
      have h := hKeep p hp hCore i b c w hIn
      change (p,atlasCoord P.phiY q₀ i) ∈ _ at h
      rwa [hRead] at h
    have hCentral (p₀ : H1PassiveParameterV1 k) (hp₀ : p₀ ∈ K)
        (p : H1PassiveParameterV1 k) (hp : p = p₀ ∨ p = h4ConjParamV1 p₀) :
        p ∈ F.param ∧ (p, (0 : MPt)) ∈ F.base.pointCore := by
      have hpK : p ∈ K := by
        rcases hp with h | h
        · rw [h]; exact hp₀
        · rw [h]; exact hKsym p₀ hp₀
      exact ⟨hΩF (hKΩ₀ hpK), F.base.pointCore_center p (hKRet hpK)⟩
    have hLsym : ∀ p ∈ Ω₀,
        L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
      fun p hp => (hΩL p hp).1
    -- The entire normalization and ray transport precede the precision.
    obtain ⟨f₁, Ω_c, r_G, ρ_in, B_N, G, gN, φ_exp, ψ_exp, hS₁o, hcore, hflat, hroot,
      hΩco, hKΩc, hΩcΩ, _, hΩcsym, hrG, hρ, hBN, hLan, hGan, _, hGp, hgNan, hgNb, hφan, hψan,
      hNp, h2c⟩ := h31b F K Ω₀ hP
        (fun p₀ hp₀ p hp i j y z hy hz ⟨ps, ys, hSeq, hpt, hyt, hzt⟩ =>
          let hc := hCentral p₀ hp₀ p hp
          hB2 i j p y z (hReadCap p hc.1 hc.2 i y hy) (hReadCap p hc.1 hc.2 j z hz)
            ⟨ps, ys, fun m => ⟨hΩF (hSeq m).1, (hSeq m).2⟩, hpt, hyt, hzt⟩)
    obtain ⟨Ω₁, ρ_N, r_N, K_N, Tm_N, F_N, γ_N, P_LT, hΩ₁o, hKΩ₁, hΩ₁Ωc, _, _, hΩ₁sym, _,
      hdual⟩ := h35b L K Ω_c r_G ρ_in B_N G gN φ_exp ψ_exp hKc hKsym hΩco hKΩc hΩcsym
        hrG hρ hBN hLan (fun p hp => hLsym p (hΩcΩ hp)) hgNan hgNb hφan hψan
        (fun p hp => by
          obtain ⟨h0, hNE, hEG, _, _, _, _, hiφ, hiψ, hψφ, hφψ, hσ⟩ := hNp p hp
          exact ⟨h0, hNE, hEG, hiφ, hiψ, hψφ, hφψ, hσ⟩)
    have hΩ₁Ω : Ω₁ ⊆ Ω₀ := Set.Subset.trans hΩ₁Ωc hΩcΩ
    have hΩ₁F : Ω₁ ⊆ F.param := Set.Subset.trans hΩ₁Ω hΩF
    have hprod := hProd F K Ω₀ Ω_c Ω₁ f₁ φ_exp ψ_exp hP r₀ W₀ hCapOpen
      (fun p hp hc i b c z hi => (hCut i _).mpr ⟨hp,hKeep p (hΩF hp) hc i b c z hi⟩)
      (fun i j p _ y hy z hz ⟨ps, ys, hSeq, hpt, hyt, hzt⟩ =>
        hB2 i j p y z ((hCut i _).mp hy).2 ((hCut j _).mp hz).2
          ⟨ps, ys, fun m => ⟨hΩF (hSeq m).1, (hSeq m).2⟩, hpt, hyt, hzt⟩)
      hflat hroot hΩco hΩcΩ hΩcsym h2c hΩ₁o hKΩ₁ hΩ₁Ωc hΩ₁sym
    refine ⟨f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT, ?_⟩
    intro ε hε
    obtain ⟨M, paramSwap, Ω, n, A, W_gl, P_gl, hFine, hCorePairs, hn, hcovo, hKcov, hcovΩ₁,
      hpair, hchart, hglue, hW3, hcoc, hgev⟩ :=
      h34 F K Ω₁ f₁ φ_exp ψ_exp hKc hKne hKsym hΩ₁o hKΩ₁ hΩ₁F hΩ₁sym
        (fun i j p v₁ v₂ hp hv₁ hv₂ ⟨ps, ys, hSeq, hpt, hyt, hzt⟩ =>
          hB2 i j p _ _ (hLabel i p (hΩ₁F hp) v₁ hv₁) (hLabel j p (hΩ₁F hp) v₂ hv₂)
            ⟨ps, ys, fun m => ⟨hΩ₁F (hSeq m).1, (hSeq m).2⟩, hpt, hyt, hzt⟩)
        hprod ε hε
    have hcovΩc : (⋃ m : Fin M, Ω m) ⊆ Ω_c := Set.Subset.trans hcovΩ₁ hΩ₁Ωc
    have hcovsym : ∀ p ∈ (⋃ m : Fin M, Ω m), h4ConjParamV1 p ∈ (⋃ m : Fin M, Ω m) := by
      intro p hp
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
      refine Set.mem_iUnion.mpr ⟨paramSwap m, ?_⟩
      rw [(hpair m).2.2.1]
      show h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω m
      rw [fineLiftConjConj]
      exact hm
    have hdual' := h35c L Ω₁ (⋃ m : Fin M, Ω m) r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N
      P_LT hcovo hcovΩ₁ hcovsym hdual
    have hjets := h35d F f₁ M paramSwap Ω (fun m => (A m).ρ_base) n
      (fun m => (A m).ref) (fun m => (A m).chartSwap) (fun m => (A m).R)
      (fun m => (A m).h_to) (fun m => (A m).h_from) (fun m => (A m).J_aff_orig)
      (fun m => (A m).J_aff) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
      (fun m => (A m).U_ov) (fun m => (A m).JOp) (fun m => (A m).TOp)
      (fun m => (A m).ZOp) (fun m => (A m).jMod) (fun m => (A m).comp)
      (fun m => (A m).V_mod) (fun m => (A m).V_mid) (fun m => (A m).V_sq)
      (fun m => (A m).q0) (fun m => (A m).rZ) (fun m => (A m).rTh)
      (fun m => (A m).phi_st) (fun m => (A m).straight) (fun m => (A m).iso)
      (fun m => (A m).isoInv) (fun m => (A m).τ_J)
      r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
      (fun m => (hchart m).1)
      (fun m p hp => hLsym p (hΩ₁Ω ((hpair m).2.1 hp))) hdual'
    -- Change only the outer parameter parent of each side. The actual
    -- windows, cores, charts and their conjugates are unchanged.
    refine ⟨M, paramSwap, Ω, n, A, W_gl, P_gl, ?_, hCorePairs, hn,
      hS₁o, hcore, hflat, hroot, hcovo, hKcov, Set.Subset.trans hcovΩ₁ hΩ₁Ω,
      fun m => ⟨(hpair m).1, Set.Subset.trans (hpair m).2.1 hΩ₁Ω, (hpair m).2.2.1,
        (hpair m).2.2.2⟩,
      fun j l => (hGan j l).mono (Set.prod_mono hcovΩc (Set.Subset.refl _)),
      fun p hp => hGp p (hcovΩc hp),
      fun m => ⟨(hchart m).1, (hchart m).2.1⟩,
      hglue, hW3, hcoc, hgev, hdual', hjets⟩
    intro m
    obtain ⟨hc, hA, hB⟩ := hFine m
    exact ⟨hc, ⟨hA.1, Set.Subset.trans hA.2.1 hΩ₁F, hA.2.2⟩,
      ⟨hB.1, Set.Subset.trans hB.2.1 hΩ₁F, hB.2.2⟩⟩
  refine ⟨hPair, ?_⟩
  intro realBase realRetained hR K_R
  obtain ⟨Ω₀, hP⟩ := hUpgrade F realBase realRetained hR
  obtain ⟨f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT, hAll⟩ :=
    hPair K_R Ω₀ hP
  refine ⟨Ω₀, hP, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT, ?_⟩
  intro ε hε
  obtain ⟨M, paramSwap, Ω, n, A, W_gl, P_gl, hFine⟩ := hAll ε hε
  refine ⟨M, paramSwap, Ω, n, A, W_gl, P_gl, hFine, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hΩL⟩ := hP
  obtain ⟨_, _, _, _, _, hKcov, _, hpair, _, _, hchart, _, _, _, _, hdual, _⟩ := hFine.2.2.2
  exact hReal F realBase realRetained f₁ M paramSwap Ω (fun m => (A m).ρ_base) n
    (fun m => (A m).ref) (fun m => (A m).chartSwap) (fun m => (A m).R)
    (fun m => (A m).h_to) (fun m => (A m).h_from) (fun m => (A m).J_aff_orig)
    (fun m => (A m).J_aff) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
    (fun m => (A m).U_ov) (fun m => (A m).JOp) (fun m => (A m).TOp)
    (fun m => (A m).ZOp) (fun m => (A m).jMod) (fun m => (A m).comp)
    (fun m => (A m).V_mod) (fun m => (A m).V_mid) (fun m => (A m).V_sq)
    (fun m => (A m).q0) (fun m => (A m).rZ) (fun m => (A m).rTh)
    (fun m => (A m).phi_st) (fun m => (A m).straight) (fun m => (A m).iso)
    (fun m => (A m).isoInv) (fun m => (A m).τ_J)
    r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
    hR hKcov (fun m => (hchart m).1)
    (fun m p hp => (hΩL p ((hpair m).2.1 hp)).1) hdual


end ProjectiveStep0
end

-- Local proposition from T_h_4c2d_lorentz_descent_keeps_original_units_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- H.1, H.4 and G.5. A simultaneous descent at precision ε over the
full parameter parent allows all prescribed comparisons within the
individual original lifts to be kept at that same precision. -/
private def T_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (K : Set (H1PassiveParameterV1 k)) (ε : ℝ),
    IsH4FineRealDescentV1Projective F K F.param ε → IsH4PrescribedFineRealDescentV1Projective F K ε
end

-- Proof adapted from S_h_4c2d_lorentz_descent_keeps_original_units_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/- The local geometry and triple argument below are the private lemmas
of the independent descent proof, specialized to the selected edges.
They use no property of the method by which those edges were chosen. -/

private lemma h4prescribed_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma h4prescribed_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (h4prescribed_conjVec_invol p.1) (star_star p.2)

private lemma h4prescribed_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4prescribed_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma h4prescribed_p1p1_to_unit_disk (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (z' : ℂ × ℂ), ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' z' := by
  have h1 : ∀ (b : Bool) (u : ℂ), ∃ (b' : Bool) (u' : ℂ), ‖u'‖ ≤ 1 ∧ P1Same b u b' u' := by
    intro b u
    by_cases hle : ‖u‖ ≤ 1
    · exact ⟨b, u, hle, Or.inl ⟨rfl, rfl⟩⟩
    · have hgt : 1 < ‖u‖ := lt_of_not_ge hle
      have hu : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hgt)
      exact ⟨!b, u⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hgt),
        Or.inr ⟨by cases b <;> decide, hu, rfl⟩⟩
  obtain ⟨a', z1', hz1', hP1⟩ := h1 ab1 z.1
  obtain ⟨b', z2', hz2', hP2⟩ := h1 ab2 z.2
  exact ⟨a', b', (z1', z2'), hz1', hz2', ⟨hP1, hP2⟩⟩

private lemma h4prescribed_q0_atlasSame_inChart {ι : Type} {Lam : ℂ} (R : IndependentOperatorTuple ι)
    (hR : IsIndependentOperatorObjectV2 Lam R) {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ}
    (hP : P1P1Same ab1 ab2 z ab1' ab2' z') {j : ι}
    (hIn : AtlasInChart R.OY (R.Q 0 ab1' ab2' z') j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j = atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j := by
  have hA := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hS := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z ab1' ab2' z' hP
  have hT := h4prescribed_atlas_trans hA hS
    (show AtlasSame R.OY R.phiY (R.Q 0 ab1' ab2' z') (j, atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j) from ⟨hIn, rfl⟩)
  exact ⟨hT.1, hT.2⟩

private lemma h4prescribed_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4prescribed_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma h4prescribed_family_mono {k : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {X₁ X₂ : Set (H1PassiveParameterV1 k)} {P : H1PassiveParameterV1 k → F1ZSym}
    (hX₂ : IsOpen X₂) (hSub : X₂ ⊆ X₁) (hP : f4FamilyIsAnalytic m X₁ U P) :
    f4FamilyIsAnalytic m X₂ U P :=
  ⟨⟨hX₂, hP.1.2.1, hP.1.2.2.1, fun p hp => hP.1.2.2.2.1 p (hSub hp),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono_left hSub), fun p hp => (hP.1.2.2.2.2 r).2 p (hSub hp)⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hSub) hKc hKs⟩

/- Restrict only the parameter variables. This retains the full conic
windows, both functions, and the original square comparison. -/
private lemma h4prescribed_edge_mono {k : ℕ} {ι : Type}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω₁ Ω₂ G₁ G₂ : Set (H1PassiveParameterV1 k)} {n₁ n₂ : ℕ}
    {A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁}
    {B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂}
    {W W' : Fin n₁ → Fin n₂ → Set F1PhasePt}
    {P P' : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym}
    (ho₁ : IsOpen G₁) (ho₂ : IsOpen G₂) (hs₁ : G₁ ⊆ Ω₁) (hs₂ : G₂ ⊆ Ω₂)
    (h : IsH4FineRealEdgeV1 O Ω₁ Ω₂ A A' B B' W W' P P') :
    IsH4FineRealEdgeV1 O G₁ G₂ A A' B B' W W' P P' := by
  have hs : G₁ ∩ G₂ ⊆ Ω₁ ∩ Ω₂ := fun _ hp => ⟨hs₁ hp.1, hs₂ hp.2⟩
  refine ⟨⟨fun i j => ?_, fun p hp => h.1.2.1 p (hs hp), fun p hp => h.1.2.2.1 p (hs hp),
    ?_⟩, fun p hp => h.2 p (hs hp)⟩
  · have hw := h.1.1 i j
    exact ⟨hw.1, hw.2.1, hw.2.2.1,
      h4prescribed_family_mono (ho₁.inter ho₂) hs hw.2.2.2.1,
      h4prescribed_family_mono (ho₁.inter ho₂) hs hw.2.2.2.2.1,
      fun p hp => hw.2.2.2.2.2 p (hs hp)⟩
  · obtain ⟨Wsq, hsq, hcover⟩ := h.1.2.2.2
    exact ⟨Wsq, fun j₁ j₂ => let t := hsq j₁ j₂;
      ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, fun p hp => t.2.2.2.2 p (hs hp)⟩,
      fun p hp => hcover p (hs hp)⟩

/- The size of the source and target sky charts can depend on the
choice. Transport on a diagonal pair reduces to the identity. -/
private lemma h4prescribed_diagonal {r N : ℕ} (X : Fin r → Fin r → Type)
    (w : Fin N → Fin N → ∀ e d, X e d)
    (v : Fin N → Fin N → ∀ e, X e e) :
    ∃ a : Fin N → Fin N → ∀ e d, X e d, (∀ i j e, a i j e e = v i j e) ∧
      ∀ i j e d, e ≠ d → a i j e d = w i j e d := by
  refine ⟨fun i j e d =>
    if h : e = d then Eq.mp (congrArg (X e) h) (v i j e) else w i j e d, ?_, ?_⟩
  · intro i j e
    exact dite_eq_left rfl
  · intro i j e d h
    exact dite_eq_right h

private lemma h4prescribed_obar_sky_O3Op {Lam : ℂ} {ι : Type} {n : ℕ}
    (hCal : T_5_7_calibrated_affine_equivalence_v1) (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    {O_p O_pbar : IndependentOperatorTuple ι}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n)}
    {ref₁ ref₁_bar : Fin n → ι}
    {h_from₁ h_from₁_bar : CalibratedAffineHom (Fin n) ι}
    {J_aff_orig₁ J_aff_orig₁_bar : CalibratedAffineHom ι ι}
    {J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n) (Fin n)}
    (hOp : IsIndependentOperatorObjectV2 Lam O_p)
    (hOpBar_src : IsIndependentOperatorObjectV2 (star Lam) O_pbar)
    (hR1 : IsIndependentOperatorObjectV2 Lam R₁)
    (hR1b : IsIndependentOperatorObjectV2 (star Lam) R₁_bar)
    (hRef1 : IsOpFiniteRefinementV2 O_p R₁ ref₁)
    (hRef1b : IsOpFiniteRefinementV2 O_pbar R₁_bar ref₁_bar)
    (hFrom1 : IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine O_p) h_from₁)
    (hFrom1b : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar) (opToCalibratedAffine O_pbar) h_from₁_bar)
    (hJorig : IsCalibratedAffineComparison (opToCalibratedAffine O_p)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_pbar)) J_aff_orig₁)
    (hJorig_b : IsCalibratedAffineComparison (opToCalibratedAffine O_pbar)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_p)) J_aff_orig₁_bar)
    (hJorig_inv : CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_pbar))
        J_aff_orig₁ (conjCalibratedAffineHom J_aff_orig₁_bar))
      (idCalibratedAffineHom (opToCalibratedAffine O_p)))
    (hJ1 : IsCalibratedAffineComparison (opToCalibratedAffine R₁)
      (opToCalibratedAffine (conjOpTuple R₁_bar)) J_aff₁)
    (hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar)
    {i₁ j₁ : Fin n} {a₂ a₃ : ι} {ab1 ab2 : Bool} {z : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hIn1 : AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) j₁)
    (hq1_dtgt : f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t ∈
      opCompDtgt (conjOpTuple R₁_bar) R₁ (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁)
    (hOOp12 : opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈ (conjOpTuple O_pbar).OOp (ref₁_bar i₁) a₂)
    (hOOp13 : opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈ (conjOpTuple O_pbar).OOp (ref₁_bar i₁) a₃) :
    opCompPhaseMap (conjOpTuple R₁_bar) (conjCalibratedAffineHom J_aff₁_bar) i₁ j₁
      (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁) t) ∈
      (conjOpTuple O_pbar).O3Op (ref₁_bar i₁) a₂ a₃ := by
  let Obar := conjOpTuple O_pbar
  let Rbar₁ := conjOpTuple R₁_bar
  let J_rev_orig := conjCalibratedAffineHom J_aff_orig₁_bar
  let J_rev₁ := conjCalibratedAffineHom J_aff₁_bar
  have hObar : IsIndependentOperatorObjectV2 Lam Obar := by have h := hConjOp.1 hOpBar_src; rwa [star_star] at h
  have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAObar := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let y₁ := atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁
  let q₁ := f1ContactToPhase y₁ t
  let qbar₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ q₁
  let ybar₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, y₁)) i₁
  have hPC1 : f1PhaseToContact q₁ = y₁ := h4prescribed_phaseToContact_contactToPhase y₁ ht
  have hqb_sec : qbar₁ ∈ f1ConicSector := (hObar.2.2.2.2.1 (ref₁_bar i₁)).1 ((hObar.1.2.1 (ref₁_bar i₁) a₂).2.2 hOOp12)
  have hPC_qb : f1PhaseToContact qbar₁ = ybar₁ :=
    (h4prescribed_phaseToContact_contactToPhase (atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, f1PhaseToContact q₁)) i₁)
      hqb_sec).trans (by rw [hPC1])
  have hqb_eq : qbar₁ = f1ContactToPhase ybar₁ (qbar₁.2 0) := by
    have h1 : f1ContactToPhase (f1PhaseToContact qbar₁) (qbar₁.2 0) = qbar₁ :=
      Prod.ext (funext fun l => by fin_cases l <;> rfl)
        (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hqb_sec])
    rw [hPC_qb] at h1; exact h1.symm
  -- Step A: `AtlasMapsTo Obar ... J_rev_orig.f (ref₁_bar i₁, ybar₁) (ref₁ j₁, y₁)` from `hJrevCoc.1`
  obtain ⟨W_tgt, _, hW_cov, hW_eq⟩ := hJrevCoc.1 hOp hOpBar_src hR1 hR1b hRef1 hRef1b hFrom1 hFrom1b hJorig_b hJ1 hJ1b
  have hMap_orig : AtlasMapsTo Obar.OY Obar.phiY O_p.OY O_p.phiY J_rev_orig.Vsrc J_rev_orig.f
      (ref₁_bar i₁, ybar₁) (ref₁ j₁, y₁) :=
    (hW_eq i₁ j₁ y₁ (hW_cov ab1 ab2 z j₁ hIn1) (hPC1 ▸ hq1_dtgt.2.1) (hPC1 ▸ hq1_dtgt.2.2.1)).1
  -- Step B: `J_aff_orig₁` maps `O_p.Q 0 ab1 ab2 z` to some `Obar.Q 0 a' b' z'`, and `J_rev_orig` sends it back!
  obtain ⟨r1, r2, hr_sky⟩ := hJorig.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
  have hAff_map := (hr_sky ab1 ab2 z).1
  rw [hJorig.2.1] at hAff_map
  obtain ⟨W_id, hWid_nbhd, _, hWid_maps, _⟩ := hJorig_inv.2
  have hWid_in := hWid_nbhd.2 (O_p.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩
  have hId_map : AtlasMapsTo O_p.OY O_p.phiY O_p.OY O_p.phiY
      (idCalibratedAffineHom (opToCalibratedAffine O_p)).Vsrc
      (idCalibratedAffineHom (opToCalibratedAffine O_p)).f (O_p.Q 0 ab1 ab2 z) (O_p.Q 0 ab1 ab2 z) := by
    rcases hWid_in with ⟨r, hrSame, hrW⟩
    exact ⟨r, hrSame, (hWid_nbhd.1 r.1).2 hrW, h4prescribed_atlas_symm hAO hrSame⟩
  rcases (hWid_maps (O_p.Q 0 ab1 ab2 z) (O_p.Q 0 ab1 ab2 z) hWid_in).mpr hId_map with
    ⟨p1, hp1_same, ⟨hp1_aff, hp1_ex⟩, hp1_f⟩
  have hp1_ex' : ∃ c : ι, AtlasInChart (opToCalibratedAffine Obar).O (J_aff_orig₁.f p1) c ∧
      atlasCoord (opToCalibratedAffine Obar).phi (J_aff_orig₁.f p1) c ∈ J_rev_orig.Vsrc c := hp1_ex
  have hComp_eq : (h4CompAffHom (opToCalibratedAffine Obar) J_aff_orig₁ J_rev_orig).f p1 =
      J_rev_orig.f (hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose) := by
    simp only [h4CompAffHom, hp1_ex', ↓reduceDIte]; rfl
  change AtlasSame (opToCalibratedAffine O_p).O (opToCalibratedAffine O_p).phi
    ((h4CompAffHom (opToCalibratedAffine Obar) J_aff_orig₁ J_rev_orig).f p1) (O_p.Q 0 ab1 ab2 z) at hp1_f
  rw [hComp_eq] at hp1_f
  rcases hAff_map with ⟨p2, hp2_same, hp2_aff, hp2_f⟩
  have h12 : AtlasSame Obar.OY Obar.phiY (J_aff_orig₁.f p2) (J_aff_orig₁.f p1) :=
    hJorig.2.2.2.2.2.1.1 p2 p1 hp2_aff hp1_aff (h4prescribed_atlas_trans hAO (h4prescribed_atlas_symm hAO hp2_same) hp1_same)
  have hSame_q0 : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z')
      (hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose) :=
    h4prescribed_atlas_trans hAObar (h4prescribed_atlas_symm hAObar hp2_f) (h4prescribed_atlas_trans hAObar h12 ⟨hp1_ex'.choose_spec.1, rfl⟩)
  have hRev_fwd : AtlasMapsTo Obar.OY Obar.phiY O_p.OY O_p.phiY J_rev_orig.Vsrc J_rev_orig.f
      (Obar.Q 0 a' b' z') (O_p.Q 0 ab1 ab2 z) :=
    ⟨(hp1_ex'.choose, atlasCoord Obar.phiY (J_aff_orig₁.f p1) hp1_ex'.choose),
      hSame_q0, hp1_ex'.choose_spec.2, hp1_f⟩
  -- Step C: Both `(Obar.Q 0 a' b' z')` and `(ref₁_bar i₁, ybar₁)` map under `J_rev_orig` to `O_p.Q 0 ab1 ab2 z`!
  have hJrev_orig : IsCalibratedAffineComparison (opToCalibratedAffine Obar) (opToCalibratedAffine O_p) J_rev_orig :=
    by have h := hCal.2.2.2.2.2.2.1 _ _ _ _ _ hJorig_b; rw [hCal.2.2.1] at h; exact h
  have hSame_y1 : AtlasSame O_p.OY O_p.phiY (O_p.Q 0 ab1 ab2 z) (ref₁ j₁, y₁) :=
    h4prescribed_atlas_symm hAO ((hRef1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
  have hInv1 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hRev_fwd
  have hInv2 := hJrev_orig.2.2.2.2.2.2.2.1 _ _ hMap_orig
  rcases hInv1 with ⟨u1, hu1_same, hu1_vtgt, hu1_f⟩
  rcases hInv2 with ⟨u2, hu2_same, hu2_vtgt, hu2_f⟩
  have hF_same : AtlasSame Obar.OY Obar.phiY (J_rev_orig.fInv u1) (J_rev_orig.fInv u2) :=
    hJrev_orig.2.2.2.2.2.2.1.1 u1 u2 hu1_vtgt hu2_vtgt
      (h4prescribed_atlas_trans hAO (h4prescribed_atlas_symm hAO hu1_same) (h4prescribed_atlas_trans hAO hSame_y1 hu2_same))
  have hSkyBar_same : AtlasSame Obar.OY Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁, ybar₁) :=
    h4prescribed_atlas_trans hAObar (h4prescribed_atlas_symm hAObar hu1_f) (h4prescribed_atlas_trans hAObar hF_same hu2_f)
  -- Step D: `(Obar.Q 0 a' b' z')` lies in charts `ref₁_bar i₁`, `a₂`, `a₃` with coord `ybar₁`, hence `qbar₁ ∈ Obar.O3Op`!
  have hOY12 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₂ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp12
  have hOY13 : ybar₁ ∈ Obar.OY (ref₁_bar i₁) a₃ := by rw [← hPC_qb]; exact (hObar.2.2.2.2.2.1 _ _).1 hOOp13
  have hIn_a1 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') (ref₁_bar i₁) := hSkyBar_same.1
  have hCoord_a1 : atlasCoord Obar.phiY (Obar.Q 0 a' b' z') (ref₁_bar i₁) = ybar₁ := hSkyBar_same.2
  have hIn_a2 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₂ :=
    (h4prescribed_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₂, Obar.phiY (ref₁_bar i₁) a₂ ybar₁) from ⟨hOY12, rfl⟩)).1
  have hIn_a3 : AtlasInChart Obar.OY (Obar.Q 0 a' b' z') a₃ :=
    (h4prescribed_atlas_trans hAObar hSkyBar_same (show AtlasSame Obar.OY Obar.phiY (ref₁_bar i₁, ybar₁)
      (a₃, Obar.phiY (ref₁_bar i₁) a₃ ybar₁) from ⟨hOY13, rfl⟩)).1
  obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hObar.2.2.2.2.2.2.2.2.1
  have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) a' b' z' (qbar₁.2 0) hqb_sec).2.2.1
    (ref₁_bar i₁) a₂ a₃ hIn_a1 hIn_a2 hIn_a3
  rwa [hCoord_a1, ← hqb_eq] at hMem

/- No comparison is chosen in this step. Prove the B5 domain and equation
for any three comparisons of the indicated parents on the actual windows. -/
set_option maxHeartbeats 1000000 in
private lemma h4prescribed_triple
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hTriGev : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {K Ω₀ Ω₁ Ω₂ Ω₃ G₁ G₂ G₃ : Set (H1PassiveParameterV1 k)} {ε : ℝ}
    {n₁ n₂ n₃ : ℕ}
    {A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁}
    {B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂}
    {C₃ C₃' : H4FineRealChartV1 (k := k) (ι := ι) n₃}
    {W₁₂ W₁₂' : Fin n₁ → Fin n₂ → Set F1PhasePt}
    {W₂₃ W₂₃' : Fin n₂ → Fin n₃ → Set F1PhasePt}
    {W₁₃ W₁₃' : Fin n₁ → Fin n₃ → Set F1PhasePt}
    {P₁₂ P₁₂' : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym}
    {P₂₃ P₂₃' : H1PassiveParameterV1 k → Fin n₂ → Fin n₃ → F1ZSym}
    {P₁₃ P₁₃' : H1PassiveParameterV1 k → Fin n₁ → Fin n₃ → F1ZSym}
    (ha : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₁ A A')
    (ha' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₁) A' A)
    (hb : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₂ B B')
    (hb' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₂) B' B)
    (hc : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₃ C₃ C₃')
    (hc' : IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₃) C₃' C₃)
    (hab : IsH4FineRealEdgeV1 O G₁ G₂ A A' B B' W₁₂ W₁₂' P₁₂ P₁₂')
    (hbc : IsH4FineRealEdgeV1 O G₂ G₃ B B' C₃ C₃' W₂₃ W₂₃' P₂₃ P₂₃')
    (hac : IsH4FineRealEdgeV1 O G₁ G₃ A A' C₃ C₃' W₁₃ W₁₃' P₁₃ P₁₃')
    {p : H1PassiveParameterV1 k}
    (hp1 : p ∈ Ω₁) (hp2 : p ∈ Ω₂) (hp3 : p ∈ Ω₃)
    (hg1 : p ∈ G₁) (hg2 : p ∈ G₂) (hg3 : p ∈ G₃) :
    IsH4FineRealTripleV1 O p A A' B B' C₃ C₃' W₁₂ W₂₃ W₁₃ P₁₂ P₂₃ P₁₃ := by
  have hCh1 := ha.2.2.2.1
  have hCh2 := hb.2.2.2.1
  have hCh3 := hc.2.2.2.1
  have hCh1' := ha'.2.2.2.1
  have hCh2' := hb'.2.2.2.1
  have hCh3' := hc'.2.2.2.1
  have hpb1 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₁ := by
    rw [Set.mem_preimage, h4prescribed_h4ConjParam_invol]; exact hp1
  have hpb2 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₂ := by
    rw [Set.mem_preimage, h4prescribed_h4ConjParam_invol]; exact hp2
  have hpb3 : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₃ := by
    rw [Set.mem_preimage, h4prescribed_h4ConjParam_invol]; exact hp3
  have hOp := F.base.fibre p (F.param_subset (hCh1.2.1 hp1))
  have hLam : L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
    hRefRig.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.1
  have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) := by
    have h := F.base.fibre (h4ConjParamV1 p) (F.param_subset (hCh1.2.2.1 p hp1)); rwa [hLam] at h
  have hR1b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (A'.R (h4ConjParamV1 p)) := by
    have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).1; rwa [hLam] at h
  have hR2b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (B'.R (h4ConjParamV1 p)) := by
    have h := (hCh2'.2.2.2.2.2.2.2.1 _ hpb2).1; rwa [hLam] at h
  have hR3b : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (C₃'.R (h4ConjParamV1 p)) := by
    have h := (hCh3'.2.2.2.2.2.2.2.1 _ hpb3).1; rwa [hLam] at h
  constructor
  · intro ab1 ab2 z t ht
    obtain ⟨ab1', ab2', z', hz1, hz2, hPP⟩ := h4prescribed_p1p1_to_unit_disk ab1 ab2 z
    obtain ⟨j₁, hj₁⟩ := ha.2.2.2.2.2.2.1 p hp1 ab1' ab2' z' hz1 hz2
    obtain ⟨j₂, hj₂⟩ := hb.2.2.2.2.2.2.1 p hp2 ab1' ab2' z' hz1 hz2
    obtain ⟨j₃, hj₃⟩ := hc.2.2.2.2.2.2.1 p hp3 ab1' ab2' z' hz1 hz2
    let i₁ := A'.chartSwap j₁
    let i₂ := B'.chartSwap j₂
    let i₃ := C₃'.chartSwap j₃
    have hSw1j : A.chartSwap i₁ = j₁ := (hCh1.2.2.2.1 j₁).1
    have hSw2j : B.chartSwap i₂ = j₂ := (hCh2.2.2.2.1 j₂).1
    have hSw3j : C₃.chartSwap i₃ = j₃ := (hCh3.2.2.2.1 j₃).1
    have h12 := hab.2 p ⟨hg1, hg2⟩ ab1' ab2' z' hz1 hz2 j₁ j₂ hj₁ hj₂
    have h13 := hac.2 p ⟨hg1, hg3⟩ ab1' ab2' z' hz1 hz2 j₁ j₃ hj₁ hj₃
    have h23 := hbc.2 p ⟨hg2, hg3⟩ ab1' ab2' z' hz1 hz2 j₂ j₃ hj₂ hj₃
    have hT1 := h4prescribed_q0_atlasSame_inChart (A.R p) (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hPP h12.1
    have hT2 := h4prescribed_q0_atlasSame_inChart (B.R p) (hCh2.2.2.2.2.2.2.2.1 p hp2).1 hPP h12.2.1
    have hT3 := h4prescribed_q0_atlasSame_inChart (C₃.R p) (hCh3.2.2.2.2.2.2.2.1 p hp3).1 hPP h13.2.1
    have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hS1 := (((hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hT1.1).1
    have hS2 := (((hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hT2.1).1
    have hS3 := (((hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₃ hT3.1).1
    have hS12 := h4prescribed_atlas_trans hAO hS1 (h4prescribed_atlas_symm hAO hS2)
    let q₁ := f1ContactToPhase (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁) t
    have hq1_12 : q₁ ∈ W₁₂ i₁ i₂ := by have h := h12.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_13 : q₁ ∈ W₁₃ i₁ i₃ := by have h := h13.2.2 t ht; rw [← hT1.2] at h; exact h
    have hq1_O3 : q₁ ∈ (O p.1 p.2).O3Op (A.ref j₁) (B.ref j₂) (C₃.ref j₃) := by
      obtain ⟨W0, hW0_nhds, _, hW0_spec⟩ := hOp.2.2.2.2.2.2.2.2.1
      have hMem := (hW0_spec 0 (mem_of_mem_nhds hW0_nhds) ab1 ab2 z t ht).2.2.1
        (A.ref j₁) (B.ref j₂) (C₃.ref j₃)
        (h4prescribed_atlas_symm hAO hS1).1 (h4prescribed_atlas_symm hAO hS2).1 (h4prescribed_atlas_symm hAO hS3).1
      have e : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (A.ref j₁) =
          atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁ := (h4prescribed_atlas_symm hAO hS1).2
      rw [e] at hMem; exact hMem
    have hSymp_23 : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
        ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ ∈ W₂₃ i₂ i₃ := by
      have hSec : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
          ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ ∈ f1ConicSector := by
        have hG12 := (hab.1.1 i₁ i₂).2.2.2.2.2 p ⟨hg1, hg2⟩
        rw [hSw1j, hSw2j] at hG12
        exact ((hCh2.2.2.2.2.2.2.2.1 p hp2).1.2.2.2.2.1 j₂).1 ((hG12.2.2.2.1 hq1_12).1)
      have hEq : f1ContactSymplect ((O p.1 p.2).phiY (A.ref j₁) (B.ref j₂))
          ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)) q₁ =
          f1ContactToPhase (atlasCoord (B.R p).phiY ((B.R p).Q 0 ab1' ab2' z') j₂)
            (((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)
              (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁))⁻¹ * t) := by
        dsimp only [f1ContactSymplect, q₁]
        have e : (O p.1 p.2).phiY (A.ref j₁) (B.ref j₂)
            (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁) =
            atlasCoord (B.R p).phiY ((B.R p).Q 0 ab1 ab2 z) j₂ := hS12.2
        rw [h4prescribed_phaseToContact_contactToPhase _ ht, e, hT2.2]; rfl
      have hNe : ((O p.1 p.2).cY (A.ref j₁) (B.ref j₂)
          (atlasCoord (A.R p).phiY ((A.R p).Q 0 ab1 ab2 z) j₁))⁻¹ * t ≠ 0 := by
        rw [hEq] at hSec; exact hSec
      rw [hEq]; exact h23.2.2 _ hNe
    have hObar_O3 : opCompPhaseMap (conjOpTuple (A'.R (h4ConjParamV1 p)))
        (conjCalibratedAffineHom (A'.J_aff (h4ConjParamV1 p))) i₁ j₁ q₁ ∈
        (h4ConjParamOpV1 O p).O3Op (A'.ref i₁)
          (B'.ref i₂) (C₃'.ref i₃) := by
      have hJorig_b : IsCalibratedAffineComparison (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
          (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2))) (A'.J_aff_orig (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.1.2.2.2.1 _ hpb1).1; simpa only [h4prescribed_h4ConjParam_invol] using h
      have hJ1b : IsCalibratedAffineComparison (opToCalibratedAffine (A'.R (h4ConjParamV1 p)))
          (conjCalibratedAffineTuple (opToCalibratedAffine (A.R p)))
          (A'.J_aff (h4ConjParamV1 p)) := by
        have h := (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.2.2.2.1
        simp only [h4prescribed_h4ConjParam_invol, h4prescribed_opToCal_conj] at h; exact h
      have hG12 := (hab.1.1 i₁ i₂).2.2.2.2.2 p ⟨hg1, hg2⟩
      have hG13 := (hac.1.1 i₁ i₃).2.2.2.2.2 p ⟨hg1, hg3⟩
      rw [hSw1j] at hG12 hG13
      exact h4prescribed_obar_sky_O3Op hCal hConjOp hJrevCoc hOp hOpBar_src
        (hCh1.2.2.2.2.2.2.2.1 p hp1).1 hR1b
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.1 (hCh1'.2.2.2.2.2.2.2.1 _ hpb1).2.2.2.2.2.2.2.1
        (hCh1.2.2.2.2.1.2.2.2.1 p hp1).1 hJorig_b (hCh1.2.2.2.2.1.2.2.2.1 p hp1).2.2.2.2.1
        (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.2.2.2.2.2.2.2.1 hJ1b ht hT1.1
        (hG12.2.1 hq1_12) (hG12.2.2.2.2.1 hq1_12) (hG13.2.2.2.2.1 hq1_13)
    exact ⟨i₁, i₂, i₃, by rw [hSw1j]; exact hT1.1, by rw [hSw2j]; exact hT2.1,
      by rw [hSw3j]; exact hT3.1,
      ⟨⟨by rwa [hSw1j], by rwa [hSw1j]⟩, by rwa [hSw1j, hSw2j, hSw3j]⟩,
      by rwa [hSw1j, hSw2j], by rwa [hSw1j]⟩
  · intro i₁ i₂ i₃
    have hG12 := hab.1.1 i₁ i₂
    have hG23 := hbc.1.1 i₂ i₃
    have hG13 := hac.1.1 i₁ i₃
    have hG12p := hG12.2.2.2.2.2 p ⟨hg1, hg2⟩
    have hG23p := hG23.2.2.2.2.2 p ⟨hg2, hg3⟩
    have hG13p := hG13.2.2.2.2.2 p ⟨hg1, hg3⟩
    exact hTriGev.1 hOp hOpBar_src hR1b hR2b hR3b
      (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.1 (hCh1.2.2.2.2.2.2.2.1 p hp1).2.2.2.1
      (hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.1 (hCh2.2.2.2.2.2.2.2.1 p hp2).2.2.2.1
      (hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.1 (hCh3.2.2.2.2.2.2.2.1 p hp3).2.2.2.1
      ((hCh1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp1).1 i₁).1
      ((hCh2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp2).1 i₂).1
      ((hCh3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp3).1 i₃).1
      hG12.1 hG12.2.1 hG12.2.2.1 hG12p.1 hG12p.2.1 hG12p.2.2.1 hG12p.2.2.2.1 hG12p.2.2.2.2.1 hG12p.2.2.2.2.2.1
      hG23.1 hG23.2.1 hG23.2.2.1 hG23p.1 hG23p.2.1 hG23p.2.2.1 hG23p.2.2.2.1 hG23p.2.2.2.2.1 hG23p.2.2.2.2.2.1
      hG13.1 hG13.2.1 hG13.2.2.1 hG13p.1 hG13p.2.1 hG13p.2.2.1 hG13p.2.2.2.1 hG13p.2.2.2.2.1 hG13p.2.2.2.2.2.1

set_option maxHeartbeats 1100000 in
/-- Obtain the parameter refinement and cross comparisons by independent
descent. Pull back the specified comparisons for every within-cover pair.
Apply the triple argument to those actual three edges in every case. -/
private theorem S_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1_v1
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hTriGev : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1) :
    T_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K ε hdesc
    f₁ r M n Ω swap A W_gl P_gl hlift
  have hdata : ∀ e, (K ⊆ ⋃ m, Ω e m) ∧
      (∀ m, swap e (swap e m) = m ∧ Ω e (swap e m) = h4ConjParamV1 ⁻¹' Ω e m ∧
        (∀ p ∈ Ω e m, h4ConjParamV1 p = p → swap e m = m) ∧
        IsH4FineRealSideV1Projective F f₁ K F.param ε (Ω e m) (A e m) (A e (swap e m)) ∧
        IsH4FineRealSideV1Projective F f₁ K F.param ε (h4ConjParamV1 ⁻¹' Ω e m) (A e (swap e m)) (A e m)) ∧
      ∀ m l, IsH4FineRealEdgeV1 O (Ω e m) (Ω e l)
        (A e m) (A e (swap e m)) (A e l) (A e (swap e l))
        (W_gl e m l) (W_gl e (swap e m) (swap e l))
        (P_gl e m l) (P_gl e (swap e m) (swap e l)) := by
    intro e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hlift e
    obtain ⟨_, _, _, _, _, hcov, _, hpair, _, _, _, hglue, _⟩ := h.2.2.2
    exact ⟨hcov, fun m => ⟨(hpair m).1, (hpair m).2.2.1, (hpair m).2.2.2, (h.1 m).2⟩,
      fun m l => ⟨hglue m l, h.2.1 m l⟩⟩
  obtain ⟨N, s, G, parent, W₀, P₀, hGK, hG, hcross, _⟩ :=
    hdesc f₁ M n Ω swap A (fun e => (hdata e).1) (fun e m =>
      let h := (hdata e).2.1 m
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  obtain ⟨W, hW, hWcross⟩ := h4prescribed_diagonal
    (fun e d => Fin (n e) → Fin (n d) → Set F1PhasePt)
    W₀ (fun i j e => W_gl e (parent i e) (parent j e))
  obtain ⟨P, hP, hPcross⟩ := h4prescribed_diagonal
    (fun e d => H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym)
    P₀ (fun i j e => P_gl e (parent i e) (parent j e))
  let R := fun i e => A e (parent i e)
  have hedge : ∀ i j e d, IsH4FineRealEdgeV1 O (G i) (G j)
      (R i e) (R (s i) e) (R j d) (R (s j) d)
      (W i j e d) (W (s i) (s j) e d) (P i j e d) (P (s i) (s j) e d) := by
    intro i j e d
    by_cases he : e = d
    · subst d
      rw [hW i j e, hW (s i) (s j) e, hP i j e, hP (s i) (s j) e]
      dsimp only [R]
      rw [((hG i).2.2.2.2 e).2, ((hG j).2.2.2.2 e).2]
      exact h4prescribed_edge_mono (hG i).1 (hG j).1
        ((hG i).2.2.2.2 e).1 ((hG j).2.2.2.2 e).1
        ((hdata e).2.2 (parent i e) (parent j e))
    · rw [hWcross i j e d he, hWcross (s i) (s j) e d he,
        hPcross i j e d he, hPcross (s i) (s j) e d he]
      exact hcross i j e d
  refine ⟨N, s, G, parent, W, P, hGK, hG, fun i j e => ⟨hW i j e, hP i j e⟩, hedge, ?_⟩
  have hsides : ∀ i e, IsH4FineRealSideV1Projective F f₁ K F.param ε
      (Ω e (parent i e)) (R i e) (R (s i) e) ∧
      IsH4FineRealSideV1Projective F f₁ K F.param ε
        (h4ConjParamV1 ⁻¹' Ω e (parent i e)) (R (s i) e) (R i e) := by
    intro i e
    dsimp only [R]
    rw [((hG i).2.2.2.2 e).2]
    exact ((hdata e).2.1 (parent i e)).2.2.2
  rintro i j l e d f p ⟨⟨h1, h2⟩, h3⟩
  exact h4prescribed_triple hCal hConjOp hRefRig hJrevCoc hTriGev
    (hsides i e).1 (hsides i e).2 (hsides j d).1 (hsides j d).2 (hsides l f).1 (hsides l f).2
    (hedge i j e d) (hedge j l d f) (hedge i l e f)
    (((hG i).2.2.2.2 e).1 h1) (((hG j).2.2.2.2 d).1 h2) (((hG l).2.2.2.2 f).1 h3)
    h1 h2 h3


end ProjectiveStep1
end

-- Proof adapted from S_h_4c2d_lorentz_fine_family_with_descent_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 1200000 in
private theorem S_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1_v1
    (hFull : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (hDesc : T_h_4c2d_independent_fine_real_descent_v1_projective_v1)
    (hPres : T_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1)
    (hLift : T_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1) :
    T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F hSep
  -- The restricted quotient is only used for its literal labels and
  -- graph property. The lifts will be taken with a prescribed tolerance.
  obtain ⟨r, q, _, _, hr, _, _, _, hLit, W, _, keep, _, _, _, _, _, _, _, _, _, hB2, _⟩ :=
    hFull F hSep
  have hLabel (i : ι) (p : H1PassiveParameterV1 k) (hp : p ∈ F.param) (v : H3ModQ)
      (hv : ((p, (0 : MPt)), v) ∈ F.base.labelledCore i) :
      let P := O p.1 p.2
      let σ := P.modPatch i
      (p,atlasCoord P.phiY (P.Q 0 σ.1 σ.2 (v 0,v 1)) i) ∈
        h4c2dActualGermCapV1 O F.param r W i := by
    intro P σ
    let t := P.Q 0 σ.1 σ.2 (v 0,v 1)
    obtain ⟨hc,hm⟩ := F.base.labelledCore_actual i _ hv
    have hi : AtlasInChart P.OY t i :=
      (((F.base.locally_standard (p,0) (F.base.pointCore_subset hc)).2.1 i
        (v 0,v 1) 1).mp hm).2
    let u : ↥(h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)) :=
      ⟨((p,(0 : MPt)),σ.1,σ.2,(v 0,v 1)), Or.inl hc⟩
    obtain ⟨ht,heq⟩ := hLit u
    have hAt : IsHoloAtlas 5 P.UY P.OY P.phiY :=
      (F.base.fibre p (F.param_subset hp)).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hy : atlasCoord P.phiY t i ∈ P.UY i :=
      (hAt.2.1 i t.1).2 (hAt.2.2.2.2.1 t.1 i hi)
    let x : ↥(h4c2dActualGermChartV1 O F.param i) := ⟨(p,atlasCoord P.phiY t i),hp,hy⟩
    have hq : q u = h4c2dGermQuotientChartV1 r i x :=
      heq.trans (Quotient.sound ((hr t.1 i ⟨(p,t.2),ht⟩ x).mpr ⟨rfl,hi,rfl⟩))
    refine ⟨x.property,?_⟩
    exact hq ▸ keep u
  -- Even the approaching sequences range over the original parameter
  -- parent. Neither the choice of frame nor the complex lift enters here.
  have tolerance (K : Set (H1PassiveParameterV1 k)) (hc : IsCompact K) (hs : K ⊆ F.param) :
      ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1Projective F K F.param ε ∧
        IsH4PrescribedFineRealDescentV1Projective F K ε := by
    obtain ⟨ε, hε, hd⟩ :=
      hDesc F K F.param F.param_open (Set.Subset.refl _) hc hs
        (fun i j p v₁ v₂ hp hv₁ hv₂ =>
          hB2 i j p _ _ (hLabel i p hp v₁ hv₁) (hLabel j p hp v₂ hv₂))
    exact ⟨ε, hε, hd, hPres F K ε hd⟩
  obtain ⟨paired, realSlice⟩ := hLift F hSep
  constructor
  · intro K Ω₀ hP
    obtain ⟨hc, _, hRet, _, _, hKΩ, hΩF, _⟩ := id hP
    have hs : K ⊆ F.param := Set.Subset.trans hKΩ hΩF
    obtain ⟨ε, hε, hd, hu⟩ := tolerance K hc hs
    obtain ⟨f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT, hAll⟩ :=
      paired K Ω₀ hP
    obtain ⟨M, s, Ω, n, A, W_gl, P_gl, hFine⟩ := hAll ε hε
    refine ⟨ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT,
      ?_, hAll, M, s, Ω, n, A, W_gl, P_gl, hFine⟩
    intro p hp
    obtain ⟨_, _, _, _, _, hCover, _, _, _, hG, _⟩ := hFine.2.2.2
    obtain ⟨_, hRec, hg, _⟩ := hG p (hCover hp)
    exact ⟨hs hp, hRet hp, F.base.pointCore_center p (hRet hp),
      F.base.fibre p (F.param_subset (hs hp)), hg, hRec⟩
  · intro realBase realRetained hR K_R
    -- The real input supplies its own complex neighborhood. Use its
    -- metric and real compatibility on the very same charts at ε.
    obtain ⟨Ω₀, hP, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp, γ_N, P_LT, hAll⟩ :=
      realSlice realBase realRetained hR
    obtain ⟨hc, _, hRet, _, _, hKΩ, hΩF, _⟩ := id hP
    have hs : K_R ⊆ F.param := Set.Subset.trans hKΩ hΩF
    obtain ⟨ε, hε, hd, hu⟩ := tolerance K_R hc hs
    obtain ⟨M, s, Ω, n, A, W_gl, P_gl, hFine, hCompat⟩ := hAll ε hε
    refine ⟨Ω₀, hP, ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N,
      φ_exp, ψ_exp, γ_N, P_LT, ?_, hAll, M, s, Ω, n, A, W_gl, P_gl, hFine, hCompat⟩
    intro p hp
    obtain ⟨_, _, _, _, _, hCover, _, _, _, hG, _⟩ := hFine.2.2.2
    obtain ⟨_, hRec, hg, _⟩ := hG p (hCover hp)
    exact ⟨hs hp, hRet hp, F.base.pointCore_center p (hRet hp),
      F.base.fibre p (F.param_subset (hs hp)), hg, hRec⟩


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1_v1
    (arg0 : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (arg1 : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1)
    (arg2 : T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1)
    (arg3 : T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1)
    (arg4 : T_h_4c2d_lorentz_family_compact_fine_cover_gluing_v1_projective_v1)
    (arg5 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1)
    (arg6 : T_5_7_calibrated_affine_equivalence_v1)
    (arg7 : T_h_4c2d_conj_op_and_root_atlas_v1)
    (arg8 : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (arg9 : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (arg10 : T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1)
    (arg11 : T_h_4c2d_independent_fine_real_descent_v1_projective_v1) :
    T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1 := by
  have aux0 : T_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_lorentz_original_fine_lifts_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4) (@arg5)
  have aux1 : T_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1 := @ProjectiveStep1.S_h_4c2d_lorentz_descent_keeps_original_units_v1_projective_v1_v1 (@arg6) (@arg7) (@arg8) (@arg9) (@arg10)
  exact @ProjectiveStep2.S_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1_v1 (@arg0) (@arg11) (@aux1) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
