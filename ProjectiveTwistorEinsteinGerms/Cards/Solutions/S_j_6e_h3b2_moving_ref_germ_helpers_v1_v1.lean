module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Atlas & Comparison Plumbing -/

private lemma h3b2_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b2_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3b2_comp_f {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ)
    (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ)
    (i : ι) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) :
    (h4CompAffHom C₂ h₁ h₂).f (i, y) =
      h₂.f (hEx.choose, atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b2_comp_unit {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ)
    (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ)
    (i : ι) (k : μ) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) :
    (h4CompAffHom C₂ h₁ h₂).unit i k y =
      h₂.unit hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) * h₁.unit i hEx.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b2_comp_shift {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ)
    (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ)
    (i : ι) (k : μ) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) :
    (h4CompAffHom C₂ h₁ h₂).shift i k y =
      (h₂.unit hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose))⁻¹ * h₁.shift i hEx.choose y +
        h₂.shift hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b2_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3b2_cmp_to_arrow {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison C₁ C₂ h) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ 1 (fun _ => 1) id id h 1 := by
  have hMat : (ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix 1 = 1 := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by
      ext i j; simp [ActualNonlinearMetricPullback.jacobian, (hasFDerivAt_id _).fderiv,
        Matrix.one_apply, Pi.single_apply]
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one]
  have hLin : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by ext x i; simp
  exact ⟨hh.1, by rw [id_eq, hh.2.1]; exact Metric.mem_ball_self one_pos, rfl,
    by rw [hMat, hLin]; exact hh.2.2.1,
    hh.2.2.2.1, by rw [hh.2.1]; exact hh.2.2.2.2.1,
    hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma h3b2_arrow_to_cmp {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hb : h.base = id)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C₁ C₂ h := by
  have h0 : h.base 0 = 0 := by rw [hb, id_eq]
  have hDF : HasFDerivAt h.base (ContinuousLinearMap.id ℂ MPt) 0 := by rw [hb]; exact hasFDerivAt_id 0
  exact ⟨hArr.1, h0, hDF, hArr.2.2.2.2.1, by rw [← h0]; exact hArr.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Section 2: Clauses (1)–(4) -/

private lemma h3b2_fixed_mark_unique
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h₁ h₂ : CalibratedAffineHom ι κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hh₁ : IsCalibratedAffineComparison C₁ C₂ h₁) (hb₁ : h₁.base = id)
    (hh₂ : IsCalibratedAffineComparison C₁ C₂ h₂) (hb₂ : h₂.base = id) :
    CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ := by
  rcases h57.1.2.1 Λ ι C₁ hC₁ with ⟨g₁, ι', hfin₁, S₁, _, _, _, _, _, hRec₁, _, _, _, hS₁, hRS₁, _⟩
  rcases h57.1.2.1 Λ κ C₂ hC₂ with ⟨g₂, κ', hfin₂, S₂, _, _, _, _, _, hRec₂, _, _, _, hS₂, hRS₂, _⟩
  rcases (h57.1.2.2.1 Λ ι κ ι' κ' hfin₁ hfin₂ C₁ C₂ S₁ S₂ g₁ g₂
      hC₁ hC₂ hRec₁ hRec₂ hS₁ hS₂ hRS₁ hRS₂).2.2 with
    ⟨_, eMetCal, _, _, heMetCal, _⟩
  let CalFix := {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h}
  let qF := eMetCal.symm (Quot.mk (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1) ⟨h₁, hh₁⟩)
  have hQeq : Quot.mk (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1) ⟨h₁, hh₁⟩ =
      Quot.mk (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1) ⟨h₂, hh₂⟩ := by
    obtain ⟨F, hFq⟩ := Quot.exists_rep qF
    have hF : eMetCal (Quot.mk _ F) = Quot.mk _ ⟨h₁, hh₁⟩ := by rw [hFq, Equiv.apply_symm_apply]
    have hF1 : F.1 =ᶠ[𝓝 (0 : MPt)] h₁.base := (heMetCal ⟨h₁, hh₁⟩ F).mp hF
    have hF2 : F.1 =ᶠ[𝓝 (0 : MPt)] h₂.base := by simpa [hb₁, hb₂] using hF1
    exact hF.symm.trans ((heMetCal ⟨h₂, hh₂⟩ F).mpr hF2)
  let s : Setoid CalFix :=
    { r := fun a b => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1
      iseqv :=
        { refl := fun a => hAffGerm.2.1.1 hC₁ hC₂ a.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.1
          symm := fun {a b} hab => hAffGerm.2.1.2.1 hC₁
            (fun i y j hy hIn => (b.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hab
          trans := fun {a b c} hab hbc => hAffGerm.2.1.2.2 hC₁ hC₂ b.2.2.2.2.2.2.1.1
            (fun i y j hy hIn => (c.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hab hbc } }
  exact @Quotient.exact CalFix s ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hQeq

private lemma h3b2_recovers_of_fixed_mark
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g : MetricField} {h : CalibratedAffineHom ι κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hRec₂ : CalibratedAffineRecovers C₂ g)
    (hh : IsCalibratedAffineComparison C₁ C₂ h) (hb : h.base = id) :
    CalibratedAffineRecovers C₁ g := by
  rcases h57.1.2.1 Λ ι C₁ hC₁ with ⟨g₁, ι', hfin₁, S₁, _, _, _, _, _, hRec₁, _, _, _, hS₁, hRS₁, _⟩
  rcases h57.1.2.1 Λ κ C₂ hC₂ with ⟨g₂, κ', hfin₂, S₂, _, _, _, _, _, hRec₂', hUniq₂, _, _, hS₂, hRS₂, _⟩
  have hg2 : g =ᶠ[𝓝 (0 : MPt)] g₂ := hUniq₂ g hRec₂
  rcases (h57.1.2.2.1 Λ ι κ ι' κ' hfin₁ hfin₂ C₁ C₂ S₁ S₂ g₁ g₂
      hC₁ hC₂ hRec₁ hRec₂' hS₁ hS₂ hRS₁ hRS₂).2.2 with
    ⟨_, eMetCal, _, _, heMetCal, _⟩
  let CalFix := {h' : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h'}
  let qF := eMetCal.symm (Quot.mk (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1) ⟨h, hh⟩)
  have hg1_eq : g₁ =ᶠ[𝓝 (0 : MPt)] g₂ := by
    obtain ⟨F, hFq⟩ := Quot.exists_rep qF
    have hF : eMetCal (Quot.mk _ F) = Quot.mk _ ⟨h, hh⟩ := by rw [hFq, Equiv.apply_symm_apply]
    have hFid : F.1 =ᶠ[𝓝 (0 : MPt)] id := by simpa [hb] using (heMetCal ⟨h, hh⟩ F).mp hF
    have hPb : ActualNonlinearMetricPullback.pullback F.1 g₂ =ᶠ[𝓝 (0 : MPt)] g₂ := by
      filter_upwards [hFid.eventually_nhds] with x hFx
      have hDF : HasFDerivAt F.1 (ContinuousLinearMap.id ℂ Point) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq hFx
      have hJ : ActualNonlinearMetricPullback.jacobian F.1 x = 1 := by
        ext i j; simp [ActualNonlinearMetricPullback.jacobian, hDF.fderiv,
          Matrix.one_apply, Pi.single_apply]
      have hFx0 : F.1 x = x := hFx.self_of_nhds
      simp [ActualNonlinearMetricPullback.pullback, hJ, hFx0]
    exact F.2.2.2.2.symm.trans hPb
  have hg1g : g₁ =ᶠ[𝓝 (0 : MPt)] g := hg1_eq.trans hg2.symm
  refine ⟨fun p q => (hRec₁.1 p q).congr (hg1g.mono fun x hx => by change g₁ x p q = g x p q; rw [hx]), ?_⟩
  filter_upwards [hRec₁.2, hg1g] with x hx hgx
  simpa [hgx] using hx

private lemma h3b2_recovers_of_adm {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hρ : 0 < ρ) (hAdm : j6eCalPullbackAdm Λ C g hN ρ E φ ψ) :
    CalibratedAffineRecovers C g := by
  have hNorm := hAdm.1
  have hψ0 : ψ 0 = 0 := hNorm.2.2.2.2.2.2.1
  have hφ0 : φ 0 = 0 := hNorm.2.2.2.1
  have hDφ0 : HasFDerivAt φ (ContinuousLinearMap.id ℂ Point) 0 := hNorm.2.2.2.2.1
  have hE0 : E 0 = 1 := hNorm.2.1.1
  have hJac0 : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDφ0.fderiv, Matrix.one_apply, Pi.single_apply]
  have hMat : (ActualNonlinearMetricPullback.jacobian φ (ψ (id 0)) * E (ψ (id 0))) *
      FullSpinGroup.vectorMatrix 1 = 1 := by
    rw [id_eq, hψ0, hJac0, hE0, FullSpinGroup.vectorMatrix_one, mul_one, mul_one]
  have hFDeriv : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (id 0)) * E (ψ (id 0))) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
    rw [hMat]
    have hLin : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by ext x i; simp
    rw [hLin]; exact hasFDerivAt_id 0
  have hRec := (hAdm.2 id 1 analyticAt_id (by rw [id_eq, hψ0]; exact Metric.mem_ball_self hρ)
    (by rw [id_eq, hψ0, hφ0]) hFDeriv).2
  have hPbEq : ActualNonlinearMetricPullback.pullback id g = g := by
    funext x
    have hJ : ActualNonlinearMetricPullback.jacobian id x = 1 := by
      ext i j; simp [ActualNonlinearMetricPullback.jacobian, (hasFDerivAt_id x).fderiv,
        Matrix.one_apply, Pi.single_apply]
    simp [ActualNonlinearMetricPullback.pullback, hJ]
  have hCEq : calibratedAffineBasePullback id C = C := by cases C; rfl
  rwa [hPbEq, hCEq] at hRec

private lemma h3b2_near_trans {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O₁ : IndependentOperatorTuple α}
    {O₂ : IndependentOperatorTuple β} {r1 : α → ι} {r2 : β → α} {x0 : MPt}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
    (hR2 : IsOpFiniteRefinementV2 O₁ O₂ r2)
    (hN1 : h4IsOpRefinementNear O O₁ r1 x0) (hN2 : h4IsOpRefinementNear O₁ O₂ r2 x0) :
    h4IsOpRefinementNear O O₂ (r1 ∘ r2) x0 := by
  have hA1 := (h3b2_cal hO₁).1.1
  filter_upwards [hN1, hN2] with x h1 h2
  have hStep : ∀ ab1 ab2 z b, AtlasInChart O₂.OY (O₂.Q x ab1 ab2 z) b →
      AtlasSame O.OY O.phiY (r1 (r2 b), atlasCoord O₂.phiY (O₂.Q x ab1 ab2 z) b) (O.Q x ab1 ab2 z) ∧
      O₂.tau x ab1 ab2 z b = O.tau x ab1 ab2 z (r1 (r2 b)) := by
    intro ab1 ab2 z b hb
    rcases (h2.1 ab1 ab2 z).2 b hb with ⟨hS1, hT1⟩
    have hIn1 : AtlasInChart O₁.OY (O₁.Q x ab1 ab2 z) (r2 b) := (h3b2_same_symm hA1 hS1).1
    have hEq1 : atlasCoord O₁.phiY (O₁.Q x ab1 ab2 z) (r2 b) = atlasCoord O₂.phiY (O₂.Q x ab1 ab2 z) b :=
      (h3b2_same_symm hA1 hS1).2
    rcases (h1.1 ab1 ab2 z).2 (r2 b) hIn1 with ⟨hS0, hT0⟩
    exact ⟨hEq1 ▸ hS0, hT1.trans hT0⟩
  refine ⟨fun ab1 ab2 z =>
      let ⟨b, hb, _⟩ := (h2.1 ab1 ab2 z).1
      ⟨⟨b, hb, (hStep ab1 ab2 z b hb).1⟩, hStep ab1 ab2 z⟩,
    h2.2.1, fun b => (h2.2.2.1 b).trans (h1.2.2.1 (r2 b)),
    fun b U W m d P v hL hP hv dd pt hpt => by
      have hL1 : OpModDomLiftsInto O₁ x (r2 b) U W :=
        ⟨hL.1, hL.2.1, hL.2.2.1.trans (hR2.1 b).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
         fun p hp => h2.2.2.1 b (hL.2.2.2.2.2.1 hp), fun p hp => by
           have hpL := hL.2.2.2.2.2.2 p hp
           have hS1 := ((h2.1 (O₂.modPatch b).1 (O₂.modPatch b).2 p.1).2 b hpL.1).1
           have hIn1 := (h3b2_same_symm hA1 hS1).1
           have hEq1 : atlasCoord O₁.phiY (O₁.Q x (O₂.modPatch b).1 (O₂.modPatch b).2 p.1) (r2 b) =
               atlasCoord O₂.phiY (O₂.Q x (O₂.modPatch b).1 (O₂.modPatch b).2 p.1) b :=
             (h3b2_same_symm hA1 hS1).2
           rw [← (hR2.1 b).1]
           exact ⟨hIn1, by rw [hEq1]; exact hpL.2⟩⟩
      exact (h2.2.2.2.1 b U W m d P v hL hP hv dd pt hpt).trans
        (h1.2.2.2.1 (r2 b) U W m d P v hL1 hP hv dd pt hpt),
    fun a b Ws Wt d v hOv hv dd pt hpt => by
      have hOvSub : ∀ p q, opModDomOv O₂ x p q ⊆ opModDomOv O₁ x (r2 p) (r2 q) := fun p q pt' hpt' => by
        have hS1 := ((h2.1 (O₂.modPatch p).1 (O₂.modPatch p).2 pt'.1).2 p hpt'.2.2.2.1).1
        have hS2 := ((h2.1 (O₂.modPatch p).1 (O₂.modPatch p).2 pt'.1).2 q hpt'.2.2.2.2.1).1
        have hIn1 := (h3b2_same_symm hA1 hS1).1
        have hEq1 : atlasCoord O₁.phiY (O₁.Q x (O₂.modPatch p).1 (O₂.modPatch p).2 pt'.1) (r2 p) =
            atlasCoord O₂.phiY (O₂.Q x (O₂.modPatch p).1 (O₂.modPatch p).2 pt'.1) p :=
          (h3b2_same_symm hA1 hS1).2
        have hIn2 := (h3b2_same_symm hA1 hS2).1
        refine ⟨h2.2.2.1 p hpt'.1, by rw [← (hR2.1 p).1, ← (hR2.1 q).1]; exact hpt'.2.1,
          by rw [← (hR2.1 p).1, ← (hR2.1 q).1]; exact hpt'.2.2.1,
          by rw [← (hR2.1 p).1]; exact hIn1,
          by rw [← (hR2.1 p).1]; exact hIn2,
          by rw [← (hR2.1 p).1, hEq1]; exact (hR2.2.1 p q).2 hpt'.2.2.2.2.2.1,
          by rw [← (hR2.1 p).1, ← (hR2.1 q).1]; exact h2.2.2.1 q hpt'.2.2.2.2.2.2⟩
      have hOv1 : OpModOvPair O₁ x (r2 a) (r2 b) Ws Wt :=
        ⟨hOv.1, hOv.2.1, hOv.2.2.1.trans (hOvSub b a), hOv.2.2.2.1, hOv.2.2.2.2.1,
         hOv.2.2.2.2.2.1.trans (hOvSub a b),
         fun p hp => by rw [← (hR2.1 a).1, ← (hR2.1 b).1]; exact hOv.2.2.2.2.2.2 p hp⟩
      exact (h2.2.2.2.2.1 a b Ws Wt d v hOv hv dd pt hpt).trans
        (h1.2.2.2.2.1 (r2 a) (r2 b) Ws Wt d v hOv1 hv dd pt hpt),
    fun b q => (h2.2.2.2.2.2 b q).trans (h1.2.2.2.2.2 (r2 b) q)⟩

/-! ### Section 3: Clause (5) — Moving 2-Step Target-Refinement Germ Composition -/

private lemma h3b2_to_shift_zero
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {κ β : Type} [Fintype β]
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β} {x2 : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hR : IsOpFiniteRefinementV2 O O' ref)
    (hSky : h4HasLocalSkyModuleDataV1 O x2) (hSky' : h4HasLocalSkyModuleDataV1 O' x2)
    (hNear : h4IsOpRefinementNear O O' ref x2)
    (hTV : h_to.Vtgt = O'.UY) (hTI : h_to.fInv = fun p => (ref p.1, p.2))
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to) :
    ∃ W_t : β → Set P9Pt,
      (∀ b, IsOpen (W_t b) ∧ W_t b ⊆ O'.UY b) ∧
      (∀ a b z k, AtlasInChart O'.OY (O'.Q x2 a b z) k → atlasCoord O'.phiY (O'.Q x2 a b z) k ∈ W_t k) ∧
      ∀ b w, w ∈ W_t b → w ∈ h_to.Vsrc (ref b) → h_to.shift (ref b) b w = 0 := by
  have hA := (h3b2_cal hO).1.1; have hA' := (h3b2_cal hO').1.1
  rcases hAffGerm.2.2.2.2.2.1.2.2.2.1 hO hO' hR hSky hSky' hNear hTV hTI hTc with ⟨Φ, hΦeq, _, hΦzero⟩
  let S : β → Set P9Pt := fun b => {w ∈ O'.UY b | Φ b w = 0}
  refine ⟨fun b => interior (S b), fun b => ⟨isOpen_interior, interior_subset.trans fun _ h => h.1⟩, ?_, ?_⟩
  · intro a b z k hk
    have hSubm := hAffGerm.2.2.2.2.2.1.2.2.2.2 hO' hSky' hk hΦzero
    have hw0U : atlasCoord O'.phiY (O'.Q x2 a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hk)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hA'.1 k).mem_nhds hw0U, hSubm] with w hwU ⟨u, hu, z', hz', heq⟩
    exact ⟨hwU, by rw [← heq]; exact hu a b z' k hz'⟩
  · intro b w hw hSrc
    have hwU : w ∈ O'.UY b := (interior_subset hw).1
    have hwUO : w ∈ O.UY (ref b) := (hR.1 b).2.1 hwU
    have hIn : AtlasInChart O.OY (ref b, w) (ref b) := by
      have hOO := (hA.2.2.1 (ref b)).1; dsimp only [opToCalibratedAffine] at hOO
      change w ∈ O.OY (ref b) (ref b); rw [hOO]; exact hwUO
    have hId : O.phiY (ref b) (ref b) w = w := (hA.2.2.1 (ref b)).2 w hwUO
    have h0 := (interior_subset hw).2
    have hPhi := hΦeq b w (ref b) hwU hIn (by rw [hId]; exact hSrc)
    have ha0 : O.u1Shift (ref b) (ref b) w = 0 := (h3b2_cal hO).2.2.2.1.2.1 (ref b) w hwUO
    rw [hPhi, hId, ha0, sub_zero] at h0
    exact h0

private lemma h3b2_to_comp_germ
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι κ βM βF : Type} [Fintype βM] [Fintype βF]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {O₂M : IndependentOperatorTuple βM} {O₂F : IndependentOperatorTuple βF}
    {r2M : βM → κ} {p2 : βF → βM}
    {h_toM : CalibratedAffineHom κ βM} {h_toFM : CalibratedAffineHom βM βF}
    {h_toF : CalibratedAffineHom κ βF}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hO₂M : IsIndependentOperatorObjectV2 Λ O₂M) (hO₂F : IsIndependentOperatorObjectV2 Λ O₂F)
    (hRM : IsOpFiniteRefinementV2 O₂ O₂M r2M) (hRPF : IsOpFiniteRefinementV2 O₂M O₂F p2)
    (hRF : IsOpFiniteRefinementV2 O₂ O₂F (r2M ∘ p2))
    (hSky2 : h4HasLocalSkyModuleDataV1 O₂ (h.base 0))
    (hSkyM : h4HasLocalSkyModuleDataV1 O₂M (h.base 0))
    (hSkyF : h4HasLocalSkyModuleDataV1 O₂F (h.base 0))
    (hNearM : h4IsOpRefinementNear O₂ O₂M r2M (h.base 0))
    (hNearPF : h4IsOpRefinementNear O₂M O₂F p2 (h.base 0))
    (hNearF : h4IsOpRefinementNear O₂ O₂F (r2M ∘ p2) (h.base 0))
    (hTMb : h_toM.base = id) (hTMV : h_toM.Vtgt = O₂M.UY) (hTMI : h_toM.fInv = fun p => (r2M p.1, p.2))
    (hTMc : IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂M) h_toM)
    (hTMcov : ∀ a b z j, AtlasInChart O₂.OY (O₂.Q (h.base 0) a b z) j → atlasCoord O₂.phiY (O₂.Q (h.base 0) a b z) j ∈ h_toM.Vsrc j)
    (hTFMb : h_toFM.base = id) (hTFMV : h_toFM.Vtgt = O₂F.UY) (hTFMI : h_toFM.fInv = fun p => (p2 p.1, p.2))
    (hTFMc : IsCalibratedAffineComparison (opToCalibratedAffine O₂M) (opToCalibratedAffine O₂F) h_toFM)
    (hTFMcov : ∀ a b z j, AtlasInChart O₂M.OY (O₂M.Q (h.base 0) a b z) j → atlasCoord O₂M.phiY (O₂M.Q (h.base 0) a b z) j ∈ h_toFM.Vsrc j)
    (hTFb : h_toF.base = id) (hTFV : h_toF.Vtgt = O₂F.UY) (hTFI : h_toF.fInv = fun p => ((r2M ∘ p2) p.1, p.2))
    (hTFc : IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂F) h_toF)
    (hTFcov : ∀ a b z j, AtlasInChart O₂.OY (O₂.Q (h.base 0) a b z) j → atlasCoord O₂.phiY (O₂.Q (h.base 0) a b z) j ∈ h_toF.Vsrc j)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ E φ ψ h s) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂F)
      (h4CompAffHom (opToCalibratedAffine O₂M) (h4CompAffHom (opToCalibratedAffine O₂) h h_toM) h_toFM)
      (h4CompAffHom (opToCalibratedAffine O₂) h h_toF) := by
  let C₁ := opToCalibratedAffine O₁; let C₂ := opToCalibratedAffine O₂
  let C₂M := opToCalibratedAffine O₂M; let C₂F := opToCalibratedAffine O₂F
  let hM := h4CompAffHom C₂ h h_toM
  let hL := h4CompAffHom C₂M hM h_toFM
  let hR := h4CompAffHom C₂ h h_toF
  have hA1 := (h3b2_cal hO₁).1.1; have hA2 := (h3b2_cal hO₂).1.1
  have hAM := (h3b2_cal hO₂M).1.1; have hAF := (h3b2_cal hO₂F).1.1
  rcases h3b2_to_shift_zero hAffGerm hO₂ hO₂M hRM hSky2 hSkyM hNearM hTMV hTMI hTMc with ⟨W_M, hWM_o, hWM_cov, hWM_sh⟩
  rcases h3b2_to_shift_zero hAffGerm hO₂M hO₂F hRPF hSkyM hSkyF hNearPF hTFMV hTFMI hTFMc with ⟨W_FM, hWFM_o, hWFM_cov, hWFM_sh⟩
  rcases h3b2_to_shift_zero hAffGerm hO₂ hO₂F hRF hSky2 hSkyF hNearF hTFV hTFI hTFc with ⟨W_F, hWF_o, hWF_cov, hWF_sh⟩
  let G : βF → Set P9Pt := fun bF =>
    W_F bF ∩ W_FM bF ∩ W_M (p2 bF) ∩ h_toFM.Vsrc (p2 bF) ∩ h_toM.Vsrc (r2M (p2 bF)) ∩ h_toF.Vsrc (r2M (p2 bF))
  have hG_o : ∀ bF, IsOpen (G bF) := fun bF =>
    (((((hWF_o bF).1.inter (hWFM_o bF).1).inter (hWM_o (p2 bF)).1).inter
      (hTFMc.2.2.2.1.1 (p2 bF)).1).inter (hTMc.2.2.2.1.1 (r2M (p2 bF))).1).inter (hTFc.2.2.2.1.1 (r2M (p2 bF))).1
  let W : ι → Set P9Pt := fun i =>
    ⋃ bF : βF, {y ∈ h.Vsrc i | AtlasInChart O₂.OY (h.f (i, y)) (r2M (p2 bF)) ∧
      atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) ∈ G bF}
  have hW_o : ∀ i, IsOpen (W i) := fun i => isOpen_iUnion fun bF => isOpen_iff_mem_nhds.mpr fun y hy => by
    rcases hy with ⟨hyV, hInK, hwG⟩
    rcases hArr.2.2.2.2.2.2.1.2 (i, y) hyV with ⟨j, hjEv, hjDiff⟩
    have hj0 : AtlasInChart O₂.OY (h.f (i, y)) j := hjEv.self_of_nhds
    have hov : atlasCoord O₂.phiY (h.f (i, y)) j ∈ O₂.OY j (r2M (p2 bF)) ∧
        O₂.phiY j (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y)) j) =
          atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) :=
      h3b2_same_trans hA2 (h3b2_same_symm hA2 (h3b2_in_coord hj0)) (h3b2_in_coord hInK)
    have hContJ : ContinuousAt (fun y' => atlasCoord O₂.phiY (h.f (i, y')) j) y := hjDiff.continuousAt
    have hPreOv : ∀ᶠ y' in 𝓝 y, atlasCoord O₂.phiY (h.f (i, y')) j ∈ O₂.OY j (r2M (p2 bF)) :=
      hContJ.preimage_mem_nhds ((hA2.2.1 j (r2M (p2 bF))).1.mem_nhds hov.1)
    have hPhiCont : ContinuousAt (fun y' => O₂.phiY j (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y')) j)) y :=
      ContinuousAt.comp (g := O₂.phiY j (r2M (p2 bF))) (f := fun y' => atlasCoord O₂.phiY (h.f (i, y')) j)
        ((hA2.2.2.2.1 j (r2M (p2 bF))).continuousOn.continuousAt
          ((hA2.2.1 j (r2M (p2 bF))).1.mem_nhds hov.1)) hContJ
    have hPreG : ∀ᶠ y' in 𝓝 y, O₂.phiY j (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y')) j) ∈ G bF :=
      hPhiCont.preimage_mem_nhds ((hG_o bF).mem_nhds (by rw [hov.2]; exact hwG))
    filter_upwards [(hArr.2.2.2.2.1.1 i).1.mem_nhds hyV, hjEv, hPreOv, hPreG] with y' hy'V hj' hov' hg'
    have hTr := h3b2_same_trans hA2 (h3b2_in_coord hj')
      (show AtlasSame O₂.OY O₂.phiY (j, atlasCoord O₂.phiY (h.f (i, y')) j)
        (r2M (p2 bF), O₂.phiY j (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y')) j)) from ⟨hov', rfl⟩)
    have hTr2 : O₂.phiY (h.f (i, y')).1 (r2M (p2 bF)) (h.f (i, y')).2 =
        O₂.phiY j (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y')) j) := hTr.2
    exact ⟨hy'V, hTr.1, by change O₂.phiY (h.f (i, y')).1 (r2M (p2 bF)) (h.f (i, y')).2 ∈ G bF; rw [hTr2]; exact hg'⟩
  have hW_sub : ∀ i, W i ⊆ O₁.UY i := fun i y hy => by
    rcases Set.mem_iUnion.mp hy with ⟨_, hyV, _, _⟩; exact (hArr.2.2.2.2.1.1 i).2 hyV
  -- Helper: evaluate hM, hL, hR at any point (i, y) landing in (r2M (p2 bF), w) with w ∈ G bF
  have hEval : ∀ (i : ι) (y : P9Pt) (bF : βF),
      y ∈ h.Vsrc i → AtlasInChart O₂.OY (h.f (i, y)) (r2M (p2 bF)) →
      atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) ∈ G bF →
      let k := r2M (p2 bF)
      let w := atlasCoord O₂.phiY (h.f (i, y)) k
      y ∈ hM.Vsrc i ∧ AtlasSame O₂M.OY O₂M.phiY (hM.f (i, y)) (p2 bF, w) ∧
      y ∈ hL.Vsrc i ∧ AtlasSame O₂F.OY O₂F.phiY (hL.f (i, y)) (bF, w) ∧
      y ∈ hR.Vsrc i ∧ AtlasSame O₂F.OY O₂F.phiY (hR.f (i, y)) (bF, w) ∧
      (∀ j : βF, AtlasInChart O₂F.OY (hL.f (i, y)) j → AtlasInChart O₂F.OY (hR.f (i, y)) j →
        hL.unit i j y = O₂F.cY bF j w * h.unit i k y ∧
        hL.shift i j y = (O₂F.cY bF j w)⁻¹ * h.shift i k y + O₂F.u1Shift bF j w ∧
        hR.unit i j y = O₂F.cY bF j w * h.unit i k y ∧
        hR.shift i j y = (O₂F.cY bF j w)⁻¹ * h.shift i k y + O₂F.u1Shift bF j w) := by
    intro i y bF hyV hInk hwG
    set k := r2M (p2 bF)
    set w := atlasCoord O₂.phiY (h.f (i, y)) k
    have hwUF : w ∈ O₂F.UY bF := (hWF_o bF).2 hwG.1.1.1.1.1
    have hwUM : w ∈ O₂M.UY (p2 bF) := (hWM_o (p2 bF)).2 hwG.1.1.1.2
    have hTM1 := hAffGerm.2.2.2.2.2.1.2.1 hO₂ hO₂M hRM hTMV hTMI hTMc hwUM hwG.1.2
    have hTFM1 := hAffGerm.2.2.2.2.2.1.2.1 hO₂M hO₂F hRPF hTFMV hTFMI hTFMc hwUF hwG.1.1.2
    have hTF1 := hAffGerm.2.2.2.2.2.1.2.1 hO₂ hO₂F hRF hTFV hTFI hTFc hwUF hwG.2
    have hTMsh : h_toM.shift k (p2 bF) w = 0 := hWM_sh (p2 bF) w hwG.1.1.1.2 hwG.1.2
    have hTFMsh : h_toFM.shift (p2 bF) bF w = 0 := hWFM_sh bF w hwG.1.1.1.1.2 hwG.1.1.2
    have hTFsh : h_toF.shift k bF w = 0 := hWF_sh bF w hwG.1.1.1.1.1 hwG.2
    have hyM : y ∈ hM.Vsrc i := ⟨hyV, k, hInk, hwG.1.2⟩
    have hExM : ∃ j, AtlasInChart C₂.O (h.f (i, y)) j ∧ atlasCoord C₂.phi (h.f (i, y)) j ∈ h_toM.Vsrc j :=
      ⟨k, hInk, hwG.1.2⟩
    set jM := hExM.choose
    have hjM : AtlasInChart O₂.OY (h.f (i, y)) jM ∧ atlasCoord O₂.phiY (h.f (i, y)) jM ∈ h_toM.Vsrc jM :=
      hExM.choose_spec
    set wM := atlasCoord O₂.phiY (h.f (i, y)) jM
    have hSameM_kw : AtlasSame O₂.OY O₂.phiY (jM, wM) (k, w) :=
      h3b2_same_trans hA2 (h3b2_same_symm hA2 (h3b2_in_coord hjM.1)) (h3b2_in_coord hInk)
    have hMf_eq : hM.f (i, y) = h_toM.f (jM, wM) := h3b2_comp_f C₂ h h_toM i y hExM
    have hMf_same : AtlasSame O₂M.OY O₂M.phiY (hM.f (i, y)) (p2 bF, w) := by
      rw [hMf_eq]
      exact h3b2_same_trans hAM (hTMc.2.2.2.2.2.1.1 (jM, wM) (k, w) hjM.2 hwG.1.2 hSameM_kw) hTM1.1
    have hInMp2 : AtlasInChart O₂M.OY (hM.f (i, y)) (p2 bF) := hMf_same.1
    have hCoordMp2 : atlasCoord O₂M.phiY (hM.f (i, y)) (p2 bF) = w := hMf_same.2
    have hyL : y ∈ hL.Vsrc i := ⟨hyM, p2 bF, hInMp2, by dsimp only [C₂M, opToCalibratedAffine]; rw [hCoordMp2]; exact hwG.1.1.2⟩
    have hExL : ∃ j, AtlasInChart C₂M.O (hM.f (i, y)) j ∧ atlasCoord C₂M.phi (hM.f (i, y)) j ∈ h_toFM.Vsrc j :=
      ⟨p2 bF, hInMp2, by dsimp only [C₂M, opToCalibratedAffine]; rw [hCoordMp2]; exact hwG.1.1.2⟩
    set jL := hExL.choose
    have hjL : AtlasInChart O₂M.OY (hM.f (i, y)) jL ∧ atlasCoord O₂M.phiY (hM.f (i, y)) jL ∈ h_toFM.Vsrc jL :=
      hExL.choose_spec
    set wL := atlasCoord O₂M.phiY (hM.f (i, y)) jL
    have hSameL_pw : AtlasSame O₂M.OY O₂M.phiY (jL, wL) (p2 bF, w) :=
      h3b2_same_trans hAM (h3b2_same_symm hAM (h3b2_in_coord hjL.1)) hMf_same
    have hLf_eq : hL.f (i, y) = h_toFM.f (jL, wL) := h3b2_comp_f C₂M hM h_toFM i y hExL
    have hLf_same : AtlasSame O₂F.OY O₂F.phiY (hL.f (i, y)) (bF, w) := by
      rw [hLf_eq]
      exact h3b2_same_trans hAF (hTFMc.2.2.2.2.2.1.1 (jL, wL) (p2 bF, w) hjL.2 hwG.1.1.2 hSameL_pw) hTFM1.1
    have hyR : y ∈ hR.Vsrc i := ⟨hyV, k, hInk, hwG.2⟩
    have hExR : ∃ j, AtlasInChart C₂.O (h.f (i, y)) j ∧ atlasCoord C₂.phi (h.f (i, y)) j ∈ h_toF.Vsrc j :=
      ⟨k, hInk, hwG.2⟩
    set jR := hExR.choose
    have hjR : AtlasInChart O₂.OY (h.f (i, y)) jR ∧ atlasCoord O₂.phiY (h.f (i, y)) jR ∈ h_toF.Vsrc jR :=
      hExR.choose_spec
    set wR := atlasCoord O₂.phiY (h.f (i, y)) jR
    have hSameR_kw : AtlasSame O₂.OY O₂.phiY (jR, wR) (k, w) :=
      h3b2_same_trans hA2 (h3b2_same_symm hA2 (h3b2_in_coord hjR.1)) (h3b2_in_coord hInk)
    have hRf_eq : hR.f (i, y) = h_toF.f (jR, wR) := h3b2_comp_f C₂ h h_toF i y hExR
    have hRf_same : AtlasSame O₂F.OY O₂F.phiY (hR.f (i, y)) (bF, w) := by
      rw [hRf_eq]
      exact h3b2_same_trans hAF (hTFc.2.2.2.2.2.1.1 (jR, wR) (k, w) hjR.2 hwG.2 hSameR_kw) hTF1.1
    refine ⟨hyM, hMf_same, hyL, hLf_same, hyR, hRf_same, fun j hInLj hInRj => ?_⟩
    have hInL_j : AtlasInChart O₂F.OY (h_toFM.f (jL, wL)) j := by rwa [← hLf_eq]
    have hInR_j : AtlasInChart O₂F.OY (h_toF.f (jR, wR)) j := by rwa [← hRf_eq]
    have hInM_jL : AtlasInChart O₂M.OY (h_toM.f (jM, wM)) jL := by rw [← hMf_eq]; exact hjL.1
    -- Cocycle reductions for hM, hL, hR against (k, w), (p2 bF, w), (bF, w)
    have hCoc_hM := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i k jM y y hyV hyV
      (h3b2_same_refl hA1 ((hArr.2.2.2.2.1.1 i).2 hyV)) hInk hjM.1
    have hCoc_toM := hTMc.2.2.2.2.2.2.2.2.2.2.2.1 k jM (p2 bF) jL w wM hwG.1.2 hjM.2
      (h3b2_same_symm hA2 hSameM_kw) hTM1.1.1 hInM_jL
    have hCoc_toFM := hTFMc.2.2.2.2.2.2.2.2.2.2.2.1 (p2 bF) jL bF j w wL hwG.1.1.2 hjL.2
      (h3b2_same_symm hAM hSameL_pw) hTFM1.1.1 hInL_j
    have hCoc_hR := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i k jR y y hyV hyV
      (h3b2_same_refl hA1 ((hArr.2.2.2.2.1.1 i).2 hyV)) hInk hjR.1
    have hCoc_toF := hTFc.2.2.2.2.2.2.2.2.2.2.2.1 k jR bF j w wR hwG.2 hjR.2
      (h3b2_same_symm hA2 hSameR_kw) hTF1.1.1 hInR_j
    have hc1ii : O₁.cY i i y = 1 := (h3b2_cal hO₁).1.2.1.1.2.1 i y ((hArr.2.2.2.2.1.1 i).2 hyV)
    have ha1ii : O₁.u1Shift i i y = 0 := (h3b2_cal hO₁).2.2.2.1.2.1 i y ((hArr.2.2.2.2.1.1 i).2 hyV)
    have hTM1_c : atlasCoord O₂M.phiY (h_toM.f (k, w)) (p2 bF) = w := hTM1.1.2
    have hTFM1_c : atlasCoord O₂F.phiY (h_toFM.f (p2 bF, w)) bF = w := hTFM1.1.2
    have hTF1_c : atlasCoord O₂F.phiY (h_toF.f (k, w)) bF = w := hTF1.1.2
    have hM_u : hM.unit i jL y = O₂M.cY (p2 bF) jL w * h.unit i k y := by
      have hEq : hM.unit i jL y = h_toM.unit jM jL wM * h.unit i jM y := h3b2_comp_unit C₂ h h_toM i jL y hExM
      rw [hEq]
      have h1 : h.unit i jM y = O₂.cY k jM w * h.unit i k y := by
        simpa [C₁, C₂, opToCalibratedAffine, hc1ii] using hCoc_hM.1
      have h2 : h_toM.unit jM jL wM * O₂.cY k jM w = O₂M.cY (p2 bF) jL w := by
        have := hCoc_toM.1; dsimp only [opToCalibratedAffine] at this
        rwa [hTM1_c, hTM1.2, mul_one] at this
      rw [h1, ← mul_assoc, h2]
    have hM_s : hM.shift i jL y = (O₂M.cY (p2 bF) jL w)⁻¹ * h.shift i k y + O₂M.u1Shift (p2 bF) jL w := by
      have hEq : hM.shift i jL y = (h_toM.unit jM jL wM)⁻¹ * h.shift i jM y + h_toM.shift jM jL wM :=
        h3b2_comp_shift C₂ h h_toM i jL y hExM
      rw [hEq]
      have h1 : h.shift i jM y = (O₂.cY k jM w)⁻¹ * h.shift i k y + O₂.u1Shift k jM w := by
        simpa [C₁, C₂, opToCalibratedAffine, ha1ii] using hCoc_hM.2
      have h2u : h_toM.unit jM jL wM * O₂.cY k jM w = O₂M.cY (p2 bF) jL w := by
        have := hCoc_toM.1; dsimp only [opToCalibratedAffine] at this
        rwa [hTM1_c, hTM1.2, mul_one] at this
      have h2s : (h_toM.unit jM jL wM)⁻¹ * O₂.u1Shift k jM w + h_toM.shift jM jL wM =
          O₂M.u1Shift (p2 bF) jL w := by
        have := hCoc_toM.2; dsimp only [opToCalibratedAffine] at this
        simpa [hTM1_c, hTMsh] using this
      rw [h1, mul_add, ← mul_assoc, ← mul_inv_rev, mul_comm (O₂.cY k jM w) (h_toM.unit jM jL wM), h2u, add_assoc, h2s]
    have hL_u : hL.unit i j y = O₂F.cY bF j w * h.unit i k y := by
      have hEq : hL.unit i j y = h_toFM.unit jL j wL * hM.unit i jL y := h3b2_comp_unit C₂M hM h_toFM i j y hExL
      rw [hEq, hM_u, ← mul_assoc]
      have h2 : h_toFM.unit jL j wL * O₂M.cY (p2 bF) jL w = O₂F.cY bF j w := by
        have := hCoc_toFM.1; dsimp only [opToCalibratedAffine] at this
        rwa [hTFM1_c, hTFM1.2, mul_one] at this
      rw [h2]
    have hL_s : hL.shift i j y = (O₂F.cY bF j w)⁻¹ * h.shift i k y + O₂F.u1Shift bF j w := by
      have hEq : hL.shift i j y = (h_toFM.unit jL j wL)⁻¹ * hM.shift i jL y + h_toFM.shift jL j wL :=
        h3b2_comp_shift C₂M hM h_toFM i j y hExL
      rw [hEq, hM_s]
      have h2u : h_toFM.unit jL j wL * O₂M.cY (p2 bF) jL w = O₂F.cY bF j w := by
        have := hCoc_toFM.1; dsimp only [opToCalibratedAffine] at this
        rwa [hTFM1_c, hTFM1.2, mul_one] at this
      have h2s : (h_toFM.unit jL j wL)⁻¹ * O₂M.u1Shift (p2 bF) jL w + h_toFM.shift jL j wL =
          O₂F.u1Shift bF j w := by
        have := hCoc_toFM.2; dsimp only [opToCalibratedAffine] at this
        simpa [hTFM1_c, hTFMsh] using this
      rw [mul_add, ← mul_assoc, ← mul_inv_rev, mul_comm (O₂M.cY (p2 bF) jL w) (h_toFM.unit jL j wL), h2u, add_assoc, h2s]
    have hR_u : hR.unit i j y = O₂F.cY bF j w * h.unit i k y := by
      have hEq : hR.unit i j y = h_toF.unit jR j wR * h.unit i jR y := h3b2_comp_unit C₂ h h_toF i j y hExR
      rw [hEq]
      have h1 : h.unit i jR y = O₂.cY k jR w * h.unit i k y := by
        simpa [C₁, C₂, opToCalibratedAffine, hc1ii] using hCoc_hR.1
      have h2 : h_toF.unit jR j wR * O₂.cY k jR w = O₂F.cY bF j w := by
        have := hCoc_toF.1; dsimp only [opToCalibratedAffine] at this
        have hU1 : h_toF.unit k bF w = 1 := hTF1.2
        rwa [hTF1_c, hU1, mul_one] at this
      rw [h1, ← mul_assoc, h2]
    have hR_s : hR.shift i j y = (O₂F.cY bF j w)⁻¹ * h.shift i k y + O₂F.u1Shift bF j w := by
      have hEq : hR.shift i j y = (h_toF.unit jR j wR)⁻¹ * h.shift i jR y + h_toF.shift jR j wR :=
        h3b2_comp_shift C₂ h h_toF i j y hExR
      rw [hEq]
      have h1 : h.shift i jR y = (O₂.cY k jR w)⁻¹ * h.shift i k y + O₂.u1Shift k jR w := by
        simpa [C₁, C₂, opToCalibratedAffine, ha1ii] using hCoc_hR.2
      have h2u : h_toF.unit jR j wR * O₂.cY k jR w = O₂F.cY bF j w := by
        have := hCoc_toF.1; dsimp only [opToCalibratedAffine] at this
        have hU1 : h_toF.unit k bF w = 1 := hTF1.2
        rwa [hTF1_c, hU1, mul_one] at this
      have h2s : (h_toF.unit jR j wR)⁻¹ * O₂.u1Shift k jR w + h_toF.shift jR j wR =
          O₂F.u1Shift bF j w := by
        have := hCoc_toF.2; dsimp only [opToCalibratedAffine] at this
        simpa [hTF1_c, hTFsh] using this
      rw [h1, mul_add, ← mul_assoc, ← mul_inv_rev, mul_comm (O₂.cY k jR w) (h_toF.unit jR j wR), h2u, add_assoc, h2s]
    exact ⟨hL_u, hL_s, hR_u, hR_s⟩
  refine ⟨Filter.EventuallyEq.of_eq (by funext u; simp [h4CompAffHom, hTMb, hTFMb, hTFb]),
    W, ⟨fun i => ⟨hW_o i, hW_sub i⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro p ⟨a, b, z, rfl⟩
    rcases hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
    set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
    rcases (hNearF.self_of_nhds.1 a' b' z').1 with ⟨bF, hInF, hSF⟩
    set w := atlasCoord O₂F.phiY (O₂F.Q (h.base 0) a' b' z') bF
    have hSM := (hNearPF.self_of_nhds.1 a' b' z').2 bF hInF
    have hInM : AtlasInChart O₂M.OY (O₂M.Q (h.base 0) a' b' z') (p2 bF) := (h3b2_same_symm hAM hSM.1).1
    have hEqM : atlasCoord O₂M.phiY (O₂M.Q (h.base 0) a' b' z') (p2 bF) = w := (h3b2_same_symm hAM hSM.1).2
    have hInO : AtlasInChart O₂.OY (O₂.Q (h.base 0) a' b' z') (r2M (p2 bF)) := (h3b2_same_symm hA2 hSF).1
    have hEqO : atlasCoord O₂.phiY (O₂.Q (h.base 0) a' b' z') (r2M (p2 bF)) = w := (h3b2_same_symm hA2 hSF).2
    have hInK : AtlasInChart O₂.OY (h.f p0) (r2M (p2 bF)) :=
      (h3b2_same_trans hA2 hp0F (h3b2_in_coord hInO)).1
    have hCoordK : atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF)) = w := by
      have h1 : atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF)) =
          atlasCoord O₂.phiY (O₂.Q (h.base 0) a' b' z') (r2M (p2 bF)) :=
        (h3b2_same_trans hA2 hp0F (h3b2_in_coord hInO)).2
      exact h1.trans hEqO
    refine ⟨p0, hp0S, Set.mem_iUnion.mpr ⟨bF, hp0V, hInK, ?_⟩⟩
    rw [hCoordK]
    exact ⟨⟨⟨⟨⟨hWF_cov a' b' z' bF hInF, hWFM_cov a' b' z' bF hInF⟩,
      hEqM ▸ hWM_cov a' b' z' (p2 bF) hInM⟩,
      hEqM ▸ hTFMcov a' b' z' (p2 bF) hInM⟩,
      hEqO ▸ hTMcov a' b' z' (r2M (p2 bF)) hInO⟩,
      hEqO ▸ hTFcov a' b' z' (r2M (p2 bF)) hInO⟩
  · rintro p ⟨p0, hp0S, hp0W⟩
    rcases Set.mem_iUnion.mp hp0W with ⟨bF, hp0V, hInk, hwG⟩
    rcases hEval p0.1 p0.2 bF hp0V hInk hwG with ⟨_, _, hyL, _, hyR, _, _⟩
    exact ⟨⟨p0, hp0S, hyL⟩, ⟨p0, hp0S, hyR⟩⟩
  · rintro p q ⟨p0, hp0S, hp0W⟩
    rcases Set.mem_iUnion.mp hp0W with ⟨bF, hp0V, hInk, hwG⟩
    rcases hEval p0.1 p0.2 bF hp0V hInk hwG with ⟨_, _, hyL, hLf, hyR, hRf, _⟩
    have hSameAt : ∀ p1, p1.2 ∈ h.Vsrc p1.1 → AtlasSame O₁.OY O₁.phiY p1 p0 →
        AtlasInChart O₂.OY (h.f p1) (r2M (p2 bF)) ∧ atlasCoord O₂.phiY (h.f p1) (r2M (p2 bF)) ∈ G bF ∧
        AtlasSame O₂F.OY O₂F.phiY (hL.f p1) (bF, atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF))) ∧
        AtlasSame O₂F.OY O₂F.phiY (hR.f p1) (bF, atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF))) := by
      intro p1 hp1V hS10
      have hF10 := hArr.2.2.2.2.2.2.1.1 p1 p0 hp1V hp0V hS10
      have hIn1 := (h3b2_same_trans hA2 hF10 (h3b2_in_coord hInk)).1
      have hEq1 : atlasCoord O₂.phiY (h.f p1) (r2M (p2 bF)) = atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF)) :=
        (h3b2_same_trans hA2 hF10 (h3b2_in_coord hInk)).2
      rcases hEval p1.1 p1.2 bF hp1V hIn1 (hEq1 ▸ hwG) with ⟨_, _, _, hL1, _, hR1, _⟩
      exact ⟨hIn1, hEq1 ▸ hwG, hEq1 ▸ hL1, hEq1 ▸ hR1⟩
    constructor
    · rintro ⟨p1, hp1S, hp1L, hp1F⟩
      have hp1V : p1.2 ∈ h.Vsrc p1.1 := hp1L.1.1
      have hS10 := h3b2_same_trans hA1 (h3b2_same_symm hA1 hp1S) hp0S
      rcases hSameAt p1 hp1V hS10 with ⟨_, _, hL1, _⟩
      exact ⟨p0, hp0S, hyR, h3b2_same_trans hAF hRf (h3b2_same_trans hAF (h3b2_same_symm hAF hL1) hp1F)⟩
    · rintro ⟨p1, hp1S, hp1R, hp1F⟩
      have hp1V : p1.2 ∈ h.Vsrc p1.1 := hp1R.1
      have hS10 := h3b2_same_trans hA1 (h3b2_same_symm hA1 hp1S) hp0S
      rcases hSameAt p1 hp1V hS10 with ⟨_, _, _, hR1⟩
      exact ⟨p0, hp0S, hyL, h3b2_same_trans hAF hLf (h3b2_same_trans hAF (h3b2_same_symm hAF hR1) hp1F)⟩
  · intro i i2 j y y2 hyL hyR ⟨p0, hp0S, hp0W⟩ hS12 hInLj hInRj
    rcases Set.mem_iUnion.mp hp0W with ⟨bF, hp0V, hInk0, hwG0⟩
    have hyV : y ∈ h.Vsrc i := hyL.1.1
    have hy2V : y2 ∈ h.Vsrc i2 := hyR.1
    have hF10 := hArr.2.2.2.2.2.2.1.1 (i, y) p0 hyV hp0V hp0S
    have hIn1 : AtlasInChart O₂.OY (h.f (i, y)) (r2M (p2 bF)) := (h3b2_same_trans hA2 hF10 (h3b2_in_coord hInk0)).1
    have hEq1 : atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) = atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF)) :=
      (h3b2_same_trans hA2 hF10 (h3b2_in_coord hInk0)).2
    have hS20 := h3b2_same_trans hA1 (h3b2_same_symm hA1 hS12) hp0S
    have hF20 := hArr.2.2.2.2.2.2.1.1 (i2, y2) p0 hy2V hp0V hS20
    have hIn2 : AtlasInChart O₂.OY (h.f (i2, y2)) (r2M (p2 bF)) := (h3b2_same_trans hA2 hF20 (h3b2_in_coord hInk0)).1
    have hEq2 : atlasCoord O₂.phiY (h.f (i2, y2)) (r2M (p2 bF)) = atlasCoord O₂.phiY (h.f p0) (r2M (p2 bF)) :=
      (h3b2_same_trans hA2 hF20 (h3b2_in_coord hInk0)).2
    rcases hEval i y bF hyV hIn1 (hEq1 ▸ hwG0) with ⟨_, _, _, _, _, _, hEv1⟩
    rcases hEval i2 y2 bF hy2V hIn2 (hEq2 ▸ hwG0) with ⟨_, _, _, hL2f, _, hR2f, hEv2⟩
    have hInLj2 : AtlasInChart O₂F.OY (hL.f (i2, y2)) j :=
      (h3b2_same_trans hAF hL2f (h3b2_same_trans hAF (h3b2_same_symm hAF hR2f) (h3b2_in_coord hInRj))).1
    have hInRj1 : AtlasInChart O₂F.OY (hR.f (i, y)) j := by
      have hSame12 : AtlasSame O₂F.OY O₂F.phiY (hR.f (i, y)) (hL.f (i, y)) := by
        rcases hEval i y bF hyV hIn1 (hEq1 ▸ hwG0) with ⟨_, _, _, hL1f, _, hR1f, _⟩
        exact h3b2_same_trans hAF hR1f (h3b2_same_symm hAF hL1f)
      exact (h3b2_same_trans hAF hSame12 (h3b2_in_coord hInLj)).1
    rcases hEv1 j hInLj hInRj1 with ⟨hLu1, hLs1, _, _⟩
    rcases hEv2 j hInLj2 hInRj with ⟨_, _, hRu2, hRs2⟩
    have hCoc := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i2 (r2M (p2 bF)) (r2M (p2 bF)) y y2 hyV hy2V hS12 hIn1 hIn2
    have hwU : atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) ∈ O₂.UY (r2M (p2 bF)) :=
      (hA2.2.1 _ _).2 (hA2.2.2.2.2.1 _ _ hIn1)
    have hc2kk : O₂.cY (r2M (p2 bF)) (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF))) = 1 :=
      (h3b2_cal hO₂).1.2.1.1.2.1 _ _ hwU
    have ha2kk : O₂.u1Shift (r2M (p2 bF)) (r2M (p2 bF)) (atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF))) = 0 :=
      (h3b2_cal hO₂).2.2.2.1.2.1 _ _ hwU
    have hu_h : h.unit i2 (r2M (p2 bF)) y2 * O₁.cY i i2 y = h.unit i (r2M (p2 bF)) y := by
      simpa [opToCalibratedAffine, hc2kk] using hCoc.1
    have hs_h : (h.unit i2 (r2M (p2 bF)) y2)⁻¹ * O₁.u1Shift i i2 y + h.shift i2 (r2M (p2 bF)) y2 =
        h.shift i (r2M (p2 bF)) y := by
      simpa [opToCalibratedAffine, hc2kk, ha2kk] using hCoc.2
    have hEqW : atlasCoord O₂.phiY (h.f (i2, y2)) (r2M (p2 bF)) = atlasCoord O₂.phiY (h.f (i, y)) (r2M (p2 bF)) :=
      hEq2.trans hEq1.symm
    rw [hEqW] at hRu2 hRs2
    refine ⟨?_, ?_⟩
    · change hR.unit i2 j y2 * O₁.cY i i2 y = hL.unit i j y
      rw [hRu2, hLu1, mul_assoc, hu_h]
    · change (hR.unit i2 j y2)⁻¹ * O₁.u1Shift i i2 y + hR.shift i2 j y2 = hL.shift i j y
      rw [hRu2, hRs2, hLs1, mul_inv_rev, mul_comm (h.unit i2 (r2M (p2 bF)) y2)⁻¹,
        mul_assoc, ← add_assoc, ← mul_add, hs_h]

/-! ### Section 4: Clause (6) — Moving 2-Step Source-Refinement Germ Composition -/

private lemma h3b2_from_fInv_sky {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO' : IsIndependentOperatorObjectV2 Λ O') (hR : IsOpFiniteRefinementV2 O O' ref)
    (hFV : h_from.Vsrc = O'.UY) (hFF : h_from.f = fun p => (ref p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_from.Vtgt h_from.fInv
      (O.Q 0 a b z) (O'.Q 0 a' b' z') := by
  intro a b z
  rcases (hR.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hk, hS⟩
  have hyU : atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ O'.UY k :=
    ((h3b2_cal hO').1.1.2.1 k _).2 ((h3b2_cal hO').1.1.2.2.2.2.1 _ k hk)
  refine ⟨a, b, z, hFc.2.2.2.2.2.2.2.1 (O'.Q 0 a b z) (O.Q 0 a b z)
    ⟨(k, atlasCoord O'.phiY (O'.Q 0 a b z) k), h3b2_in_coord hk, hFV ▸ hyU, ?_⟩⟩
  dsimp only [opToCalibratedAffine]; rw [hFF]; exact hS

theorem S_j_6e_h3b2_moving_ref_germ_helpers_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1) :
    T_j_6e_h3b2_moving_ref_germ_helpers_v1 := by
  refine ⟨fun hC₁ hC₂ hh₁ hb₁ hh₂ hb₂ => h3b2_fixed_mark_unique h57 hAffGerm hC₁ hC₂ hh₁ hb₁ hh₂ hb₂,
    fun hC₁ hC₂ hRec₂ hh hb => h3b2_recovers_of_fixed_mark h57 hC₁ hC₂ hRec₂ hh hb,
    fun hρ hAdm => h3b2_recovers_of_adm hρ hAdm,
    fun hO₁ hR2 hN1 hN2 => h3b2_near_trans hO₁ hR2 hN1 hN2,
    fun hO₁ hO₂ hO₂M hO₂F hRM hRPF hRF hSky2 hSkyM hSkyF hNearM hNearPF hNearF
        hTMb hTMV hTMI hTMc hTMcov hTFMb hTFMV hTFMI hTFMc hTFMcov hTFb hTFV hTFI hTFc hTFcov hArr =>
      h3b2_to_comp_germ hAffGerm hO₁ hO₂ hO₂M hO₂F hRM hRPF hRF hSky2 hSkyM hSkyF hNearM hNearPF hNearF
        hTMb hTMV hTMI hTMc hTMcov hTFMb hTFMV hTFMI hTFMc hTFMcov hTFb hTFV hTFI hTFc hTFcov hArr,
    ?_⟩
  intro Λ ι αM αF κ _ _ O₁ O₁M O₁F C₂ r1M p1 h_fromM h_fromFM h_fromF ρ E φ ψ h s
    hO₁ hO₁M hO₁F hC₂ hRM hRPF hFMb hFMV hFMF hFMc hFFMb hFFMV hFFMF hFFMc hFFb hFFc hArr
  let C₁ := opToCalibratedAffine O₁; let C₁M := opToCalibratedAffine O₁M; let C₁F := opToCalibratedAffine O₁F
  have hC₁ := h3b2_cal hO₁; have hC₁M := h3b2_cal hO₁M; have hC₁F := h3b2_cal hO₁F
  have hCompArr := (hAffGerm.2.2.2.1.2.2.1 hC₁F hC₁M hC₁ hFFMb hFFMc (h3b2_cmp_to_arrow hFMc)
    (by simpa [opToCalibratedAffine, hFFMb] using h3b2_from_fInv_sky hO₁F hRPF hFFMV hFFMF hFFMc)
    (by simpa [opToCalibratedAffine, hFMb] using h3b2_from_fInv_sky hO₁M hRM hFMV hFMF hFMc)).1
  have hCompB : (h4CompAffHom C₁M h_fromFM h_fromM).base = id := by
    funext u; simp [h4CompAffHom, hFMb, hFFMb]
  have hCompCmp : IsCalibratedAffineComparison C₁F C₁ (h4CompAffHom C₁M h_fromFM h_fromM) :=
    h3b2_arrow_to_cmp hCompB hCompArr
  have hFromEq : CalibratedAffineComparisonGermEq C₁F C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h_fromF :=
    h3b2_fixed_mark_unique h57 hAffGerm hC₁F hC₁ hCompCmp hCompB hFFc hFFb
  have hAssoc := hAffGerm.2.2.2.1.1 hC₁F hC₁M hC₁ hC₂ hFFMc hFMc hArr
  have hL_to_M : CalibratedAffineComparisonGermEq C₁F C₂
      (h4CompAffHom C₁M h_fromFM (h4CompAffHom C₁ h_fromM h))
      (h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h) := by
    refine hAffGerm.2.1.2.1 hC₁F ?_ hAssoc
    intro i y j hy hIn
    have hEx1 : ∃ j1, AtlasInChart C₁M.O (h_fromFM.f (i, y)) j1 ∧
        atlasCoord C₁M.phi (h_fromFM.f (i, y)) j1 ∈ (h4CompAffHom C₁ h_fromM h).Vsrc j1 := hy.2
    have hUnit : (h4CompAffHom C₁M h_fromFM (h4CompAffHom C₁ h_fromM h)).unit i j y =
        (h4CompAffHom C₁ h_fromM h).unit hEx1.choose j (atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose) *
          h_fromFM.unit i hEx1.choose y := h3b2_comp_unit C₁M h_fromFM (h4CompAffHom C₁ h_fromM h) i j y hEx1
    have hIn1 : AtlasInChart C₂.O ((h4CompAffHom C₁ h_fromM h).f
        (hEx1.choose, atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose)) j := by
      have hf := h3b2_comp_f C₁M h_fromFM (h4CompAffHom C₁ h_fromM h) i y hEx1
      rwa [← hf]
    have hEx2 : ∃ j2, AtlasInChart C₁.O (h_fromM.f (hEx1.choose, atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose)) j2 ∧
        atlasCoord C₁.phi (h_fromM.f (hEx1.choose, atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose)) j2 ∈ h.Vsrc j2 :=
      hEx1.choose_spec.2.2
    have hUnit2 : (h4CompAffHom C₁ h_fromM h).unit hEx1.choose j (atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose) =
        h.unit hEx2.choose j (atlasCoord C₁.phi (h_fromM.f (hEx1.choose, atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose)) hEx2.choose) *
          h_fromM.unit hEx1.choose hEx2.choose (atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose) :=
      h3b2_comp_unit C₁ h_fromM h hEx1.choose j _ hEx2
    have hIn2 : AtlasInChart C₂.O (h.f (hEx2.choose,
        atlasCoord C₁.phi (h_fromM.f (hEx1.choose, atlasCoord C₁M.phi (h_fromFM.f (i, y)) hEx1.choose)) hEx2.choose)) j := by
      have hf := h3b2_comp_f C₁ h_fromM h hEx1.choose _ hEx2
      rwa [← hf]
    rw [hUnit, hUnit2]
    exact mul_ne_zero (mul_ne_zero (hArr.2.2.2.2.2.2.2.2.2.2.2.1 _ _ j hEx2.choose_spec.2 hIn2).1
      (hFMc.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hEx1.choose_spec.2.1 hEx2.choose_spec.1).1)
      (hFFMc.2.2.2.2.2.2.2.2.2.2.1 i y hEx1.choose hy.1 hEx1.choose_spec.1).1
  have hCong : CalibratedAffineComparisonGermEq C₁F C₂
      (h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h)
      (h4CompAffHom C₁ h_fromF h) :=
    hAffGerm.2.2.1 hC₁F hC₁ hC₂ (by rw [hCompB]; exact continuousAt_id) (by rw [hCompB, id_eq])
      hCompCmp.2.2.2.1 hFFc.2.2.2.1 hArr.2.2.2.2.1 hArr.2.2.2.2.1
      hCompCmp.2.2.2.2.2.1 hFFc.2.2.2.2.2.1 hArr.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.1
      (fun a b z => let ⟨r1, r2, hr⟩ := hCompCmp.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
        ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), by rw [hCompB, id_eq] at hr; exact (hr a b z).1⟩)
      (fun i y j hy hIn => (hCompCmp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hFFc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      hCompCmp.2.2.2.2.2.2.2.2.2.2.2.1 hFFc.2.2.2.2.2.2.2.2.2.2.2.1
      hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFromEq (hAffGerm.2.1.1 hC₁ hC₂ hArr.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hMap_mid : ∀ p q : αF × P9Pt,
      p.2 ∈ (h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h).Vsrc p.1 →
      q.2 ∈ (h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h).Vsrc q.1 →
      AtlasSame C₁F.O C₁F.phi p q →
      AtlasSame C₂.O C₂.phi
        ((h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h).f p)
        ((h4CompAffHom C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h).f q) := by
    intro p q hp hq hS
    rcases p with ⟨ip, yp⟩; rcases q with ⟨iq, yq⟩
    have hExP := hp.2; have hExQ := hq.2
    have hfP := h3b2_comp_f C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h ip yp hExP
    have hfQ := h3b2_comp_f C₁ (h4CompAffHom C₁M h_fromFM h_fromM) h iq yq hExQ
    rw [hfP, hfQ]
    exact hArr.2.2.2.2.2.2.1.1 _ _ hExP.choose_spec.2 hExQ.choose_spec.2
      (h3b2_same_trans hC₁.1.1 (h3b2_same_symm hC₁.1.1 (h3b2_in_coord hExP.choose_spec.1))
        (h3b2_same_trans hC₁.1.1 (hCompCmp.2.2.2.2.2.1.1 (ip, yp) (iq, yq) hp.1 hq.1 hS)
          (h3b2_in_coord hExQ.choose_spec.1)))
  have hUnit_rhs : ∀ i y j, y ∈ (h4CompAffHom C₁ h_fromF h).Vsrc i →
      AtlasInChart C₂.O ((h4CompAffHom C₁ h_fromF h).f (i, y)) j →
      (h4CompAffHom C₁ h_fromF h).unit i j y ≠ 0 := by
    intro i y j hy hIn
    have hEx := hy.2
    have hu := h3b2_comp_unit C₁ h_fromF h i j y hEx
    have hIn' : AtlasInChart C₂.O (h.f (hEx.choose, atlasCoord C₁.phi (h_fromF.f (i, y)) hEx.choose)) j := by
      have hf := h3b2_comp_f C₁ h_fromF h i y hEx
      rwa [← hf]
    rw [hu]
    exact mul_ne_zero (hArr.2.2.2.2.2.2.2.2.2.2.2.1 _ _ j hEx.choose_spec.2 hIn').1
      (hFFc.2.2.2.2.2.2.2.2.2.2.1 i y hEx.choose hy.1 hEx.choose_spec.1).1
  exact hAffGerm.2.1.2.2 hC₁F hC₂ hMap_mid hUnit_rhs hL_to_M hCong

end ProjectiveTwistorEinsteinGerms.Cards

end
