module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_reality_functor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Connected.Clopen

/-!
# Proof of `T_8_4_ray_affine_reality_v1` (Section 8.4 Blocks LR5–LR6: Grand Lorentzian Reality Equivalence and Contact-Affine Commutation)

Given the antiholomorphic conjugation functor core `T_8_4_ray_reality_functor_v1`, proves:
- Part 3: Five-way Lorentzian reality equivalence for arbitrary independently admitted ray objects
  `S ∈ 𝔖_Λ` (`Λ : ℝ`, `Fintype ι`), plus identity-germ base witness for `σ`-real germs;
- Part 4a: Contact-affine reality involution on Proposition 8.1 chart comparisons;
- Part 4b: Base and Proposition 8.1 contact-affine commutation of reality involutions with
  arbitrary fixed-mark ray comparisons.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma lr5_conjVec_inv {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma lr5_conjAtlasSets_inv {ι : Type} {n : ℕ} (V : ι → Set (Fin n → ℂ)) :
    conjAtlasSets (conjAtlasSets V) = V := by
  funext i; ext y; change conjVec (conjVec y) ∈ V i ↔ y ∈ V i; rw [lr5_conjVec_inv]

private lemma lr5_conjVecField_inv {ι : Type} {n r : ℕ} (T : ι → (Fin n → ℂ) → (Fin r → ℂ)) :
    conjVecField (conjVecField T) = T := by
  funext i y; simp only [conjVecField, lr5_conjVec_inv]

/-! ### Part 3: Grand Lorentzian Reality Equivalence for Arbitrary Ray Objects (`Λ : ℝ`, `Fintype ι`) -/

private lemma lr5_det_fixedTangent_metric : FixedTangent.metric.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)

private lemma lr5_fixedMarkIsometry_id (g h : MetricField) (hgh : h =ᶠ[𝓝 (0 : Point)] g) :
    IsFixedMarkIsometryVia id g h := by
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, ?_⟩
  filter_upwards [hgh] with x hx
  unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  rw [fderiv_id]
  change (LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point))ᵀ * h x *
      LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = g x
  rw [LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact hx

private lemma lr5_fixedMarkIsometry_comp {F₁ F₂ : Point → Point} {g₁ g₂ g₃ : MetricField}
    (h₁ : IsFixedMarkIsometryVia F₁ g₁ g₂) (h₂ : IsFixedMarkIsometryVia F₂ g₂ g₃) :
    IsFixedMarkIsometryVia (fun x => F₂ (F₁ x)) g₁ g₃ := by
  obtain ⟨hF₁_ana, hF₁_0, hF₁_d, hF₁_pb⟩ := h₁
  obtain ⟨hF₂_ana, hF₂_0, hF₂_d, hF₂_pb⟩ := h₂
  have hT₁ : Tendsto F₁ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hF₁_0] using hF₁_ana.continuousAt.tendsto
  refine ⟨hF₂_ana.comp_of_eq hF₁_ana hF₁_0, by dsimp only; rw [hF₁_0, hF₂_0], ?_, ?_⟩
  · have h2 : HasFDerivAt F₂ (ContinuousLinearMap.id ℂ Point) (F₁ 0) := by rwa [hF₁_0]
    simpa using h2.comp (0 : Point) hF₁_d
  · filter_upwards [hF₁_ana.eventually_analyticAt, hT₁.eventually hF₂_ana.eventually_analyticAt,
      hF₁_pb, hT₁.eventually hF₂_pb] with x hx1 hx2 hpb1 hpb2
    unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian at hpb1 hpb2 ⊢
    have hfd : fderiv ℂ (fun y => F₂ (F₁ y)) x = (fderiv ℂ F₂ (F₁ x)).comp (fderiv ℂ F₁ x) :=
      (hx2.differentiableAt.hasFDerivAt.comp x hx1.differentiableAt.hasFDerivAt).fderiv
    rw [hfd]
    have hJ : LinearMap.toMatrix' ((fderiv ℂ F₂ (F₁ x)).comp (fderiv ℂ F₁ x)).toLinearMap =
        LinearMap.toMatrix' (fderiv ℂ F₂ (F₁ x)).toLinearMap *
          LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap :=
      LinearMap.toMatrix'_comp (fderiv ℂ F₂ (F₁ x)).toLinearMap (fderiv ℂ F₁ x).toLinearMap
    rw [hJ, Matrix.transpose_mul]
    calc
      ((LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap)ᵀ *
          (LinearMap.toMatrix' (fderiv ℂ F₂ (F₁ x)).toLinearMap)ᵀ) * g₃ (F₂ (F₁ x)) *
        (LinearMap.toMatrix' (fderiv ℂ F₂ (F₁ x)).toLinearMap *
          LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap)
        = (LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap)ᵀ *
            ((LinearMap.toMatrix' (fderiv ℂ F₂ (F₁ x)).toLinearMap)ᵀ * g₃ (F₂ (F₁ x)) *
              LinearMap.toMatrix' (fderiv ℂ F₂ (F₁ x)).toLinearMap) *
            LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap := by
          simp only [Matrix.mul_assoc]
      _ = (LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap)ᵀ * g₂ (F₁ x) *
            LinearMap.toMatrix' (fderiv ℂ F₁ x).toLinearMap := by rw [hpb2]
      _ = g₁ x := hpb1

private lemma lr5_rayComparableT_iff {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ} :
    RayComparableT S₁ S₂ ↔ ∃ h : RayHom ι κ, IsRayComparisonT S₁ S₂ h := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  constructor
  · rintro ⟨ψ, V, V', f, f', B, hh⟩
    exact ⟨(ψ, V, V', f, f', B), hh⟩
  · rintro ⟨⟨ψ, V, V', f, f', B⟩, hh⟩
    exact ⟨ψ, V, V', f, f', B, hh⟩

private lemma lr5_star_ofReal (Λ : ℝ) : star (Λ : ℂ) = (Λ : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma lr5_rayComparison_isInvolution
    (hFunc : T_8_4_ray_reality_functor_v1) (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge) (hRec : T_4_3_ray_recognition)
    {Λ : ℝ} {ι : Type} (hι : Fintype ι) {S : RayTuple ι} (hS : IsRayObjectT (Λ : ℂ) S)
    {h : RayHom ι ι} (hh : IsRayComparisonT S (conjRayTuple S) h) :
    IsRayRealityInvolution S h := by
  have hΛ : star (Λ : ℂ) = (Λ : ℂ) := lr5_star_ofReal Λ
  have hS_conj : IsRayObjectT (Λ : ℂ) (conjRayTuple S) := hΛ ▸ hFunc.2.1 (Λ : ℂ) ι S hS
  obtain ⟨g, hg, hMark_g⟩ := (hRec (Λ : ℂ) ι hι S hS).1.1
  have hg_conj : RayRecoversT (conjRayTuple S) (conjMetric g) := hFunc.2.2.1 ι S g hg
  have hMark_gc : IsMarkedEinsteinGerm (Λ : ℂ) (conjMetric g) :=
    hΛ ▸ hConj.2.2.2.2.2.2.1 (Λ : ℂ) g hMark_g
  have hh_conj : IsRayComparisonT (conjRayTuple S) S (conjRayHom h) := by
    have h1 := hFunc.2.2.2.1 ι ι S (conjRayTuple S) h hh
    rwa [hFunc.1.1 ι S] at h1
  have hIso₁ : IsFixedMarkIsometryVia h.1 g (conjMetric g) :=
    ((hRec (Λ : ℂ) ι hι S hS).2.2 ι hι (conjRayTuple S) hS_conj g (conjMetric g) hg hg_conj).1 h hh
  have hIso₂ : IsFixedMarkIsometryVia (conjRayHom h).1 (conjMetric g) g :=
    ((hRec (Λ : ℂ) ι hι (conjRayTuple S) hS_conj).2.2 ι hι S hS (conjMetric g) g hg_conj hg).1
      (conjRayHom h) hh_conj
  have hcomp₁ : IsFixedMarkIsometryVia (fun x => (conjRayHom h).1 (h.1 x)) g g :=
    lr5_fixedMarkIsometry_comp hIso₁ hIso₂
  have hcomp₂ : IsFixedMarkIsometryVia (fun x => h.1 ((conjRayHom h).1 x)) (conjMetric g) (conjMetric g) :=
    lr5_fixedMarkIsometry_comp hIso₂ hIso₁
  have hid₁ := lr5_fixedMarkIsometry_id g g EventuallyEq.rfl
  have hid₂ := lr5_fixedMarkIsometry_id (conjMetric g) (conjMetric g) EventuallyEq.rfl
  exact ⟨hh, hh_conj,
    hBridge.2.2.2.2.1 (Λ : ℂ) g g _ id hMark_g hMark_g hcomp₁ hid₁,
    hBridge.2.2.2.2.1 (Λ : ℂ) (conjMetric g) (conjMetric g) _ id hMark_gc hMark_gc hcomp₂ hid₂⟩

private lemma lr5_part3_grand_equiv
    (hFunc : T_8_4_ray_reality_functor_v1) (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge) (hRecEq : T_8_4_record_reality_equiv)
    (hRecInv : T_4_1_record_fixed_mark_invariant) (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (Λ : ℝ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT (Λ : ℂ) S)
    (g : MetricField) (hg : RayRecoversT S g) :
    ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
        ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
      FixedMarkIsometric g (conjMetric g)) ∧
    (FixedMarkIsometric g (conjMetric g) ↔
      IsLorentzRealRecordPair (Λ : ℂ)
        (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
    (IsLorentzRealRecordPair (Λ : ℂ)
        (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
      RayComparableT S (conjRayTuple S)) ∧
    (RayComparableT S (conjRayTuple S) ↔
      ∃ h : RayHom ι ι, IsRayRealityInvolution S h) ∧
    (IsLorentzRealGerm g →
      ∃ h : RayHom ι ι, IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id) ∧
    (IsLorentzRealGerm g →
      ∀ h : RayHom ι ι, IsRayComparisonT S (conjRayTuple S) h →
        IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id) := by
  have hΛ : star (Λ : ℂ) = (Λ : ℂ) := lr5_star_ofReal Λ
  have hS_conj : IsRayObjectT (Λ : ℂ) (conjRayTuple S) := hΛ ▸ hFunc.2.1 (Λ : ℂ) ι S hS
  have hg_conj : RayRecoversT (conjRayTuple S) (conjMetric g) := hFunc.2.2.1 ι S g hg
  have hMark_g : IsMarkedEinsteinGerm (Λ : ℂ) g := (hP81.2.2.2.2.1 (Λ : ℂ) ι hι S hS g hg).1
  have hMark_gc : IsMarkedEinsteinGerm (Λ : ℂ) (conjMetric g) :=
    hΛ ▸ hConj.2.2.2.2.2.2.1 (Λ : ℂ) g hMark_g
  have hdet_g : (g 0).det ≠ 0 := by rw [hMark_g.2.2.1]; exact lr5_det_fixedTangent_metric
  have hRecConj : ∀ r : ℕ,
      germPlusRecord (Λ : ℂ) (conjMetric g) r = recordConjPlus r (germMinusRecord (Λ : ℂ) g r) ∧
      germMinusRecord (Λ : ℂ) (conjMetric g) r = recordConjMinus r (germPlusRecord (Λ : ℂ) g r) := by
    intro r
    have h := hConj.2.2.2.2.2.2.2.2.2.1 (Λ : ℂ) g hMark_g.1 hdet_g r
    rwa [hΛ] at h
  have h_i_iff_iii :
      (∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
        ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) := by
    constructor
    · rintro ⟨gR, hgR, h, hh_comp, hgh⟩
      have hMark_h : IsMarkedEinsteinGerm (Λ : ℂ) h := hBridge.2.2.2.1 Λ h gR hgR hh_comp
      exact (hRecEq.2.2.2.2.2.2.2.2.2 (Λ : ℂ) g hMark_g).mp ⟨h, hMark_h, hh_comp.2.1, hgh⟩
    · intro hreal
      obtain ⟨h, hMark_h, hreal_h, hgh⟩ := (hRecEq.2.2.2.2.2.2.2.2.2 (Λ : ℂ) g hMark_g).mpr hreal
      obtain ⟨hgR, hcomp⟩ := hBridge.2.1 Λ h hMark_h hreal_h
      exact ⟨restrictToRealMetric h, hgR, h, hcomp, hgh⟩
  have h_iii_to_p81 :
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
      FixedMarkIsometric g (conjMetric g) ∧ RayComparableT S (conjRayTuple S) := by
    intro hreal
    have hp : germPlusRecord (Λ : ℂ) g = germPlusRecord (Λ : ℂ) (conjMetric g) := by
      funext r
      rw [(hRecConj r).1, hreal.2 r, hConj.2.2.2.1 r]
    have hm : germMinusRecord (Λ : ℂ) g = germMinusRecord (Λ : ℂ) (conjMetric g) := by
      funext r
      rw [(hRecConj r).2, ← hreal.2 r]
    obtain ⟨χ₁, ψ₁, χ₂, ψ₂, h, _, _, _, _, _, _, hIso, _, hh, _⟩ :=
      hP81.1 (Λ : ℂ) ι ι hι hι S (conjRayTuple S) hS hS_conj g (conjMetric g) hg hg_conj hp hm
    exact ⟨⟨χ₂ ∘ ψ₁, hIso⟩, lr5_rayComparableT_iff.mpr ⟨h, hh⟩⟩
  have h_ii_iff_iii :
      FixedMarkIsometric g (conjMetric g) ↔
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) := by
    constructor
    · intro hgc
      obtain ⟨_, hm⟩ := hRecInv (Λ : ℂ) g (conjMetric g) hMark_g hMark_gc hgc
      refine ⟨hΛ, fun r => ?_⟩
      rw [← (hRecConj r).2]
      exact congrFun hm r
    · intro hreal
      exact (h_iii_to_p81 hreal).1
  have h_iii_iff_iv :
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
      RayComparableT S (conjRayTuple S) := by
    constructor
    · intro hreal
      exact (h_iii_to_p81 hreal).2
    · intro hcomp
      obtain ⟨h, hh⟩ := lr5_rayComparableT_iff.mp hcomp
      have hIso : IsFixedMarkIsometryVia h.1 g (conjMetric g) :=
        ((hRec (Λ : ℂ) ι hι S hS).2.2 ι hι (conjRayTuple S) hS_conj g (conjMetric g) hg hg_conj).1 h hh
      exact h_ii_iff_iii.mp ⟨h.1, hIso⟩
  have h_iv_iff_v :
      RayComparableT S (conjRayTuple S) ↔ ∃ h : RayHom ι ι, IsRayRealityInvolution S h := by
    constructor
    · intro hcomp
      obtain ⟨h, hh⟩ := lr5_rayComparableT_iff.mp hcomp
      exact ⟨h, lr5_rayComparison_isInvolution hFunc hConj hBridge hRec hι hS hh⟩
    · rintro ⟨h, hh⟩
      exact lr5_rayComparableT_iff.mpr ⟨h, hh.1⟩
  refine ⟨h_i_iff_iii.trans h_ii_iff_iii.symm, h_ii_iff_iii, h_iii_iff_iv, h_iv_iff_v, ?_, ?_⟩
  · intro hreal_g
    have hgc : conjMetric g =ᶠ[𝓝 (0 : Point)] g := (hConj.2.1 g).mp hreal_g
    have hid : IsFixedMarkIsometryVia id g (conjMetric g) := lr5_fixedMarkIsometry_id g (conjMetric g) hgc
    obtain ⟨h, hh, hbase⟩ :=
      ((hRec (Λ : ℂ) ι hι S hS).2.2 ι hι (conjRayTuple S) hS_conj g (conjMetric g) hg hg_conj).2.1 id hid
    exact ⟨h, lr5_rayComparison_isInvolution hFunc hConj hBridge hRec hι hS hh, hbase⟩
  · intro hreal_g h hh
    have hinv := lr5_rayComparison_isInvolution hFunc hConj hBridge hRec hι hS hh
    have hgc : conjMetric g =ᶠ[𝓝 (0 : Point)] g := (hConj.2.1 g).mp hreal_g
    have hid : IsFixedMarkIsometryVia id g (conjMetric g) := lr5_fixedMarkIsometry_id g (conjMetric g) hgc
    have hIso : IsFixedMarkIsometryVia h.1 g (conjMetric g) :=
      ((hRec (Λ : ℂ) ι hι S hS).2.2 ι hι (conjRayTuple S) hS_conj g (conjMetric g) hg hg_conj).1 h hh
    exact ⟨hinv, hBridge.2.2.2.2.1 (Λ : ℂ) g (conjMetric g) h.1 id hMark_g hMark_gc hIso hid⟩


/-! ### Part 4: Contact-Affine Reality Involution and Commutation with Proposition 8.1 Comparisons -/

private lemma lr5_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma lr5_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1,
   by rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1⟩

private lemma lr5_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private lemma lr5_atlasIn_congr {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {V : ι → Set (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasIn O φ V p ↔ AtlasIn O φ V q :=
  ⟨fun ⟨r, hpr, hrV⟩ => ⟨r, lr5_atlasSame_trans hA (lr5_atlasSame_symm hA hpq) hpr, hrV⟩,
   fun ⟨r, hqr, hrV⟩ => ⟨r, lr5_atlasSame_trans hA hpq hqr, hrV⟩⟩

private lemma lr5_atlasMapsTo_congr {ι κ : Type} {n m : ℕ}
    {U₁ : ι → Set (Fin n → ℂ)} {O₁ : ι → ι → Set (Fin n → ℂ)}
    {φ₁ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U₂ : κ → Set (Fin m → ℂ)} {O₂ : κ → κ → Set (Fin m → ℂ)}
    {φ₂ : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hA₁ : IsHoloAtlas n U₁ O₁ φ₁) (hA₂ : IsHoloAtlas m U₂ O₂ φ₂)
    {p₁ p₂ : ι × (Fin n → ℂ)} {q₁ q₂ : κ × (Fin m → ℂ)}
    (hp : AtlasSame O₁ φ₁ p₁ p₂) (hq : AtlasSame O₂ φ₂ q₁ q₂) :
    AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p₁ q₁ ↔ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p₂ q₂ :=
  ⟨fun ⟨p₀, hp1, hp0V, hf1⟩ =>
      ⟨p₀, lr5_atlasSame_trans hA₁ (lr5_atlasSame_symm hA₁ hp) hp1, hp0V,
        lr5_atlasSame_trans hA₂ hf1 hq⟩,
   fun ⟨p₀, hp2, hp0V, hf2⟩ =>
      ⟨p₀, lr5_atlasSame_trans hA₁ hp hp2, hp0V,
        lr5_atlasSame_trans hA₂ hf2 (lr5_atlasSame_symm hA₂ hq)⟩⟩

private lemma lr5_p1_unit_disk (a : Bool) (w : ℂ) :
    ∃ a' w', P1Same a w a' w' ∧ w' ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hw : ‖w‖ ≤ 1
  · exact ⟨a, w, Or.inl ⟨rfl, rfl⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  · have hw : 1 < ‖w‖ := lt_of_not_ge hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    refine ⟨!a, w⁻¹, Or.inr ⟨by cases a <;> decide, hw0, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hw.le

private def lr5_idRayHom {ι : Type} (S : RayTuple ι) : RayHom ι ι :=
  match S with
  | (U, _, _, _, _, _, G, _, _, _, _) =>
    (id, U, U, id, id, G)

private lemma lr5_idRayHom_isComparison {Λ : ℂ} {ι : Type} {S : RayTuple ι}
    (hS : IsRayObjectT Λ S) :
    IsRayComparisonT S S (lr5_idRayHom S) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨⟨⟨hAtlas, hCont, ⟨W, hW, hHol⟩, _⟩, hG, hH, hI, hAff, _, _, _, _⟩, _, _, _⟩ := hS
  have hInU : ∀ x ∈ W, ∀ a b z, AtlasIn O φ U (Q x a b z) := by
    intro x hx a b z
    obtain ⟨j, hj, _⟩ := hHol a b (x, z) ⟨hx, mem_univ _⟩
    have hin : AtlasInChart O (Q x a b z) j := hj.self_of_nhds
    refine ⟨(j, atlasCoord φ (Q x a b z) j), ⟨hin, rfl⟩, ?_⟩
    exact (hAtlas.2.1 j (Q x a b z).1).2 (hAtlas.2.2.2.2.1 (Q x a b z).1 j hin)
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0,
    ⟨fun i => ⟨hAtlas.1 i, Subset.rfl⟩, ?_⟩,
    ⟨fun i => ⟨hAtlas.1 i, Subset.rfl⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨a, b, z, rfl⟩; exact hInU 0 (mem_of_mem_nhds hW) a b z
  · rintro p ⟨a, b, z, rfl⟩; exact hInU 0 (mem_of_mem_nhds hW) a b z
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact (hAtlas.2.1 p.1 p.1).1.mem_nhds (by rw [(hAtlas.2.2.1 p.1).1]; exact hp)
    · have heq : (fun y' => atlasCoord φ (p.1, y') p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hAtlas.1 p.1).mem_nhds hp] with y' hy'
        exact (hAtlas.2.2.1 p.1).2 y' hy'
      exact differentiableAt_id.congr_of_eventuallyEq heq
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact (hAtlas.2.1 p.1 p.1).1.mem_nhds (by rw [(hAtlas.2.2.1 p.1).1]; exact hp)
    · have heq : (fun y' => atlasCoord φ (p.1, y') p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hAtlas.1 p.1).mem_nhds hp] with y' hy'
        exact (hAtlas.2.2.1 p.1).2 y' hy'
      exact differentiableAt_id.congr_of_eventuallyEq heq
  · intro p q ⟨p₀, hp0, hp0U, hp0q⟩
    exact ⟨p₀, lr5_atlasSame_symm hAtlas hp0q, hp0U, lr5_atlasSame_symm hAtlas hp0⟩
  · intro p q ⟨p₀, hp0, hp0U, hp0q⟩
    exact ⟨p₀, lr5_atlasSame_symm hAtlas hp0q, hp0U, lr5_atlasSame_symm hAtlas hp0⟩
  · intro i y j hy hij
    have hc_ne : c i j y ≠ 0 := by
      intro hz
      have hcoc := hCont.1.2.2 i j i y hij (hAtlas.2.2.2.2.1 i j hij)
      rw [hz, mul_zero, hCont.1.2.1 i y hy] at hcoc
      exact zero_ne_one hcoc
    exact ⟨c i j y, hc_ne, fun w => hCont.2.2.2.2 i j y hij w⟩
  · filter_upwards [hW] with x hx
    refine ⟨Prod.mk, Prod.mk, fun a b z => ?_⟩
    obtain ⟨p₀, hp₀, hp₀U⟩ := hInU x hx a b z
    exact ⟨p₀, hp₀, hp₀U, lr5_atlasSame_symm hAtlas hp₀⟩
  · intro i j a b
    exact (hG.1 i j a b).mono fun _ hy => hy.2
  · intro i i₂ j j₂ y y₂ _ _ hsame hij hi₂j₂
    have h1 : y₂ = φ i i₂ y := hsame.2.symm
    have h2 : φ i i₂ y ∈ O i₂ j₂ := by rw [← h1]; exact hi₂j₂
    have h3 : φ i j y ∈ O j j₂ := by
      have hji : φ i j y ∈ O j i := hAtlas.2.2.2.2.1 i j hij
      have h1' : y ∈ O i j₂ := (hAtlas.2.2.2.2.2.2.1 i i₂ j₂ y hsame.1 h2).1
      have h2' : φ j i (φ i j y) ∈ O i j₂ := by rw [hAtlas.2.2.2.2.2.1 i j y hij]; exact h1'
      exact (hAtlas.2.2.2.2.2.2.1 j i j₂ (φ i j y) hji h2').1
    rw [h1, hG.2.2 i i₂ j₂ y hsame.1 h2]
    change G i j₂ y = G j j₂ (φ i j y) * G i j y
    exact (hG.2.2 i j j₂ y hij h3).symm
  · intro i j y hy hij
    have hdet : (G i j y).det ≠ 0 := by
      intro hz
      have hcoc := hG.2.2 i j i y hij (hAtlas.2.2.2.2.1 i j hij)
      have hd := congrArg Matrix.det hcoc
      rw [Matrix.det_mul, hz, mul_zero, hG.2.1 i y hy, Matrix.det_one] at hd
      exact zero_ne_one hd
    obtain ⟨a_aff, e_aff, he_ne, hT_eq, hY_eq⟩ := hAff.2.2 i j y hij
    refine ⟨hH.2.2 i j y hij, hdet, ?_, ⟨e_aff, he_ne, hT_eq⟩, ⟨a_aff, hY_eq⟩⟩
    exact (hI.2 i j y hij hy ((hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hij))).symm

/-! ### Part 4a: Contact-Affine Reality Involution on Proposition 8.1 Chart Comparisons -/

private lemma lr5_part4a
    (hFunc : T_8_4_ray_reality_functor_v1)
    (hCalThm : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (Λ : ℝ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT (Λ : ℂ) S)
    (J : RayHom ι ι) (hJ : IsRayRealityInvolution S J)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hCal : IsContactDualTranslation S V Tcal) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i j : ι) (C C_rev : P81SourceComparison),
        AtlasInChart O (Q 0 a b z₀) i →
        let y₀ := atlasCoord φ (Q 0 a b z₀) i
        y₀ ∈ C.ray.source → C.ray y₀ ∈ C_rev.ray.source →
        IsProp81ChartComparison S (conjRayTuple S)
          V Tcal (conjAtlasSets V) (conjVecField Tcal) J i j C →
        IsProp81ChartComparison (conjRayTuple S) S
          (conjAtlasSets V) (conjVecField Tcal) V Tcal (conjRayHom J) j i C_rev →
        (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
          U ⊆ (C.comp C_rev).ray.source ∧
          Set.EqOn (C.comp C_rev).ray (P81SourceComparison.identity U hU).ray U ∧
          Set.EqOn (C.comp C_rev).unit (P81SourceComparison.identity U hU).unit U ∧
          Set.EqOn (C.comp C_rev).shift (P81SourceComparison.identity U hU).shift U ∧
          Set.EqOn (C.comp C_rev).affine
            (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
        (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
          W ⊆ C_rev.ray.source ∧ W ⊆ C.inverse.ray.source ∧
          Set.EqOn C_rev.ray C.inverse.ray W ∧
          Set.EqOn C_rev.unit C.inverse.unit W ∧
          Set.EqOn C_rev.shift C.inverse.shift W ∧
          Set.EqOn C_rev.affine C.inverse.affine (W ×ˢ Set.univ))) ∧
      (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (C : P81SourceComparison),
        AtlasInChart O (Q 0 a b z₀) i →
        let y₀ := atlasCoord φ (Q 0 a b z₀) i
        y₀ ∈ C.ray.source → C.ray y₀ ∈ (conjP81Comparison C).ray.source →
        IsProp81ChartComparison S (conjRayTuple S)
          V Tcal (conjAtlasSets V) (conjVecField Tcal) J i i C →
        (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
          U ⊆ (C.comp (conjP81Comparison C)).ray.source ∧
          Set.EqOn (C.comp (conjP81Comparison C)).ray
            (P81SourceComparison.identity U hU).ray U ∧
          Set.EqOn (C.comp (conjP81Comparison C)).unit
            (P81SourceComparison.identity U hU).unit U ∧
          Set.EqOn (C.comp (conjP81Comparison C)).shift
            (P81SourceComparison.identity U hU).shift U ∧
          Set.EqOn (C.comp (conjP81Comparison C)).affine
            (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
        (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
          W ⊆ (conjP81Comparison C).ray.source ∧ W ⊆ C.inverse.ray.source ∧
          Set.EqOn (conjP81Comparison C).ray C.inverse.ray W ∧
          Set.EqOn (conjP81Comparison C).unit C.inverse.unit W ∧
          Set.EqOn (conjP81Comparison C).shift C.inverse.shift W ∧
          Set.EqOn (conjP81Comparison C).affine C.inverse.affine (W ×ˢ Set.univ))) := by
  have hΛ : star (Λ : ℂ) = (Λ : ℂ) := lr5_star_ofReal Λ
  have hS_conj : IsRayObjectT (Λ : ℂ) (conjRayTuple S) := hΛ ▸ hFunc.2.1 (Λ : ℂ) ι S hS
  have hCal_conj : IsContactDualTranslation (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal) :=
    hFunc.2.2.2.2.2.1 ι S V Tcal hCal
  have hIdCmp : IsRayComparisonT S S (lr5_idRayHom S) := lr5_idRayHom_isComparison hS
  rcases S with ⟨U_at, O, φ, α, c, Q, G, H, I, Y, T⟩
  let S' : RayTuple ι := (U_at, O, φ, α, c, Q, G, H, I, Y, T)
  have hAtlas := hS.1.1.1
  have hGen : ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i j : ι) (C C_rev : P81SourceComparison),
      AtlasInChart O (Q 0 a b z₀) i →
      let y₀ := atlasCoord φ (Q 0 a b z₀) i
      y₀ ∈ C.ray.source → C.ray y₀ ∈ C_rev.ray.source →
      IsProp81ChartComparison S' (conjRayTuple S')
        V Tcal (conjAtlasSets V) (conjVecField Tcal) J i j C →
      IsProp81ChartComparison (conjRayTuple S') S'
        (conjAtlasSets V) (conjVecField Tcal) V Tcal (conjRayHom J) j i C_rev →
      (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
        U ⊆ (C.comp C_rev).ray.source ∧
        Set.EqOn (C.comp C_rev).ray (P81SourceComparison.identity U hU).ray U ∧
        Set.EqOn (C.comp C_rev).unit (P81SourceComparison.identity U hU).unit U ∧
        Set.EqOn (C.comp C_rev).shift (P81SourceComparison.identity U hU).shift U ∧
        Set.EqOn (C.comp C_rev).affine
          (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
      (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
        W ⊆ C_rev.ray.source ∧ W ⊆ C.inverse.ray.source ∧
        Set.EqOn C_rev.ray C.inverse.ray W ∧
        Set.EqOn C_rev.unit C.inverse.unit W ∧
        Set.EqOn C_rev.shift C.inverse.shift W ∧
        Set.EqOn C_rev.affine C.inverse.affine (W ×ˢ Set.univ)) := by
    intro a b z₀ i j C C_rev hi y₀ hsrc1 hsrc2 hC hC_rev
    constructor
    · have hyU : y₀ ∈ U_at i := (hAtlas.2.1 i (Q 0 a b z₀).1).2 (hAtlas.2.2.2.2.1 (Q 0 a b z₀).1 i hi)
      have hyV : y₀ ∈ V i := (hC.2.2.1 y₀ hsrc1).2.1
      have hself : AtlasInChart O (i, y₀) i := by
        change y₀ ∈ O i i; rw [(hAtlas.2.2.1 i).1]; exact hyU
      have hcoord : atlasCoord φ (i, y₀) i = y₀ := (hAtlas.2.2.1 i).2 y₀ hyU
      obtain ⟨C_id, hsrc_id, hC_id⟩ :=
        hCalThm.2.2.2 (Λ : ℂ) ι ι hι hι S' S' (lr5_idRayHom S') hS hS hIdCmp
          V Tcal V Tcal hCal hCal a b z₀ i i hi hyU hyV hself
          (by change atlasCoord φ (i, y₀) i ∈ U_at i; rw [hcoord]; exact hyU)
          (by change atlasCoord φ (i, y₀) i ∈ V i; rw [hcoord]; exact hyV)
      obtain ⟨U₁, hU₁_open, hy_U₁, hU₁_sub1, _, hR₁, hUn₁, hSh₁, hAf₁⟩ :=
        hP81.2.2.1.1 (Λ : ℂ) ι ι ι hι hι hι S' (conjRayTuple S') S'
          J (conjRayHom J) (lr5_idRayHom S') hS hS_conj hS hJ.1 hJ.2.1 hIdCmp hJ.2.2.1
          V Tcal (conjAtlasSets V) (conjVecField Tcal) V Tcal hCal hCal_conj hCal
          a b z₀ i j i C C_rev C_id hi hsrc1 hsrc2 hsrc_id hC hC_rev hC_id
      obtain ⟨U₂, hU₂_open, hy_U₂, _, hR₂, hUn₂, hSh₂, hAf₂⟩ :=
        hP81.2.2.1.2.1 (Λ : ℂ) ι hι S' (lr5_idRayHom S') hS hIdCmp EventuallyEq.rfl
          V Tcal hCal a b z₀ i C_id hi hsrc_id hC_id
      refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hy_U₁, hy_U₂⟩,
        inter_subset_left.trans hU₁_sub1, ?_, ?_, ?_, ?_⟩
      · intro y hy; exact (hR₁ hy.1).trans (hR₂ hy.2)
      · intro y hy; exact (hUn₁ hy.1).trans (hUn₂ hy.2)
      · intro y hy; exact (hSh₁ hy.1).trans (hSh₂ hy.2)
      · intro p hp; exact (hAf₁ ⟨hp.1.1, hp.2⟩).trans (hAf₂ ⟨hp.1.2, hp.2⟩)
    · exact hP81.2.2.1.2.2 (Λ : ℂ) ι ι hι hι S' (conjRayTuple S') J (conjRayHom J)
        hS hS_conj hJ.1 hJ.2.1 hJ.2.2.1 V Tcal (conjAtlasSets V) (conjVecField Tcal)
        hCal hCal_conj a b z₀ i j C C_rev hi hsrc1 hsrc2 hC hC_rev
  refine ⟨hGen, ?_⟩
  intro a b z₀ i C hi y₀ hsrc1 hsrc2 hC
  have hC_conj : IsProp81ChartComparison (conjRayTuple S') S'
      (conjAtlasSets V) (conjVecField Tcal) V Tcal (conjRayHom J) i i (conjP81Comparison C) := by
    have h1 := hFunc.2.2.2.2.2.2.2.1 ι ι S' (conjRayTuple S') V Tcal (conjAtlasSets V) (conjVecField Tcal) J i i C hC
    rwa [hFunc.1.1 ι S', lr5_conjAtlasSets_inv V, lr5_conjVecField_inv Tcal] at h1
  exact hGen a b z₀ i i C (conjP81Comparison C) hi hsrc1 hsrc2 hC hC_conj

/-! ### Part 4b Helpers: Atlas Holomorphy, Limits, Central-Sky Surjectivity, and Composition of Ray Comparisons -/

private lemma lr5_atlasHolAt_inChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {F : E → ι × (Fin 5 → ℂ)} {x₀ : E} {j : ι}
    (hHol : ∃ k, IsAtlasHolAt O φ F x₀ k) (hj : AtlasInChart O (F x₀) j) :
    IsAtlasHolAt O φ F x₀ j := by
  obtain ⟨k, hk_ev, hk_diff⟩ := hHol
  have hk0 : AtlasInChart O (F x₀) k := hk_ev.self_of_nhds
  let g : E → Fin 5 → ℂ := fun y => atlasCoord φ (F y) k
  have hg_in : g x₀ ∈ O k j := by
    have h1 : g x₀ ∈ O k (F x₀).1 := hA.2.2.2.2.1 (F x₀).1 k hk0
    have h2 : φ k (F x₀).1 (g x₀) ∈ O (F x₀).1 j := by
      change φ k (F x₀).1 (φ (F x₀).1 k (F x₀).2) ∈ O (F x₀).1 j
      rw [hA.2.2.2.2.2.1 (F x₀).1 k (F x₀).2 hk0]; exact hj
    exact (hA.2.2.2.2.2.2.1 k (F x₀).1 j (g x₀) h1 h2).1
  have hEv : ∀ᶠ y in 𝓝 x₀, AtlasInChart O (F y) k ∧ g y ∈ O k j :=
    hk_ev.and (hk_diff.continuousAt.tendsto.eventually ((hA.2.1 k j).1.mem_nhds hg_in))
  refine ⟨hEv.mono fun y hy => (hA.2.2.2.2.2.2.1 (F y).1 k j (F y).2 hy.1 hy.2).1, ?_⟩
  have heq : (fun y => atlasCoord φ (F y) j) =ᶠ[𝓝 x₀] (fun y => φ k j (g y)) :=
    hEv.mono fun y hy => ((hA.2.2.2.2.2.2.1 (F y).1 k j (F y).2 hy.1 hy.2).2).symm
  have hcomp : DifferentiableAt ℂ (fun y => φ k j (g y)) x₀ :=
    ((hA.2.2.2.1 k j).differentiableAt ((hA.2.1 k j).1.mem_nhds hg_in)).comp x₀ hk_diff
  exact hcomp.congr_of_eventuallyEq heq

private lemma lr5_analyticAt_of_diffOn_fin5 (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : Set E} {F : E → Fin 5 → ℂ} {x : E}
    (hD : IsOpen D) (hF : DifferentiableOn ℂ F D) (hx : x ∈ D) :
    AnalyticAt ℂ F x := by
  have hana (k : Fin 5) : AnalyticAt ℂ (fun y => F y k) x :=
    hOsg E D (fun y => F y k) hD
      (fun y hy => ((ContinuousLinearMap.proj k : (Fin 5 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt y (hF y hy)))
      x hx
  have hsum : AnalyticAt ℂ (fun y => ∑ k : Fin 5, F y k • Pi.single k (1 : ℂ)) x :=
    Finset.analyticAt_fun_sum Finset.univ fun k _ => (hana k).smul analyticAt_const
  have heq : (fun y => ∑ k : Fin 5, F y k • Pi.single k (1 : ℂ)) = F := by
    funext y m
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hsum

private lemma lr5_atlasHolOn_inChart_open_analytic (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {D : Set E} {F : E → ι × (Fin 5 → ℂ)} {x₀ : E} {j : ι}
    (hD : IsOpen D) (hHol : IsAtlasHolOn O φ D F) (hx₀ : x₀ ∈ D) (hj : AtlasInChart O (F x₀) j) :
    IsOpen {x ∈ D | AtlasInChart O (F x) j} ∧
    AnalyticAt ℂ (fun x => atlasCoord φ (F x) j) x₀ := by
  let S_j : Set E := {x ∈ D | AtlasInChart O (F x) j}
  have hAt : ∀ x ∈ S_j, IsAtlasHolAt O φ F x j :=
    fun x hx => lr5_atlasHolAt_inChart hA (hHol x hx.1) hx.2
  have hOpen : IsOpen S_j := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hD.mem_nhds hx.1, (hAt x hx).1] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hDiff : DifferentiableOn ℂ (fun x => atlasCoord φ (F x) j) S_j :=
    fun x hx => (hAt x hx).2.differentiableWithinAt
  exact ⟨hOpen, lr5_analyticAt_of_diffOn_fin5 hOsg hOpen hDiff ⟨hx₀, hj⟩⟩

private lemma lr5_atlasSame_limit {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ)
    {p q : ℕ → ι × (Fin 5 → ℂ)} {p₀ q₀ : ι × (Fin 5 → ℂ)} {i j : ι}
    (hp_in : ∀ᶠ n in atTop, AtlasInChart O (p n) i) (hp₀ : AtlasInChart O p₀ i)
    (hp_lim : Tendsto (fun n => atlasCoord φ (p n) i) atTop (𝓝 (atlasCoord φ p₀ i)))
    (hq_in : ∀ᶠ n in atTop, AtlasInChart O (q n) j) (hq₀ : AtlasInChart O q₀ j)
    (hq_lim : Tendsto (fun n => atlasCoord φ (q n) j) atTop (𝓝 (atlasCoord φ q₀ j)))
    (hsame : ∀ᶠ n in atTop, AtlasSame O φ (p n) (q n)) :
    AtlasSame O φ p₀ q₀ := by
  have hEv := hp_in.and (hq_in.and hsame)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  let s : ℕ → Fin 5 → ℂ := fun m => atlasCoord φ (p (m + N)) i
  let t : ℕ → Fin 5 → ℂ := fun m => atlasCoord φ (q (m + N)) j
  have hst : ∀ m, s m ∈ O i j ∧ φ i j (s m) = t m := by
    intro m
    obtain ⟨h1, h2, h3⟩ := hN (m + N) (Nat.le_add_left N m)
    have hp_s : AtlasSame O φ (i, s m) (p (m + N)) := lr5_atlasSame_symm hA ⟨h1, rfl⟩
    have hq_t : AtlasSame O φ (q (m + N)) (j, t m) := ⟨h2, rfl⟩
    exact lr5_atlasSame_trans hA (lr5_atlasSame_trans hA hp_s h3) hq_t
  have hU_i : atlasCoord φ p₀ i ∈ U i := (hA.2.1 i p₀.1).2 (hA.2.2.2.2.1 p₀.1 i hp₀)
  have hU_j : atlasCoord φ q₀ j ∈ U j := (hA.2.1 j q₀.1).2 (hA.2.2.2.2.1 q₀.1 j hq₀)
  have hs_lim : Tendsto s atTop (𝓝 (atlasCoord φ p₀ i)) :=
    hp_lim.comp (tendsto_add_atTop_nat N)
  have ht_lim : Tendsto (fun m => φ i j (s m)) atTop (𝓝 (atlasCoord φ q₀ j)) := by
    have hfun : (fun m => φ i j (s m)) = t := funext fun m => (hst m).2
    rw [hfun]
    exact hq_lim.comp (tendsto_add_atTop_nat N)
  have hLim : AtlasSame O φ (i, atlasCoord φ p₀ i) (j, atlasCoord φ q₀ j) :=
    hA.2.2.2.2.2.2.2 i j (atlasCoord φ p₀ i) hU_i (atlasCoord φ q₀ j) hU_j
      ⟨s, fun m => (hst m).1, hs_lim, ht_lim⟩
  have hp_s : AtlasSame O φ p₀ (i, atlasCoord φ p₀ i) := ⟨hp₀, rfl⟩
  have hq_s : AtlasSame O φ q₀ (j, atlasCoord φ q₀ j) := ⟨hq₀, rfl⟩
  exact lr5_atlasSame_trans hA hp_s (lr5_atlasSame_trans hA hLim (lr5_atlasSame_symm hA hq_s))

private lemma lr5_bool_pair_subseq (ab : ℕ → Bool × Bool) :
    ∃ (c : Bool × Bool) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ n, ab (σ n) = c := by
  classical
  have hInf : ∃ c : Bool × Bool, Set.Infinite {n : ℕ | ab n = c} := by
    by_contra h
    push Not at h
    have hFin : (Set.univ : Set ℕ).Finite := by
      have hcov : (Set.univ : Set ℕ) = ⋃ c : Bool × Bool, {n : ℕ | ab n = c} := by
        ext n; simp
      rw [hcov]
      exact Set.finite_iUnion fun c => h c
    exact Set.infinite_univ hFin
  obtain ⟨c, hc⟩ := hInf
  have hUnb : ∀ N : ℕ, ∃ m, N ≤ m ∧ ab m = c := by
    intro N
    by_contra h; push Not at h
    exact hc ((Set.finite_lt_nat N).subset fun m hm => lt_of_not_ge fun hge => h m hge hm)
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hUnb 0))
    (fun _ prev => Classical.choose (hUnb (prev + 1)))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun n =>
      Nat.lt_of_succ_le (Classical.choose_spec (hUnb (σ n + 1))).1
  have hσ_eq : ∀ n, ab (σ n) = c := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hUnb 0)).2
    | succ k => exact (Classical.choose_spec (hUnb (σ k + 1))).2
  exact ⟨c, σ, hσ_mono, hσ_eq⟩

private lemma lr5_sky0_hol {Λ : ℂ} {ι : Type} {S : RayTuple ι} (hS : IsRayObjectT Λ S) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ a b, IsAtlasHolOn O φ Set.univ (fun z : ℂ × ℂ => Q 0 a b z) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨W, hW, hHol⟩ := hS.1.1.2.2.1
  intro a b z _
  obtain ⟨j, hj_ev, hj_diff⟩ := hHol a b (0, z) ⟨mem_of_mem_nhds hW, mem_univ _⟩
  have hEmb : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ((0 : MPt), z')) z :=
    (hasFDerivAt_prodMk_right (0 : MPt) z).differentiableAt
  exact ⟨j, hEmb.continuousAt.tendsto.eventually hj_ev, hj_diff.comp z hEmb⟩

private lemma lr5_rayComparison_surj_centralSky (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ} {h : RayHom ι κ}
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hh : IsRayComparisonT S₁ S₂ h) :
    match S₁, S₂, h with
    | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _), (_, O₂, φ₂, _, _, Q₂, _, _, _, _, _), (_, V, _, f, _, _) =>
      ∀ (a' b' : Bool) (z' : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a b z) (Q₂ 0 a' b' z') := by
  classical
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  have hA₁ := hS₁.1.1.1
  have hA₂ := hS₂.1.1.1
  have hSky₁ := hS₁.1.1.2.2.2.self_of_nhds
  have hSky₂ := hS₂.1.1.2.2.2.self_of_nhds
  have hHol₁ := lr5_sky0_hol hS₁
  have hHol₂ := lr5_sky0_hol hS₂
  obtain ⟨_, hψ0, _, hVnb, hV'nb, hfmap, hf'map, hmf, _, _, hsky, _, _, _⟩ := hh
  let S_img : Bool → Bool → Set (ℂ × ℂ) :=
    fun a' b' => {z' | ∃ a b z, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a b z) (Q₂ 0 a' b' z')}
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hClosed : ∀ a' b', IsClosed (S_img a' b') := by
    intro a' b'
    refine IsSeqClosed.isClosed fun z'n z'₀ hz'n hz'_lim => ?_
    have hKlift : ∀ n, ∃ (ab : Bool × Bool) (z : ℂ × ℂ),
        z ∈ K ∧ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 ab.1 ab.2 z) (Q₂ 0 a' b' (z'n n)) := by
      intro n
      obtain ⟨a, b, z, hmap⟩ := hz'n n
      obtain ⟨a₁, w₁, hp1, hw1⟩ := lr5_p1_unit_disk a z.1
      obtain ⟨b₁, w₂, hp2, hw2⟩ := lr5_p1_unit_disk b z.2
      have hs := hSky₁.1 a b z a₁ b₁ (w₁, w₂) ⟨hp1, hp2⟩
      have hself2 := lr5_atlasSame_refl hA₂
        ((hA₂.2.1 _ _).2 (hHol₂ a' b' (z'n n) (mem_univ _)).choose_spec.1.self_of_nhds)
      exact ⟨(a₁, b₁), (w₁, w₂), ⟨hw1, hw2⟩,
        (lr5_atlasMapsTo_congr hA₁ hA₂ hs hself2).mp hmap⟩
    choose ab_n z_n hz_K hz_map using hKlift
    obtain ⟨⟨a₀, b₀⟩, σ, hσ_mono, hσ_eq⟩ := lr5_bool_pair_subseq ab_n
    obtain ⟨z₀, _, τ, hτ_mono, hz_lim⟩ := hK.tendsto_subseq fun n => hz_K (σ n)
    let idx : ℕ → ℕ := fun n => σ (τ n)
    have hidx_lim : Tendsto idx atTop atTop := (hσ_mono.comp hτ_mono).tendsto_atTop
    have hz'_sub : Tendsto (fun n => z'n (idx n)) atTop (𝓝 z'₀) := hz'_lim.comp hidx_lim
    obtain ⟨p₀, hp₀_same, hp₀_V⟩ := hVnb.2 (Q₁ 0 a₀ b₀ z₀) ⟨a₀, b₀, z₀, rfl⟩
    let i := p₀.1
    have hi₀ : AtlasInChart O₁ (Q₁ 0 a₀ b₀ z₀) i := hp₀_same.1
    have hq₁_at := lr5_atlasHolAt_inChart hA₁ (hHol₁ a₀ b₀ z₀ (mem_univ _)) hi₀
    have hy₀_V : atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i ∈ V i := by
      change φ₁ (Q₁ 0 a₀ b₀ z₀).1 i (Q₁ 0 a₀ b₀ z₀).2 ∈ V i
      rw [hp₀_same.2]; exact hp₀_V
    have hq₁_ev : ∀ᶠ n in atTop,
        AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧
        atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∈ V i :=
      (hz_lim.eventually hq₁_at.1).and
        ((hq₁_at.2.continuousAt.tendsto.comp hz_lim).eventually ((hVnb.1 i).1.mem_nhds hy₀_V))
    obtain ⟨k₁, hk₁_ev, hk₁_diff⟩ := hfmap.2 (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i) hy₀_V
    obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a' b' z'₀ (mem_univ _)
    have hyn_lim : Tendsto (fun n => atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i) atTop
        (𝓝 (atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i)) := hq₁_at.2.continuousAt.tendsto.comp hz_lim
    have hSame_ev : ∀ᶠ n in atTop,
        AtlasSame O₂ φ₂ (f (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i)) (Q₂ 0 a' b' (z'n (idx n))) := by
      filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
      have hm := hz_map (idx n)
      have hab : ab_n (idx n) = (a₀, b₀) := hσ_eq (τ n)
      rw [hab] at hm
      obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
      have hs_ir : AtlasSame O₁ φ₁ (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i) r₀ :=
        lr5_atlasSame_trans hA₁ (lr5_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same
      exact lr5_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V hs_ir) hr₀_f
    have hLim : AtlasSame O₂ φ₂ (f (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i)) (Q₂ 0 a' b' z'₀) :=
      lr5_atlasSame_limit hA₂
        (hyn_lim.eventually hk₁_ev) hk₁_ev.self_of_nhds (hk₁_diff.continuousAt.tendsto.comp hyn_lim)
        (hz'_sub.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hz'_sub)
        hSame_ev
    exact ⟨a₀, b₀, z₀, (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i), ⟨hi₀, rfl⟩, hy₀_V, hLim⟩
  have hOpen : ∀ a' b', IsOpen (S_img a' b') := by
    intro a' b'
    rw [isOpen_iff_mem_nhds]
    intro z'₀ hz'₀
    obtain ⟨a₀, b₀, z₀, ⟨i, y₀⟩, hp₀_same, hy₀_V, hf_same⟩ := hz'₀
    obtain ⟨⟨k, w₀⟩, hq₀_same, hw₀_V'⟩ := hV'nb.2 (Q₂ 0 a' b' z'₀) ⟨a', b', z'₀, rfl⟩
    have hi₀ : AtlasInChart O₁ (Q₁ 0 a₀ b₀ z₀) i := hp₀_same.1
    have hy₀_eq : atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i = y₀ := hp₀_same.2
    have hfk_same : AtlasSame O₂ φ₂ (f (i, y₀)) (k, w₀) := lr5_atlasSame_trans hA₂ hf_same hq₀_same
    have hfk_in : AtlasInChart O₂ (f (i, y₀)) k := hfk_same.1
    have hfk_eq : atlasCoord φ₂ (f (i, y₀)) k = w₀ := hfk_same.2
    have hk₀_in : AtlasInChart O₂ (Q₂ 0 a' b' z'₀) k := hq₀_same.1
    have hk₀_eq : atlasCoord φ₂ (Q₂ 0 a' b' z'₀) k = w₀ := hq₀_same.2
    let q₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => atlasCoord φ₁ (Q₁ 0 a₀ b₀ z) i
    let F : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord φ₂ (f (i, y)) k
    let g₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => F (q₁ z)
    let g₂ : ℂ × ℂ → Fin 5 → ℂ := fun z' => atlasCoord φ₂ (Q₂ 0 a' b' z') k
    have hq₁_oa := lr5_atlasHolOn_inChart_open_analytic hOsg hA₁ isOpen_univ (hHol₁ a₀ b₀) (mem_univ z₀) hi₀
    have hF_oa := lr5_atlasHolOn_inChart_open_analytic hOsg hA₂ (F := fun y => f (i, y))
      (hVnb.1 i).1 (fun y hy => hfmap.2 (i, y) hy) hy₀_V hfk_in
    have hg₂_oa := lr5_atlasHolOn_inChart_open_analytic hOsg hA₂ isOpen_univ (hHol₂ a' b') (mem_univ z'₀) hk₀_in
    have hg₁_ana : AnalyticAt ℂ g₁ z₀ := hF_oa.2.comp_of_eq hq₁_oa.2 hy₀_eq
    have hinj₂ : Function.Injective (fderiv ℂ g₂ z'₀) := hSky₂.2.1.2 a' b' z'₀ k hk₀_in
    obtain ⟨π_lin, hπ_lin⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ g₂ z'₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj₂)
    let π : (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ) := π_lin.toContinuousLinearMap
    have hπ_comp : ∀ v, π (fderiv ℂ g₂ z'₀ v) = v := fun v => LinearMap.congr_fun hπ_lin v
    let G₂ : ℂ × ℂ → ℂ × ℂ := fun z' => π (g₂ z')
    have hG₂_ana : AnalyticAt ℂ G₂ z'₀ := (π.analyticAt (g₂ z'₀)).comp hg₂_oa.2
    have hG₂_fd : fderiv ℂ G₂ z'₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have hfd : fderiv ℂ G₂ z'₀ = π.comp (fderiv ℂ g₂ z'₀) :=
        (π.hasFDerivAt.comp z'₀ hg₂_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [hfd]
      apply ContinuousLinearMap.ext; intro v; exact hπ_comp v
    have hG₂_strict : HasStrictFDerivAt G₂
        (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z'₀ := by
      have h1 := hG₂_ana.hasStrictFDerivAt
      rwa [hG₂_fd] at h1
    let e₂ := hG₂_strict.toOpenPartialHomeomorph G₂
    have hz'₀_src : z'₀ ∈ e₂.source := hG₂_strict.mem_toOpenPartialHomeomorph_source
    have hloc₂ : HasStrictFDerivAt e₂.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (G₂ z'₀) :=
      hG₂_strict.to_localInverse
    let η : ℂ × ℂ → ℂ × ℂ := fun z => e₂.symm (π (g₁ z))
    have hg₁_0 : g₁ z₀ = g₂ z'₀ := by
      dsimp only [g₁, F, q₁, g₂]; rw [hy₀_eq, hfk_eq, hk₀_eq]
    have hη_0 : η z₀ = z'₀ := by
      change e₂.symm (π (g₁ z₀)) = z'₀
      rw [hg₁_0]
      exact e₂.left_inv hz'₀_src
    have hη_strict : HasStrictFDerivAt η (π.comp (fderiv ℂ g₁ z₀)) z₀ := by
      have h1 : HasStrictFDerivAt e₂.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (π (g₁ z₀)) := by
        rwa [hg₁_0]
      simpa only [ContinuousLinearMap.id_comp] using
        h1.comp z₀ (π.hasStrictFDerivAt.comp z₀ hg₁_ana.hasStrictFDerivAt)
    have hTq₁ : Tendsto q₁ (𝓝 z₀) (𝓝 y₀) := by
      have h1 : Tendsto q₁ (𝓝 z₀) (𝓝 (q₁ z₀)) := hq₁_oa.2.continuousAt.tendsto
      have hq₁_0 : q₁ z₀ = y₀ := hy₀_eq
      rwa [hq₁_0] at h1
    have hη_maps : ∀ᶠ z in 𝓝 z₀,
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ z) (Q₂ 0 a' b' (η z)) ∧ η z ∈ e₂.source := by
      by_contra hnot
      have hEx : ∀ n : ℕ, ∃ z ∈ Metric.ball z₀ (1 / ((n : ℝ) + 1)),
          ¬ (AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ z) (Q₂ 0 a' b' (η z)) ∧ η z ∈ e₂.source) := by
        intro n
        by_contra hall; push Not at hall
        exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (by positivity)) hall)
      choose z_n hz_ball hz_bad using hEx
      have hz_lim : Tendsto z_n atTop (𝓝 z₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun n => le_of_lt (Metric.mem_ball.mp (hz_ball n)))
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨r₁, r₂, hr⟩ := hsky.self_of_nhds
      rw [hψ0] at hr
      have hWlift : ∀ n, ∃ (ab : Bool × Bool) (w : ℂ × ℂ),
          w ∈ K ∧ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ (z_n n)) (Q₂ 0 ab.1 ab.2 w) := by
        intro n
        let a1 := (r₁ a₀ (z_n n).1).1
        let b1 := (r₂ b₀ (z_n n).2).1
        let u1 := (r₁ a₀ (z_n n).1).2
        let u2 := (r₂ b₀ (z_n n).2).2
        obtain ⟨a2, v1, hp1, hv1⟩ := lr5_p1_unit_disk a1 u1
        obtain ⟨b2, v2, hp2, hv2⟩ := lr5_p1_unit_disk b1 u2
        have hs := hSky₂.1 a1 b1 (u1, u2) a2 b2 (v1, v2) ⟨hp1, hp2⟩
        have hself := lr5_atlasSame_refl hA₁
          ((hA₁.2.1 _ _).2 (hHol₁ a₀ b₀ (z_n n) (mem_univ _)).choose_spec.1.self_of_nhds)
        exact ⟨(a2, b2), (v1, v2), ⟨hv1, hv2⟩,
          (lr5_atlasMapsTo_congr hA₁ hA₂ hself hs).mp (hr a₀ b₀ (z_n n))⟩
      choose ab_n w_n hw_K hw_map using hWlift
      obtain ⟨⟨a'₁, b'₁⟩, σ, hσ_mono, hσ_eq⟩ := lr5_bool_pair_subseq ab_n
      obtain ⟨w₀', _, τ, hτ_mono, hw_lim⟩ := hK.tendsto_subseq fun n => hw_K (σ n)
      let idx : ℕ → ℕ := fun n => σ (τ n)
      have hz_sub : Tendsto (fun n => z_n (idx n)) atTop (𝓝 z₀) :=
        hz_lim.comp (hσ_mono.comp hτ_mono).tendsto_atTop
      have hq₁_ev : ∀ᶠ n in atTop,
          AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i := by
        have h1 := hq₁_oa.1.mem_nhds ⟨mem_univ z₀, hi₀⟩
        have h2 := hTq₁.eventually ((hVnb.1 i).1.mem_nhds hy₀_V)
        exact (hz_sub.eventually (Filter.inter_mem h1 h2)).mono fun n hn => ⟨hn.1.2, hn.2⟩
      have hqn_lim : Tendsto (fun n => q₁ (z_n (idx n))) atTop (𝓝 y₀) :=
        hTq₁.comp hz_sub
      obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a'₁ b'₁ w₀' (mem_univ _)
      have hSame_ev : ∀ᶠ n in atTop,
          AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx n)))) (Q₂ 0 a'₁ b'₁ (w_n (idx n))) := by
        filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
        have hm := hw_map (idx n)
        have hab : ab_n (idx n) = (a'₁, b'₁) := hσ_eq (τ n)
        rw [hab] at hm
        obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
        have hs_ir : AtlasSame O₁ φ₁ (i, q₁ (z_n (idx n))) r₀ :=
          lr5_atlasSame_trans hA₁ (lr5_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same
        exact lr5_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V hs_ir) hr₀_f
      have hLim : AtlasSame O₂ φ₂ (f (i, y₀)) (Q₂ 0 a'₁ b'₁ w₀') :=
        lr5_atlasSame_limit hA₂
          (hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩) |>.mono fun _ h => h.2) hfk_in
          (hF_oa.2.continuousAt.tendsto.comp hqn_lim)
          (hw_lim.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hw_lim)
          hSame_ev
      have hp1p1 : P1P1Same a'₁ b'₁ w₀' a' b' z'₀ :=
        hSky₂.2.1.1 a'₁ b'₁ w₀' a' b' z'₀ (lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ hLim) hf_same)
      let M₁ : ℂ → ℂ := fun u => if a'₁ = a' then u else u⁻¹
      let M₂ : ℂ → ℂ := fun v => if b'₁ = b' then v else v⁻¹
      let M : ℂ × ℂ → ℂ × ℂ := fun w => (M₁ w.1, M₂ w.2)
      have hM₁_eq : M₁ w₀'.1 = z'₀.1 := by
        rcases hp1p1.1 with ⟨heq, h1⟩ | ⟨hne, _, h1⟩
        · simp only [M₁, heq, ↓reduceIte, h1]
        · simp only [M₁, hne, ↓reduceIte, h1]
      have hM₂_eq : M₂ w₀'.2 = z'₀.2 := by
        rcases hp1p1.2 with ⟨heq, h1⟩ | ⟨hne, _, h1⟩
        · simp only [M₂, heq, ↓reduceIte, h1]
        · simp only [M₂, hne, ↓reduceIte, h1]
      have hM_cont : ContinuousAt M w₀' := by
        have hc1 : ContinuousAt M₁ w₀'.1 := by
          rcases hp1p1.1 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · simp only [M₁, heq, ↓reduceIte]; exact continuousAt_id
          · simp only [M₁, hne, ↓reduceIte]; exact continuousAt_inv₀ hw0
        have hc2 : ContinuousAt M₂ w₀'.2 := by
          rcases hp1p1.2 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · simp only [M₂, heq, ↓reduceIte]; exact continuousAt_id
          · simp only [M₂, hne, ↓reduceIte]; exact continuousAt_inv₀ hw0
        exact (hc1.comp continuousAt_fst).prodMk (hc2.comp continuousAt_snd)
      have hM_lim : Tendsto (fun n => M (w_n (idx n))) atTop (𝓝 z'₀) := by
        have h0 : M w₀' = z'₀ := Prod.ext hM₁_eq hM₂_eq
        have h1 : Tendsto M (𝓝 w₀') (𝓝 z'₀) := by
          have h2 := hM_cont.tendsto
          rwa [h0] at h2
        exact h1.comp hw_lim
      have hM_p1 : ∀ᶠ n in atTop, P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) := by
        have h1 : ∀ᶠ n in atTop, P1Same a'₁ (w_n (idx n)).1 a' (M₁ (w_n (idx n)).1) := by
          rcases hp1p1.1 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨heq, by simp only [M₁, heq, ↓reduceIte]⟩
          · have hne_ev := (continuousAt_fst.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)
            exact hne_ev.mono fun n hn => Or.inr ⟨hne, hn, by simp only [M₁, hne, ↓reduceIte]⟩
        have h2 : ∀ᶠ n in atTop, P1Same b'₁ (w_n (idx n)).2 b' (M₂ (w_n (idx n)).2) := by
          rcases hp1p1.2 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨heq, by simp only [M₂, heq, ↓reduceIte]⟩
          · have hne_ev := (continuousAt_snd.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)
            exact hne_ev.mono fun n hn => Or.inr ⟨hne, hn, by simp only [M₂, hne, ↓reduceIte]⟩
        exact h1.and h2
      have hBig : ∀ᶠ n in atTop,
          (AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i) ∧
          AtlasInChart O₂ (f (i, q₁ (z_n (idx n)))) k ∧
          M (w_n (idx n)) ∈ e₂.source ∧
          AtlasInChart O₂ (Q₂ 0 a' b' (M (w_n (idx n)))) k ∧
          AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx n)))) (Q₂ 0 a'₁ b'₁ (w_n (idx n))) ∧
          P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) :=
        hq₁_ev.and
          ((hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩) |>.mono fun _ h => h.2).and
            ((hM_lim.eventually (e₂.open_source.mem_nhds hz'₀_src)).and
              ((hM_lim.eventually (hg₂_oa.1.mem_nhds ⟨mem_univ z'₀, hk₀_in⟩) |>.mono fun _ h => h.2).and
                (hSame_ev.and hM_p1))))
      obtain ⟨N, ⟨hin, hVn⟩, hfkN, hsrcN, hgkN, hsameN, hp1N⟩ := hBig.exists
      have hsame_M : AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx N)))) (Q₂ 0 a' b' (M (w_n (idx N)))) :=
        lr5_atlasSame_trans hA₂ hsameN (hSky₂.1 _ _ _ _ _ _ hp1N)
      have hcoord_eq : g₁ (z_n (idx N)) = g₂ (M (w_n (idx N))) := by
        have h1 : AtlasSame O₂ φ₂ (k, g₁ (z_n (idx N))) (k, g₂ (M (w_n (idx N)))) :=
          lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ ⟨hfkN, rfl⟩)
            (lr5_atlasSame_trans hA₂ hsame_M ⟨hgkN, rfl⟩)
        have hu : g₁ (z_n (idx N)) ∈ U₂ k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfkN)
        have h2 := h1.2
        rwa [(hA₂.2.2.1 k).2 _ hu] at h2
      have hM_eq_η : M (w_n (idx N)) = η (z_n (idx N)) := by
        change M (w_n (idx N)) = e₂.symm (π (g₁ (z_n (idx N))))
        rw [hcoord_eq]
        exact (e₂.left_inv hsrcN).symm
      rw [hM_eq_η] at hsame_M hsrcN
      exact hz_bad (idx N) ⟨⟨(i, q₁ (z_n (idx N))), ⟨hin, rfl⟩, hVn, hsame_M⟩, hsrcN⟩
    have hg2η : (fun z => g₂ (η z)) =ᶠ[𝓝 z₀] g₁ := by
      have hTη : Tendsto η (𝓝 z₀) (𝓝 z'₀) := by
        simpa only [hη_0] using hη_strict.continuousAt.tendsto
      filter_upwards [hη_maps, hq₁_oa.1.mem_nhds ⟨mem_univ z₀, hi₀⟩,
        hTq₁.eventually ((hVnb.1 i).1.mem_nhds hy₀_V),
        hTq₁.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩),
        hTη.eventually (hg₂_oa.1.mem_nhds ⟨mem_univ z'₀, hk₀_in⟩)]
        with z ⟨⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩, _⟩ ⟨_, hin⟩ hVn ⟨_, hfk_z⟩ ⟨_, hgk_z⟩
      have hsame_f : AtlasSame O₂ φ₂ (f (i, q₁ z)) (Q₂ 0 a' b' (η z)) :=
        lr5_atlasSame_trans hA₂
          (hfmap.1 _ _ hVn hr₀_V (lr5_atlasSame_trans hA₁ (lr5_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same))
          hr₀_f
      have h1 : AtlasSame O₂ φ₂ (k, g₁ z) (k, g₂ (η z)) :=
        lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ ⟨hfk_z, rfl⟩)
          (lr5_atlasSame_trans hA₂ hsame_f ⟨hgk_z, rfl⟩)
      have hu : g₁ z ∈ U₂ k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfk_z)
      have h2 := h1.2
      rw [(hA₂.2.2.1 k).2 _ hu] at h2
      exact h2.symm
    have hF_inj : Function.Injective (fderiv ℂ F y₀) := by
      let F' : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => atlasCoord φ₁ (f' (k, w)) i
      have hmap_0 : AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' (k, w₀) (i, y₀) :=
        hmf (i, y₀) (k, w₀) ⟨(i, y₀), lr5_atlasSame_refl hA₁ ((hVnb.1 i).2 hy₀_V), hy₀_V, hfk_same⟩
      obtain ⟨r₀, hr₀_same, hr₀_V', hr₀_f'⟩ := hmap_0
      have hf'_same : AtlasSame O₁ φ₁ (f' (k, w₀)) (i, y₀) :=
        lr5_atlasSame_trans hA₁ (hf'map.1 _ _ hw₀_V' hr₀_V' hr₀_same) hr₀_f'
      have hF'_at := lr5_atlasHolAt_inChart hA₁ (hf'map.2 (k, w₀) hw₀_V') hf'_same.1
      have hFF' : (fun y => F' (F y)) =ᶠ[𝓝 y₀] id := by
        filter_upwards [hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩,
          hF_oa.2.continuousAt.tendsto.eventually ((hV'nb.1 k).1.mem_nhds (by rwa [hfk_eq]))]
          with y ⟨hyV, hfk_y⟩ hFyV'
        have hm1 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y) (k, F y) :=
          ⟨(i, y), lr5_atlasSame_refl hA₁ ((hVnb.1 i).2 hyV), hyV, ⟨hfk_y, rfl⟩⟩
        obtain ⟨q₀, hq₀_s, hq₀_V', hq₀_f'⟩ := hmf _ _ hm1
        have hs : AtlasSame O₁ φ₁ (f' (k, F y)) (i, y) :=
          lr5_atlasSame_trans hA₁ (hf'map.1 _ _ hFyV' hq₀_V' hq₀_s) hq₀_f'
        exact hs.2
      have hFy₀ : F y₀ = w₀ := hfk_eq
      have hcomp : (fderiv ℂ F' w₀).comp (fderiv ℂ F y₀) = ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
        have h1 : DifferentiableAt ℂ F' (F y₀) := by rw [hFy₀]; exact hF'_at.2
        have h2 : fderiv ℂ (fun y => F' (F y)) y₀ = (fderiv ℂ F' (F y₀)).comp (fderiv ℂ F y₀) :=
          (h1.hasFDerivAt.comp y₀ hF_oa.2.differentiableAt.hasFDerivAt).fderiv
        rw [hFy₀] at h2
        rw [← h2, Filter.EventuallyEq.fderiv_eq hFF', fderiv_id]
      intro u v huv
      have h1 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L u) hcomp
      have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hg₁_inj : Function.Injective (fderiv ℂ g₁ z₀) := by
      have hq₁_0 : q₁ z₀ = y₀ := hy₀_eq
      have h1 : DifferentiableAt ℂ F (q₁ z₀) := by rw [hq₁_0]; exact hF_oa.2.differentiableAt
      have hfd : fderiv ℂ g₁ z₀ = (fderiv ℂ F (q₁ z₀)).comp (fderiv ℂ q₁ z₀) :=
        (h1.hasFDerivAt.comp z₀ hq₁_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [hq₁_0] at hfd
      rw [hfd]
      exact hF_inj.comp (hSky₁.2.1.2 a₀ b₀ z₀ i hi₀)
    have hη_inj : Function.Injective (fderiv ℂ η z₀) := by
      have h1 : DifferentiableAt ℂ g₂ (η z₀) := by rw [hη_0]; exact hg₂_oa.2.differentiableAt
      have hfd : fderiv ℂ (fun z => g₂ (η z)) z₀ = (fderiv ℂ g₂ (η z₀)).comp (fderiv ℂ η z₀) :=
        (h1.hasFDerivAt.comp z₀ hη_strict.hasFDerivAt.differentiableAt.hasFDerivAt).fderiv
      rw [hη_0, Filter.EventuallyEq.fderiv_eq hg2η] at hfd
      intro u v huv
      apply hg₁_inj
      rw [hfd]
      simp only [ContinuousLinearMap.comp_apply, huv]
    have hη_surj : Function.Surjective (fderiv ℂ η z₀) :=
      LinearMap.injective_iff_surjective.mp hη_inj
    let L_η : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ η z₀).toLinearMap ⟨hη_inj, hη_surj⟩).toContinuousLinearEquiv
    have hη_strict' : HasStrictFDerivAt η (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z₀ := by
      have hcoe : (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = fderiv ℂ η z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hcoe, hη_strict.hasFDerivAt.fderiv]
      exact hη_strict
    let e_η := hη_strict'.toOpenPartialHomeomorph η
    have hz₀_src : z₀ ∈ e_η.source := hη_strict'.mem_toOpenPartialHomeomorph_source
    have hz'₀_tgt : z'₀ ∈ e_η.target := by rw [← hη_0]; exact e_η.map_source hz₀_src
    have htend_symm : Tendsto e_η.symm (𝓝 z'₀) (𝓝 z₀) := by
      have hc := (e_η.continuousOn_symm.continuousAt (e_η.open_target.mem_nhds hz'₀_tgt)).tendsto
      have hl : e_η.symm z'₀ = z₀ := by rw [← hη_0]; exact e_η.left_inv hz₀_src
      rwa [hl] at hc
    filter_upwards [e_η.open_target.mem_nhds hz'₀_tgt, htend_symm.eventually hη_maps] with z' hz'_tgt ⟨hmap, _⟩
    have hinv : η (e_η.symm z') = z' := e_η.right_inv hz'_tgt
    rw [hinv] at hmap
    exact ⟨a₀, b₀, e_η.symm z', hmap⟩
  obtain ⟨r₁, r₂, hr0⟩ := hsky.self_of_nhds
  rw [hψ0] at hr0
  let a'₀ := (r₁ false 0).1
  let b'₀ := (r₂ false 0).1
  have hU0 : S_img a'₀ b'₀ = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a'₀ b'₀, hOpen a'₀ b'₀⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨((r₁ false 0).2, (r₂ false 0).2), false, false, (0, 0), hr0 false false (0, 0)⟩)
  have h11_0 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a'₀ b'₀ := by rw [hU0]; exact mem_univ _
  intro a' b' z'
  have h11 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a' b' := by
    obtain ⟨a, b, z, hmap⟩ := h11_0
    have hp1 : P1Same a'₀ 1 a' 1 := by
      by_cases he : a'₀ = a'
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨he, one_ne_zero, inv_one.symm⟩
    have hp2 : P1Same b'₀ 1 b' 1 := by
      by_cases he : b'₀ = b'
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨he, one_ne_zero, inv_one.symm⟩
    have hself := lr5_atlasSame_refl hA₁
      ((hA₁.2.1 _ _).2 (hHol₁ a b z (mem_univ _)).choose_spec.1.self_of_nhds)
    exact ⟨a, b, z, (lr5_atlasMapsTo_congr hA₁ hA₂ hself (hSky₂.1 _ _ _ _ _ _ ⟨hp1, hp2⟩)).mp hmap⟩
  have hU : S_img a' b' = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a' b', hOpen a' b'⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), h11⟩)
  have hz' : z' ∈ S_img a' b' := by rw [hU]; exact mem_univ _
  exact hz'

private lemma lr5_atlasInChart_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hpj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := lr5_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 j := by rw [hqp.2]; exact hpj
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 h1
  exact ⟨h2.1, by change φ q.1 j q.2 = φ p.1 j p.2; rw [← h2.2, hqp.2]⟩

private lemma lr5_compRayHom (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι₁ ι₂ ι₃ : Type} {S₁ : RayTuple ι₁} {S₂ : RayTuple ι₂} {S₃ : RayTuple ι₃}
    {h₁₂ : RayHom ι₁ ι₂} {h₂₃ : RayHom ι₂ ι₃}
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hS₃ : IsRayObjectT Λ S₃)
    (hh₁₂ : IsRayComparisonT S₁ S₂ h₁₂) (hh₂₃ : IsRayComparisonT S₂ S₃ h₂₃) :
    ∃ h₁₃ : RayHom ι₁ ι₃,
      IsRayComparisonT S₁ S₃ h₁₃ ∧
      h₁₃.1 = (fun x => h₂₃.1 (h₁₂.1 x)) ∧
      match S₂, S₃, h₁₂, h₂₃, h₁₃ with
      | (_, O₂, φ₂, _, _, _, _, _, _, _, _), (_, O₃, φ₃, _, _, _, _, _, _, _, _),
        (_, V₁₂, V'₁₂, f₁₂, _, _), (_, V₂₃, V'₂₃, f₂₃, _, _), (_, V₁₃, V'₁₃, f₁₃, _, _) =>
        ∀ (i : ι₁) (j : ι₂) (k : ι₃) (y : Fin 5 → ℂ),
          y ∈ V₁₂ i → AtlasInChart O₂ (f₁₂ (i, y)) j →
          let w := atlasCoord φ₂ (f₁₂ (i, y)) j
          w ∈ V'₁₂ j → w ∈ V₂₃ j →
          AtlasInChart O₃ (f₂₃ (j, w)) k →
          let z := atlasCoord φ₃ (f₂₃ (j, w)) k
          z ∈ V'₂₃ k →
          y ∈ V₁₃ i ∧ AtlasInChart O₃ (f₁₃ (i, y)) k ∧
            atlasCoord φ₃ (f₁₃ (i, y)) k = z ∧ z ∈ V'₁₃ k := by
  classical
  have hSurj₂₃ := lr5_rayComparison_surj_centralSky hOsg hS₂ hS₃ hh₂₃
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases S₃ with ⟨U₃, O₃, φ₃, α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
  rcases h₁₂ with ⟨ψ₁₂, V₁₂, V'₁₂, f₁₂, f'₁₂, B₁₂⟩
  rcases h₂₃ with ⟨ψ₂₃, V₂₃, V'₂₃, f₂₃, f'₂₃, B₂₃⟩
  have hA₁ := hS₁.1.1.1
  have hA₂ := hS₂.1.1.1
  have hA₃ := hS₃.1.1.1
  have hG₁ := hS₁.1.2.1
  have hG₃ := hS₃.1.2.1
  obtain ⟨hψ12_ana, hψ12_0, hψ12_d, hV12nb, hV'12nb, hf12map, hf'12map, hmf12, hmf'12,
    hcont12, hsky12, hBdiff12, hBtr12, hBfib12⟩ := hh₁₂
  obtain ⟨hψ23_ana, hψ23_0, hψ23_d, hV23nb, hV'23nb, hf23map, hf'23map, hmf23, hmf'23,
    hcont23, hsky23, hBdiff23, hBtr23, hBfib23⟩ := hh₂₃
  let ψ₁₃ : MPt → MPt := fun x => ψ₂₃ (ψ₁₂ x)
  let V₁₃ : ι₁ → Set (Fin 5 → ℂ) := fun i => {y | y ∈ V₁₂ i ∧ AtlasIn O₂ φ₂ V₂₃ (f₁₂ (i, y))}
  let V'₁₃ : ι₃ → Set (Fin 5 → ℂ) := fun k => {w | w ∈ V'₂₃ k ∧ AtlasIn O₂ φ₂ V'₁₂ (f'₂₃ (k, w))}
  let f₁₃ : ι₁ × (Fin 5 → ℂ) → ι₃ × (Fin 5 → ℂ) := fun p =>
    if h : AtlasIn O₂ φ₂ V₂₃ (f₁₂ p) then f₂₃ (Classical.choose h) else f₂₃ (f₁₂ p)
  let f'₁₃ : ι₃ × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ) := fun r =>
    if h : AtlasIn O₂ φ₂ V'₁₂ (f'₂₃ r) then f'₁₂ (Classical.choose h) else f'₁₂ (f'₂₃ r)
  let B₁₃ : ι₁ → ι₃ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ := fun i k y =>
    if h : AtlasIn O₂ φ₂ V₂₃ (f₁₂ (i, y)) then
      let q₀ := Classical.choose h
      B₂₃ q₀.1 k q₀.2 * B₁₂ i q₀.1 y
    else 1
  have hf13_same : ∀ {p : ι₁ × (Fin 5 → ℂ)} {q : ι₂ × (Fin 5 → ℂ)},
      AtlasSame O₂ φ₂ (f₁₂ p) q → q.2 ∈ V₂₃ q.1 →
      AtlasSame O₃ φ₃ (f₁₃ p) (f₂₃ q) := by
    intro p q hpq hqV
    have hIn : AtlasIn O₂ φ₂ V₂₃ (f₁₂ p) := ⟨q, hpq, hqV⟩
    have hdef : f₁₃ p = f₂₃ (Classical.choose hIn) := by
      dsimp only [f₁₃]; exact dite_eq_left_of_eq_true (eq_true hIn)
    rw [hdef]
    obtain ⟨hq0_same, hq0_V⟩ := Classical.choose_spec hIn
    exact hf23map.1 _ _ hq0_V hqV (lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ hq0_same) hpq)
  have hf'13_same : ∀ {r : ι₃ × (Fin 5 → ℂ)} {q : ι₂ × (Fin 5 → ℂ)},
      AtlasSame O₂ φ₂ (f'₂₃ r) q → q.2 ∈ V'₁₂ q.1 →
      AtlasSame O₁ φ₁ (f'₁₃ r) (f'₁₂ q) := by
    intro r q hrq hqV'
    have hIn : AtlasIn O₂ φ₂ V'₁₂ (f'₂₃ r) := ⟨q, hrq, hqV'⟩
    have hdef : f'₁₃ r = f'₁₂ (Classical.choose hIn) := by
      dsimp only [f'₁₃]; exact dite_eq_left_of_eq_true (eq_true hIn)
    rw [hdef]
    obtain ⟨hq0_same, hq0_V'⟩ := Classical.choose_spec hIn
    exact hf'12map.1 _ _ hq0_V' hqV' (lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ hq0_same) hrq)
  have hB13_eq : ∀ {i : ι₁} {k : ι₃} {y : Fin 5 → ℂ} {q : ι₂ × (Fin 5 → ℂ)},
      y ∈ V₁₂ i → AtlasSame O₂ φ₂ (f₁₂ (i, y)) q → q.2 ∈ V₂₃ q.1 →
      AtlasInChart O₃ (f₂₃ q) k →
      B₁₃ i k y = B₂₃ q.1 k q.2 * B₁₂ i q.1 y := by
    intro i k y q hyV hpq hqV hfk
    have hIn : AtlasIn O₂ φ₂ V₂₃ (f₁₂ (i, y)) := ⟨q, hpq, hqV⟩
    let q₀ := Classical.choose hIn
    have hdef : B₁₃ i k y = B₂₃ q₀.1 k q₀.2 * B₁₂ i q₀.1 y := by
      dsimp only [B₁₃]; exact dite_eq_left_of_eq_true (eq_true hIn)
    rw [hdef]
    obtain ⟨hq0_same, hq0_V⟩ := Classical.choose_spec hIn
    have hq0q : AtlasSame O₂ φ₂ q₀ q := lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ hq0_same) hpq
    have hf0q : AtlasSame O₃ φ₃ (f₂₃ q₀) (f₂₃ q) := hf23map.1 _ _ hq0_V hqV hq0q
    have hfk0 : AtlasInChart O₃ (f₂₃ q₀) k := (lr5_atlasInChart_of_same hA₃ (lr5_atlasSame_symm hA₃ hf0q) hfk).1
    have hB23_c := hBtr23 q₀.1 q.1 k k q₀.2 q.2 hq0_V hqV hq0q hfk0 hfk
    have hG3_id : G₃ k k (atlasCoord φ₃ (f₂₃ (q₀.1, q₀.2)) k) = 1 :=
      hG₃.2.1 k _ ((hA₃.2.1 k _).2 (hA₃.2.2.2.2.1 _ k hfk0))
    rw [hG3_id, Matrix.one_mul] at hB23_c
    have hB12_c := hBtr12 i i q₀.1 q.1 y y hyV hyV
      (lr5_atlasSame_refl hA₁ ((hV12nb.1 i).2 hyV)) hq0_same.1 hpq.1
    have hG1_id : G₁ i i y = 1 := hG₁.2.1 i y ((hV12nb.1 i).2 hyV)
    have hq0_coord : atlasCoord φ₂ (f₁₂ (i, y)) q₀.1 = q₀.2 := hq0_same.2
    rw [hG1_id, Matrix.mul_one, hq0_coord] at hB12_c
    rw [hB12_c, ← Matrix.mul_assoc, hB23_c]
  have hV13_open : ∀ i, IsOpen (V₁₃ i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hy12, ⟨⟨j, w₀⟩, hsame, hw0⟩⟩
    have hf12_at := lr5_atlasHolAt_inChart hA₂ (hf12map.2 (i, y) hy12) hsame.1
    have hcont : ContinuousAt (fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) y := hf12_at.2.continuousAt
    have hmem : atlasCoord φ₂ (f₁₂ (i, y)) j ∈ V₂₃ j := by change φ₂ _ j _ ∈ V₂₃ j; rw [hsame.2]; exact hw0
    filter_upwards [(hV12nb.1 i).1.mem_nhds hy12, hf12_at.1,
      hcont.tendsto.eventually ((hV23nb.1 j).1.mem_nhds hmem)] with y' h1 h2 h3
    exact ⟨h1, ⟨(j, atlasCoord φ₂ (f₁₂ (i, y')) j), ⟨h2, rfl⟩, h3⟩⟩
  have hV'13_open : ∀ k, IsOpen (V'₁₃ k) := by
    intro k
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hw23, ⟨⟨j, u₀⟩, hsame, hu0⟩⟩
    have hf'23_at := lr5_atlasHolAt_inChart hA₂ (hf'23map.2 (k, w) hw23) hsame.1
    have hcont : ContinuousAt (fun w' => atlasCoord φ₂ (f'₂₃ (k, w')) j) w := hf'23_at.2.continuousAt
    have hmem : atlasCoord φ₂ (f'₂₃ (k, w)) j ∈ V'₁₂ j := by change φ₂ _ j _ ∈ V'₁₂ j; rw [hsame.2]; exact hu0
    filter_upwards [(hV'23nb.1 k).1.mem_nhds hw23, hf'23_at.1,
      hcont.tendsto.eventually ((hV'12nb.1 j).1.mem_nhds hmem)] with w' h1 h2 h3
    exact ⟨h1, ⟨(j, atlasCoord φ₂ (f'₂₃ (k, w')) j), ⟨h2, rfl⟩, h3⟩⟩
  have htend12 : Tendsto ψ₁₂ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ12_0] using hψ12_ana.continuousAt.tendsto
  refine ⟨(ψ₁₃, V₁₃, V'₁₃, f₁₃, f'₁₃, B₁₃), ?_, rfl, ?_⟩
  · refine ⟨hψ23_ana.comp_of_eq hψ12_ana hψ12_0, by dsimp only [ψ₁₃]; rw [hψ12_0, hψ23_0],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h2 : HasFDerivAt ψ₂₃ (ContinuousLinearMap.id ℂ MPt) (ψ₁₂ 0) := by rwa [hψ12_0]
      simpa using h2.comp (0 : MPt) hψ12_d
    · refine ⟨fun i => ⟨hV13_open i, fun y hy => (hV12nb.1 i).2 hy.1⟩, ?_⟩
      rintro p ⟨a, b, z, rfl⟩
      obtain ⟨r₁, r₂, hr⟩ := hsky12.self_of_nhds
      rw [hψ12_0] at hr
      obtain ⟨p₀, hp₀_same, hp₀_V, hp₀_f⟩ := hr a b z
      have hIn23 : AtlasIn O₂ φ₂ V₂₃ (f₁₂ p₀) :=
        (lr5_atlasIn_congr hA₂ hp₀_f).mpr (hV23nb.2 _ ⟨_, _, _, rfl⟩)
      exact ⟨p₀, hp₀_same, hp₀_V, hIn23⟩
    · refine ⟨fun k => ⟨hV'13_open k, fun w hw => (hV'23nb.1 k).2 hw.1⟩, ?_⟩
      rintro q ⟨a'', b'', z'', rfl⟩
      obtain ⟨a', b', z', hmap23⟩ := hSurj₂₃ a'' b'' z''
      obtain ⟨r₀, hr₀_same, hr₀_V', hr₀_f'⟩ := hmf23 _ _ hmap23
      have hIn'12 : AtlasIn O₂ φ₂ V'₁₂ (f'₂₃ r₀) :=
        (lr5_atlasIn_congr hA₂ hr₀_f').mpr (hV'12nb.2 _ ⟨a', b', z', rfl⟩)
      exact ⟨r₀, hr₀_same, hr₀_V', hIn'12⟩
    · refine ⟨fun p₁ p₂ hp₁ hp₂ hsame => ?_, fun p hp => ?_⟩
      · obtain ⟨q₁, hq₁_s, hq₁_V⟩ := hp₁.2
        have hq₂_s : AtlasSame O₂ φ₂ (f₁₂ p₂) q₁ :=
          lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ (hf12map.1 _ _ hp₁.1 hp₂.1 hsame)) hq₁_s
        exact lr5_atlasSame_trans hA₃ (hf13_same hq₁_s hq₁_V) (lr5_atlasSame_symm hA₃ (hf13_same hq₂_s hq₁_V))
      · obtain ⟨⟨j, w₀⟩, hq₀_s, hw₀_V⟩ := hp.2
        have hf12_at := lr5_atlasHolAt_inChart hA₂ (hf12map.2 p hp.1) hq₀_s.1
        obtain ⟨k, hk_ev, hk_diff⟩ := hf23map.2 (j, w₀) hw₀_V
        have hcont12 : ContinuousAt (fun y' => atlasCoord φ₂ (f₁₂ (p.1, y')) j) p.2 := hf12_at.2.continuousAt
        have hw₀_eq : atlasCoord φ₂ (f₁₂ (p.1, p.2)) j = w₀ := hq₀_s.2
        have hw₀_eq' : atlasCoord φ₂ (f₁₂ p) j = w₀ := hq₀_s.2
        have hEv : ∀ᶠ y' in 𝓝 p.2,
            AtlasInChart O₂ (f₁₂ (p.1, y')) j ∧
            atlasCoord φ₂ (f₁₂ (p.1, y')) j ∈ V₂₃ j ∧
            AtlasInChart O₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k := by
          have hT : Tendsto (fun y' => atlasCoord φ₂ (f₁₂ (p.1, y')) j) (𝓝 p.2) (𝓝 w₀) := by
            simpa only [hw₀_eq] using hcont12.tendsto
          exact hf12_at.1.and ((hT.eventually ((hV23nb.1 j).1.mem_nhds hw₀_V)).and (hT.eventually hk_ev))
        refine ⟨k, ?_, ?_⟩
        · filter_upwards [hEv] with y' ⟨h1, h2, h3⟩
          exact (lr5_atlasInChart_of_same hA₃
            (lr5_atlasSame_symm hA₃ (hf13_same (q := (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) ⟨h1, rfl⟩ h2)) h3).1
        · have heq : (fun y' => atlasCoord φ₃ (f₁₃ (p.1, y')) k) =ᶠ[𝓝 p.2]
              (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k) :=
            hEv.mono fun y' ⟨h1, h2, h3⟩ =>
              (lr5_atlasInChart_of_same hA₃
                (lr5_atlasSame_symm hA₃ (hf13_same (q := (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) ⟨h1, rfl⟩ h2)) h3).2
          have hcomp : DifferentiableAt ℂ (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k) p.2 := by
            have h1 : DifferentiableAt ℂ (fun w => atlasCoord φ₃ (f₂₃ (j, w)) k) (atlasCoord φ₂ (f₁₂ p) j) := by
              rw [hw₀_eq']; exact hk_diff
            exact h1.comp p.2 hf12_at.2
          exact hcomp.congr_of_eventuallyEq heq
    · refine ⟨fun r₁ r₂ hr₁ hr₂ hsame => ?_, fun r hr => ?_⟩
      · obtain ⟨q₁, hq₁_s, hq₁_V⟩ := hr₁.2
        have hq₂_s : AtlasSame O₂ φ₂ (f'₂₃ r₂) q₁ :=
          lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ (hf'23map.1 _ _ hr₁.1 hr₂.1 hsame)) hq₁_s
        exact lr5_atlasSame_trans hA₁ (hf'13_same hq₁_s hq₁_V) (lr5_atlasSame_symm hA₁ (hf'13_same hq₂_s hq₁_V))
      · obtain ⟨⟨j, u₀⟩, hq₀_s, hu₀_V⟩ := hr.2
        have hf'23_at := lr5_atlasHolAt_inChart hA₂ (hf'23map.2 r hr.1) hq₀_s.1
        obtain ⟨i, hi_ev, hi_diff⟩ := hf'12map.2 (j, u₀) hu₀_V
        have hcont23 : ContinuousAt (fun w' => atlasCoord φ₂ (f'₂₃ (r.1, w')) j) r.2 := hf'23_at.2.continuousAt
        have hu₀_eq : atlasCoord φ₂ (f'₂₃ (r.1, r.2)) j = u₀ := hq₀_s.2
        have hu₀_eq' : atlasCoord φ₂ (f'₂₃ r) j = u₀ := hq₀_s.2
        have hEv : ∀ᶠ w' in 𝓝 r.2,
            AtlasInChart O₂ (f'₂₃ (r.1, w')) j ∧
            atlasCoord φ₂ (f'₂₃ (r.1, w')) j ∈ V'₁₂ j ∧
            AtlasInChart O₁ (f'₁₂ (j, atlasCoord φ₂ (f'₂₃ (r.1, w')) j)) i := by
          have hT : Tendsto (fun w' => atlasCoord φ₂ (f'₂₃ (r.1, w')) j) (𝓝 r.2) (𝓝 u₀) := by
            simpa only [hu₀_eq] using hcont23.tendsto
          exact hf'23_at.1.and ((hT.eventually ((hV'12nb.1 j).1.mem_nhds hu₀_V)).and (hT.eventually hi_ev))
        refine ⟨i, ?_, ?_⟩
        · filter_upwards [hEv] with w' ⟨h1, h2, h3⟩
          exact (lr5_atlasInChart_of_same hA₁
            (lr5_atlasSame_symm hA₁ (hf'13_same (q := (j, atlasCoord φ₂ (f'₂₃ (r.1, w')) j)) ⟨h1, rfl⟩ h2)) h3).1
        · have heq : (fun w' => atlasCoord φ₁ (f'₁₃ (r.1, w')) i) =ᶠ[𝓝 r.2]
              (fun w' => atlasCoord φ₁ (f'₁₂ (j, atlasCoord φ₂ (f'₂₃ (r.1, w')) j)) i) :=
            hEv.mono fun w' ⟨h1, h2, h3⟩ =>
              (lr5_atlasInChart_of_same hA₁
                (lr5_atlasSame_symm hA₁ (hf'13_same (q := (j, atlasCoord φ₂ (f'₂₃ (r.1, w')) j)) ⟨h1, rfl⟩ h2)) h3).2
          have hcomp : DifferentiableAt ℂ (fun w' => atlasCoord φ₁ (f'₁₂ (j, atlasCoord φ₂ (f'₂₃ (r.1, w')) j)) i) r.2 := by
            have h1 : DifferentiableAt ℂ (fun u => atlasCoord φ₁ (f'₁₂ (j, u)) i) (atlasCoord φ₂ (f'₂₃ r) j) := by
              rw [hu₀_eq']; exact hi_diff
            exact h1.comp r.2 hf'23_at.2
          exact hcomp.congr_of_eventuallyEq heq
    · intro p r ⟨p₀, hp0_s, ⟨hp0_12, ⟨q₀, hq0_s, hq0_V23⟩⟩, hf13_r⟩
      have hf23_r : AtlasSame O₃ φ₃ (f₂₃ q₀) r :=
        lr5_atlasSame_trans hA₃ (lr5_atlasSame_symm hA₃ (hf13_same hq0_s hq0_V23)) hf13_r
      obtain ⟨r₀, hr0_s, hr0_V'23, hf'23_q0⟩ := hmf23 q₀ r
        ⟨q₀, lr5_atlasSame_refl hA₂ ((hV23nb.1 q₀.1).2 hq0_V23), hq0_V23, hf23_r⟩
      obtain ⟨q₁, hq1_s, hq1_V'12, hf'12_p0⟩ := hmf12 p₀ q₀
        ⟨p₀, lr5_atlasSame_refl hA₁ ((hV12nb.1 p₀.1).2 hp0_12), hp0_12, hq0_s⟩
      have hf'23_q1 : AtlasSame O₂ φ₂ (f'₂₃ r₀) q₁ := lr5_atlasSame_trans hA₂ hf'23_q0 hq1_s
      refine ⟨r₀, hr0_s, ⟨hr0_V'23, ⟨q₁, hf'23_q1, hq1_V'12⟩⟩, ?_⟩
      exact lr5_atlasSame_trans hA₁ (hf'13_same hf'23_q1 hq1_V'12)
        (lr5_atlasSame_trans hA₁ hf'12_p0 (lr5_atlasSame_symm hA₁ hp0_s))
    · intro p r ⟨r₀, hr0_s, ⟨hr0_23, ⟨q₀, hq0_s, hq0_V'12⟩⟩, hf'13_p⟩
      have hf'12_p : AtlasSame O₁ φ₁ (f'₁₂ q₀) p :=
        lr5_atlasSame_trans hA₁ (lr5_atlasSame_symm hA₁ (hf'13_same hq0_s hq0_V'12)) hf'13_p
      obtain ⟨p₀, hp0_s, hp0_V12, hf12_q0⟩ := hmf'12 p q₀
        ⟨q₀, lr5_atlasSame_refl hA₂ ((hV'12nb.1 q₀.1).2 hq0_V'12), hq0_V'12, hf'12_p⟩
      obtain ⟨q₁, hq1_s, hq1_V23, hf23_r0⟩ := hmf'23 q₀ r₀
        ⟨r₀, lr5_atlasSame_refl hA₃ ((hV'23nb.1 r₀.1).2 hr0_23), hr0_23, hq0_s⟩
      have hf12_q1 : AtlasSame O₂ φ₂ (f₁₂ p₀) q₁ := lr5_atlasSame_trans hA₂ hf12_q0 hq1_s
      refine ⟨p₀, hp0_s, ⟨hp0_V12, ⟨q₁, hf12_q1, hq1_V23⟩⟩, ?_⟩
      exact lr5_atlasSame_trans hA₃ (hf13_same hf12_q1 hq1_V23)
        (lr5_atlasSame_trans hA₃ hf23_r0 (lr5_atlasSame_symm hA₃ hr0_s))
    · intro i y k ⟨hy12, ⟨⟨j, w₀⟩, hq₀_s, hw₀_V⟩⟩ hk_in
      have hf13_s := hf13_same hq₀_s hw₀_V
      have ⟨hfk_w₀, hcoord_eq⟩ := lr5_atlasInChart_of_same hA₃ hf13_s hk_in
      obtain ⟨μ₁, hμ₁, hα₁⟩ := hcont12 i y j hy12 hq₀_s.1
      obtain ⟨μ₂, hμ₂, hα₂⟩ := hcont23 j w₀ k hw₀_V hfk_w₀
      have hf12_at := lr5_atlasHolAt_inChart hA₂ (hf12map.2 (i, y) hy12) hq₀_s.1
      have hf23_at := lr5_atlasHolAt_inChart hA₃ (hf23map.2 (j, w₀) hw₀_V) hfk_w₀
      have hw₀_eq : atlasCoord φ₂ (f₁₂ (i, y)) j = w₀ := hq₀_s.2
      have hT : Tendsto (fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) (𝓝 y) (𝓝 w₀) := by
        simpa only [hw₀_eq] using hf12_at.2.continuousAt.tendsto
      have heq : (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) =ᶠ[𝓝 y]
          (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) k) := by
        filter_upwards [hf12_at.1, hT.eventually ((hV23nb.1 j).1.mem_nhds hw₀_V), hT.eventually hf23_at.1]
          with y' h1 h2 h3
        exact (lr5_atlasInChart_of_same hA₃
          (lr5_atlasSame_symm hA₃ (hf13_same (q := (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) ⟨h1, rfl⟩ h2)) h3).2
      have hfd : fderiv ℂ (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) y =
          (fderiv ℂ (fun w => atlasCoord φ₃ (f₂₃ (j, w)) k) w₀).comp
            (fderiv ℂ (fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) y) := by
        rw [Filter.EventuallyEq.fderiv_eq heq]
        have h1 : DifferentiableAt ℂ (fun w => atlasCoord φ₃ (f₂₃ (j, w)) k) (atlasCoord φ₂ (f₁₂ (i, y)) j) := by
          rw [hw₀_eq]; exact hf23_at.2
        have h2 := (h1.hasFDerivAt.comp y hf12_at.2.hasFDerivAt).fderiv
        rwa [hw₀_eq] at h2
      refine ⟨μ₂ * μ₁, mul_ne_zero hμ₂ hμ₁, fun v => ?_⟩
      rw [hfd, ContinuousLinearMap.comp_apply, ← hcoord_eq, hα₂, ← hw₀_eq, hα₁ v, mul_assoc]
    · filter_upwards [hsky12, htend12.eventually hsky23] with x ⟨r₁, r₂, hr12⟩ ⟨s₁, s₂, hr23⟩
      refine ⟨fun a z₁ => s₁ (r₁ a z₁).1 (r₁ a z₁).2, fun b z₂ => s₂ (r₂ b z₂).1 (r₂ b z₂).2, fun a b z => ?_⟩
      obtain ⟨p₀, hp₀_s, hp₀_V12, hp₀_f12⟩ := hr12 a b z
      obtain ⟨q₀, hq₀_s, hq₀_V23, hq₀_f23⟩ := hr23 (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)
      have hf12_q0 : AtlasSame O₂ φ₂ (f₁₂ p₀) q₀ := lr5_atlasSame_trans hA₂ hp₀_f12 hq₀_s
      refine ⟨p₀, hp₀_s, ⟨hp₀_V12, ⟨q₀, hf12_q0, hq₀_V23⟩⟩, ?_⟩
      exact lr5_atlasSame_trans hA₃ (hf13_same hf12_q0 hq₀_V23) hq₀_f23
    · intro i k a b y₀ ⟨⟨hy12, ⟨⟨j, w₀⟩, hq₀_s, hw₀_V⟩⟩, hk_in⟩
      have hf13_s := hf13_same hq₀_s hw₀_V
      have hfk_w₀ := (lr5_atlasInChart_of_same hA₃ hf13_s hk_in).1
      have hf12_at := lr5_atlasHolAt_inChart hA₂ (hf12map.2 (i, y₀) hy12) hq₀_s.1
      have hf23_at := lr5_atlasHolAt_inChart hA₃ (hf23map.2 (j, w₀) hw₀_V) hfk_w₀
      have hW12 : {y | y ∈ V₁₂ i ∧ AtlasInChart O₂ (f₁₂ (i, y)) j} ∈ 𝓝 y₀ :=
        Filter.inter_mem ((hV12nb.1 i).1.mem_nhds hy12) hf12_at.1
      have hW23 : {w | w ∈ V₂₃ j ∧ AtlasInChart O₃ (f₂₃ (j, w)) k} ∈ 𝓝 w₀ :=
        Filter.inter_mem ((hV23nb.1 j).1.mem_nhds hw₀_V) hf23_at.1
      have hw₀_eq : atlasCoord φ₂ (f₁₂ (i, y₀)) j = w₀ := hq₀_s.2
      have hT : Tendsto (fun y => atlasCoord φ₂ (f₁₂ (i, y)) j) (𝓝 y₀) (𝓝 w₀) := by
        simpa only [hw₀_eq] using hf12_at.2.continuousAt.tendsto
      have heq : (fun y => B₁₃ i k y a b) =ᶠ[𝓝 y₀]
          (fun y => ∑ m : Fin 6, B₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) a m * B₁₂ i j y m b) := by
        filter_upwards [hW12, hT.eventually hW23] with y ⟨hyV, hfj⟩ ⟨hwV, hfk⟩
        rw [hB13_eq (q := (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) hyV ⟨hfj, rfl⟩ hwV hfk]
        rfl
      have hdiff_rhs : DifferentiableAt ℂ
          (fun y => ∑ m : Fin 6, B₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) a m * B₁₂ i j y m b) y₀ := by
        refine DifferentiableAt.fun_sum fun m _ => ?_
        have h1 : DifferentiableAt ℂ (fun w => B₂₃ j k w a m) (atlasCoord φ₂ (f₁₂ (i, y₀)) j) := by
          rw [hw₀_eq]; exact (hBdiff23 j k a m).differentiableAt hW23
        exact (h1.comp y₀ hf12_at.2).mul ((hBdiff12 i j m b).differentiableAt hW12)
      exact (hdiff_rhs.congr_of_eventuallyEq heq).differentiableWithinAt
    · intro i i₂ k k₂ y y₂ hy13 hy₂13 hsame hk1 hk2
      obtain ⟨⟨j₀, w₀⟩, hq₀_s, hq₀_V⟩ := hy13.2
      have hq₀_s2 : AtlasSame O₂ φ₂ (f₁₂ (i₂, y₂)) (j₀, w₀) :=
        lr5_atlasSame_trans hA₂ (lr5_atlasSame_symm hA₂ (hf12map.1 _ _ hy13.1 hy₂13.1 hsame)) hq₀_s
      have ⟨hfk1, hcoord1⟩ := lr5_atlasInChart_of_same hA₃ (hf13_same hq₀_s hq₀_V) hk1
      have hfk2 := (lr5_atlasInChart_of_same hA₃ (hf13_same hq₀_s2 hq₀_V) hk2).1
      have hw₀_eq : atlasCoord φ₂ (f₁₂ (i, y)) j₀ = w₀ := hq₀_s.2
      rw [hB13_eq hy13.1 hq₀_s hq₀_V hfk1, hB13_eq hy₂13.1 hq₀_s2 hq₀_V hfk2,
        Matrix.mul_assoc, hBtr12 i i₂ j₀ j₀ y y₂ hy13.1 hy₂13.1 hsame hq₀_s.1 hq₀_s2.1,
        hw₀_eq, ← Matrix.mul_assoc,
        hBtr23 j₀ j₀ k k₂ w₀ w₀ hq₀_V hq₀_V
          (lr5_atlasSame_refl hA₂ ((hV23nb.1 j₀).2 hq₀_V)) hfk1 hfk2,
        Matrix.mul_assoc, hcoord1]
    · intro i k y ⟨hy12, ⟨⟨j₀, w₀⟩, hq₀_s, hq₀_V⟩⟩ hk_in
      have ⟨hfk, hcoord⟩ := lr5_atlasInChart_of_same hA₃ (hf13_same hq₀_s hq₀_V) hk_in
      rw [hB13_eq hy12 hq₀_s hq₀_V hfk]
      obtain ⟨hH1, hdet1, hI1, ⟨e₁, he₁, hT1⟩, ⟨t₁, hY1⟩⟩ := hBfib12 i j₀ y hy12 hq₀_s.1
      obtain ⟨hH2, hdet2, hI2, ⟨e₂, he₂, hT2⟩, ⟨t₂, hY2⟩⟩ := hBfib23 j₀ k w₀ hq₀_V hfk
      have hw₀_eq : atlasCoord φ₂ (f₁₂ (i, y)) j₀ = w₀ := hq₀_s.2
      rw [hw₀_eq] at hH1 hI1 hT1 hY1
      rw [← hcoord]
      refine ⟨?_, ?_, ?_, ⟨e₁ * e₂, mul_ne_zero he₁ he₂, ?_⟩, ⟨t₂ + t₁ * e₂, ?_⟩⟩
      · rw [Matrix.transpose_mul]
        calc
          ((B₁₂ i j₀ y)ᵀ * (B₂₃ j₀ k w₀)ᵀ) * H₃ k (atlasCoord φ₃ (f₂₃ (j₀, w₀)) k) *
              (B₂₃ j₀ k w₀ * B₁₂ i j₀ y)
            = (B₁₂ i j₀ y)ᵀ * ((B₂₃ j₀ k w₀)ᵀ * H₃ k (atlasCoord φ₃ (f₂₃ (j₀, w₀)) k) *
                B₂₃ j₀ k w₀) * B₁₂ i j₀ y := by simp only [Matrix.mul_assoc]
          _ = (B₁₂ i j₀ y)ᵀ * H₂ j₀ w₀ * B₁₂ i j₀ y := by rw [hH2]
          _ = H₁ i y := hH1
      · rw [Matrix.det_mul]; exact mul_ne_zero hdet2 hdet1
      · rw [← Matrix.mulVec_mulVec, hI1, hI2]
      · rw [← Matrix.mulVec_mulVec, hT1, Matrix.mulVec_smul, hT2, smul_smul]
      · rw [← Matrix.mulVec_mulVec, hY1, Matrix.mulVec_add, Matrix.mulVec_smul, hY2, hT2,
          smul_smul, add_assoc, ← add_smul]
  · intro i j k y hy12 hj w hw'12 hw23 hk z hz'23
    have hIn23 : AtlasIn O₂ φ₂ V₂₃ (f₁₂ (i, y)) := ⟨(j, w), ⟨hj, rfl⟩, hw23⟩
    have hf13_s : AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, w)) := hf13_same (q := (j, w)) ⟨hj, rfl⟩ hw23
    have ⟨hfk_13, hcoord_13⟩ := lr5_atlasInChart_of_same hA₃ (lr5_atlasSame_symm hA₃ hf13_s) hk
    have hm23 : AtlasMapsTo O₃ φ₃ O₂ φ₂ V'₂₃ f'₂₃ (k, z) (j, w) :=
      hmf23 (j, w) (k, z) ⟨(j, w), lr5_atlasSame_refl hA₂ ((hV23nb.1 j).2 hw23), hw23, ⟨hk, rfl⟩⟩
    obtain ⟨r₀, hr₀_s, hr₀_V', hr₀_f'⟩ := hm23
    have hf'23_jw : AtlasSame O₂ φ₂ (f'₂₃ (k, z)) (j, w) :=
      lr5_atlasSame_trans hA₂ (hf'23map.1 _ _ hz'23 hr₀_V' hr₀_s) hr₀_f'
    exact ⟨⟨hy12, hIn23⟩, hfk_13, hcoord_13, ⟨hz'23, ⟨(j, w), hf'23_jw, hw'12⟩⟩⟩

/-! ### Part 4b: Base and Contact-Affine Commutation of Reality Involutions with Arbitrary Fixed-Mark Comparisons -/

private lemma lr5_part4b
    (hFunc : T_8_4_ray_reality_functor_v1)
    (hOsg : T_holo_osgood) (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge) (hRec : T_4_3_ray_recognition)
    (hCalThm : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (Λ : ℝ) (ι κ : Type) (hι : Fintype ι) (hκ : Fintype κ)
    (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (hS₁ : IsRayObjectT (Λ : ℂ) S₁) (hS₂ : IsRayObjectT (Λ : ℂ) S₂)
    (J₁ : RayHom ι ι) (J₂ : RayHom κ κ) (h : RayHom ι κ)
    (hJ₁ : IsRayRealityInvolution S₁ J₁) (hJ₂ : IsRayRealityInvolution S₂ J₂)
    (hh : IsRayComparisonT S₁ S₂ h) :
    (fun x => J₂.1 (h.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => (conjRayHom h).1 (J₁.1 x)) ∧
    ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S₁ V₁ Tcal₁ →
      IsContactDualTranslation S₂ V₂ Tcal₂ →
      match S₁ with
      | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ i₁' : ι) (i₂ i₂' : κ)
          (C_h C_J₁ C_J₂ C_h_conj : P81SourceComparison),
          AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
          let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
          y₀ ∈ C_h.ray.source → C_h.ray y₀ ∈ C_J₂.ray.source →
          y₀ ∈ C_J₁.ray.source → C_J₁.ray y₀ ∈ C_h_conj.ray.source →
          IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₁ i₂ C_h →
          IsProp81ChartComparison S₁ (conjRayTuple S₁)
            V₁ Tcal₁ (conjAtlasSets V₁) (conjVecField Tcal₁) J₁ i₁ i₁' C_J₁ →
          IsProp81ChartComparison S₂ (conjRayTuple S₂)
            V₂ Tcal₂ (conjAtlasSets V₂) (conjVecField Tcal₂) J₂ i₂ i₂' C_J₂ →
          IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
            (conjAtlasSets V₁) (conjVecField Tcal₁)
            (conjAtlasSets V₂) (conjVecField Tcal₂)
            (conjRayHom h) i₁' i₂' C_h_conj →
          ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
            U ⊆ (C_h.comp C_J₂).ray.source ∧
            U ⊆ (C_J₁.comp C_h_conj).ray.source ∧
            Set.EqOn (C_h.comp C_J₂).ray (C_J₁.comp C_h_conj).ray U ∧
            Set.EqOn (C_h.comp C_J₂).unit (C_J₁.comp C_h_conj).unit U ∧
            Set.EqOn (C_h.comp C_J₂).shift (C_J₁.comp C_h_conj).shift U ∧
            Set.EqOn (C_h.comp C_J₂).affine (C_J₁.comp C_h_conj).affine (U ×ˢ Set.univ) := by
  have hΛ : star (Λ : ℂ) = (Λ : ℂ) := lr5_star_ofReal Λ
  have hS₁_conj : IsRayObjectT (Λ : ℂ) (conjRayTuple S₁) := hΛ ▸ hFunc.2.1 (Λ : ℂ) ι S₁ hS₁
  have hS₂_conj : IsRayObjectT (Λ : ℂ) (conjRayTuple S₂) := hΛ ▸ hFunc.2.1 (Λ : ℂ) κ S₂ hS₂
  have hh_conj : IsRayComparisonT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h) :=
    hFunc.2.2.2.1 ι κ S₁ S₂ h hh
  obtain ⟨g₁, hg₁, hMark_g₁⟩ := (hRec (Λ : ℂ) ι hι S₁ hS₁).1.1
  obtain ⟨g₂, hg₂, hMark_g₂⟩ := (hRec (Λ : ℂ) κ hκ S₂ hS₂).1.1
  have hg₁_conj : RayRecoversT (conjRayTuple S₁) (conjMetric g₁) := hFunc.2.2.1 ι S₁ g₁ hg₁
  have hg₂_conj : RayRecoversT (conjRayTuple S₂) (conjMetric g₂) := hFunc.2.2.1 κ S₂ g₂ hg₂
  have hMark_g₂c : IsMarkedEinsteinGerm (Λ : ℂ) (conjMetric g₂) :=
    hΛ ▸ hConj.2.2.2.2.2.2.1 (Λ : ℂ) g₂ hMark_g₂
  have hIso_h : IsFixedMarkIsometryVia h.1 g₁ g₂ :=
    ((hRec (Λ : ℂ) ι hι S₁ hS₁).2.2 κ hκ S₂ hS₂ g₁ g₂ hg₁ hg₂).1 h hh
  have hIso_J₁ : IsFixedMarkIsometryVia J₁.1 g₁ (conjMetric g₁) :=
    ((hRec (Λ : ℂ) ι hι S₁ hS₁).2.2 ι hι (conjRayTuple S₁) hS₁_conj g₁ (conjMetric g₁) hg₁ hg₁_conj).1 J₁ hJ₁.1
  have hIso_J₂ : IsFixedMarkIsometryVia J₂.1 g₂ (conjMetric g₂) :=
    ((hRec (Λ : ℂ) κ hκ S₂ hS₂).2.2 κ hκ (conjRayTuple S₂) hS₂_conj g₂ (conjMetric g₂) hg₂ hg₂_conj).1 J₂ hJ₂.1
  have hIso_hc : IsFixedMarkIsometryVia (conjRayHom h).1 (conjMetric g₁) (conjMetric g₂) :=
    ((hRec (Λ : ℂ) ι hι (conjRayTuple S₁) hS₁_conj).2.2 κ hκ (conjRayTuple S₂) hS₂_conj
      (conjMetric g₁) (conjMetric g₂) hg₁_conj hg₂_conj).1 (conjRayHom h) hh_conj
  have hBaseComm : (fun x => J₂.1 (h.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => (conjRayHom h).1 (J₁.1 x)) :=
    hBridge.2.2.2.2.1 (Λ : ℂ) g₁ (conjMetric g₂) _ _ hMark_g₁ hMark_g₂c
      (lr5_fixedMarkIsometry_comp hIso_h hIso_J₂) (lr5_fixedMarkIsometry_comp hIso_J₁ hIso_hc)
  refine ⟨hBaseComm, ?_⟩
  obtain ⟨h₁₃, hh₁₃, hh₁₃_base, hh₁₃_eval⟩ := lr5_compRayHom hOsg hS₁ hS₂ hS₂_conj hh hJ₂.1
  obtain ⟨h₁₃', hh₁₃', hh₁₃'_base, hh₁₃'_eval⟩ := lr5_compRayHom hOsg hS₁ hS₁_conj hS₂_conj hJ₁.1 hh_conj
  intro V₁ Tcal₁ V₂ Tcal₂ hCal₁ hCal₂
  have hCal₁_c := hFunc.2.2.2.2.2.1 ι S₁ V₁ Tcal₁ hCal₁
  have hCal₂_c := hFunc.2.2.2.2.2.1 κ S₂ V₂ Tcal₂ hCal₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  let S₁' : RayTuple ι := (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
  intro a b z₀ i₁ i₁' i₂ i₂' C_h C_J₁ C_J₂ C_h_conj hi₁ y₀ hsrc_h hsrc_J₂ hsrc_J₁ hsrc_hc
    hC_h hC_J₁ hC_J₂ hC_hc
  have hC13_ex : ∃ C₁₃ : P81SourceComparison, y₀ ∈ C₁₃.ray.source ∧
      IsProp81ChartComparison S₁' (conjRayTuple S₂)
        V₁ Tcal₁ (conjAtlasSets V₂) (conjVecField Tcal₂) h₁₃ i₁ i₂' C₁₃ := by
    rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
    rcases h with ⟨ψh, Vh, V'h, fh, f'h, Bh⟩
    rcases J₂ with ⟨ψJ₂, VJ₂, V'J₂, fJ₂, f'J₂, BJ₂⟩
    rcases h₁₃ with ⟨ψ13, V13, V'13, f13, f'13, B13⟩
    obtain ⟨hy_Vh, hy_V₁, hfh_in, hCh_eq, hCh_V'h, _, _, _, _, _⟩ := hC_h.2.2.1 y₀ hsrc_h
    obtain ⟨hw_VJ₂, _, hfJ₂_in, hCJ₂_eq, hCJ₂_V'J₂, hCJ₂_V₂c, _, _, _, _⟩ := hC_J₂.2.2.1 (C_h.ray y₀) hsrc_J₂
    rw [hCh_eq] at hw_VJ₂ hfJ₂_in hCJ₂_eq hCJ₂_V'J₂ hCJ₂_V₂c
    obtain ⟨hy_V13, hf13_in, hf13_eq, hz_V'13⟩ :=
      hh₁₃_eval i₁ i₂ i₂' y₀ hy_Vh hfh_in (by rwa [← hCh_eq]) hw_VJ₂ hfJ₂_in (by rwa [← hCJ₂_eq])
    exact hCalThm.2.2.2 (Λ : ℂ) ι κ hι hκ S₁'
      (conjRayTuple (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂))
      (ψ13, V13, V'13, f13, f'13, B13) hS₁ hS₂_conj hh₁₃
      V₁ Tcal₁ (conjAtlasSets V₂) (conjVecField Tcal₂) hCal₁ hCal₂_c
      a b z₀ i₁ i₂' hi₁ hy_V13 hy_V₁ hf13_in
      (by change atlasCoord _ (f13 (i₁, y₀)) i₂' ∈ V'13 i₂'; rw [hf13_eq]; exact hz_V'13)
      (by change atlasCoord _ (f13 (i₁, y₀)) i₂' ∈ conjAtlasSets V₂ i₂'; rw [hf13_eq, ← hCJ₂_eq]; exact hCJ₂_V₂c)
  have hC13'_ex : ∃ C₁₃' : P81SourceComparison, y₀ ∈ C₁₃'.ray.source ∧
      IsProp81ChartComparison S₁' (conjRayTuple S₂)
        V₁ Tcal₁ (conjAtlasSets V₂) (conjVecField Tcal₂) h₁₃' i₁ i₂' C₁₃' := by
    rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
    rcases h with ⟨ψh, Vh, V'h, fh, f'h, Bh⟩
    rcases J₁ with ⟨ψJ₁, VJ₁, V'J₁, fJ₁, f'J₁, BJ₁⟩
    rcases h₁₃' with ⟨ψ13', V13', V'13', f13', f'13', B13'⟩
    obtain ⟨hy_VJ₁, hy_V₁, hfJ₁_in, hCJ₁_eq, hCJ₁_V'J₁, _, _, _, _, _⟩ := hC_J₁.2.2.1 y₀ hsrc_J₁
    obtain ⟨hu_Vhc, _, hfhc_in, hChc_eq, hChc_V'hc, hChc_V₂c, _, _, _, _⟩ := hC_hc.2.2.1 (C_J₁.ray y₀) hsrc_hc
    rw [hCJ₁_eq] at hu_Vhc hfhc_in hChc_eq hChc_V'hc hChc_V₂c
    obtain ⟨hy_V13', hf13'_in, hf13'_eq, hz_V'13'⟩ :=
      hh₁₃'_eval i₁ i₁' i₂' y₀ hy_VJ₁ hfJ₁_in (by rwa [← hCJ₁_eq]) hu_Vhc hfhc_in (by rwa [← hChc_eq])
    exact hCalThm.2.2.2 (Λ : ℂ) ι κ hι hκ S₁'
      (conjRayTuple (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂))
      (ψ13', V13', V'13', f13', f'13', B13') hS₁ hS₂_conj hh₁₃'
      V₁ Tcal₁ (conjAtlasSets V₂) (conjVecField Tcal₂) hCal₁ hCal₂_c
      a b z₀ i₁ i₂' hi₁ hy_V13' hy_V₁ hf13'_in
      (by change atlasCoord _ (f13' (i₁, y₀)) i₂' ∈ V'13' i₂'; rw [hf13'_eq]; exact hz_V'13')
      (by change atlasCoord _ (f13' (i₁, y₀)) i₂' ∈ conjAtlasSets V₂ i₂'; rw [hf13'_eq, ← hChc_eq]; exact hChc_V₂c)
  obtain ⟨C₁₃, hsrc_13, hC₁₃⟩ := hC13_ex
  obtain ⟨C₁₃', hsrc_13', hC₁₃'⟩ := hC13'_ex
  obtain ⟨U₁', hU₁_open, hy_U₁, hU₁_sub, _, hR₁, hUn₁, hSh₁, hAf₁⟩ :=
    hP81.2.2.1.1 (Λ : ℂ) ι κ κ hι hκ hκ S₁' S₂ (conjRayTuple S₂) h J₂ h₁₃
      hS₁ hS₂ hS₂_conj hh hJ₂.1 hh₁₃ (by change (fun x => J₂.1 (h.1 x)) =ᶠ[𝓝 0] h₁₃.1; rw [hh₁₃_base])
      V₁ Tcal₁ V₂ Tcal₂ (conjAtlasSets V₂) (conjVecField Tcal₂) hCal₁ hCal₂ hCal₂_c
      a b z₀ i₁ i₂ i₂' C_h C_J₂ C₁₃ hi₁ hsrc_h hsrc_J₂ hsrc_13 hC_h hC_J₂ hC₁₃
  obtain ⟨U₂', hU₂_open, hy_U₂, hU₂_sub, _, hR₂, hUn₂, hSh₂, hAf₂⟩ :=
    hP81.2.2.1.1 (Λ : ℂ) ι ι κ hι hι hκ S₁' (conjRayTuple S₁') (conjRayTuple S₂) J₁ (conjRayHom h) h₁₃'
      hS₁ hS₁_conj hS₂_conj hJ₁.1 hh_conj hh₁₃'
      (by change (fun x => (conjRayHom h).1 (J₁.1 x)) =ᶠ[𝓝 0] h₁₃'.1; rw [hh₁₃'_base])
      V₁ Tcal₁ (conjAtlasSets V₁) (conjVecField Tcal₁) (conjAtlasSets V₂) (conjVecField Tcal₂)
      hCal₁ hCal₁_c hCal₂_c a b z₀ i₁ i₁' i₂' C_J₁ C_h_conj C₁₃' hi₁ hsrc_J₁ hsrc_hc hsrc_13'
      hC_J₁ hC_hc hC₁₃'
  obtain ⟨U₃', hU₃_open, hy_U₃, _, _, hR₃, hUn₃, hSh₃, hAf₃⟩ :=
    hP81.2.2.2.1 (Λ : ℂ) ι κ hι hκ S₁' (conjRayTuple S₂) h₁₃ h₁₃' hS₁ hS₂_conj hh₁₃ hh₁₃'
      (by change h₁₃.1 =ᶠ[𝓝 0] h₁₃'.1; rw [hh₁₃_base, hh₁₃'_base]; exact hBaseComm)
      V₁ V₁ Tcal₁ Tcal₁ (conjAtlasSets V₂) (conjAtlasSets V₂) (conjVecField Tcal₂) (conjVecField Tcal₂)
      hCal₁ hCal₁ hCal₂_c hCal₂_c a b z₀ i₁ i₂' C₁₃ C₁₃' hi₁ hsrc_13 hsrc_13' hC₁₃ hC₁₃'
  refine ⟨(U₁' ∩ U₂') ∩ U₃', (hU₁_open.inter hU₂_open).inter hU₃_open, ⟨⟨hy_U₁, hy_U₂⟩, hy_U₃⟩,
    (inter_subset_left.trans inter_subset_left).trans hU₁_sub,
    (inter_subset_left.trans inter_subset_right).trans hU₂_sub, ?_, ?_, ?_, ?_⟩
  · intro y hy; exact (hR₁ hy.1.1).trans ((hR₃ hy.2).trans (hR₂ hy.1.2).symm)
  · intro y hy; exact (hUn₁ hy.1.1).trans ((hUn₃ hy.2).trans (hUn₂ hy.1.2).symm)
  · intro y hy; exact (hSh₁ hy.1.1).trans ((hSh₃ hy.2).trans (hSh₂ hy.1.2).symm)
  · intro p hp; exact (hAf₁ ⟨hp.1.1.1, hp.2⟩).trans ((hAf₃ ⟨hp.1.2, hp.2⟩).trans (hAf₂ ⟨hp.1.1.2, hp.2⟩).symm)

/-! ### Main Theorem Assembly -/

theorem S_8_4_ray_affine_reality_v1_v2
    (hFunc : T_8_4_ray_reality_functor_v1)
    (hOsg : T_holo_osgood)
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hRecEq : T_8_4_record_reality_equiv)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hRec : T_4_3_ray_recognition)
    (hCalThm : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1) :
    T_8_4_ray_affine_reality_v1 := by
  refine ⟨hFunc.1, hFunc.2,
    lr5_part3_grand_equiv hFunc hConj hBridge hRecEq hRecInv hRec hP81,
    ⟨lr5_part4a hFunc hCalThm hP81,
      lr5_part4b hFunc hOsg hConj hBridge hRec hCalThm hP81⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
