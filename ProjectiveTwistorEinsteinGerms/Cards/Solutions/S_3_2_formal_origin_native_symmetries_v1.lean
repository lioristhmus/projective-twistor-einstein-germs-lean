module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_2_formal_origin_native_symmetries
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_2_formal_metric_polynomial_truncation
public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter
open scoped Topology

theorem S_3_2_formal_origin_native_symmetries_v1.identity_frame :
    ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
  change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = _
  exact LinearMap.toMatrix'_id

/-- The original commutator equations at order r only read the family through order r. -/
theorem S_3_2_formal_origin_native_symmetries_v1.commutator_congr {r : ℕ}
    {Φ Ψ : TensorCurvature.Family} (he : ∀ s, s ≤ r → Φ s = Ψ s)
    (h : TensorCurvature.NativeCommutatorAt r Φ) : TensorCurvature.NativeCommutatorAt r Ψ := by
  have hΦ : OrderedCurvature.CommutatorAt r (TensorCurvature.rawOfFamily Φ) := by
    have h' := TensorCurvature.familyCommutator_iff (TensorCurvature.rawOfFamily Φ) r
    rw [TensorCurvature.familyOfRaw_rawOfFamily] at h'
    exact h'.mp h
  have hs : OrderedCurvature.SameThrough r (TensorCurvature.rawOfFamily Φ)
      (TensorCurvature.rawOfFamily Ψ) := (TensorCurvature.sameThrough_family_iff r Φ Ψ).mpr he
  have hΨ : OrderedCurvature.CommutatorAt r (TensorCurvature.rawOfFamily Ψ) := by
    intro pre suf a b q hr
    have hx (x y : Index) : TensorCurvature.rawOfFamily Φ (pre ++ (x :: y :: suf)) =
        TensorCurvature.rawOfFamily Ψ (pre ++ (x :: y :: suf)) := by
      apply hs
      simp only [List.length_append, List.length_cons]
      omega
    have hl : OrderedCurvature.SameThrough (suf.length + pre.length)
        (TensorCurvature.rawOfFamily Φ) (TensorCurvature.rawOfFamily Ψ) := by
      intro v hv
      exact hs v (by omega)
    have hc := OrderedCurvature.evaluate_eq_of_bounded
      (OrderedCurvature.correction_mem_bounded pre suf a b q) hl
    rw [← hx a b, ← hx b a, ← hc]
    exact hΦ pre suf a b q hr
  have h' := TensorCurvature.familyCommutator_iff (TensorCurvature.rawOfFamily Ψ) r
  rw [TensorCurvature.familyOfRaw_rawOfFamily] at h'
  exact h'.mpr hΨ

theorem S_3_2_formal_origin_native_symmetries_v1
    (h₁ : T_3_2_formal_metric_polynomial_truncation) :
    T_3_2_formal_origin_native_symmetries := by
  have htr := h₁
  unfold T_3_2_formal_metric_polynomial_truncation at htr
  unfold T_3_2_formal_origin_native_symmetries
  intro g hg r Φ
  obtain ⟨P, hP, hsym, h0, hagree⟩ := htr g hg (r + 2)
  have hGram : (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      P 0 * ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [S_3_2_formal_origin_native_symmetries_v1.identity_frame, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, h0]
  have hd : (P 0).det ≠ 0 :=
    (ActualPointMarkedContraction.ordinary_inverse_of_point_gram P 0
      (LinearEquiv.refl ℂ Point) hGram).2.1
  have hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, P x i j = P x j i :=
    Filter.Eventually.of_forall hsym
  have hm : (MvPowerSeries.constantCoeff : ActualSpinTaylor.Series →+* ℂ).mapMatrix
      (ActualMarkedMetricTaylor.matrixTaylor P hP) = metricOver ℂ := by
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0,
      ActualMarkedMetricTaylor.metricOver_complex]
  have hjet : ∀ s, s ≤ r → ∀ w : FormalOrderedTensorSlots.Slots s → Index,
      MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet g s w) =
        ActualFullRiemannJets.riemannJet P s 0 w := by
    intro s hsr w
    calc
      _ = MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
          (ActualMarkedMetricTaylor.matrixTaylor P hP) s w) :=
        FormalFiniteCurvaturePrefix.curvatureJet_origin_agree g _ hg.2 hm s
          (FormalFiniteMetricPrefix.metric_agree_mono hagree (by omega)) w
      _ = MvPowerSeries.constantCoeff
          (ActualSpinTaylor.taylor (fun x => ActualFullRiemannJets.riemannJet P s x w)
            (ActualFullRiemannJets.analyticAt_riemannJet P 0 hP hd s w)) :=
        congrArg MvPowerSeries.constantCoeff
          (ActualMetricTaylorCurvature.taylor_riemannJet P hP hd hs s w).symm
      _ = ActualFullRiemannJets.riemannJet P s 0 w := ActualSpinTaylor.taylor_value _ _
  have hfam : ∀ s, s ≤ r →
      Φ s = ActualPointMarkedNativeCommutator.actualFamily P 0 (LinearEquiv.refl ℂ Point) s := by
    intro s hsr
    simp only [Φ, ActualPointMarkedNativeCommutator.actualFamily, LinearEquiv.refl_apply,
      FrameContraction.transform_identity]
    congr 1
    funext v a b c d
    exact hjet s hsr _
  have hSym := ActualPointMarkedNativeSymmetries.actual_marked_native_symmetries P 0
    (LinearEquiv.refl ℂ Point) hP hd hs r
  dsimp only at hSym
  have hCom := ActualPointMarkedNativeCommutator.actual_marked_nativeCommutatorAt P 0
    (LinearEquiv.refl ℂ Point) hP hs hGram r
  rw [hfam r le_rfl]
  exact ⟨hSym.1, hSym.2,
    S_3_2_formal_origin_native_symmetries_v1.commutator_congr
      (fun s hsr => (hfam s hsr).symm) hCom⟩

end ProjectiveTwistorEinsteinGerms.Cards
