module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_pair_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_saturated_refinement_inclusion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_actual_refinement_normalized_affine_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_exact_final_common_refinement_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem pairCal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem pairSky {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W, hn, ho, hcov⟩
  rcases (pairCal hO).1.2.2.1 with ⟨V, hv, hhol⟩
  have hloc : OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hloc with ⟨U, hu, huo, hmod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hv (pairCal hO).1.2.2.2) with
    ⟨A, ha, hao, ha0⟩
  exact ⟨W ∩ U ∩ A, Filter.inter_mem (Filter.inter_mem hn hu) (hao.mem_nhds ha0),
    (ho.inter huo).inter hao, fun a b y hy => hhol a b y ⟨(ha hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(ha hx.2).2, hcov x hx.1.1, hmod x hx.1.2⟩⟩

private theorem pairNear {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {r : κ → ι}
    (hr : IsOpFiniteRefinementV2 O R r) : h4IsOpRefinementNear O R r 0 := by
  filter_upwards [hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1] with x hx hy hz
  exact ⟨hx, hy, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩

private theorem pairLinear (x : Point) :
    (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id x * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
  have hj : ActualNonlinearMetricPullback.jacobian id x = 1 := by
    ext a b
    simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  rw [hj, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]
  ext v
  simp

private theorem pairGerm (hRec : T_5_7_affine_recognition_v1)
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    {f g : CalibratedAffineHom ι κ}
    (hf : IsCalibratedAffineComparison C D f) (hg : IsCalibratedAffineComparison C D g)
    (hb : f.base =ᶠ[𝓝 (0 : MPt)] g.base) :
    CalibratedAffineComparisonGermEq C D f g := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hg₁, _⟩ := hEq.1.2.1 Λ ι C hC
  obtain ⟨g₂, _, _, _, _, _, _, _, _, hg₂, _⟩ := hEq.1.2.1 Λ κ D hD
  exact (hRec.2.2.1 Λ ι κ C D hC hD g₁ g₂ hg₁ hg₂).2.2 f g hf hg hb

-- A saturated target inclusion can have a different forward chart selector.
-- Recognition identifies the entire germ for each such choice.
private theorem pairPin (hRec : T_5_7_affine_recognition_v1)
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι κ μ ν : Type}
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {R : IndependentOperatorTuple μ} {S : IndependentOperatorTuple ν}
    {h : CalibratedAffineHom ι κ} {f : CalibratedAffineHom μ ν}
    {a : CalibratedAffineHom μ ι} {b : CalibratedAffineHom κ ν}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (hR : IsIndependentOperatorObjectV2 Λ R) (hS : IsIndependentOperatorObjectV2 Λ S)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h)
    (hf : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine S) f)
    (ha : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) a)
    (hb : IsCalibratedAffineComparison (opToCalibratedAffine Q) (opToCalibratedAffine S) b)
    (ha0 : a.base = id) (hb0 : b.base = id) (hbase : f.base =ᶠ[𝓝 (0 : MPt)] h.base) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine S) f
      (h4CompAffHom (opToCalibratedAffine Q)
        (h4CompAffHom (opToCalibratedAffine O) a h) b) := by
  have h₁ := hComp Λ _ _ _ _ _ _ a h (pairCal hR) (pairCal hO) (pairCal hQ) ha hh
  have h₂ := hComp Λ _ _ _ _ _ _ _ b (pairCal hR) (pairCal hQ) (pairCal hS) h₁ hb
  refine pairGerm hRec hEq (pairCal hR) (pairCal hS) hf h₂ ?_
  filter_upwards [hbase] with x hx
  change f.base x = b.base (h.base (a.base x))
  rw [ha0, hb0]
  exact hx

-- The common-refinement statement transports the endpoint parameter,
-- keeping the predicate on module coordinates fixed.
private theorem pairTopAnchor {κ α₀ : Type} [Fintype α₀] {n k : ℕ}
    {Q : IndependentOperatorTuple κ} {S : IndependentOperatorTuple (Fin n)}
    {x y : MPt} (e : x = y) (t : Fin n → κ)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) Q y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => S)
      (fun _ => x) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom x b))
    (h : j6eRefRootSliceAnchoredTo t old (e ▸ C)) :
    j6eRefRootSliceAnchoredTo t old
      (Eq.rec (motive := fun u _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k)
        (fun _ : MPt => S) (fun _ => u)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom x b)) C e) := by
  cases e
  exact h

private theorem pairLegAnchor {κ α₀ : Type} [Fintype α₀] {n k : ℕ}
    {Q : IndependentOperatorTuple κ} {S : IndependentOperatorTuple (Fin n)}
    {x y : MPt} (e : x = y) (t : Fin n → κ)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) Q y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => S)
      (fun _ => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom y b))
    (h : j6eRefRootSliceAnchoredTo t old C) :
    j6eRefRootSliceAnchoredTo t old
      (Eq.rec (motive := fun u _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k)
        (fun _ : MPt => S) (fun _ => u)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom x b)) (e.symm ▸ C) e) := by
  cases e
  exact h

/-- Build literal inclusions on the supplied full overlaps, saturate the
target inclusions, and use fixed-mark rigidity before applying H3d to
the two given rooted representatives. -/
theorem S_9_12_real_pair_iso_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hEq : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hSat : T_j_6e_h3c3_saturated_refinement_inclusion_v1)
    (hMaps : T_j_6e_h3d_actual_refinement_normalized_affine_maps_v1)
    (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1) :
    T_9_12_real_pair_iso_v1 := by
  intro Λ ι κ α₀ β₀ _ _ m n O Q oldS oldT h g L R S r t c
    hO hQ hh hL hR hS hr ht hFullR hFullS hSpin hBase hc0 hRoot
  obtain ⟨k1, k2, C1, C2, hC1, hC2, hc⟩ := hRoot
  have hClock : ∀ᶠ u in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 Q u :=
    (pairCal hQ).2.2.2.2.1.mono fun _ hu => hu.2.2.2.1
  have hPhys : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O)
      (opToCalibratedAffine Q) 1 (fun _ => 1) id id h 1 :=
    ⟨hh.1, by simp [hh.2.1], rfl, (pairLinear (h.base 0)).symm ▸ hh.2.2.1, hh.2.2.2.1,
      by rw [hh.2.1]; exact hh.2.2.2.2.1, hh.2.2.2.2.2⟩
  have hAffine : IsCalibratedAffineComparison (opToCalibratedAffine R)
      (opToCalibratedAffine S) c.affHom := by
    have hp := hc.1
    rw [hSpin] at hp
    exact ⟨hp.1, hc0, pairLinear (c.affHom.base 0) ▸ hp.2.2.2.1, hp.2.2.2.2.1,
      by rw [← hc0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  obtain ⟨a, _, ha0, hav, haf, ha, _⟩ := hMaps O R r hO hR hr hFullR
  obtain ⟨d, _, hd0, hdv, hdf, hd, _⟩ := hMaps Q S t hQ hS ht hFullS
  obtain ⟨b, hb0, hbv, hbi, hb, hcov⟩ := hSat Q S t d hQ hS ht hd0 hdv hdf hd
  have hPin := pairPin hRec hEq hComp hO hQ hR hS hh hAffine ha hb ha0 hb0 hBase
  have hSrc := hL.2.2.2.2.2.2.2.2.2.2
  have hTgt := hSrc.2.2.2.2.2.2.2.2.2
  have hData := hTgt.2.2.2.2.2.2.2.2.2
  obtain ⟨hTo0, _, hTo, _⟩ := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨bL, hbL0, hbLv, hbLi, hbL, hcovL⟩ :=
    hSat Q L.tgtObj L.tgtRef L.h_from_tgt hQ hL.2.1 hL.2.2.2.1
      hTgt.1 hTgt.2.1 hTgt.2.2.1 hTgt.2.2.2.1
  have hPinL := pairPin hRec hEq hComp hO hQ hL.1 hL.2.1 hh hData.2.2.2.2.2.2.2.2.1
    hSrc.2.2.2.1 hbL hSrc.1 hbL0 (EventuallyEq.of_eq hData.2.2.2.2.2.2.1)
  have hSelf := pairGerm hRec hEq (pairCal hO) (pairCal hQ) hh hh (Eventually.of_forall fun _ => rfl)
  let N2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin L.k2) (fun _ : MPt => L.tgtObj)
      (fun _ => L.cTo.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (L.cTo.affHom.base 0) b) :=
    hTo0.symm ▸ L.N2
  exact hFinal Λ O Q R S L.srcObj L.tgtObj r t L.srcRef L.tgtRef
    a b L.h_from_src bL 1 (fun _ => 1) id id 1 h h c L.cTo 0 hh.2.1 oldS oldT
    C1 C2 L.N1 N2 hc0 hTo0
    hO hQ hR hS hL.1 hL.2.1 (pairSky hQ) hClock hr ht hL.2.2.1 hL.2.2.2.1
    (pairSky hS) (pairSky hL.2.1) (pairNear ht) (pairNear hL.2.2.2.1)
    ha0 hav haf ha hb0 hbv hbi hb (hcov 0 (pairNear ht))
    hSrc.1 hSrc.2.1 hSrc.2.2.1 hSrc.2.2.2.1 hbL0 hbLv hbLi hbL (hcovL 0 (pairNear hL.2.2.2.1))
    hSpin hData.2.2.2.2.1 hPhys hPhys ⟨hSelf, rfl⟩ hPin hPinL
    hC1 (pairTopAnchor hc0 t oldT C2 hC2) hData.2.2.1
    (pairLegAnchor hTo0 L.tgtRef oldT L.N2 hData.2.2.2.1) hc hTo

end ProjectiveTwistorEinsteinGerms.Cards

end
