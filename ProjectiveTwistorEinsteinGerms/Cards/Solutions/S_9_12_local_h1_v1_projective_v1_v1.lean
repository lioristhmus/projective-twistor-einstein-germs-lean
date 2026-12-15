module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_local_h1_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_common_parent_v1_projective_v1
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma localH1Factor (b : Bool) (z : ℂ) :
    ∃ c : Bool, (b ≠ c → z ≠ 0) ∧ p1FactorCoord b c z ∈ closedBall (0 : ℂ) 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨b, fun hn => (hn rfl).elim, by simpa [p1FactorCoord, mem_closedBall] using h⟩
  have hne : z ≠ 0 := by
    intro hz
    exact h (by simp [hz])
  have hbc : b ≠ (!b) := by cases b <;> decide
  refine ⟨!b, fun _ => hne, ?_⟩
  simpa [p1FactorCoord, hbc, mem_closedBall] using
    (inv_le_one_of_one_le₀ (le_of_not_ge h))

private lemma localH1Avoid {X : Type} [TopologicalSpace X] (A : Set X) (y : X) :
    ∀ᶠ u in 𝓝 y, u ∈ A → y ∈ closure A := by
  by_cases h : y ∈ closure A
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with u hu
  exact fun hm => (hu (subset_closure hm)).elim

/-- In the product of the neighbourhood filter with the upper-bound
filter, finite intersections keep both a chart neighbourhood and a bound.
Compactness makes these choices uniform. The tube lemma retains every
angle and every point, including those at which a label becomes inactive. -/
theorem S_9_12_local_h1_v1_projective_v1_v1 (common : T_9_12_common_parent_v1_projective_v1) :
    T_9_12_local_h1_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F Q active disc reads seen test
    base hd hb good
  have hdisc : IsCompact disc :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let K := F.base.pointCore ×ˢ disc
  let H := {p : (H1PassivePointV1 k × (ℂ × ℂ)) × ℝ |
    ∀ σ i j l m, p.1.2 ∈ disc → test σ p.1 i j l m p.2}
  have hH : H ∈ 𝓝ˢ K ×ˢ (atTop : Filter ℝ) := by
    apply (F.base.pointCore_compact.prod hdisc).mem_nhdsSet_prod_of_forall
    intro y hy
    change ∀ᶠ p in 𝓝 y ×ˢ (atTop : Filter ℝ),
      ∀ σ i j l m, p.1.2 ∈ disc → test σ p.1 i j l m p.2
    refine eventually_all.mpr fun σ => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_all.mpr fun l => eventually_all.mpr fun m => ?_
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ u in 𝓝 y, u.2 ∈ disc → test σ u i j l m M := by
      by_cases hc : y ∈ closure (seen σ i) ∧ y ∈ closure (seen σ j) ∧
          y ∈ closure (seen σ l) ∧ y ∈ closure (seen σ m)
      · exact hd σ y hy i j l m hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      refine ⟨1, ?_⟩
      filter_upwards [localH1Avoid (seen σ i) y, localH1Avoid (seen σ j) y,
        localH1Avoid (seen σ l) y, localH1Avoid (seen σ m) y] with u hi hj hl hm
      intro hu τ z hz ai aj al am
      exact (hc ⟨hi ⟨hu,τ,z,hz,ai⟩, hj ⟨hu,τ,z,hz,aj⟩,
        hl ⟨hu,τ,z,hz,al⟩, hm ⟨hu,τ,z,hz,am⟩⟩).elim
    refine (hM.prod_mk (eventually_ge_atTop M)).mono fun p hp hu τ z hz ai aj al am => ?_
    obtain ⟨h4,hfr,hr,hne,hsq,hcan,htri,hco,hbnd⟩ := hp.1 hu τ z hz ai aj al am
    exact ⟨h4,hfr,hr,hne,hsq,hcan,htri,hco,fun e =>
      ⟨(hbnd e).1.trans hp.2,(hbnd e).2.trans hp.2⟩⟩
  obtain ⟨W,hW,B,hB,hprod⟩ := Filter.mem_prod_iff.mp hH
  obtain ⟨M,hMB,hM⟩ := ((eventually_mem_set.mpr hB).and (eventually_ge_atTop 1)).exists
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨P,Z,hP,_,hcore,hZ,hPZ⟩ := generalized_tube_lemma F.base.pointCore_compact hdisc
    isOpen_interior (subset_interior_iff_mem_nhdsSet.mpr hW)
  have htest (s) (hs : s ∈ P) (w) (hw : w ∈ disc) (σ : P1P1Chart) (i j l m : ι) :
      test σ (s,w) i j l m M :=
    hprod (a := ((s,w),M)) ⟨interior_subset (hPZ ⟨hs,hZ hw⟩),hMB⟩ σ i j l m hw
  have hread (s) (hs : s ∈ P) (τ : P1P1Chart) (z : ℂ × ℂ) (i j l m : ι) :
      ∃ σ w, reads σ w τ z ∧ test σ (s,w) i j l m M := by
    obtain ⟨b,hb₁,hb₂⟩ := localH1Factor τ.1 z.1
    obtain ⟨c,hc₁,hc₂⟩ := localH1Factor τ.2 z.2
    exact ⟨(b,c),p1p1Coord τ (b,c) z,⟨hb₁,hc₁,rfl⟩,
      htest s hs (p1p1Coord τ (b,c) z) ⟨hb₂,hc₂⟩ (b,c) i j l m⟩
  let Pb := interior {s | ∀ i j, base s i j}
  have hPb : F.base.pointCore ⊆ Pb := by
    intro s hs
    exact mem_interior_iff_mem_nhds.mpr
      (eventually_all.mpr fun i => eventually_all.mpr fun j => hb s hs i j)
  let A := F.skyParent ∩ P
  have hA : IsOpen A ∧ F.base.pointCore ⊆ A :=
    ⟨F.skyParent_open.inter hP, fun _ hs => ⟨F.skyParent_core hs,hcore hs⟩⟩
  have h4 : ∀ s ∈ A, ∀ b c z i j l m,
      active s (b,c) z i → active s (b,c) z j → active s (b,c) z l → active s (b,c) z m →
      f1ContactToPhase (atlasCoord (Q s).phiY ((Q s).Q s.2 b c z) i) 1 ∈
        (Q s).O4Op i j l m := by
    intro s hs b c z i j l m ai aj al am
    obtain ⟨σ,w,hw,ht⟩ := hread s hs.2 (b,c) z i j l m
    exact (ht (b,c) z hw ai aj al am).1
  have hfr : ∀ s ∈ A, ∀ i z, (z,1) ∈ (Q s).modDom s.2 i →
      AnalyticAt ℂ (fun v : H1PassivePointV1 k × (ℂ × ℂ) =>
        (Q v.1).skyFrame v.1.2 i v.2) (s,z) := by
    intro s hs i z hz
    let τ := (Q s).modPatch i
    have hi : active s τ z i :=
      (((F.base.locally_standard s (F.skyParent_subset hs.1).1).2.1 i z 1).mp hz).2
    obtain ⟨σ,w,hw,ht⟩ := hread s hs.2 τ z i i i i
    exact (ht τ z hw hi hi hi hi).2.1 hz rfl
  have hresult := common F A A A Pb hA hA hA ⟨isOpen_interior,hPb⟩ h4 hfr
  let P' := F.skyParent ∩ A ∩ A ∩ A ∩ Pb
  refine ⟨P', ?_⟩
  suffices h : IsOpen P' ∧ F.base.pointCore ⊆ P' ∧
      (∀ p : H1PassiveParameterV1 k, Thm912OperatorParentV1 (O p.1 p.2) {x | (p,x) ∈ P'}) ∧
      (∀ s ∈ P', good s) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F.base.pointCore, Metric.ball s δ ⊆ P') ∧
      (∀ s ∈ F.base.pointCore, good s) ∧
      (∀ s ∈ sites, good s) ∧
      (∀ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R, good (p,0)) ∧
      ∀ c s q, (s,q) ∈ F.base.rootCore c → good s from
    ⟨h.1,h.2.1,fun _ hs => hs.1.1.1.1,h.2.2⟩
  apply hresult
  · intro s hs b c z i j ai aj
    obtain ⟨σ,w,hw,ht⟩ := hread s hs.2 (b,c) z i j j j
    have e := (ht (b,c) z hw ai aj aj aj).2.2
    exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
  · intro s hs b c z i j l ai aj al
    obtain ⟨σ,w,hw,ht⟩ := hread s hs.2 (b,c) z i j l l
    exact (ht (b,c) z hw ai aj al al).2.2.2.2.2.2.1
  · intro s hs i j τ ν z h₁ h₂ ai aj
    obtain ⟨σ,w,hw,ht⟩ := hread s hs.2 τ z i j j j
    exact (ht τ z hw ai aj aj aj).2.2.2.2.2.2.2.1 ν h₁ h₂
  · refine ⟨M⁻¹,M,inv_pos.mpr hpos,(inv_le_one_of_one_le₀ hM).trans hM,?_⟩
    intro s hs b c z i j hz₁ hz₂ ai aj
    have hz : z ∈ disc := ⟨by simpa [mem_closedBall] using hz₁,
      by simpa [mem_closedBall] using hz₂⟩
    have hw : reads (b,c) z (b,c) z :=
      ⟨fun h => (h rfl).elim,fun h => (h rfl).elim,by simp [p1p1Coord,p1FactorCoord]⟩
    have e := htest s hs.2 z hz (b,c) i j j j (b,c) z hw ai aj aj aj
    have hbound := e.2.2.2.2.2.2.2.2 rfl
    exact ⟨(inv_le_comm₀ hpos (norm_pos_iff.mpr e.2.2.2.1)).mpr hbound.2,hbound.1⟩
  · exact fun _ hs => interior_subset hs

end ProjectiveTwistorEinsteinGerms.Cards
end
