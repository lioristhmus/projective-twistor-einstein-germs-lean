module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_relative_homogeneous_origin_v6
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem spinor_hat_ne_zero {v : SpinIndex → ℂ} (hv : v ≠ 0) :
    v (p1Hat (h1SpinorChartV1 v)) ≠ 0 := by
  by_cases h0 : v 0 = 0
  · simp only [h1SpinorChartV1, h0, decide_true, p1Hat, ite_true]
    intro h1
    apply hv
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · simp [h1SpinorChartV1, h0, p1Hat]

private theorem spinor_p1Same {v : SpinIndex → ℂ} {a : Bool}
    (ha : v (p1Hat a) ≠ 0) :
    P1Same (h1SpinorChartV1 v) (h1SpinorAffCoordV1 (h1SpinorChartV1 v) v)
      a (h1SpinorAffCoordV1 a v) := by
  by_cases h0 : v 0 = 0
  · cases a with
    | false =>
      simp [p1Hat] at ha
      exact absurd h0 ha
    | true =>
      simp only [h1SpinorChartV1, h0, decide_true]
      exact Or.inl ⟨rfl, rfl⟩
  · cases a with
    | false =>
      simp only [h1SpinorChartV1, h0, decide_false]
      exact Or.inl ⟨rfl, rfl⟩
    | true =>
      have h1 : v 1 ≠ 0 := by simpa [p1Hat] using ha
      simp only [h1SpinorChartV1, h0, decide_false, h1SpinorAffCoordV1, Bool.false_eq_true,
        ite_false, ite_true]
      exact Or.inr ⟨Bool.false_ne_true, div_ne_zero h1 h0, (inv_div (v 1) (v 0)).symm⟩

private theorem p1Spinor_hat_ne_zero (a : Bool) (z : ℂ) :
    p1Spinor a z (p1Hat a) ≠ 0 := by
  simp [p1Spinor]

private theorem p1Spinor_affCoord (a : Bool) (z : ℂ) :
    h1SpinorAffCoordV1 a (p1Spinor a z) = z := by
  cases a <;> simp [h1SpinorAffCoordV1, p1Spinor, p1Hat]

private theorem spinorAffCoord_analytic (a : Bool) (v : SpinIndex → ℂ)
    (hv : v (p1Hat a) ≠ 0) :
    AnalyticAt ℂ (h1SpinorAffCoordV1 a) v := by
  cases a with
  | false =>
    have h0 : v 0 ≠ 0 := by simpa [p1Hat] using hv
    have heq : h1SpinorAffCoordV1 false = fun u => u 1 / u 0 := by
      funext u; simp [h1SpinorAffCoordV1]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (1 : SpinIndex)).analyticAt v).div
      ((ContinuousLinearMap.proj (R := ℂ) (0 : SpinIndex)).analyticAt v) h0
  | true =>
    have h1 : v 1 ≠ 0 := by simpa [p1Hat] using hv
    have heq : h1SpinorAffCoordV1 true = fun u => u 0 / u 1 := by
      funext u; simp [h1SpinorAffCoordV1]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (0 : SpinIndex)).analyticAt v).div
      ((ContinuousLinearMap.proj (R := ℂ) (1 : SpinIndex)).analyticAt v) h1

private theorem atlas_same_chart {ι : Type}
    {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (h : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (same : AtlasSame O phi p q) (i : ι) :
    (AtlasInChart O p i ↔ AtlasInChart O q i) ∧
      (AtlasInChart O p i → atlasCoord phi p i = atlasCoord phi q i) := by
  have back : q.2 ∈ O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (phi q.1 i) same.2)

/-- Pass locally to a fixed projective chart. The chart selected by a
spinor may jump at its pole. All the functions are read in the fixed
chart by the overlap relation, including at such a jump. -/
private theorem readHomogeneous {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (V : Set (B × MPt)) (C : B → CalibratedAffineTuple ι)
    (ho : IsOpen V)
    (ha : ∀ p ∈ V, IsHoloAtlas 5 (C p.1).U (C p.1).O (C p.1).phi)
    (hq : ∀ p ∈ V, IsSkyAt (C p.1).O (C p.1).phi (C p.1).alpha (C p.1).c (C p.1).Q p.2)
    (hr : ∀ p ∈ V, ∀ a b z i, AtlasInChart (C p.1).O ((C p.1).Q p.2 a b z) i →
        (∀ᶠ q : (B × MPt) × (ℂ × ℂ) in 𝓝 (p,z),
          AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) i) ∧
        AnalyticAt ℂ (fun q : (B × MPt) × (ℂ × ℂ) =>
          atlasCoord (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) i) (p,z)) :
    ∃ Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ),
      (∀ p : H1SkyHomogeneousPtV1 B, p.1 ∈ V → p.2.1 ≠ 0 → p.2.2 ≠ 0 →
        ∃ i : ι, (∀ᶠ q in 𝓝 p, AtlasInChart (C q.1.1).O (Qh q) i) ∧
          AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 B =>
            atlasCoord (C q.1.1).phi (Qh q) i) p) ∧
      ∀ p ∈ V, ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame (C p.1).O (C p.1).phi (Qh (p,(p1Spinor a z.1,p1Spinor b z.2)))
          ((C p.1).Q p.2 a b z) := by
  let Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ) := fun q =>
    let a := h1SpinorChartV1 q.2.1
    let b := h1SpinorChartV1 q.2.2
    (C q.1.1).Q q.1.2 a b (h1SpinorAffCoordV1 a q.2.1, h1SpinorAffCoordV1 b q.2.2)
  refine ⟨Qh, ?_, ?_⟩
  · intro p hp hlam hpi
    let a := h1SpinorChartV1 p.2.1
    let b := h1SpinorChartV1 p.2.2
    let w : H1SkyHomogeneousPtV1 B → (B × MPt) × (ℂ × ℂ) :=
      fun q => (q.1,h1SpinorAffCoordV1 a q.2.1,h1SpinorAffCoordV1 b q.2.2)
    let i := (Qh p).1
    have hiv : AtlasInChart (C p.1.1).O ((C p.1.1).Q p.1.2 a b (w p).2) i :=
      ((hq _ hp).1 a b (w p).2 a b (w p).2
        ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩).1
    obtain ⟨hu,hf⟩ := hr p.1 hp a b (w p).2 i hiv
    have h1 : p.2.1 (p1Hat a) ≠ 0 := spinor_hat_ne_zero hlam
    have h2 : p.2.2 (p1Hat b) ≠ 0 := spinor_hat_ne_zero hpi
    have hw : AnalyticAt ℂ w p := by
      have hfst : AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 B => q.2.1) p :=
        analyticAt_fst.comp_of_eq analyticAt_snd rfl
      have hsnd : AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 B => q.2.2) p :=
        analyticAt_snd.comp_of_eq analyticAt_snd rfl
      exact analyticAt_fst.prod (((spinorAffCoord_analytic a p.2.1 h1).comp_of_eq hfst rfl).prod
        ((spinorAffCoord_analytic b p.2.2 h2).comp_of_eq hsnd rfl))
    have hn1 : ∀ᶠ q : H1SkyHomogeneousPtV1 B in 𝓝 p, q.2.1 (p1Hat a) ≠ 0 :=
      (show ContinuousAt (fun q : H1SkyHomogeneousPtV1 B => q.2.1 (p1Hat a)) p by
        fun_prop).eventually_ne h1
    have hn2 : ∀ᶠ q : H1SkyHomogeneousPtV1 B in 𝓝 p, q.2.2 (p1Hat b) ≠ 0 :=
      (show ContinuousAt (fun q : H1SkyHomogeneousPtV1 B => q.2.2 (p1Hat b)) p by
        fun_prop).eventually_ne h2
    have hag : ∀ᶠ q in 𝓝 p, AtlasInChart (C q.1.1).O (Qh q) i ∧
        atlasCoord (C q.1.1).phi (Qh q) i =
          atlasCoord (C q.1.1).phi ((C q.1.1).Q q.1.2 a b (w q).2) i := by
      filter_upwards [hn1, hn2, hw.continuousAt.tendsto.eventually hu,
        (show ∀ᶠ q in 𝓝 p, q.1 ∈ V from continuousAt_fst.eventually (ho.eventually_mem hp))]
        with q hq1 hq2 hqu hvq
      have he : AtlasSame (C q.1.1).O (C q.1.1).phi (Qh q)
          ((C q.1.1).Q q.1.2 a b (w q).2) :=
        (hq q.1 hvq).1 _ _ _ a b _ ⟨spinor_p1Same hq1, spinor_p1Same hq2⟩
      obtain ⟨hvis,hval⟩ := atlas_same_chart (ha q.1 hvq) he i
      exact ⟨hvis.mpr hqu, hval (hvis.mpr hqu)⟩
    exact ⟨i, hag.mono fun _ h => h.1, (hf.comp_of_eq hw rfl).congr
      (hag.mono fun _ h => h.2.symm)⟩
  · intro p hp a b z
    have h1 := spinor_p1Same (p1Spinor_hat_ne_zero a z.1)
    have h2 := spinor_p1Same (p1Spinor_hat_ne_zero b z.2)
    rw [p1Spinor_affCoord] at h1 h2
    exact (hq p hp).1 _ _ _ a b z ⟨h1,h2⟩

theorem S_h_3_prescribed_relative_homogeneous_origin_v6_v1 :
    T_h_3_prescribed_relative_homogeneous_origin_v6 := by
  intro B ι _ _ _ s Q hG Ω L O hop hzero hsub hcl hcal hshift
  let C : B → CalibratedAffineTuple ι := fun b => opToCalibratedAffine (O b)
  have ho : ∀ b ∈ Ω, (C b).U = s.U b ∧ (C b).O = s.O b ∧ (C b).phi = s.phi b ∧
      (C b).alpha = s.alpha b ∧ (C b).c = s.c b ∧ (C b).Q = fun x => Q (b,x) := hcl
  let W : Set (B × MPt) :=
    {p | p.1 ∈ Ω ∧
      IsSkyAt (s.O p.1) (s.phi p.1) (s.alpha p.1) (s.c p.1) (fun x => Q (p.1,x)) p.2 ∧
      ∀ a b z i, AtlasInChart (s.O p.1) (Q p a b z) i → s.HolAt Q a b p z i}
  have hW : W ∈ 𝓝 (0 : B × MPt) := by
    change ∀ᶠ p in 𝓝 (0 : B × MPt), p ∈ W
    have hΩ : ∀ᶠ p in 𝓝 (0 : B × MPt), p.1 ∈ Ω :=
      continuousAt_fst.eventually (hop.eventually_mem hzero)
    filter_upwards [hΩ,hG.2.2.1] with p hp h
    exact ⟨hp,h.2.1,fun a b z i hi => (h.2.2.2 a b z i hi).1⟩
  let V := interior W
  have hV : IsOpen V := isOpen_interior
  have h0 : ((0 : B), (0 : MPt)) ∈ V := mem_interior_iff_mem_nhds.mpr hW
  have hm (p : B × MPt) (hp : p ∈ V) : p ∈ W := interior_subset hp
  have hpar : V ⊆ Ω ×ˢ (univ : Set MPt) := fun p hp => ⟨(hm p hp).1,mem_univ _⟩
  have hat : ∀ p ∈ V, IsHoloAtlas 5 (C p.1).U (C p.1).O (C p.1).phi := by
    intro p hp
    obtain ⟨hu,ho',hf,_⟩ := ho p.1 (hm p hp).1
    rw [hu,ho',hf]
    exact s.atlas _ (hsub (hm p hp).1)
  have hsky : ∀ p ∈ V, IsSkyAt (C p.1).O (C p.1).phi (C p.1).alpha (C p.1).c (C p.1).Q p.2 := by
    intro p hp
    obtain ⟨_,ho',hf,ha,hc,hq⟩ := ho p.1 (hm p hp).1
    rw [ho',hf,ha,hc,hq]
    exact (hm p hp).2.1
  have hread : ∀ p ∈ V, ∀ a b z i, AtlasInChart (C p.1).O ((C p.1).Q p.2 a b z) i →
      (∀ᶠ q : (B × MPt) × (ℂ × ℂ) in 𝓝 (p,z),
        AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) i) ∧
      AnalyticAt ℂ (fun q : (B × MPt) × (ℂ × ℂ) =>
        atlasCoord (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) i) (p,z) := by
    intro p hp a b z i hi
    obtain ⟨_,ho',_,_,_,hq⟩ := ho p.1 (hm p hp).1
    rw [ho',hq] at hi
    obtain ⟨hu,hf⟩ := (hm p hp).2.2 a b z i hi
    have huv : ∀ᶠ q : (B × MPt) × (ℂ × ℂ) in 𝓝 (p,z), q.1 ∈ V :=
      continuousAt_fst.eventually (hV.eventually_mem hp)
    constructor
    · filter_upwards [huv,hu] with q hv h
      obtain ⟨_,hqo,_,_,_,hqq⟩ := ho _ (hm _ hv).1
      rw [hqo,hqq]
      exact h
    · refine hf.congr ?_
      filter_upwards [huv] with q hv
      obtain ⟨_,_,hqf,_,_,hqq⟩ := ho _ (hm _ hv).1
      simp only [hqf,hqq]
  obtain ⟨Qh,hread',hsame⟩ := readHomogeneous V C hV hat hsky hread
  have hk : {b : B | (b,(0 : MPt)) ∈ V} ∈ 𝓝 0 :=
    (show ContinuousAt (fun b : B => (b,(0 : MPt))) 0 by fun_prop).preimage_mem_nhds (hV.mem_nhds h0)
  let : ProperSpace B := FiniteDimensional.proper ℂ B
  obtain ⟨δ,hδ,hδK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hk
  have hov (i j : ι) : h1RelativeContactOverlapV1 Ω C i j =
      {p : B × (Fin 5 → ℂ) | p.1 ∈ Ω} ∩
      {p : B × (Fin 5 → ℂ) | p.1 ∈ s.V ∧ p.2 ∈ s.O p.1 i j} := by
    ext p
    change (p.1 ∈ Ω ∧ p.2 ∈ (C p.1).O i j) ↔ p.1 ∈ Ω ∧ p.1 ∈ s.V ∧ p.2 ∈ s.O p.1 i j
    exact ⟨fun h => ⟨h.1, hsub h.1, (ho _ h.1).2.1 ▸ h.2⟩,
      fun h => ⟨h.1, (ho _ h.1).2.1.symm ▸ h.2.2⟩⟩
  refine ⟨Metric.closedBall 0 δ, V, Qh, Metric.closedBall_mem_nhds _ hδ, isCompact_closedBall _ _,
    fun _ h => hδK h, hV, hpar, hat, hsky, fun p hp => (hcal p.1 (hm p hp).1).2.2.2.1,
    ?_, ?_, ?_, ?_, hread', hsame⟩
  · intro i j
    rw [hov]
    exact (hop.preimage continuous_fst).inter (s.overlap i j)
  · intro i j p hp
    rw [hov] at hp
    refine (s.transition i j p hp.2).congr ?_
    filter_upwards [show ∀ᶠ q in 𝓝 p, q.1 ∈ Ω from continuousAt_fst.eventually
      (hop.eventually_mem hp.1)] with q hq
    exact congrArg (fun f => f i j q.2) (ho _ hq).2.2.1.symm
  · intro i p hp
    have hpo : p.1 ∈ Ω := hp.1
    have hpu : p.2 ∈ s.U p.1 i := (ho _ hpo).1 ▸ hp.2
    refine (s.form i p ⟨hsub hpo,hpu⟩).congr ?_
    filter_upwards [show ∀ᶠ q in 𝓝 p, q.1 ∈ Ω from continuousAt_fst.eventually
      (hop.eventually_mem hpo)] with q hq
    exact congrArg (fun f => f i q.2) (ho _ hq).2.2.2.1.symm
  · intro i j p hp
    rw [hov] at hp
    exact hshift i j p ⟨hp.1,hp.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
