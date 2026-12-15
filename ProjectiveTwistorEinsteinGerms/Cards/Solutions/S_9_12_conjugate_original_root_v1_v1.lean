module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conjugate_original_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/- Local coordinate identities from the proof of H.4's conjugate atlas.
Here we also need the triple overlap and reflection at individual points. -/
private def rbcConjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private abbrev rbcConjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private lemma rbc_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma rbc_conjQ_invol (q : H3ModQ) : rbcConjQ (rbcConjQ q) = q := by funext k; fin_cases k <;> simp [rbcConjQ]
private lemma rbc_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma rbc_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by
  ext pt; simp [opConjModDom, conjAngular]
private lemma rbc_cont_conjQ : Continuous rbcConjQ :=
  continuous_pi fun k => by fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _)
private lemma rbc_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) := fun d p hp => congrArg star (h d (rbcConjModPt p) hp)
private lemma rbc_contactToPhase_conj (y : P9Pt) (t : ℂ) :
    f1ContactToPhase (conjVec y) (star t) = g5ConjPhasePt (f1ContactToPhase y t) := by
  refine Prod.ext ?_ ?_ <;> (funext a; fin_cases a <;> simp [f1ContactToPhase, g5ConjPhasePt, conjVec, star_mul'])
private lemma rbc_p1p1Coord_conj (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord (σ.2, σ.1) (τ.2, τ.1) q = conjAngular (p1p1Coord σ τ (conjAngular q)) := by
  rcases σ with ⟨a, b⟩; rcases τ with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [p1p1Coord, p1FactorCoord, conjAngular, star_inv₀]

private lemma rbc_conj_domOv {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {a b : ι} {pt : (ℂ × ℂ) × ℂ}
    (hpt : pt ∈ opModDomOv (conjOpTuple O) x a b) :
    rbcConjModPt pt ∈ opModDomOv O (LorentzWavePair.sigma x) a b := by
  have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1 =
      conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1) a =
      conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) a) := by
    rw [hQ]; simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, rbc_conjVec_invol]
  refine ⟨hpt.1, fun h => star_ne_zero.mpr (hpt.2.2.1 h), fun h => star_ne_zero.mpr (hpt.2.1 h),
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, rbc_conjVec_invol] using hpt.2.2.2.1,
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, rbc_conjVec_invol] using hpt.2.2.2.2.1,
    by have h2 := hpt.2.2.2.2.2.1; rw [hC, ← star_star pt.2, rbc_contactToPhase_conj] at h2
       simpa [conjOpTuple, f1ConjPhaseSet, g5ConjPhasePt, rbc_conjVec_invol] using h2,
    by simpa [conjOpTuple, opConjModDom, rbc_p1p1Coord_conj, conjAngular] using hpt.2.2.2.2.2.2⟩

private lemma rbc_antilin_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (B : F → F) (hB_add : ∀ x y, B (x + y) = B x + B y) (hB_sm : ∀ (c : ℂ) x, B (c • x) = star c • B x) (hB_norm : ∀ x, ‖B x‖ = ‖x‖)
    {f : E → F} {x : E} (hf : DifferentiableAt ℂ f (A x)) :
    ∃ L : E →L[ℂ] F, (∀ v, L v = B (fderiv ℂ f (A x) (A v))) ∧ HasFDerivAt (fun z => B (f (A z))) L x := by
  have hB_sub : ∀ u v, B (u - v) = B u - B v := fun u v => by rw [sub_eq_add_neg, hB_add, ← neg_one_smul ℂ v, hB_sm]; simp [sub_eq_add_neg]
  let Llin : E →ₗ[ℂ] F :=
    { toFun := fun v => B (fderiv ℂ f (A x) (A v)), map_add' := fun u v => by rw [hA_add, map_add, hB_add]
      map_smul' := fun c v => by rw [hA_sm, map_smul, hB_sm, star_star]; rfl }
  let L : E →L[ℂ] F := Llin.mkContinuous ‖fderiv ℂ f (A x)‖ fun v => by
    change ‖B (fderiv ℂ f (A x) (A v))‖ ≤ _; rw [hB_norm]; simpa [hA_norm] using (fderiv ℂ f (A x)).le_opNorm (A v)
  refine ⟨L, fun _ => rfl, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt)) hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  have heq : B (f (A (x + y))) - B (f (A x)) - L y = B (f (A x + A y) - f (A x) - fderiv ℂ f (A x) (A y)) := by
    rw [hB_sub, hB_sub, hA_add]; rfl
  rw [heq, hB_norm]; simpa [hA_norm] using hball (by simpa [dist_zero_right, hA_norm] using hy : dist (A y) 0 < δ)

private lemma rbc_schwarz_an_C (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y) (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x)
    (hA_norm : ∀ x, ‖A x‖ = ‖x‖) (hA_cont : Continuous A)
    {U : Set E} (hUo : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z => star (f (A z))) (A ⁻¹' U) :=
  hC2a.1.1 E (A ⁻¹' U) (fun z => star (f (A z))) (hUo.preimage hA_cont) fun x hx =>
    let ⟨_, _, hfd⟩ := rbc_antilin_hasFDerivAt A hA_add hA_sm hA_norm star star_add
      (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star (hf (A x) hx).differentiableAt
    hfd.differentiableAt.differentiableWithinAt

private lemma rbc_triple {ι : Type} {O : IndependentOperatorTuple ι}
    {a b c : ι} {pt : (ℂ × ℂ) × ℂ}
    (hpt : pt ∈ opModDom3 (conjOpTuple O) 0 a b c) :
    rbcConjModPt pt ∈ opModDom3 O (LorentzWavePair.sigma 0) a b c := by
  have hab := rbc_conj_domOv hpt.1.1
  have hac := rbc_conj_domOv hpt.1.2
  have hbc := rbc_conj_domOv hpt.2.2.2.2.2.2.2
  have hC : atlasCoord (conjOpTuple O).phiY
      ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1) a =
      conjVec (atlasCoord O.phiY
        (O.Q (LorentzWavePair.sigma 0) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) a) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine,
      atlasCoord, conjAtlasPt, rbc_conjVec_invol]
  have heq : conjAngular (p1p1Coord ((conjOpTuple O).modPatch a) ((conjOpTuple O).modPatch b) pt.1) =
      p1p1Coord (O.modPatch a) (O.modPatch b) (conjAngular pt.1) := by
    simp [conjOpTuple, rbc_p1p1Coord_conj, conjAngular]
  change (conjAngular _, star pt.2) ∈ opModDomOv O (LorentzWavePair.sigma 0) b c at hbc
  rw [heq] at hbc
  refine ⟨⟨hab, hac⟩, hac.2.1, hac.2.2.1, hbc.2.1, hbc.2.2.1, hac.2.2.2.2.1, ?_, hbc⟩
  have h := hpt.2.2.2.2.2.2.1
  rw [hC, ← star_star pt.2, rbc_contactToPhase_conj] at h
  simpa [conjOpTuple, f1ConjPhaseSet, g5ConjPhasePt, rbc_conjVec_invol] using h

private lemma rbc_reflect (hAn : T_h_4c2a_local_quant_and_unitary_v1)
    {f : H3ModQ → ℂ} {x : H3ModQ} (hf : AnalyticAt ℂ f (rbcConjQ x)) :
    AnalyticAt ℂ (fun z => star (f (rbcConjQ z))) x := by
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  exact rbc_schwarz_an_C hAn rbcConjQ
    (fun _ _ => by funext k; fin_cases k <;> simp [rbcConjQ])
    (fun _ _ => by funext k; fin_cases k <;> simp [rbcConjQ, Pi.smul_apply, smul_eq_mul])
    (fun _ => by simp [Pi.norm_def, Fin.univ_succ, rbcConjQ, max_comm])
    rbc_cont_conjQ Metric.isOpen_ball (f := f) (fun _ h => hU h) x (Metric.mem_ball_self hε)

private lemma rbc_pair {a b : Bool} {z w : ℂ} (h : P1Same a (star z) b w) :
    P1Same a z b (star w) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, (star_star z).symm⟩
  · exact Or.inr ⟨hne, star_ne_zero.mp hz, by simp [star_inv₀]⟩

/-- Keep every chart at zero, reusing one such chart at the unused indices.
Conjugate this atlas, then transport the representative equivalence, the
analytic root transitions and the two- and three-chart canonical laws. -/
theorem S_9_12_conjugate_original_root_v1_v1
    (hAtlas : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hAn : T_h_4c2a_local_quant_and_unitary_v1) :
    T_9_12_conjugate_original_root_v1 := by
  intro ι α _ O r
  obtain ⟨a₀, _, ha₀, _, _⟩ := r.cover false false 0
  let t : α → α := fun a => if (0 : MPt) ∈ r.atlas.X a then a else a₀
  have ht : ∀ a, (0 : MPt) ∈ r.atlas.X (t a) := by
    intro a
    unfold t
    split <;> assumption
  have hf : ∀ a, (0 : MPt) ∈ r.atlas.X a → t a = a := fun _ h => ite_eq_left h
  let C : H1SlitProjectiveCalibrationAtlasV1 (B := MPt) (α := α) (fun _ => O) (fun _ => (0 : MPt))
      (fun s i q => s = 0 ∧ r.keep 0 i q) := {
    index := fun a => r.atlas.index (t a)
    X := fun a => r.atlas.X (t a)
    V := fun a => r.atlas.V (t a)
    open_base := fun a => r.atlas.open_base (t a)
    open_angle := fun a => r.atlas.open_angle (t a)
    standard := fun a => r.atlas.standard (t a)
    line := fun a => r.atlas.line (t a)
    lift := fun a => r.atlas.lift (t a)
    cover := by
      rintro _ i q ⟨rfl, hq⟩
      obtain ⟨a, hi, hx, hv⟩ := r.atlas.cover 0 i q hq
      exact ⟨a, by rw [hf a hx]; exact hi, by rw [hf a hx]; exact hx, by rw [hf a hx]; exact hv⟩
    flat := r.atlas.flat
    flat_iso := fun s ⟨a, ha⟩ => r.atlas.flat_iso s ⟨t a, ha⟩
    square := fun a b => r.atlas.square (t a) (t b)
    angular := fun a b => r.atlas.angular (t a) (t b) }
  have hStd : h4RootSliceStandardAtV1 C := by
    intro a ha W ho hW
    have h := r.standard (t a) ha W ho hW
    exact ⟨h.1, h.2.1⟩
  obtain ⟨B, hb, hm, hflat, href, hline, hstd, hread⟩ := hAtlas.2 C hStd ht
  let rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple O) 0 := {
    keep := fun _ i q => (0 : MPt) = 0 ∧ r.keep 0 i (rbcConjQ q)
    atlas := B
    cover := by
      intro l m z
      obtain ⟨a, q, hx, hv, hp, hq⟩ := r.cover m l (conjAngular z)
      refine ⟨a, rbcConjQ q, by rw [(hm a).2.1]; exact Set.mem_univ _, ?_, ?_⟩
      · rw [(hm a).2.2]
        change rbcConjQ (rbcConjQ q) ∈ r.atlas.V (t a)
        rwa [rbc_conjQ_invol, hf a hx]
      · rw [(hm a).1]
        change P1P1Same l m z (O.modPatch (r.atlas.index (t a))).2
          (O.modPatch (r.atlas.index (t a))).1 (star (q 1), star (q 0))
        rw [hf a hx]
        exact ⟨rbc_pair hq, rbc_pair hp⟩
    standard := by
      intro a ha W ho hW
      have hs := hb a ha W ho hW
      refine ⟨hs.1, hs.2, ?_⟩
      intro v w hv hw he
      let W₀ := rbcConjQ ⁻¹' W
      have hu : W₀ ⊆ r.atlas.V (t a) := by
        intro q hq
        rw [(hm a).2.2] at hW
        have h : rbcConjQ (rbcConjQ q) ∈ r.atlas.V (t a) := hW hq
        rwa [rbc_conjQ_invol] at h
      have heq : opConjModDom (h1SymbolCone W) = h1SymbolCone W₀ := by
        ext ⟨q, z⟩
        simp [opConjModDom, h1SymbolCone, W₀, conjAngular, rbcConjQ]
      have hinv : opConjModDom (h1SymbolCone W₀) = h1SymbolCone W := by
        rw [← heq, rbc_opConjModDom_invol]
      have h := (r.standard (t a) (ht a) W₀ (ho.preimage rbc_cont_conjQ) hu).2.2
        (opModSecConj v) (opModSecConj w)
        (heq ▸ hTr.1.2.2.1 0 _ _ hv) (heq ▸ hTr.1.2.2.1 0 _ _ hw)
        (heq ▸ rbc_opModSecConj_eqOn he)
      rw [hstd, hstd, ← hinv]
      exact rbc_opModSecConj_eqOn h
    rootAnalytic := by
      intro i j q hq
      have h := rbc_conj_domOv hq
      rw [rbc_sigma_zero] at h
      have h' := r.rootAnalytic i j (rbcConjQ q) (by simpa [rbcConjModPt, conjAngular, rbcConjQ] using h)
      simpa [conjOpTuple, rbc_sigma_zero, rbcConjQ, conjAngular] using rbc_reflect hAn (x := q) h'
    canonical := by
      intro i j q hq
      have h := rbc_conj_domOv hq
      rw [rbc_sigma_zero] at h
      obtain ⟨hs, hn, hc⟩ := r.canonical i j (rbcConjQ q)
        (by simpa [rbcConjModPt, conjAngular, rbcConjQ] using h)
      refine ⟨?_, ?_, ?_⟩
      · simpa [conjOpTuple, rbc_sigma_zero, rbcConjQ, conjAngular] using congrArg star hs
      · simpa [conjOpTuple, rbc_sigma_zero] using star_ne_zero.mpr hn
      · simpa [conjOpTuple, rbc_sigma_zero, rbcConjQ, conjAngular, star_mul'] using congrArg star hc
    canonicalBase := by
      intro i j k q hq
      have h := rbc_triple hq
      rw [rbc_sigma_zero] at h
      have hc := r.canonicalBase i j k (rbcConjQ q)
        (by simpa [rbcConjModPt, conjAngular, rbcConjQ] using h)
      simpa [conjOpTuple, rbc_sigma_zero, star_mul'] using congrArg star hc
    reference := href r.reference }
  exact ⟨rc, fun _ _ _ => ⟨And.right, fun h => ⟨rfl, h⟩⟩,
    hflat, t, ht, hf, hm, hline, hstd, hread⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
