module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

-- Compact estimates survive replacing the oriented representative by the
-- chosen sheaf operator. The passive parameters here are ordered as (ε,p).
private theorem gen912_f4_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : ∀ p ∈ Ω, f1ZEqOn U (A p) (B p)) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

private theorem gen912_f4_at_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private theorem gen912_parent
    (hPull : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {R : ℝ} {U V : Set F1PhasePt}
    {φ₀ : F1ZSym → F1ZSym} {φ : ℂ → E → ℤ → F1ZSym → F1ZSym}
    {b : ℂ → E → F1ZSym} {A : ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {op : E → F1ZSym → F1ZSym}
    (hOne : (1 : ℂ) ∈ Metric.ball 0 R)
    (hTr : f4IsEdgeTransportMap R M U V φ₀ φ b A)
    (hEq : ∀ μ ∈ M, ∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn V (op μ Q) (φ 1 μ m Q))
    (m : ℤ) (F : E → F1ZSym) (hF : f4FamilyIsAnalytic m M U F) :
    f4FamilyIsAnalytic m M V (fun μ => op μ (F μ)) := by
  let W := Metric.ball (0 : ℂ) R ×ˢ M
  have hW : IsOpen W := Metric.isOpen_ball.prod hF.1.1
  have hUp := hPull.1 Prod.snd W M U m F hW (fun _ _ => analyticAt_snd) (fun _ hx => hx.2) hF
  have hFwd := hTr.1 m _ hUp
  have hDown := hPull.1 (fun μ : E => ((1 : ℂ), μ)) M W V m _ hF.1.1
    (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ hμ => ⟨hOne, hμ⟩) hFwd
  exact gen912_f4_congr hDown fun μ hμ d q hq =>
    (hEq μ hμ m (F μ) (gen912_f4_at_param hF hμ) d q hq).symm

private theorem gen912_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

-- In the original atlas the output root may use a different label
-- from either of the compact charts of the angle.
private theorem gen912_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩



private theorem gen912_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private theorem gen912_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

private theorem gen912_model_overlap (i j : K5Chart) (w w' : ℂ × ℂ)
    (hw1 : ‖w.1‖ ≤ 1) (hw2 : ‖w.2‖ ≤ 1) (hw1' : ‖w'.1‖ ≤ 1) (hw2' : ‖w'.2‖ ≤ 1)
    (hs : P1P1Same i.2 i.1 w j.2 j.1 w') :
    CompactModelSkyOverlap i j ![0, 0, w.1, 0, w.2] := by
  have hn1 : i.2 ≠ j.2 → w.1 ≠ 0 :=
    fun h => hs.1.elim (fun e => (h e.1).elim) (fun e => e.2.1)
  have hn2 : i.1 ≠ j.1 → w.2 ≠ 0 :=
    fun h => hs.2.elim (fun e => (h e.1).elim) (fun e => e.2.1)
  have he1 : w'.1 = if i.2 = j.2 then w.1 else w.1⁻¹ := by
    rcases hs.1 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
    · simpa [he] using hv.symm
    · simpa [hne] using hv
  have he2 : w'.2 = if i.1 = j.1 then w.2 else w.2⁻¹ := by
    rcases hs.2 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
    · simpa [he] using hv.symm
    · simpa [hne] using hv
  have hflat : k5Transition i j ![0, 0, w.1, 0, w.2] = ![0, 0, w'.1, 0, w'.2] := by
    rw [he1, he2]
    unfold k5Transition
    split_ifs <;> funext r <;> fin_cases r <;> simp [k5FlipPi, k5FlipKappa]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, hw1, hw2⟩, ⟨hn2, hn1⟩,
    by rw [hflat]; exact ⟨⟨rfl, rfl, rfl⟩, hw1', hw2'⟩⟩

private theorem gen912_ray_data
    {D : GenerationDomains} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    {C₀ : CalibratedAffineTuple K5Chart}
    (hr : 1 < D.directionRadius) (hg : IsStoredRayGeometry D Y S)
    (hc : IsActualCentralStorage D Y S) (hs : HasH5StoredSkyRestriction C₀ S) :
    IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 ∧
    (∀ i j, ∀ y ∈ S.2.1 i j, Y (.multiplier i j false) y ≠ 0) ∧
    C₀.phi = S.2.2.1 ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasSame S.2.1 S.2.2.1 (C₀.Q x a b z)
      (S.2.2.2.2.2.1 x a b z)) ∧
    ∀ (I : K5Chart) (w : ℂ × ℂ), ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
      AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 0 I.2 I.1 w) (I, ![0, 0, w.1, 0, w.2]) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, L, T⟩
  obtain ⟨_, _, _, _, _, _, _, hAt, _, hStored⟩ := hg
  refine ⟨hAt, ?_, hs.1, hs.2.2, ?_⟩
  · intro i j y hy he
    have hm := (hStored i j y hy).2.2.1
    rw [he, zero_mul] at hm
    exact zero_ne_one hm
  · intro i w hw1 hw2
    let z : K5Dir := ![w.1, w.2]
    have hz : ‖z‖ < D.directionRadius := by
      refine (pi_norm_lt_iff (by linarith)).mpr fun r => ?_
      fin_cases r
      · exact hw1.trans_lt hr
      · exact hw2.trans_lt hr
    obtain ⟨hIn, he⟩ := hc.2.2.2.2.1 i z hz
    exact ⟨hIn, he⟩

-- The inner refinement gives equality in C₁, not equality of labels.
-- Inverting it first supplies the C₁ chart needed by the outer refinement.
private theorem gen912_incidence
    {n n' : ℕ} {C₀ : CalibratedAffineTuple K5Chart} {C₁ : CalibratedAffineTuple (Fin n)}
    {O : IndependentOperatorTuple (Fin n')} {ref : Fin n → K5Chart} {ref' : Fin n' → Fin n}
    {S : RayTuple K5Chart}
    (hAt : IsHoloAtlas 5 C₁.U C₁.O C₁.phi)
    (hRef : h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref)
    (hRef' : h4IsCalibratedAffineFiniteRefinement C₁ (opToCalibratedAffine O) ref')
    (hR : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1)
    (hO : ∀ i j, C₀.O i j ⊆ S.2.1 i j) (hφ : C₀.phi = S.2.2.1)
    (hQ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
      AtlasSame S.2.1 S.2.2.1 (C₀.Q x a b z) (S.2.2.2.2.2.1 x a b z)) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      (∃ i, AtlasInChart O.OY (O.Q x a b z) i) ∧
      ∀ i, AtlasInChart O.OY (O.Q x a b z) i →
        AtlasSame S.2.1 S.2.2.1 (ref (ref' i), atlasCoord O.phiY (O.Q x a b z) i)
          (S.2.2.2.2.2.1 x a b z) ∧ O.tau x a b z i = C₀.tau x a b z (ref (ref' i)) := by
  filter_upwards [hRef.2.2.2.2.1, hRef'.2.2.2.2.1, hQ] with x h₁ h₂ h₃
  intro a b z
  obtain ⟨i, hi, _⟩ := (h₂ a b z).1
  refine ⟨⟨i, hi⟩, ?_⟩
  intro j hj
  obtain ⟨he, ht⟩ := (h₂ a b z).2 j hj
  have he' := gen912_atlas_same_symm hAt he
  obtain ⟨hf, hu⟩ := (h₁ a b z).2 (ref' j) he'.1
  refine ⟨gen912_atlas_same_trans hR ?_ (h₃ a b z), ht.trans hu⟩
  have hcoord : atlasCoord C₁.phi (C₁.Q x a b z) (ref' j) =
      atlasCoord O.phiY (O.Q x a b z) j := he'.2
  rw [← hcoord]
  exact ⟨hO _ _ hf.1, by rw [← hφ]; exact hf.2⟩

private theorem gen912_cover {Λ : ℂ} {out : SameRootedGeneratedOperator}
    (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
    (hIXV : ∀ i, out.root.index i = i ∧ out.root.X i = univ ∧
      out.root.V i = {q | sameSourceKeep out.tuple 0 i q})
    (hStd : ∀ i s, out.root.standard i s = id)
    (hFlat : ∀ s, out.root.flat s ((false, false), false) f1CalibratedConePt = out.tuple.coneFrame 0) :
    J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMod, _⟩ := hInd
  obtain ⟨W, hW, _, hAt, _⟩ := hMod
  obtain ⟨_, hDom, _, hSky, _⟩ := hAt 0 (mem_of_mem_nhds hW)
  refine ⟨rfl, ?_, ?_, hFlat 0⟩
  · intro i _ V _ _
    rw [hStd i 0]
    exact ⟨fun _ hv => hv, fun _ _ _ _ _ _ => rfl⟩
  · intro a b z
    obtain ⟨i, h₁, h₂, hi⟩ := hSky a b z
    refine ⟨i, (hIXV i).2.1.symm ▸ Set.mem_univ (0 : MPt), ?_⟩
    rw [(hIXV i).1]
    refine ⟨h₁, h₂, ?_⟩
    rw [(hIXV i).2.2]
    exact (hDom i (p1p1Coord (a, b) (out.tuple.modPatch i) z) 1).2 ⟨one_ne_zero, hi⟩

-- Pass to the first refinement's actual triple and quadruple sets.
-- The last face of a quadruple is read at the transported phase.
private theorem gen912_higher
    {n n' : ℕ} {O : IndependentOperatorTuple (Fin n')} {Λ : ℂ}
    {C₁ : CalibratedAffineTuple (Fin n)} {ref' : Fin n' → Fin n}
    (hInd : IsIndependentOperatorObjectV2 Λ O)
    (hRef' : h4IsCalibratedAffineFiniteRefinement C₁ (opToCalibratedAffine O) ref')
    (hDom : ∀ i j, O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j}) :
    let O₃ := fun i j l => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C₁.O i j ∧
      C₁.phi i j (f1PhaseToContact q) ∈ C₁.O j l ∧ f1PhaseToContact q ∈ C₁.O i l}
    let A := fun i j => f1ContactSymplect (C₁.phi i j) (C₁.c i j)
    let O₄ := fun i j l d => {q ∈ O₃ i j l | q ∈ O₃ i l d ∧ q ∈ O₃ i j d ∧ A i j q ∈ O₃ j l d}
    (∀ i j l, O.O3Op i j l ⊆ O₃ (ref' i) (ref' j) (ref' l)) ∧
    (∀ i j l d, O.O4Op i j l d ⊆ O₄ (ref' i) (ref' j) (ref' l) (ref' d)) := by
  intro O₃ A O₄
  obtain ⟨hStr, _, _, _, _, h2, h3, h4, _⟩ := hInd
  have lift (i j l) : O.O3Op i j l ⊆ O₃ (ref' i) (ref' j) (ref' l) := by
    intro q hq
    have hij := (hStr.2.2.1 i j l).2.2.1 hq
    have hil := (hStr.2.2.1 i j l).2.2.2 hq
    have hjl := h3 i j l hq
    rw [hDom] at hij hil hjl
    have ht : (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := hjl.1
    refine ⟨hij.1, hRef'.2.1 i j hij.2, ?_, hRef'.2.1 i l hil.2⟩
    have hy := hRef'.2.1 j l hjl.2
    change f1PhaseToContact (f1ContactToPhase (O.phiY i j (f1PhaseToContact q))
      ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) ∈ C₁.O (ref' j) (ref' l) at hy
    rw [gen912_project _ ht] at hy
    have he : O.phiY i j (f1PhaseToContact q) = C₁.phi (ref' i) (ref' j) (f1PhaseToContact q) :=
      (hRef'.2.2.1 i j _ hij.2).1
    rwa [← he]
  refine ⟨lift, ?_⟩
  intro i j l d q hq
  obtain ⟨_, _, h₁, h₂, h₃⟩ := hStr.2.2.2.1 i j l d
  refine ⟨lift i j l (h₁ hq), lift i l d (h₂ hq), lift i j d (h₃ hq), ?_⟩
  have hij := (h2 i j).1 ((hStr.2.2.1 i j l).2.2.1 (h₁ hq))
  have he : A (ref' i) (ref' j) q = f1ContactSymplect (O.phiY i j) (O.cY i j) q := by
    obtain ⟨hf, hc, _⟩ := hRef'.2.2.1 i j _ hij
    change O.phiY i j _ = _ at hf
    change O.cY i j _ = _ at hc
    simp only [A, f1ContactSymplect, hf, hc]
  rw [he]
  exact lift j l d (h4 i j l d hq)

set_option maxHeartbeats 1100000 in
/-- Use the descent already selected with the output. Its full packet
contains the larger parents and the incidence data prior to projecting
to the original-side unit. There is no second choice of sheaf maps. -/
theorem S_9_12_generated_analytic_incidence_v1_projective_v1_v1
    (hPull : T_9_12_coordinate_to_family_transport_v1)
    (hAdj : T_f_8_joint_order_zero_adjoint_v1) : T_9_12_generated_analytic_incidence_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M T tube U A Φ Ψ H b φ G C E₀ Ecl K
  obtain ⟨hΩ, hRet, hΩB, hO, h3, h4, hBound, ⟨hOne, hDes⟩, hActual, _, _, hLocal, hEq, hAt⟩ :=
    tracedRootedSourceOverlapSpec src a ha u v
  have hμ (p) (hp : p ∈ Ω) : ((1 : ℂ), p) ∈ M :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact v.e_lt, hp⟩
  have hPar (i j) : D.O i j ⊆ D.O_par i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hBound.2.2.2.2.2.2.1 i j
    exact hSub
  refine ⟨hΩ, hRet, hΩB, hOne, hμ, fun i j => ⟨hO i j, hPar i j⟩, h3, h4,
    hDes, hActual, hLocal, ?_, ?_, ?_⟩
  · intro i j m F hF
    refine gen912_parent hPull hOne (hDes.2.2.1 i j) ?_ m F hF
    intro μ hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ho, hc, _, _⟩ := hBound.2.2.2.2.2.2.1 i j
    refine hEq i j μ hm (U j) (D.O_par i j) hF.1.2.1 hF.1.2.2.1 (Subset.refl _)
      ho hc (Subset.refl _) ?_
    intro q hq
    have hq' := (hActual i j 1 hOne μ hm q hq).2.1
    rw [one_mul] at hq'
    exact hq'
  · intro i j l
    have hC := (hDes.2.2.2.2.2.2.2.2.2.1 i j l).1
    have h1 := hPull.1 (fun μ : E => ((1 : ℂ), μ)) M (T ×ˢ M) (D.O3 i j l) 0 _
      hDes.2.1 (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ hm => ⟨hOne, hm⟩) hC
    exact ⟨h1, hAdj _ _ _ h1⟩
  intro p hp
  have hSelected : pick.operator a ha u v p hp = (hAt p hp).choose := rfl
  rw [hSelected]
  intro out O R S Y μ
  obtain ⟨_, _, _, _, _, _, _, hTc, hNorm, _⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hDisk : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
    have hTc' : B.Tc = u.Tc := hTc
    rw [Metric.mem_closedBall, dist_zero_right, norm_one, hTc']
    exact u.one_lt.le
  obtain ⟨_, _, _, _, hGeom, _, hCentral, _⟩ :=
    hNorm.1.2.2.2.2.2.2.2.2 p (hΩB hp) 1 hDisk
  obtain ⟨C₀, g, hC₀, _, _, hgRay, _, hPlus, hMinus, hU, hOin, hPhase, hAffine, _, _, _,
    hSky, hFine⟩ := (hAt p hp).choose_spec
  obtain ⟨n, C₁, ref, patch, frame, _, _, _, hC₁, _, hRef, _, _, _, _, _, _, _, _, _, _, _,
    hOverlap, hTriple, hQuad, _, _, _, _, ref', _, _, _, _, hRef',
    _, _, _, _, _, _, hOp, hCop, hPatch, hFrame, _, hDom, _, hInd, hSymbol, hRoot,
    hClock, _, _, _, _, _, _, hg⟩ := hFine
  obtain ⟨hIXV, hStd, hLine, hFlat⟩ := hRoot
  let r := ref ∘ ref'
  obtain ⟨hRay, hNe, hφ, hQ, hModel⟩ :=
    gen912_ray_data (S := S) (Y := Y) (D := B.D) hNorm.1.2.1.2.1 hGeom hCentral hSky
  have hInc := gen912_incidence (O := O) (S := S) hC₁.1.1 hRef hRef' hRay hOin hφ hQ
  obtain ⟨hFT, hFQ⟩ := gen912_higher (O := O) hInd hRef' hDom
  have hUS (i : Fin out.n) : O.UOp i ⊆ U (r i) := by
    intro q hq
    have hi := hInd.2.2.2.2.1 i
    exact ⟨hi.1 hq, hU _ (hRef.1 _ (hRef'.1 _ (hi.2 hq)))⟩
  have hOS (i j : Fin out.n) : O.OOp i j ⊆ D.O (r i) (r j) := by
    intro q hq
    have hD : O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j} := hDom i j
    rw [hD] at hq
    exact hOverlap (ref' i) (ref' j) ⟨hq.1, hRef'.2.1 _ _ hq.2⟩
  have hTS (i j l : Fin out.n) : O.O3Op i j l ⊆ D.O3 (r i) (r j) (r l) :=
    (hFT i j l).trans (hTriple (ref' i) (ref' j) (ref' l))
  have hQS (i j l d : Fin out.n) : O.O4Op i j l d ⊆ D.O4 (r i) (r j) (r l) (r d) :=
    (hFQ i j l d).trans (hQuad (ref' i) (ref' j) (ref' l) (ref' d))
  have hTrans (i j : Fin out.n) (y) (hy : y ∈ O.OY i j) :
      y ∈ S.2.1 (r i) (r j) ∧
      O.phiY i j y = storedPoint Y (r i) (r j) y ∧
      O.cY i j y = Y (.multiplier (r i) (r j) false) y ∧ O.cY i j y ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
        storedAffine Y (r i) (r j) (y,t) =
          (O.phiY i j y, (O.cY i j y)⁻¹ * t + O.u1Shift i j y) := by
    have h1 := hRef'.2.1 i j hy
    have h0 := hRef.2.1 (ref' i) (ref' j) h1
    have hS := hOin (r i) (r j) h0
    obtain ⟨h₁, h₂, h₃⟩ := hRef'.2.2.1 i j y hy
    obtain ⟨h₄, h₅, h₆⟩ := hRef.2.2.1 (ref' i) (ref' j) y h1
    have hf : O.phiY i j y = C₀.phi (r i) (r j) y := h₁.trans h₄
    have hc : O.cY i j y = C₀.c (r i) (r j) y := h₂.trans h₅
    have ht : O.u1Shift i j y = C₀.a (r i) (r j) y := h₃.trans h₆
    obtain ⟨h₇, h₈⟩ := hPhase (r i) (r j) y h0
    refine ⟨hS, hf.trans h₇, hc.trans h₈, ?_, ?_⟩
    · rw [hc, h₈]
      exact hNe _ _ _ hS
    · intro t ht'
      rw [hf, hc, ht]
      exact hAffine _ _ y h0 t ht'
  have he (i j : Fin out.n) :
      EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (A (r i) (r j) p 1) (O.OOp i j) := by
    intro q hq
    obtain ⟨_, hf, hc, _⟩ := hTrans i j _ ((hInd.2.2.2.2.2.1 i j).1 hq)
    simp only [A, f1ContactSymplect, hf, hc, Y]
  refine ⟨C₀, g, n, C₁, ref, ref', patch, frame, hC₀, hC₁, hSky, hRef, hRef', hInd, hSymbol,
    hgRay, hg, hPlus, hMinus, hIXV, hStd, hLine, gen912_cover (out := out) hInd hIXV hStd hFlat,
    hPatch, hFrame, hUS, hOS, hTS, hQS, hTrans, he, hOp, hCop, ?_, hClock, ?_, ?_, ?_⟩
  · intro i j Vs Vt hso hsc hs hto htc ht hMap m Q hQ'
    have hMaps : MapsTo (A (r i) (r j) p 1) Vt Vs := by
      intro q hq
      rw [← he i j (ht hq)]
      exact hMap hq
    have hOp' : O.phiOp i j = D.op (r i) (r j) μ := hOp i j
    rw [hOp']
    exact hEq (r i) (r j) μ (hμ p hp) Vs Vt hso hsc (hs.trans (hUS j))
      hto htc (ht.trans ((hOS i j).trans (hPar _ _))) hMaps m Q hQ'
  · obtain ⟨W, hw, _, hAll⟩ := hInd.2.2.2.2.2.2.2.2.1
    filter_upwards [hInc, hw] with x hx hxW
    intro α β z
    refine ⟨(hx α β z).1, (hx α β z).2, ?_⟩
    intro t ht i j l d hi hj hl hd
    obtain ⟨_, h2x, h3x, h4x⟩ := hAll x hxW α β z t ht
    have hq₂ := h2x i j hi hj
    have hq₃ := h3x i j l hi hj hl
    have hq₄ := h4x i j l d hi hj hl hd
    exact ⟨hq₂, hq₃, hq₄, hOS i j hq₂, hTS i j l hq₃, hQS i j l d hq₄⟩
  · intro α β z
    obtain ⟨α', β', w, hw₁, hw₂, hs⟩ := gen912_p1p1_unit_rep α β z
    let I : K5Chart := (β', α')
    refine ⟨I, w, hs, hw₁, hw₂, ?_⟩
    intro i hi
    have hA := (hInc.self_of_nhds α β z).2 i hi
    have hz := hC₀.1.2.2.2.self_of_nhds.1 α β z α' β' w hs
    have hLift : AtlasSame S.2.1 S.2.2.1 (C₀.Q 0 α β z) (C₀.Q 0 α' β' w) :=
      ⟨hOin _ _ hz.1, by rw [← hφ]; exact hz.2⟩
    exact gen912_atlas_same_trans hRay hA.1
      (gen912_atlas_same_trans hRay (gen912_atlas_same_symm hRay (hQ.self_of_nhds α β z))
        (gen912_atlas_same_trans hRay hLift (gen912_atlas_same_trans hRay
          (hQ.self_of_nhds α' β' w) (hModel I w hw₁ hw₂))))
  · intro I J w w' hw1 hw2 hw1' hw2' hs y
    have hc := gen912_model_overlap I J w w' hw1 hw2 hw1' hw2' hs
    have hz := hC₀.1.2.2.2.self_of_nhds.1 I.2 I.1 w J.2 J.1 w' hs
    have hLift : AtlasSame S.2.1 S.2.2.1 (C₀.Q 0 I.2 I.1 w) (C₀.Q 0 J.2 J.1 w') :=
      ⟨hOin _ _ hz.1, by rw [← hφ]; exact hz.2⟩
    have hI := gen912_atlas_same_trans hRay (hQ.self_of_nhds I.2 I.1 w) (hModel I w hw1 hw2)
    have hJ := gen912_atlas_same_trans hRay (hQ.self_of_nhds J.2 J.1 w') (hModel J w' hw1' hw2')
    refine ⟨hc, gen912_atlas_same_trans hRay (gen912_atlas_same_symm hRay hI)
      (gen912_atlas_same_trans hRay hLift hJ), ?_⟩
    intro t ht
    exact hO I J ⟨ht, by rw [gen912_project y ht]; exact hc⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
