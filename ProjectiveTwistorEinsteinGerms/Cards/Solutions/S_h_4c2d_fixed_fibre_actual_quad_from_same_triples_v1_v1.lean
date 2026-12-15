module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_canonical_h2_formal_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_relative_quad_coherence_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

private lemma s3EnrichedAnalyticCoordY {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZCoordY, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | r
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q : F1PhasePt => q.1 i := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]
      intro q _
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]; exact analyticOnNhd_const
  · intro q _ c _
    rcases r with _ | r
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply i).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    rcases r with _ | r
    · simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hM q hq).trans (le_max_left M 0)
    · have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hne : ((0 : ℤ) - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
      positivity

/-- Use the same return inverse and the same triple unit. Evaluate its
formal inner action on the actual short-edge image of X. -/
private theorem s3QuadLiteralTriangleLaw
    {Vi Vm Vj : Set F1PhasePt} {a b direct reverse : F1ZSym → F1ZSym}
    {A B D R : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hCanon : T_h_4c2d_canonical_h2_formal_lift_v1)
    (h : S3QuadTripleEulerOnOldEdges Vi Vm Vj a b direct reverse A B D R P) :
    ∀ X, f1ZIsAnalytic 0 Vj X →
      f1ZEqOn Vi (a (b X)) (f1ZProd 0 0 (f1ZProd 0 0 P (direct X)) (f1ZAdjoint 0 P)) := by
  intro X hX
  have hd := (h.short.2.2.2.2.1 0 X hX).1
  have hform : f1ZIsFormalAnalytic 0 Vi (direct X) :=
    ⟨hd.2.1,hd.2.2.1,hd.1,hd.2.2.2.1⟩
  have hr := (h.back.2.2.2.2.1 0 (direct X) hd).1
  have hb := (h.second.2.2.2.2.1 0 _ hr).1
  have eR := hCanon.2.2.1 h.back hd
  have eB := hCanon.2.2.1 h.second hr
  have eA := hCanon.2.2.1 h.first hb
  have e₁ := hCanon.2.2.2.2 h.first
    (hCanon.2.2.2.2 h.second eR)
  have e₂ := hCanon.2.2.2.2 h.first eB
  have e₄ := h.first.1 _ _ (h.second.1 _ _ (h.back_short X hX))
  intro d q hq
  exact (e₄ d q hq).symm.trans
    (((e₁ d q hq).trans ((e₂ d q hq).trans (eA d q hq))).symm.trans ((h.formalAd _ hform) d q hq))


theorem S_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1_v1 (hCanon : T_h_4c2d_canonical_h2_formal_lift_v1) (hQuad : T_h_4c2d_actual_relative_quad_coherence_v1) :
    T_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1 := by
  intro N₀ N₁ N₂ N₃ H F h P
  let E := Fin 0 → ℂ
  let word := fun X => H 0 1 (H 1 2 (H 2 3 (H 3 0 X)))
  have hy := s3EnrichedAnalyticCoordY h.open₀ h.conic₀
  have hloc := h.word N₀ N₀ h.open₀ h.conic₀ Subset.rfl h.open₀ h.conic₀ Subset.rfl
    (fun _ hq => hq)
  have hfa (i : Fin 3) : h2FamilyIsAnalytic 0 (univ : Set E) N₀
      (fun _ => word (f1ZCoordY i)) := by
    have hA := (hloc.2.2.2.2.1 0 (f1ZCoordY i) (hy i)).1
    refine ⟨⟨isOpen_univ,hA.2.1,hA.2.2.1,fun _ _ => hA.1,
      fun r => ⟨(hA.2.2.2.1 r).1.comp analyticOnNhd_snd (fun w hw => hw.2),
        fun _ _ => (hA.2.2.2.1 r).2⟩⟩,?_⟩
    intro S K _ _ hK hKN
    obtain ⟨M,A,hM,hApos,hG⟩ := hA.2.2.2.2 K hK hKN
    exact ⟨M,A,hM,hApos,fun _ _ => ⟨hM,hApos,hG⟩⟩
  have he := hQuad E (Fin 4) univ N₀ N₁ N₂ N₃
    0 1 2 3 (fun i j _ => H i j) (fun i j _ => F i j) (fun i j l _ => P i j l)
    isOpen_univ h.open₀ h.conic₀ h.sector₀ (fun _ _ => h.word) hfa hy
    (fun _ _ => ⟨h.maps01,h.t023.back,h.t023.second,h.t013.second,h.t012.first,h.return03,
      ⟨h.t012.analytic,h.t012.normalized,h.t012.unitary_left⟩,
      ⟨h.t023.analytic,h.t023.normalized,h.t023.unitary_left⟩,
      ⟨h.t013.analytic,h.t013.normalized,h.t013.unitary_left⟩,
      ⟨h.t123.analytic,h.t123.normalized,h.t123.unitary_left⟩,
      s3QuadLiteralTriangleLaw hCanon h.t012,s3QuadLiteralTriangleLaw hCanon h.t023,
      s3QuadLiteralTriangleLaw hCanon h.t123,s3QuadLiteralTriangleLaw hCanon h.t013⟩)
  exact he (0 : E) trivial


end ProjectiveTwistorEinsteinGerms.Cards
end
