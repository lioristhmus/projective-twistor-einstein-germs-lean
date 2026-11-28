module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteRightHandSide

/-!
# Actual recursive candidates from the original independent free lists

The stages are constructed by Nat recursion, not supplied by existence fields.
Every lower ordered tensor is retained. The conditional uniqueness statements
use genuine finite source completions. No general row consistency or geometric
realization is inferred from the construction of a candidate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature TensorCurvature

def candidateStage (U : FreeLists ℂ) (Λ : ℂ) : ℕ → RawFamily
  | 0 => 0
  | r + 1 => replaceTop r (candidateStage U Λ r)
      (affineCandidate r Λ (candidateStage U Λ r) (U r).1 (U r).2)

def candidateJet (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) : Jet r :=
  affineCandidate r Λ (candidateStage U Λ r) (U r).1 (U r).2

theorem candidateStage_succ_sameBelow (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    SameBelow r (candidateStage U Λ (r + 1)) (candidateStage U Λ r) :=
  replaceTop_sameBelow r _ _

theorem atOrderJet_candidateStage_succ (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    atOrderJet r (candidateStage U Λ (r + 1)) = candidateJet U Λ r :=
  atOrderJet_replaceTop r _ _

theorem atOrderJet_eq_of_sameBelow {r n : ℕ} {F G : RawFamily}
    (h : SameBelow r F G) (hn : n < r) : atOrderJet n F = atOrderJet n G := by
  funext v
  exact h (List.ofFn v) (by simpa only [List.length_ofFn] using hn)

theorem candidateStage_lower (U : FreeLists ℂ) (Λ : ℂ) (r n : ℕ) :
    n < r → atOrderJet n (candidateStage U Λ r) = candidateJet U Λ n := by
  induction r with
  | zero => intro hn; omega
  | succ r ih =>
    intro hn
    by_cases he : n = r
    · subst n
      exact atOrderJet_candidateStage_succ U Λ r
    · have hnr : n < r := by omega
      exact (atOrderJet_eq_of_sameBelow (candidateStage_succ_sameBelow U Λ r) hnr).trans
        (ih hnr)

def candidateFamily (U : FreeLists ℂ) (Λ : ℂ) : Family :=
  fun r => tensor (candidateJet U Λ r)

def candidateRaw (U : FreeLists ℂ) (Λ : ℂ) : RawFamily :=
  rawOfFamily (candidateFamily U Λ)

theorem atOrderJet_candidateRaw (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    atOrderJet r (candidateRaw U Λ) = candidateJet U Λ r := by
  funext v
  change rawOfFamily (candidateFamily U Λ) (List.ofFn v) = candidateJet U Λ r v
  rw [rawOfFamily_ofFn]
  change components (tensor (candidateJet U Λ r)) v = _
  rw [components_tensor]

theorem candidateStage_sameBelow_raw (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    SameBelow r (candidateStage U Λ r) (candidateRaw U Λ) := by
  intro w hw
  have he := (candidateStage_lower U Λ r w.length hw).trans
    (atOrderJet_candidateRaw U Λ w.length).symm
  have hv := congrFun he w.get
  simpa only [atOrderJet, List.ofFn_get] using hv

theorem candidateJet_eq_affineRaw (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    candidateJet U Λ r = affineCandidate r Λ (candidateRaw U Λ) (U r).1 (U r).2 :=
  affineCandidate_eq_of_sameBelow (candidateStage_sameBelow_raw U Λ r) Λ _ _

/-- This equivalence identifies the source consistency obligation for the
constructed entire candidate family; neither side is assumed automatically. -/
theorem candidateJet_source_iff (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    coefficientMap r (candidateJet U Λ r) =
        rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2 ↔
      AtOrder r Λ (candidateRaw U Λ) ∧ sourceProjection r Λ (candidateRaw U Λ) = U r := by
  have he := rightHandSide_eq_of_sameBelow (candidateStage_sameBelow_raw U Λ r)
    Λ (U r).1 (U r).2
  have h := row_system_iff r Λ (candidateRaw U Λ) (U r).1 (U r).2
  rwa [atOrderJet_candidateRaw, ← he] at h

theorem candidateFinite_iff (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) :
    (∀ r, r ≤ N → coefficientMap r (candidateJet U Λ r) =
      rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2) ↔
      FiniteCompletion N Λ (candidateRaw U Λ) ∧
        ∀ r, r ≤ N → sourceProjection r Λ (candidateRaw U Λ) = U r := by
  constructor
  · intro h
    exact ⟨fun r hr => ((candidateJet_source_iff U Λ r).mp (h r hr)).1,
      fun r hr => ((candidateJet_source_iff U Λ r).mp (h r hr)).2⟩
  · rintro ⟨hF, hP⟩ r hr
    exact (candidateJet_source_iff U Λ r).mpr ⟨hF r hr, hP r hr⟩

theorem candidateNativeFinite_iff (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) :
    (NativeFiniteCompletion N Λ (candidateFamily U Λ) ∧
      ∀ r, r ≤ N → sourceProjection r Λ (candidateRaw U Λ) = U r) ↔
      ∀ r, r ≤ N → coefficientMap r (candidateJet U Λ r) =
        rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2 := by
  rw [nativeFinite_iff_raw]
  exact (candidateFinite_iff U Λ N).symm

/-- Any genuine source completion with the prescribed original finite free
prefix agrees with the constructed candidates throughout that prefix. -/
theorem source_prefix_eq_candidate (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) (F : RawFamily)
    (hF : FiniteCompletion N Λ F)
    (hP : ∀ r, r ≤ N → sourceProjection r Λ F = U r) :
    ∀ r, r ≤ N → atOrderJet r F = candidateJet U Λ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have hs : SameBelow r F (candidateStage U Λ r) := by
      intro w hw
      have hk : w.length ≤ N := (Nat.le_of_lt hw).trans hr
      have he := (ih w.length hw hk).trans (candidateStage_lower U Λ r w.length hw).symm
      have hv := congrFun he w.get
      simpa only [atOrderJet, List.ofFn_get] using hv
    exact (source_jet_eq_affineCandidate (hF r hr) (hP r hr)).trans
      (affineCandidate_eq_of_sameBelow hs Λ (U r).1 (U r).2)

theorem native_prefix_eq_candidate (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) (Φ : Family)
    (hΦ : NativeFiniteCompletion N Λ Φ)
    (hP : ∀ r, r ≤ N →
      (plusInput (components (Φ r) - scalarJet r Λ),
        minusInput (components (Φ r) - scalarJet r Λ)) = U r) :
    ∀ r, r ≤ N → Φ r = candidateFamily U Λ r := by
  have he (r : ℕ) : atOrderJet r (rawOfFamily Φ) = components (Φ r) := by
    funext v
    exact rawOfFamily_ofFn Φ v
  have hp : ∀ r, r ≤ N → sourceProjection r Λ (rawOfFamily Φ) = U r := by
    intro r hr
    simpa only [sourceProjection, he] using hP r hr
  have hj := source_prefix_eq_candidate U Λ N (rawOfFamily Φ)
    ((nativeFinite_iff_raw Φ N Λ).mp hΦ) hp
  intro r hr
  apply components_injective r
  change components (Φ r) = components (tensor (candidateJet U Λ r))
  rw [components_tensor, ← he r]
  exact hj r hr

theorem candidateStage_eq_of_prefix (U V : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (∀ j, j < r → U j = V j) → candidateStage U Λ r = candidateStage V Λ r := by
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    have hs := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hu := h r (Nat.lt_succ_self r)
    change replaceTop r (candidateStage U Λ r)
      (affineCandidate r Λ (candidateStage U Λ r) (U r).1 (U r).2) =
      replaceTop r (candidateStage V Λ r)
        (affineCandidate r Λ (candidateStage V Λ r) (V r).1 (V r).2)
    rw [hs, hu]

theorem candidateJet_eq_of_prefix (U V : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (h : ∀ j, j ≤ r → U j = V j) : candidateJet U Λ r = candidateJet V Λ r := by
  unfold candidateJet
  rw [candidateStage_eq_of_prefix U V Λ r (fun j hj => h j (Nat.le_of_lt hj)),
    h r (Nat.le_refl r)]

theorem candidateRaw_eq_of_prefix (U V : FreeLists ℂ) (Λ : ℂ) (N : ℕ)
    (h : ∀ j, j ≤ N → U j = V j) : SameThrough N (candidateRaw U Λ) (candidateRaw V Λ) := by
  intro w hw
  have he : atOrderJet w.length (candidateRaw U Λ) = atOrderJet w.length (candidateRaw V Λ) := by
    rw [atOrderJet_candidateRaw, atOrderJet_candidateRaw]
    exact candidateJet_eq_of_prefix U V Λ w.length (fun j hj => h j (hj.trans hw))
  have hv := congrFun he w.get
  simpa only [atOrderJet, List.ofFn_get] using hv

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
