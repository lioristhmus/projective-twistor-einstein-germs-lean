module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteRows

/-!
# The exact original finite right-hand side and source-system equivalence

The lower commutator term is the constructed ordered-derivation polynomial.
At zero order the scalar curvature projection is moved to the right-hand side,
so the prescribed free data are still read from the Weyl part. Existence and
general consistency of the resulting affine system remain separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature TensorCurvature

def atOrderJet (r : ℕ) (F : RawFamily) : Jet r := fun v => F (List.ofFn v)

def scalarJet : (r : ℕ) → ℂ → Jet r
  | 0, Λ => fun _ => scalarPart Λ
  | _ + 1, _ => 0

def sourceProjection (r : ℕ) (Λ : ℂ) (F : RawFamily) :
    FreePlus ℂ r × FreeMinus ℂ r :=
  (plusInput (atOrderJet r F - scalarJet r Λ),
    minusInput (atOrderJet r F - scalarJet r Λ))

theorem sourceProjection_zero (Λ : ℂ) (F : RawFamily) :
    sourceProjection 0 Λ F =
      (plusInput (fun _ => weylPart Λ (F [])), minusInput (fun _ => weylPart Λ (F []))) :=
  rfl

theorem sourceProjection_succ (n : ℕ) (Λ : ℂ) (F : RawFamily) :
    sourceProjection (n + 1) Λ F =
      (plusInput (atOrderJet (n + 1) F), minusInput (atOrderJet (n + 1) F)) := by
  simp only [sourceProjection, scalarJet, sub_zero]

def rightHandSide (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) : Row r → ℂ
  | .inl _ => 0
  | .inr (.inl (_, b, c)) => if r = 0 then Λ * metric b c else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl ⟨_, pre, suf, a, b, q⟩))) =>
      evaluate F (correction (List.ofFn pre) (List.ofFn suf) a b q)
  | .inr (.inr (.inr (.inr (t, k)))) =>
      (if t != 0 then mixedComponent ℂ r (r + 4) k.2 k.1 V
        else mixedComponent ℂ (r + 4) r k.1 k.2 U) +
      coefficientMap r (scalarJet r Λ) (.inr (.inr (.inr (.inr (t, k)))))

theorem rightHandSide_eq_of_sameBelow {r : ℕ} {F G : RawFamily}
    (h : SameBelow r F G) (Λ : ℂ) (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    rightHandSide r Λ F U V = rightHandSide r Λ G U V := by
  funext row
  rcases row with ar | row
  · rfl
  rcases row with rr | row
  · rfl
  rcases row with br | row
  · rfl
  rcases row with cr | pr
  · rcases cr with ⟨ps, pre, suf, a, b, q⟩
    apply evaluate_eq_of_bounded (correction_mem_bounded (List.ofFn pre) (List.ofFn suf) a b q)
    intro w hw
    apply h w
    simp only [List.length_ofFn] at hw
    have hh := ps.property
    omega
  · rfl

private theorem wordCoordinate_atOrderJet (r : ℕ) (F : RawFamily) (w : List Index)
    (q : Fin 4 → Index) (hw : w.length = r) :
    wordCoordinate w q (atOrderJet r F) = F w (q 0) (q 1) (q 2) (q 3) := by
  simp [wordCoordinate, hw, coordinate, atOrderJet, ofFn_tupleOfWord]

private theorem word_update_last {n : ℕ} (v : Fin (n + 1) → Index) (a : Index) :
    List.ofFn (Function.update v (Fin.last n) a) =
      List.ofFn (fun i : Fin n => v (Fin.castSucc i)) ++ [a] := by
  have hr : (fun i : Fin n => Function.update v (Fin.last n) a (Fin.castSucc i)) =
      (fun i : Fin n => v (Fin.castSucc i)) := by
    funext i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [List.ofFn_succ', hr, Function.update_self, List.concat_eq_append]

theorem source_conditions_of_rows {r : ℕ} {Λ : ℂ} {F : RawFamily}
    {U : FreePlus ℂ r} {V : FreeMinus ℂ r}
    (h : coefficientMap r (atOrderJet r F) = rightHandSide r Λ F U V) :
    AtOrder r Λ F ∧ sourceProjection r Λ F = (U, V) := by
  have ha (v : Fin r → Index) : IsAlgebraic (atOrderJet r F v) := by
    constructor
    · intro a b c d
      have he := congrFun h (.inl (0, v, ![a, b, c, d]))
      change atOrderJet r F v b a c d + atOrderJet r F v a b c d = 0 at he
      exact eq_neg_of_add_eq_zero_left he
    · intro a b c d
      have he := congrFun h (.inl (1, v, ![a, b, c, d]))
      change atOrderJet r F v a b d c + atOrderJet r F v a b c d = 0 at he
      exact eq_neg_of_add_eq_zero_left he
    · intro a b c d
      have he := congrFun h (.inl (2, v, ![a, b, c, d]))
      change atOrderJet r F v c d a b - atOrderJet r F v a b c d = 0 at he
      exact sub_eq_zero.mp he
    · intro a b c d
      exact congrFun h (.inl (3, v, ![a, b, c, d]))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Prod.ext ?_ ?_⟩
  · intro w hw
    simpa only [atOrderJet, ofFn_tupleOfWord] using ha (tupleOfWord w hw)
  · intro w hw b c
    have he := congrFun h (.inr (.inl (tupleOfWord w hw, b, c)))
    rw [coefficientMap_ricci] at he
    simpa only [atOrderJet, ofFn_tupleOfWord, rightHandSide] using he
  · intro pre a b c d e hr
    subst r
    have he := congrFun h (.inr (.inr (.inl
      (⟨Fin.last pre.length, rfl⟩, Fin.snoc pre.get (0, 0), ![a, b, c, d, e]))))
    change atOrderJet _ F (Function.update (Fin.snoc pre.get (0, 0)) (Fin.last _) a) b c d e +
      atOrderJet _ F (Function.update (Fin.snoc pre.get (0, 0)) (Fin.last _) b) c a d e +
      atOrderJet _ F (Function.update (Fin.snoc pre.get (0, 0)) (Fin.last _) c) a b d e = 0 at he
    have hw (z : Index) : List.ofFn (Fin.snoc pre.get z) = pre ++ [z] := by
      rw [List.ofFn_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get, List.concat_eq_append]
    simp only [atOrderJet, Fin.update_snoc_last] at he
    rwa [hw a, hw b, hw c] at he
  · intro pre suf a b q hr
    let ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r} :=
      ⟨(⟨pre.length, by omega⟩, ⟨suf.length, by omega⟩), hr⟩
    have he := congrFun h (.inr (.inr (.inr (.inl
      (⟨ps, pre.get, suf.get, a, b, q⟩ : CommutatorRow r)))))
    change wordCoordinate _ _ (atOrderJet r F) - wordCoordinate _ _ (atOrderJet r F) =
      evaluate F (correction (List.ofFn pre.get) (List.ofFn suf.get) a b q) at he
    simp only [List.ofFn_get] at he
    have h₁ : (pre ++ a :: b :: suf).length = r := by
      simp only [List.length_append, List.length_cons]
      omega
    have h₂ : (pre ++ b :: a :: suf).length = r := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [wordCoordinate_atOrderJet r F _ q h₁, wordCoordinate_atOrderJet r F _ q h₂] at he
    exact he
  · apply mixedComponent_ext ℂ
    intro a j
    have he := congrFun h (.inr (.inr (.inr (.inr (0, (a, j))))))
    change coefficientMap r (atOrderJet r F) (.inr (.inr (.inr (.inr (0, (a, j)))))) =
      mixedComponent ℂ (r + 4) r a j U +
        coefficientMap r (scalarJet r Λ) (.inr (.inr (.inr (.inr (0, (a, j)))))) at he
    change mixedComponent ℂ (r + 4) r a j (plusInput (atOrderJet r F - scalarJet r Λ)) = _
    rw [← coefficientMap_projection_plus (atOrderJet r F - scalarJet r Λ) (a, j), map_sub]
    change coefficientMap r (atOrderJet r F) _ - coefficientMap r (scalarJet r Λ) _ = _
    exact (sub_eq_iff_eq_add).mpr he
  · apply mixedComponent_ext ℂ
    intro a j
    have he := congrFun h (.inr (.inr (.inr (.inr (1, (j, a))))))
    change coefficientMap r (atOrderJet r F) (.inr (.inr (.inr (.inr (1, (j, a)))))) =
      mixedComponent ℂ r (r + 4) a j V +
        coefficientMap r (scalarJet r Λ) (.inr (.inr (.inr (.inr (1, (j, a)))))) at he
    change mixedComponent ℂ r (r + 4) a j (minusInput (atOrderJet r F - scalarJet r Λ)) = _
    rw [← coefficientMap_projection_minus (atOrderJet r F - scalarJet r Λ) (j, a), map_sub]
    change coefficientMap r (atOrderJet r F) _ - coefficientMap r (scalarJet r Λ) _ = _
    exact (sub_eq_iff_eq_add).mpr he

theorem rows_of_source_conditions {r : ℕ} {Λ : ℂ} {F : RawFamily}
    {U : FreePlus ℂ r} {V : FreeMinus ℂ r}
    (hF : AtOrder r Λ F) (hP : sourceProjection r Λ F = (U, V)) :
    coefficientMap r (atOrderJet r F) = rightHandSide r Λ F U V := by
  funext row
  rcases row with ⟨t, v, q⟩ | row
  · have ha := hF.algebraic (List.ofFn v) (by simp)
    fin_cases t
    · change F (List.ofFn v) (q 1) (q 0) (q 2) (q 3) +
        F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
      rw [ha.first_swap, neg_add_cancel]
    · change F (List.ofFn v) (q 0) (q 1) (q 3) (q 2) +
        F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
      rw [ha.last_swap, neg_add_cancel]
    · change F (List.ofFn v) (q 2) (q 3) (q 0) (q 1) -
        F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
      rw [ha.pair_swap, sub_self]
    · exact ha.bianchi (q 0) (q 1) (q 2) (q 3)
  rcases row with ⟨v, b, c⟩ | row
  · rw [coefficientMap_ricci]
    exact hF.ricci (List.ofFn v) (by simp) b c
  rcases row with ⟨i, v, q⟩ | row
  · cases r with
    | zero => exact Fin.elim0 i.val
    | succ n =>
      have hi : i.val = Fin.last n := by
        apply Fin.ext
        change i.val.val = n
        have hh := i.property
        omega
      change F (List.ofFn (Function.update v i.val (q 0))) (q 1) (q 2) (q 3) (q 4) +
        F (List.ofFn (Function.update v i.val (q 1))) (q 2) (q 0) (q 3) (q 4) +
        F (List.ofFn (Function.update v i.val (q 2))) (q 0) (q 1) (q 3) (q 4) = 0
      rw [hi, word_update_last, word_update_last, word_update_last]
      exact hF.bianchi _ (q 0) (q 1) (q 2) (q 3) (q 4) (by simp)
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have hr := ps.property
    change wordCoordinate _ _ (atOrderJet r F) - wordCoordinate _ _ (atOrderJet r F) =
      evaluate F (correction (List.ofFn pre) (List.ofFn suf) a b q)
    have h₁ : (List.ofFn pre ++ a :: b :: List.ofFn suf).length = r := by
      simp only [List.length_append, List.length_cons, List.length_ofFn]
      omega
    have h₂ : (List.ofFn pre ++ b :: a :: List.ofFn suf).length = r := by
      simp only [List.length_append, List.length_cons, List.length_ofFn]
      omega
    rw [wordCoordinate_atOrderJet r F _ q h₁, wordCoordinate_atOrderJet r F _ q h₂]
    exact hF.commutator _ _ a b q (by simpa only [List.length_ofFn] using hr)
  · fin_cases t
    · have hp := congrArg Prod.fst hP
      change plusInput (atOrderJet r F - scalarJet r Λ) = U at hp
      have he := congrArg (mixedComponent ℂ (r + 4) r k.1 k.2) hp
      rw [← coefficientMap_projection_plus, map_sub] at he
      simp only [Pi.sub_apply] at he
      change coefficientMap r (atOrderJet r F) _ = mixedComponent ℂ (r + 4) r k.1 k.2 U +
        coefficientMap r (scalarJet r Λ) _
      exact (sub_eq_iff_eq_add).mp he
    · have hp := congrArg Prod.snd hP
      change minusInput (atOrderJet r F - scalarJet r Λ) = V at hp
      have he := congrArg (mixedComponent ℂ r (r + 4) k.2 k.1) hp
      rw [← coefficientMap_projection_minus, map_sub] at he
      simp only [Pi.sub_apply] at he
      change coefficientMap r (atOrderJet r F) _ = mixedComponent ℂ r (r + 4) k.2 k.1 V +
        coefficientMap r (scalarJet r Λ) _
      exact (sub_eq_iff_eq_add).mp he

theorem row_system_iff (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    coefficientMap r (atOrderJet r F) = rightHandSide r Λ F U V ↔
      AtOrder r Λ F ∧ sourceProjection r Λ F = (U, V) :=
  ⟨source_conditions_of_rows, fun h => rows_of_source_conditions h.1 h.2⟩

theorem native_row_system_iff (r : ℕ) (Λ : ℂ) (Φ : Family)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    coefficientMap r (components (Φ r)) = rightHandSide r Λ (rawOfFamily Φ) U V ↔
      NativeAtOrder r Λ Φ ∧
        (plusInput (components (Φ r) - scalarJet r Λ),
          minusInput (components (Φ r) - scalarJet r Λ)) = (U, V) := by
  have he : atOrderJet r (rawOfFamily Φ) = components (Φ r) := by
    funext v
    exact rawOfFamily_ofFn Φ v
  have h := row_system_iff r Λ (rawOfFamily Φ) U V
  simp only [sourceProjection, he] at h
  exact h.trans (and_congr (nativeAtOrder_iff_raw Φ r Λ).symm Iff.rfl)

/-- Replace exactly the target order, retaining every lower ordered tensor. -/
def replaceTop (r : ℕ) (F : RawFamily) (J : Jet r) : RawFamily :=
  perturb F (J - atOrderJet r F)

theorem replaceTop_sameBelow (r : ℕ) (F : RawFamily) (J : Jet r) :
    SameBelow r (replaceTop r F J) F := perturb_below F _

theorem atOrderJet_replaceTop (r : ℕ) (F : RawFamily) (J : Jet r) :
    atOrderJet r (replaceTop r F J) = J := by
  funext v a b c d
  change F (List.ofFn v) a b c d + liftTop (J - atOrderJet r F) (List.ofFn v) a b c d = _
  rw [liftTop_ofFn]
  change F (List.ofFn v) a b c d + (J v a b c d - F (List.ofFn v) a b c d) = _
  ring

/-- The fixed-lower system for an arbitrary unknown jet, with all source
conditions on the actual top replacement. -/
theorem row_solution_iff (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) (J : Jet r) :
    coefficientMap r J = rightHandSide r Λ F U V ↔
      AtOrder r Λ (replaceTop r F J) ∧ sourceProjection r Λ (replaceTop r F J) = (U, V) := by
  have he := rightHandSide_eq_of_sameBelow (replaceTop_sameBelow r F J) Λ U V
  have h := row_system_iff r Λ (replaceTop r F J) U V
  rwa [atOrderJet_replaceTop, he] at h

def affineCandidate (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) : Jet r :=
  constantLeftInverse r (rightHandSide r Λ F U V)

theorem affineCandidate_eq_of_sameBelow {r : ℕ} {F G : RawFamily}
    (h : SameBelow r F G) (Λ : ℂ) (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    affineCandidate r Λ F U V = affineCandidate r Λ G U V :=
  congrArg (constantLeftInverse r) (rightHandSide_eq_of_sameBelow h Λ U V)

theorem source_jet_eq_affineCandidate {r : ℕ} {Λ : ℂ} {F : RawFamily}
    {U : FreePlus ℂ r} {V : FreeMinus ℂ r}
    (hF : AtOrder r Λ F) (hP : sourceProjection r Λ F = (U, V)) :
    atOrderJet r F = affineCandidate r Λ F U V :=
  solution_eq_candidate _ _ (rows_of_source_conditions hF hP)

theorem native_jet_eq_affineCandidate {r : ℕ} {Λ : ℂ} {Φ : Family}
    {U : FreePlus ℂ r} {V : FreeMinus ℂ r}
    (hΦ : NativeAtOrder r Λ Φ)
    (hP : (plusInput (components (Φ r) - scalarJet r Λ),
      minusInput (components (Φ r) - scalarJet r Λ)) = (U, V)) :
    components (Φ r) = affineCandidate r Λ (rawOfFamily Φ) U V :=
  solution_eq_candidate _ _ ((native_row_system_iff r Λ Φ U V).mpr ⟨hΦ, hP⟩)

/-- This equivalence exposes the remaining consistency obligation; neither
side is asserted for arbitrary independent inputs. -/
theorem affineCandidate_source_iff (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    coefficientMap r (affineCandidate r Λ F U V) = rightHandSide r Λ F U V ↔
      AtOrder r Λ (replaceTop r F (affineCandidate r Λ F U V)) ∧
        sourceProjection r Λ (replaceTop r F (affineCandidate r Λ F U V)) = (U, V) :=
  row_solution_iff r Λ F U V _

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
