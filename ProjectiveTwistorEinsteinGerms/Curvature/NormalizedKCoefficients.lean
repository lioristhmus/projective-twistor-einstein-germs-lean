module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKWords

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKCoefficients

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCurvatureFactors NormalizedKWords
open OriginalRecordHorizontalBracket OriginalHorizontalQRecursion OriginalUpperRowsTensorBridge

/-- Independent first and second input positions, including coincident labels. -/
def twoFactorValue {σ : Type*} (v : List σ) (x y : σ → ℂ) : ℂ :=
  match v with
  | [z, w] => x z * y w
  | _ => 0

theorem twoFactor_add_left {σ : Type*} (v : List σ) (x x' y : σ → ℂ) :
    twoFactorValue v (x + x') y = twoFactorValue v x y + twoFactorValue v x' y := by
  cases v with
  | nil => simp [twoFactorValue]
  | cons z v =>
      cases v with
      | nil => simp [twoFactorValue]
      | cons w v => cases v <;> simp [twoFactorValue, add_mul]

theorem twoFactor_add_right {σ : Type*} (v : List σ) (x y y' : σ → ℂ) :
    twoFactorValue v x (y + y') = twoFactorValue v x y + twoFactorValue v x y' := by
  cases v with
  | nil => simp [twoFactorValue]
  | cons z v =>
      cases v with
      | nil => simp [twoFactorValue]
      | cons w v => cases v <;> simp [twoFactorValue, mul_add]

theorem twoFactor_smul_left {σ : Type*} (v : List σ) (c : ℂ) (x y : σ → ℂ) :
    twoFactorValue v (c • x) y = c * twoFactorValue v x y := by
  cases v with
  | nil => simp [twoFactorValue]
  | cons z v =>
      cases v with
      | nil => simp [twoFactorValue]
      | cons w v => cases v <;> simp [twoFactorValue, mul_assoc]

theorem twoFactor_smul_right {σ : Type*} (v : List σ) (c : ℂ) (x y : σ → ℂ) :
    twoFactorValue v x (c • y) = c * twoFactorValue v x y := by
  cases v with
  | nil => simp [twoFactorValue]
  | cons z v =>
      cases v with
      | nil => simp [twoFactorValue]
      | cons w v =>
          cases v <;> simp only [twoFactorValue, Pi.smul_apply, smul_eq_mul, mul_zero]
          ring

/-- A finite uncollected coefficient list defines a genuine bilinear map. -/
def bilinearEvaluate {σ : Type*} (x y : σ → ℂ) : Expansion σ → ℂ
  | [] => 0
  | (c, v) :: P => c * twoFactorValue v x y + bilinearEvaluate x y P

theorem bilinear_add_left {σ : Type*} (P : Expansion σ) (x x' y : σ → ℂ) :
    bilinearEvaluate (x + x') y P = bilinearEvaluate x y P + bilinearEvaluate x' y P := by
  induction P with
  | nil => simp [bilinearEvaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      simp only [bilinearEvaluate, twoFactor_add_left, ih]
      ring

theorem bilinear_add_right {σ : Type*} (P : Expansion σ) (x y y' : σ → ℂ) :
    bilinearEvaluate x (y + y') P = bilinearEvaluate x y P + bilinearEvaluate x y' P := by
  induction P with
  | nil => simp [bilinearEvaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      simp only [bilinearEvaluate, twoFactor_add_right, ih]
      ring

theorem bilinear_smul_left {σ : Type*} (P : Expansion σ) (c : ℂ) (x y : σ → ℂ) :
    bilinearEvaluate (c • x) y P = c * bilinearEvaluate x y P := by
  induction P with
  | nil => simp [bilinearEvaluate]
  | cons t P ih =>
      rcases t with ⟨b, v⟩
      simp only [bilinearEvaluate, twoFactor_smul_left, ih]
      ring

theorem bilinear_smul_right {σ : Type*} (P : Expansion σ) (c : ℂ) (x y : σ → ℂ) :
    bilinearEvaluate x (c • y) P = c * bilinearEvaluate x y P := by
  induction P with
  | nil => simp [bilinearEvaluate]
  | cons t P ih =>
      rcases t with ⟨b, v⟩
      simp only [bilinearEvaluate, twoFactor_smul_right, ih]
      ring

def coefficientMap {σ : Type*} (P : Expansion σ) :
    (σ → ℂ) →ₗ[ℂ] (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => bilinearEvaluate x y P
      map_add' := bilinear_add_right P x
      map_smul' := by intro c y; exact bilinear_smul_right P c x y }
  map_add' x x' := by
    ext y
    exact bilinear_add_left P x x' y
  map_smul' c x := by
    ext y
    exact bilinear_smul_left P c x y

theorem bilinear_diagonal {σ : Type*} (P : Expansion σ) (x : σ → ℂ)
    (hP : ∀ t ∈ P, t.1 ≠ 0 → ∃ z w, t.2 = [z, w]) :
    bilinearEvaluate x x P = evaluate x P := by
  revert hP
  induction P with
  | nil => intro hP; rfl
  | cons t P ih =>
      intro hP
      rcases t with ⟨c, v⟩
      have ht := ih (fun t ht hc => hP t (List.mem_cons_of_mem (c, v) ht) hc)
      by_cases hc : c = 0
      · subst c
        simpa only [bilinearEvaluate, evaluate, zero_mul, zero_smul, zero_add] using ht
      · obtain ⟨z, w, he⟩ := hP (c, v) List.mem_cons_self hc
        change v = [z, w] at he
        subst v
        simp only [bilinearEvaluate, twoFactorValue, evaluate, wordValue, mul_one,
          smul_eq_mul, ht]

theorem bilinear_congr {σ : Type*} (P : Expansion σ) (x x' y y' : σ → ℂ)
    (hP : ∀ t ∈ P, t.1 ≠ 0 → ∃ z w, t.2 = [z, w] ∧ x z = x' z ∧ y w = y' w) :
    bilinearEvaluate x y P = bilinearEvaluate x' y' P := by
  revert hP
  induction P with
  | nil => intro hP; rfl
  | cons t P ih =>
      intro hP
      rcases t with ⟨c, v⟩
      have ht := ih (fun t ht hc => hP t (List.mem_cons_of_mem (c, v) ht) hc)
      by_cases hc : c = 0
      · subst c
        simpa only [bilinearEvaluate, zero_mul, zero_add] using ht
      · obtain ⟨z, w, he, hx, hy⟩ := hP (c, v) List.mem_cons_self hc
        change v = [z, w] at he
        subst v
        simp only [bilinearEvaluate, twoFactorValue, hx, hy, ht]

/-- The two argument positions remain independent even at rank zero. -/
def KcoefficientMap (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    (RecordVariable → ℂ) →ₗ[ℂ] (RecordVariable → ℂ) →ₗ[ℂ] ℂ :=
  coefficientMap (KWord a b r q)

theorem KcoefficientMap_diagonal (U : FreeLists ℂ) (Λ : ℂ) (a b : Index)
    (r : ℕ) (q : ProjectionRow r) :
    KcoefficientMap a b r q (recordAssignment U Λ) (recordAssignment U Λ) =
      KRows U Λ r a (b, q) := by
  change bilinearEvaluate _ _ _ = _
  rw [bilinear_diagonal]
  · exact evaluate_KWord U Λ a b r q
  · intro t ht hc
    obtain ⟨z, k, he, _⟩ := KWord_placement a b r q t ht hc
    exact ⟨z, .inr ⟨r, (q.1, k)⟩, he⟩

theorem KcoefficientMap_curvature_target_congr (a b : Index) (r : ℕ) (q : ProjectionRow r)
    (x x' y y' : RecordVariable → ℂ)
    (hx : ∀ z, CurvatureFactor z → x z = x' z)
    (hy : ∀ k, y (.inr ⟨r, (q.1, k)⟩) = y' (.inr ⟨r, (q.1, k)⟩)) :
    KcoefficientMap a b r q x y = KcoefficientMap a b r q x' y' := by
  apply bilinear_congr
  intro t ht hc
  obtain ⟨z, k, he, hf⟩ := KWord_placement a b r q t ht hc
  exact ⟨z, .inr ⟨r, (q.1, k)⟩, he, hx z hf, hy k⟩

end ProjectiveTwistorEinsteinGerms.NormalizedKCoefficients
end
