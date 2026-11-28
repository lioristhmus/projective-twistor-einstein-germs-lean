module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordExpansion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedWordExpansion

/-- Each factor is replaced by its ordered inner block in the SAME position. -/
def wordSubstitution {σ τ : Type*} (F : σ → Expansion τ) : List σ → Expansion τ
  | [] => constant 1
  | z :: v => multiply (F z) (wordSubstitution F v)

def substitute {σ τ : Type*} (F : σ → Expansion τ) (P : Expansion σ) : Expansion τ :=
  P.flatMap (fun t => scale t.1 (wordSubstitution F t.2))

theorem homogeneous_wordSubstitution {σ τ : Type*} {w : σ → ℕ} {w' : τ → ℕ}
    (F : σ → Expansion τ) (hF : ∀ z, Homogeneous w' (w z) (F z)) (v : List σ) :
    Homogeneous w' (wordWeight w v) (wordSubstitution F v) := by
  induction v with
  | nil => exact homogeneous_constant w' 1
  | cons z v ih => exact homogeneous_multiply (hF z) ih

theorem homogeneous_substitute {σ τ : Type*} {w : σ → ℕ} {w' : τ → ℕ} {n : ℕ}
    (F : σ → Expansion τ) (hF : ∀ z, Homogeneous w' (w z) (F z))
    {P : Expansion σ} (hP : Homogeneous w n P) : Homogeneous w' n (substitute F P) := by
  intro t ht hn
  obtain ⟨⟨c, v⟩, hp, hrest⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨d, u⟩, hd, rfl⟩ := List.mem_map.mp hrest
  have hv := hP (c, v) hp (mul_ne_zero_iff.mp hn).1
  have hw := homogeneous_wordSubstitution F hF v (d, u) hd (mul_ne_zero_iff.mp hn).2
  simpa only [hv] using hw

theorem evaluate_wordSubstitution {σ τ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : τ → A) (F : σ → Expansion τ) (v : List σ) :
    evaluate f (wordSubstitution F v) = wordValue (fun z => evaluate f (F z)) v := by
  induction v with
  | nil => simp [wordSubstitution, evaluate_constant, wordValue]
  | cons z v ih =>
      change evaluate f (multiply (F z) (wordSubstitution F v)) =
        evaluate f (F z) * wordValue (fun z => evaluate f (F z)) v
      rw [evaluate_multiply, ih]

theorem evaluate_substitute {σ τ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : τ → A) (F : σ → Expansion τ) (P : Expansion σ) :
    evaluate f (substitute F P) = evaluate (fun z => evaluate f (F z)) P := by
  induction P with
  | nil => simp [substitute, evaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      change evaluate f (scale c (wordSubstitution F v) ++ substitute F P) =
        c • wordValue (fun z => evaluate f (F z)) v + evaluate (fun z => evaluate f (F z)) P
      rw [evaluate_append, evaluate_scale, evaluate_wordSubstitution, ih]

theorem map_wordValue {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (g : A →ₐ[ℂ] B) (f : σ → A) (v : List σ) :
    g (wordValue f v) = wordValue (fun z => g (f z)) v := by
  induction v with
  | nil => exact g.map_one
  | cons z v ih =>
      change g (f z * wordValue f v) = g (f z) * wordValue (fun z => g (f z)) v
      rw [map_mul, ih]

theorem map_evaluate {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (g : A →ₐ[ℂ] B) (f : σ → A) (P : Expansion σ) :
    g (evaluate f P) = evaluate (fun z => g (f z)) P := by
  induction P with
  | nil => exact g.map_zero
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      have hs : g (c • wordValue f v) = c • g (wordValue f v) :=
        g.toLinearMap.map_smul c (wordValue f v)
      change g (c • wordValue f v + evaluate f P) =
        c • wordValue (fun z => g (f z)) v + evaluate (fun z => g (f z)) P
      rw [map_add, hs, map_wordValue, ih]

end ProjectiveTwistorEinsteinGerms.OrderedWordExpansion
end
