module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ordered_ruling_grid

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

private noncomputable def p1Key (x : Bool × ℂ) : Option ℂ := by
  classical
  exact if x.1 then (if x.2 = 0 then none else some x.2⁻¹) else some x.2

private theorem p1Key_eq (x y : Bool × ℂ) :
    p1Key x = p1Key y ↔ P1Same x.1 x.2 y.1 y.2 := by
  rcases x with ⟨a,z⟩
  rcases y with ⟨b,w⟩
  cases a <;> cases b
  · simp [p1Key, P1Same]
  · by_cases hw : w = 0
    · subst w
      simp [p1Key, P1Same]
      exact fun h => Ne.symm h
    · have he : z = w⁻¹ ↔ z ≠ 0 ∧ w = z⁻¹ := by
        constructor
        · intro h
          exact ⟨h.symm ▸ inv_ne_zero hw, by rw [h, inv_inv]⟩
        · rintro ⟨_,rfl⟩
          exact (inv_inv z).symm
      simpa [p1Key, P1Same, hw] using he
  · by_cases hz : z = 0
    · subst z
      simp [p1Key, P1Same]
    · simpa [p1Key, P1Same, hz] using (eq_comm : z⁻¹ = w ↔ w = z⁻¹)
  · by_cases hz : z = 0 <;> by_cases hw : w = 0 <;>
      simp [p1Key, P1Same, hz, hw]
    exact Ne.symm hw

theorem S_4_3_ordered_ruling_grid_v1 : T_4_3_ordered_ruling_grid := by
  intro f eq same adj a₀ a₁ b₀ diff diff'
  let u := fun a b => p1Key (f (a,b)).1
  let v := fun a b => p1Key (f (a,b)).2
  have sameKey (a b a' b' : Bool × ℂ) :
      (p1Key a = p1Key a' ∧ p1Key b = p1Key b') ↔
        (u a b = u a' b' ∧ v a b = v a' b') := by
    simpa only [u,v,p1Key_eq] using same (a,b) (a',b')
  have incKey (a b a' b' : Bool × ℂ) :
      (p1Key a = p1Key a' ∨ p1Key b = p1Key b') ↔
        (u a b = u a' b' ∨ v a b = v a' b') := by
    simpa only [u,v,p1Key_eq] using adj (a,b) (a',b')
  have firstDistinct : p1Key a₀ ≠ p1Key a₁ := fun h => diff ((p1Key_eq _ _).mp h)
  have imageDistinct : u a₀ b₀ ≠ u a₁ b₀ := fun h => diff' ((p1Key_eq _ _).mp h)
  have fixedSecond : v a₀ b₀ = v a₁ b₀ :=
    ((incKey a₀ b₀ a₁ b₀).mp (Or.inr rfl)).resolve_left imageDistinct
  have secondAlongRow (a : Bool × ℂ) : v a b₀ = v a₀ b₀ := by
    by_contra h
    have hn : v a b₀ ≠ v a₁ b₀ := fun hv => h (hv.trans fixedSecond.symm)
    have h₀ := ((incKey a b₀ a₀ b₀).mp (Or.inr rfl)).resolve_right h
    have h₁ := ((incKey a b₀ a₁ b₀).mp (Or.inr rfl)).resolve_right hn
    exact imageDistinct (h₀.symm.trans h₁)
  have first (a b : Bool × ℂ) : u a b = u a b₀ := by
    by_cases hb : p1Key b = p1Key b₀
    · exact ((sameKey a b a b₀).mp ⟨rfl,hb⟩).1
    · have hn : v a b ≠ v a b₀ := by
        intro h
        have h₀ := h.trans (secondAlongRow a)
        have h₁ := h₀.trans fixedSecond
        have s₀ := ((incKey a b a₀ b₀).mpr (Or.inr h₀)).resolve_right hb
        have s₁ := ((incKey a b a₁ b₀).mpr (Or.inr h₁)).resolve_right hb
        exact firstDistinct (s₀.symm.trans s₁)
      exact ((incKey a b a b₀).mp (Or.inl rfl)).resolve_right hn
  have rowFirst (a a' : Bool × ℂ) (h : u a b₀ = u a' b₀) : p1Key a = p1Key a' :=
    ((sameKey a b₀ a' b₀).mpr ⟨h,(secondAlongRow a).trans (secondAlongRow a').symm⟩).1
  have second (a b : Bool × ℂ) : v a b = v a₀ b := by
    by_cases ha : p1Key a = p1Key a₀
    · exact ((sameKey a b a₀ b).mp ⟨ha,rfl⟩).2
    · have hn : u a b ≠ u a₀ b :=
        fun h => ha (rowFirst a a₀ ((first a b).symm.trans (h.trans (first a₀ b))))
      exact ((incKey a b a₀ b).mp (Or.inr rfl)).resolve_left hn
  refine ⟨fun a => (f (a,b₀)).1,fun b => (f (a₀,b)).2,?_⟩
  intro a b
  exact ⟨(p1Key_eq _ _).mp (first a b),(p1Key_eq _ _).mp (second a b)⟩

end ProjectiveTwistorEinsteinGerms.Cards
