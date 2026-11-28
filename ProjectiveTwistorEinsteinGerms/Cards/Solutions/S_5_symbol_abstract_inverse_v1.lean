module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_abstract_inverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_abstract_inverse_v1 : T_5_symbol_abstract_inverse := by
  intro W C Q Z _ _ _ _ _ _ _ _ ι o d p hpι hι ho
  have hoι : ∀ U, o (ι U) = 0 := by
    intro U
    have hU : ι U ∈ LinearMap.ker o := by
      rw [← hι]
      exact LinearMap.mem_range_self ι U
    exact LinearMap.mem_ker.mp hU
  have huniq : ∀ x x' : C, p x = 0 → p x' = 0 → o x = o x' → x = x' := by
    intro x x' hx hx' hox
    have hk : x - x' ∈ LinearMap.ker o := by
      rw [LinearMap.mem_ker, map_sub, hox, sub_self]
    rw [← hι] at hk
    obtain ⟨U, hU⟩ := LinearMap.mem_range.mp hk
    have hU0 : U = 0 := by
      have hpU := congrArg p hU
      rw [hpι, map_sub, hx, hx', sub_self] at hpU
      exact hpU
    rw [hU0, map_zero] at hU
    exact sub_eq_zero.mp hU.symm
  have hex : ∀ y ∈ LinearMap.ker d, ∃ x, p x = 0 ∧ o x = y := by
    intro y hy
    rw [← ho] at hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    refine ⟨x - ι (p x), ?_, ?_⟩
    · rw [map_sub, hpι, sub_self]
    · rw [map_sub, hoι, sub_zero]
  have hspec : ∀ y ∈ LinearMap.ker d,
      p (d5SymbolInverse o p y) = 0 ∧ o (d5SymbolInverse o p y) = y := by
    intro y hy
    exact Classical.epsilon_spec (hex y hy)
  have heq : ∀ y ∈ LinearMap.ker d, ∀ x, p x = 0 → o x = y →
      x = d5SymbolInverse o p y := by
    intro y hy x hx hox
    refine huniq _ _ hx (hspec y hy).1 ?_
    rw [hox, (hspec y hy).2]
  have hlin : ∀ y ∈ LinearMap.ker d, ∀ y' ∈ LinearMap.ker d, ∀ c : ℂ,
      d5SymbolInverse o p (y + c • y') =
        d5SymbolInverse o p y + c • d5SymbolInverse o p y' := by
    intro y hy y' hy' c
    have hmem : y + c • y' ∈ LinearMap.ker d :=
      (LinearMap.ker d).add_mem hy ((LinearMap.ker d).smul_mem c hy')
    have h1 : p (d5SymbolInverse o p y + c • d5SymbolInverse o p y') = 0 := by
      rw [map_add, map_smul, (hspec y hy).1, (hspec y' hy').1, smul_zero, add_zero]
    have h2 : o (d5SymbolInverse o p y + c • d5SymbolInverse o p y') = y + c • y' := by
      rw [map_add, map_smul, (hspec y hy).2, (hspec y' hy').2]
    exact (heq (y + c • y') hmem _ h1 h2).symm
  have hrange : ∀ x, o x ∈ LinearMap.ker d := by
    intro x
    rw [← ho]
    exact LinearMap.mem_range_self o x
  have hLo : ∀ x, d5SymbolInverse o p (o x) = x - ι (p x) := by
    intro x
    have h1 : p (x - ι (p x)) = 0 := by rw [map_sub, hpι, sub_self]
    have h2 : o (x - ι (p x)) = o x := by rw [map_sub, hoι, sub_zero]
    exact (heq (o x) (hrange x) _ h1 h2).symm
  have hz : d5SymbolInverse o p 0 = 0 :=
    (heq 0 (LinearMap.ker d).zero_mem 0 (map_zero p) (map_zero o)).symm
  refine ⟨?_, hspec, heq, hlin, hLo, ?_, ?_⟩
  · let L : LinearMap.ker d →ₗ[ℂ] LinearMap.ker p :=
      { toFun := fun y => ⟨d5SymbolInverse o p y, LinearMap.mem_ker.mpr (hspec y y.2).1⟩
        map_add' := by
          intro y y'
          apply Subtype.ext
          show d5SymbolInverse o p ((y : Q) + y') =
            d5SymbolInverse o p y + d5SymbolInverse o p y'
          have h := hlin y y.2 y' y'.2 1
          rw [one_smul, one_smul] at h
          exact h
        map_smul' := by
          intro c y
          apply Subtype.ext
          show d5SymbolInverse o p (c • (y : Q)) = c • d5SymbolInverse o p y
          have h := hlin 0 (LinearMap.ker d).zero_mem y y.2 c
          rw [zero_add, hz, zero_add] at h
          exact h }
    refine ⟨L, fun y => (hspec y y.2).2, ?_⟩
    intro L' hL'
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact heq y y.2 _ (LinearMap.mem_ker.mp (L' y).2) (hL' y)
  · intro a ha Z₀
    have h1 : o (-d5SymbolInverse o p a + ι Z₀) = -a := by
      rw [map_add, map_neg, (hspec a ha).2, hoι, add_zero]
    have h2 : p (-d5SymbolInverse o p a + ι Z₀) = Z₀ := by
      rw [map_add, map_neg, (hspec a ha).1, hpι, neg_zero, zero_add]
    refine ⟨h1, h2, ?_⟩
    intro c hc hpc
    have hk : c - (-d5SymbolInverse o p a + ι Z₀) ∈ LinearMap.ker o := by
      rw [LinearMap.mem_ker, map_sub, hc, h1, sub_self]
    rw [← hι] at hk
    obtain ⟨U, hU⟩ := LinearMap.mem_range.mp hk
    have hU0 : U = 0 := by
      have hpU := congrArg p hU
      rw [hpι, map_sub, hpc, h2, sub_self] at hpU
      exact hpU
    rw [hU0, map_zero] at hU
    exact sub_eq_zero.mp hU.symm
  · intro a ha Z₀ v
    have h := hlin a ha (o v) (hrange v) 1
    rw [one_smul, one_smul, hLo] at h
    rw [h, map_sub]
    abel

end ProjectiveTwistorEinsteinGerms.Cards
