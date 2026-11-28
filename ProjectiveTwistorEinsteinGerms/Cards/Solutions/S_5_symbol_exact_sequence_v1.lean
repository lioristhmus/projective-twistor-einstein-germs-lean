module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_exact_sequence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_rep_facts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_pi_iota
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_dm_surjective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_q2_zero

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_exact_sequence_v1.target_bot {m : ℕ} (h4 : m < 4) : d5Target m = ⊥ := by
  unfold d5Target
  simp only [show ¬(4 ≤ m) from Nat.not_le.mpr h4, ↓reduceIte]

theorem S_5_symbol_exact_sequence_v1 (h₁ : T_5_symbol_rep_facts) (h₂ : T_5_symbol_pi_iota)
    (h₃ : T_5_symbol_kernel) (h₄ : T_5_symbol_image) (h₅ : T_5_symbol_dm_surjective)
    (h₆ : T_5_symbol_q2_zero) : T_5_symbol_exact_sequence := by
  intro m hm
  obtain ⟨rA, rB, rC, rD, rE, rF, rG, rH⟩ := h₁ m hm
  -- `o_m` is well defined
  have ho_ex : ∃ g : D5C m →ₗ[ℂ] D5Q m, ∀ h : d5SymTF m,
      ∃ hP : d5SchoutenTF h.1 ∈ d5SymTF (m - 2),
        g (Submodule.Quotient.mk h) = Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP⟩ := by
    have hker : (d5KillingImage (m + 1)).comap (d5SymTF m).subtype ≤ LinearMap.ker
        (Submodule.mkQ ((d5HessImage m).comap (d5SymTF (m - 2)).subtype) ∘ₗ
          d5SchoutenTF.restrict (fun h hh => rA h hh)) := by
      intro h hh
      rw [LinearMap.mem_ker]
      obtain ⟨ξ, hξ, hξh⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hh)
      have hh1 : h.1 = d5Killing ξ := by rw [hξh, Submodule.subtype_apply]
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.subtype_apply, LinearMap.coe_restrict_apply, hh1]
      exact rD ξ hξ
    refine ⟨Submodule.liftQ _ _ hker, fun h => ⟨rA h.1 h.2, ?_⟩⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearMap.restrict_apply]
  -- `d_m` is well defined
  have hd_ex : ∃ g : D5Q m →ₗ[ℂ] D5Z m, ∀ A : d5SymTF (m - 2),
      ((g (Submodule.Quotient.mk A) : D5Z m) : D5Tensor) = d5Ext (d5Div A.1) := by
    have hker : (d5HessImage m).comap (d5SymTF (m - 2)).subtype ≤
        LinearMap.ker ((d5Ext ∘ₗ d5Div).restrict (fun A hA => rB A hA)) := by
      intro A hA
      rw [LinearMap.mem_ker]
      obtain ⟨φ, hφ, hφA⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hA)
      have hA1 : A.1 = d5Hess0 φ := by rw [hφA, Submodule.subtype_apply]
      apply Subtype.ext
      rw [LinearMap.coe_restrict_apply, LinearMap.comp_apply, hA1, Submodule.coe_zero]
      exact rE φ hφ
    refine ⟨Submodule.liftQ _ _ hker, fun A => ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.coe_restrict_apply, LinearMap.comp_apply]
  -- `Π_{m+1}` is well defined
  have hr_ex : ∃ g : D5C m →ₗ[ℂ] D5W m, ∀ h : d5SymTF m,
      g (Submodule.Quotient.mk h) = d5RecordFun (m - 2) h.1 := by
    have hker : (d5KillingImage (m + 1)).comap (d5SymTF m).subtype ≤ LinearMap.ker
        (IsLinearMap.mk' (d5RecordFun (m - 2)) rG ∘ₗ (d5SymTF m).subtype) := by
      intro h hh
      rw [LinearMap.mem_ker]
      obtain ⟨ξ, hξ, hξh⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hh)
      have hh1 : h.1 = d5Killing ξ := by rw [hξh, Submodule.subtype_apply]
      rw [LinearMap.comp_apply, IsLinearMap.mk'_apply, Submodule.subtype_apply, hh1]
      exact rF ξ hξ
    refine ⟨Submodule.liftQ (M₂ := D5W m) _
      (IsLinearMap.mk' (d5RecordFun (m - 2)) rG ∘ₗ (d5SymTF m).subtype) hker, fun h => ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, IsLinearMap.mk'_apply,
      Submodule.subtype_apply]
  -- `ι_{m+1}` is well defined
  have hi_ex : ∃ g : D5W m →ₗ[ℂ] D5C m, ∀ U : D5W m,
      ∃ hv : d5TF (d5RadialMetric (m - 2) U) ∈ d5SymTF m,
        g U = Submodule.Quotient.mk ⟨d5TF (d5RadialMetric (m - 2) U), hv⟩ := by
    refine ⟨Submodule.mkQ ((d5KillingImage (m + 1)).comap (d5SymTF m).subtype) ∘ₗ
      LinearMap.codRestrict (d5SymTF m) (d5TF ∘ₗ IsLinearMap.mk' (d5RadialMetric (m - 2)) rH)
        (fun U => rC U), fun U => ⟨rC U, ?_⟩⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply]
    refine congrArg (Submodule.Quotient.mk (p := (d5KillingImage (m + 1)).comap
      (d5SymTF m).subtype)) (Subtype.ext ?_)
    erw [LinearMap.codRestrict_apply, LinearMap.comp_apply, IsLinearMap.mk'_apply rH]
  have oS : ∀ h : d5SymTF m, ∃ hP : d5SchoutenTF h.1 ∈ d5SymTF (m - 2),
      d5Obstruction m (Submodule.Quotient.mk h) = Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP⟩ :=
    Classical.epsilon_spec ho_ex
  have dS : ∀ A : d5SymTF (m - 2),
      ((d5SymbolD m (Submodule.Quotient.mk A) : D5Z m) : D5Tensor) = d5Ext (d5Div A.1) :=
    Classical.epsilon_spec hd_ex
  have rS : ∀ h : d5SymTF m, d5Record m (Submodule.Quotient.mk h) = d5RecordFun (m - 2) h.1 :=
    Classical.epsilon_spec hr_ex
  have iS : ∀ U : D5W m, ∃ hv : d5TF (d5RadialMetric (m - 2) U) ∈ d5SymTF m,
      d5Iota m U = Submodule.Quotient.mk ⟨d5TF (d5RadialMetric (m - 2) U), hv⟩ :=
    Classical.epsilon_spec hi_ex
  have hpi : ∀ U : D5W m, d5Record m (d5Iota m U) = U := by
    intro U
    have key := h₂ m hm U
    obtain ⟨hv, hU⟩ := iS U
    rw [hU, rS, Submodule.coe_mk]
    exact key
  have hinj : Function.Injective (d5Iota m) := by
    intro U U' hUU
    have h := congrArg (d5Record m) hUU
    rwa [hpi, hpi] at h
  have hrange : LinearMap.range (d5Iota m) = LinearMap.ker (d5Obstruction m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨U, rfl⟩ := LinearMap.mem_range.mp hx
      have key := (h₃ m hm).1 U
      rw [LinearMap.mem_ker]
      obtain ⟨hv, hU⟩ := iS U
      rw [hU]
      obtain ⟨hP, hoU⟩ := oS ⟨_, hv⟩
      rw [hoU, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
      dsimp only
      exact key
    · intro hx
      obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.mem_ker] at hx
      obtain ⟨hP, hoh⟩ := oS h
      rw [hoh, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.coe_mk] at hx
      have key := (h₃ m hm).2 h.1 h.2
      obtain ⟨U, hU⟩ := key hx
      refine LinearMap.mem_range.mpr ⟨U, ?_⟩
      obtain ⟨hv, hιU⟩ := iS U
      rw [hιU, Submodule.Quotient.eq, Submodule.mem_comap, map_sub, Submodule.subtype_apply,
        Submodule.subtype_apply, Submodule.coe_mk, ← neg_sub]
      exact Submodule.neg_mem _ hU
  have himage : LinearMap.range (d5Obstruction m) = LinearMap.ker (d5SymbolD m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨hP, hoh⟩ := oS h
      rw [LinearMap.mem_ker, hoh]
      apply Subtype.ext
      have key := (h₄ m hm).1 h.1 h.2
      rw [dS, Submodule.coe_zero, Submodule.coe_mk]
      exact key
    · intro hy
      obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [LinearMap.mem_ker] at hy
      have hA : d5Ext (d5Div A.1) = 0 := by
        have h := congrArg Subtype.val hy
        rw [dS, Submodule.coe_zero] at h
        exact h
      have key := (h₄ m hm).2 A.1 A.2
      obtain ⟨h, hh, hdiff⟩ := key hA
      refine LinearMap.mem_range.mpr ⟨Submodule.Quotient.mk ⟨h, hh⟩, ?_⟩
      obtain ⟨hP, hoh⟩ := oS ⟨h, hh⟩
      rw [hoh, Submodule.Quotient.eq, Submodule.mem_comap, map_sub, Submodule.subtype_apply,
        Submodule.subtype_apply]
      dsimp only
      exact hdiff
  have hsurj : Function.Surjective (d5SymbolD m) := by
    intro y
    by_cases h4 : 4 ≤ m
    · have hy : (y : D5Tensor) ∈ d5ClosedTwo (m - 4) := by
        have h := y.2
        unfold d5Target at h
        simp only [h4, ↓reduceIte] at h
        exact h
      obtain ⟨A, hA, hdA⟩ := h₅ m h4 _ hy
      refine ⟨Submodule.Quotient.mk ⟨A, hA⟩, ?_⟩
      apply Subtype.ext
      rw [dS, Submodule.coe_mk]
      exact hdA
    · have hb := S_5_symbol_exact_sequence_v1.target_bot (Nat.not_le.mp h4)
      have hy0 : (y : D5Tensor) = 0 := (Submodule.eq_bot_iff _).mp hb _ y.2
      refine ⟨0, ?_⟩
      apply Subtype.ext
      rw [map_zero, Submodule.coe_zero]
      exact hy0.symm
  have hlow : m < 4 → ∀ y : D5Q m, d5SymbolD m y = 0 := by
    intro h4 y
    apply Subtype.ext
    rw [Submodule.coe_zero]
    exact (Submodule.eq_bot_iff _).mp (S_5_symbol_exact_sequence_v1.target_bot h4) _
      (d5SymbolD m y).2
  have hq2 : m = 2 → ∀ y : D5Q m, y = 0 := by
    intro h2 y
    subst h2
    obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have key := h₆ A.1 A.2
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact key
  exact ⟨oS, dS, rS, iS, hinj, hrange, himage, hsurj, hpi, hlow, hq2⟩

end ProjectiveTwistorEinsteinGerms.Cards
