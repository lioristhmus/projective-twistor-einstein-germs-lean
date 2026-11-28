module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta0_family
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One factor: the multiplier and the coordinate change are holomorphic where the coordinate
does not vanish (in a cut factor). -/
theorem S_p1p1_cech_delta0_family_v1.fmult {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (s s' : Bool) (g : X → ℂ) (S : Set X) (hg : DifferentiableOn ℂ g S)
    (hz : s ≠ s' → ∀ x ∈ S, g x ≠ 0) :
    DifferentiableOn ℂ (fun x => p1FactorMult k s s' (g x)) S ∧
      DifferentiableOn ℂ (fun x => p1FactorCoord s s' (g x)) S := by
  by_cases h : s = s'
  · have e1 : (fun x => p1FactorMult k s s' (g x)) = fun _ => (1 : ℂ) := by
      funext x
      simp [p1FactorMult, h]
    have e2 : (fun x => p1FactorCoord s s' (g x)) = g := by
      funext x
      simp [p1FactorCoord, h]
    rw [e1, e2]
    exact ⟨differentiableOn_const 1, hg⟩
  · have e1 : (fun x => p1FactorMult k s s' (g x)) = fun x => g x ^ k := by
      funext x
      simp [p1FactorMult, h]
    have e2 : (fun x => p1FactorCoord s s' (g x)) = fun x => (g x)⁻¹ := by
      funext x
      simp [p1FactorCoord, h]
    rw [e1, e2]
    exact ⟨hg.zpow (Or.inl (hz h)), hg.fun_inv (hz h)⟩

/-- One factor: the coordinate change keeps the point in the disc. -/
theorem S_p1p1_cech_delta0_family_v1.fc_lt {R : ℝ} {s s' : Bool} {z : ℂ} (h1 : ‖z‖ < R)
    (h2 : s ≠ s' → R⁻¹ < ‖z‖) : ‖p1FactorCoord s s' z‖ < R := by
  by_cases h : s = s'
  · have e : p1FactorCoord s s' z = z := by simp [p1FactorCoord, h]
    rw [e]
    exact h1
  · have e : p1FactorCoord s s' z = z⁻¹ := by simp [p1FactorCoord, h]
    have hz := h2 h
    have hR : 0 < R := lt_of_le_of_lt (norm_nonneg z) h1
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hR) hz
    rw [e, norm_inv]
    exact (inv_lt_comm₀ hzpos hR).mpr hz

/-- A coordinate in a cut factor is nonzero. -/
theorem S_p1p1_cech_delta0_family_v1.ne_zero {R : ℝ} {z : ℂ} {cut : Prop}
    (h1 : ‖z‖ < R) (h2 : cut → R⁻¹ < ‖z‖) (hc : cut) : z ≠ 0 := by
  intro hz
  subst hz
  have h0 : (0 : ℝ) < R := by simpa using h1
  have h3 : R⁻¹ < 0 := by simpa using h2 hc
  linarith [inv_pos.mpr h0]

theorem S_p1p1_cech_delta0_family_v1 : T_p1p1_cech_delta0_family := by
  unfold T_p1p1_cech_delta0_family
  intro E _ _ P a b R f hf σ τ
  have hq : ∀ q ∈ P ×ˢ p1p1Overlap R σ τ, q.1 ∈ P ∧
      ((‖q.2.1‖ < R ∧ (σ.1 ≠ τ.1 → R⁻¹ < ‖q.2.1‖)) ∧
        (‖q.2.2‖ < R ∧ (σ.2 ≠ τ.2 → R⁻¹ < ‖q.2.2‖))) := fun q h => ⟨h.1, h.2⟩
  have m1 := S_p1p1_cech_delta0_family_v1.fmult a σ.1 τ.1 (fun q : E × (ℂ × ℂ) => q.2.1)
    (P ×ˢ p1p1Overlap R σ τ) (by fun_prop)
    (fun h q hq' => S_p1p1_cech_delta0_family_v1.ne_zero (hq q hq').2.1.1 (hq q hq').2.1.2 h)
  have m2 := S_p1p1_cech_delta0_family_v1.fmult b σ.2 τ.2 (fun q : E × (ℂ × ℂ) => q.2.2)
    (P ×ˢ p1p1Overlap R σ τ) (by fun_prop)
    (fun h q hq' => S_p1p1_cech_delta0_family_v1.ne_zero (hq q hq').2.2.1 (hq q hq').2.2.2 h)
  have hmaps : Set.MapsTo (fun q : E × (ℂ × ℂ) =>
      (q.1, (p1FactorCoord σ.1 τ.1 q.2.1, p1FactorCoord σ.2 τ.2 q.2.2)))
      (P ×ˢ p1p1Overlap R σ τ) (P ×ˢ p1p1ChartDomain R) := by
    intro q hq'
    obtain ⟨h0, h1, h2⟩ := hq q hq'
    refine ⟨h0, ?_⟩
    show (‖p1FactorCoord σ.1 τ.1 q.2.1‖ < R ∧ (False → R⁻¹ < ‖p1FactorCoord σ.1 τ.1 q.2.1‖)) ∧
      (‖p1FactorCoord σ.2 τ.2 q.2.2‖ < R ∧ (False → R⁻¹ < ‖p1FactorCoord σ.2 τ.2 q.2.2‖))
    exact ⟨⟨S_p1p1_cech_delta0_family_v1.fc_lt h1.1 h1.2, fun h => h.elim⟩,
      ⟨S_p1p1_cech_delta0_family_v1.fc_lt h2.1 h2.2, fun h => h.elim⟩⟩
  have hsub : P ×ˢ p1p1Overlap R σ τ ⊆ P ×ˢ p1p1ChartDomain R := by
    intro q hq'
    obtain ⟨h0, h1, h2⟩ := hq q hq'
    refine ⟨h0, ?_⟩
    show (‖q.2.1‖ < R ∧ (False → R⁻¹ < ‖q.2.1‖)) ∧ (‖q.2.2‖ < R ∧ (False → R⁻¹ < ‖q.2.2‖))
    exact ⟨⟨h1.1, fun h => h.elim⟩, ⟨h2.1, fun h => h.elim⟩⟩
  have hcoord : DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) =>
      (q.1, (p1FactorCoord σ.1 τ.1 q.2.1, p1FactorCoord σ.2 τ.2 q.2.2)))
      (P ×ˢ p1p1Overlap R σ τ) :=
    differentiableOn_fst.prodMk (m1.2.prodMk m2.2)
  have hft := (hf τ).comp hcoord hmaps
  have hfs := (hf σ).mono hsub
  exact ((m1.1.fun_mul m2.1).fun_mul hft).fun_sub hfs

end ProjectiveTwistorEinsteinGerms.Cards
