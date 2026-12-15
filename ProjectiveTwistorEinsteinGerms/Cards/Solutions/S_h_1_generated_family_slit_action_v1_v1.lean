module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_family_slit_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_family_prescribed_root_sheaf_lift_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private lemma h4s_f1ZIsAnalytic_ofDropQ0 {m : ℤ} {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hf_ana : AnalyticOnNhd ℂ f U) (hf_hom : f1IsHomog m U f) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, not_le.mpr hd], hOU, hCU,
    fun r => by
      have hle : m - (r : ℤ) ≤ m := by omega
      have hn : (m - (m - (r : ℤ))).toNat = r := by omega
      by_cases hr : r = 0
      · subst hr
        have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) 0 = f :=
          funext fun q => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        refine ⟨by rw [heq]; exact hf_ana, fun q hq c hc => by
          simpa only [heq, Nat.cast_zero, sub_zero] using hf_hom q hq c hc⟩
      · have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) r = fun _ => 0 :=
          funext fun _ => by simp [f1Piece, f1ToDrop, f1OfDrop, hle, f1DropQ0, hr]
        exact ⟨by rw [heq]; exact analyticOnNhd_const,
          fun q _ c _ => by simp [heq]⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf_ana.continuousOn.mono hKU)
  refine ⟨max C 0, 1, le_max_right C 0, zero_lt_one, fun r q hq => ?_⟩
  have hle : m - (r : ℤ) ≤ m := by omega
  have hn : (m - (m - (r : ℤ))).toNat = r := by omega
  by_cases hr : r = 0
  · subst hr
    simpa only [f1ToDrop, Nat.cast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
      Int.toNat_zero, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using
      (hC q hq).trans (le_max_left C 0)
  · simp only [f1ToDrop, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]; positivity

private theorem coordinate_analytic {U : Set F1PhasePt} (ho : IsOpen U)
    (hc : f1IsConic U) (hsub : U ⊆ f1ConicSector) (j : Fin 5) :
    f1ZIsAnalytic 0 U (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)) := by
  apply h4s_f1ZIsAnalytic_ofDropQ0 ho hc
  · intro w hw
    have h1 (k : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 k) w :=
      ((ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
    have h2 (k : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 k) w :=
      ((ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
    have hn : w.2 0 ≠ 0 := hsub hw
    fin_cases j
    · exact h1 0
    · exact h1 1
    · exact (h2 1).div (h2 0) hn
    · exact (h2 2).div (h2 0) hn
    · exact h1 2
  · intro q _ c hc'
    fin_cases j <;> simp [f1PhaseToContact,mul_div_mul_left _ _ hc']

theorem S_h_1_generated_family_slit_action_v1_v1
    (hLift : T_h_1_family_prescribed_root_sheaf_lift_v1) :
    T_h_1_generated_family_slit_action_v1 := by
  -- The germ readback is made in the actual selected frame. We never
  -- replace a chosen straightening by an independently selected one.
  intro B ι _ _ _ P O x K χ hSym hLaw y hy
  obtain ⟨_,α,finite,A,C,g,_,hX,hC,hCA,hCover,hSt,hg,hJ,hN,hOne,hM,hF,hF₀,_,hRead,_⟩ := hLift χ
  let := finite
  refine ⟨α,finite,A,C,g,hX,hC,hCA,hCover,hSt,hg,hJ,hN,hOne,hM,hF,hF₀,hRead,?_⟩
  intro c j f
  let i := A.index c
  let L := (A.line c).frame.line
  have hne (p : B × H3ModQ) : L p 1 ≠ 0 := fun he =>
    one_ne_zero ((L p).injective (he.trans (map_zero _).symm))
  have heta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by ext k; fin_cases k <;> rfl
  have hpt (q : H3ModQ) (hq : q ∈ A.V c) :
      ((q 0,q 1),(1 : ℂ)) ∈ h1SymbolCone (A.V c) :=
    ⟨by change (![q 0,q 1] : H3ModQ) ∈ A.V c; rw [heta]; exact hq, one_ne_zero⟩
  have hEq : ∀ p ∈ A.X c ×ˢ A.V c, f p = y i p j / L p 1 := by
    rintro ⟨s,q⟩ ⟨hs,hq⟩
    have hsP := hX c hs
    obtain ⟨U,hU⟩ := A.lift c s hs
    let R := f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)
    let v := (O s).modAct (x s) i R (g c s)
    let z := ((q 0,q 1),(1 : ℂ))
    have hz : z ∈ h1SymbolCone (A.V c) := hpt q hq
    have hR : f1ZIsAnalytic 0 U R :=
      coordinate_analytic hU.1 hU.2.1 (hU.2.2.1.trans (χ.UOp_sector s hsP i)) j
    have hv : opModIsAnalytic 0 (h1SymbolCone (A.V c)) v := by
      have hAct := (χ.locally_standard s hsP).2.2.2.2.2.1
      simpa only [add_zero] using hAct i U _ 0 0 R _ hU hR (hg c s hs)
    let rep : H1RootGermRepV1 (O s) (x s) i z := ⟨U,_,hU,hz,⟨v,hv⟩⟩
    have hRead' := (hRead c s hs z hz rep).1
    have hModel := (A.line c).model_reads s hs z hz rep Subset.rfl
    unfold h1GermAngularReadV1 at hRead'
    rw [hModel,hSym] at hRead'
    have hAngle : h1ProjectiveAngleV1 z = q := heta q
    rw [hAngle] at hRead'
    change L (s,q) (f (s,q)) = opModPrincipal 0 v (q 0,q 1) 1 at hRead'
    have hVal := hLaw s hsP i U _ R _ hU hR (hg c s hs) z hz
    have hG := hOne c s hs q hq
    rw [hSym] at hG
    change opModPrincipal 0 (g c s) (q 0,q 1) 1 = 1 at hG
    have h0 (b : P9Pt) : f1Principal 0 R (f1ContactToPhase b 1) = b j := by
      fin_cases j <;> simp [f1Principal,R,f1OfDrop,f1DropQ0,f1PhaseToContact,f1ContactToPhase]
    change opModPrincipal 0 v (q 0,q 1) 1 =
      f1Principal 0 R (f1ContactToPhase (y i (s,q)) 1) * opModPrincipal 0 (g c s) (q 0,q 1) 1 at hVal
    rw [h0,hG,mul_one] at hVal
    apply (eq_div_iff (hne (s,q))).mpr
    have hlin := (L (s,q)).map_smul (f (s,q)) (1 : ℂ)
    simp only [smul_eq_mul,mul_one] at hlin
    exact hlin.symm.trans (hRead'.trans hVal)
  refine ⟨?_,hEq⟩
  refine AnalyticOnNhd.congr ((A.open_base c).prod (A.open_angle c))
    (f := fun p => y i p j / L p 1) ?_ (fun p hp => (hEq p hp).symm)
  rintro ⟨s,q⟩ ⟨hs,hq⟩
  obtain ⟨U,hU⟩ := A.lift c s hs
  have hA := hy i (s,q) (hX c hs) (hU.2.2.2.2.2.1 (hpt q hq))
  have hB := ((ContinuousLinearMap.proj j : P9Pt →L[ℂ] ℂ).analyticAt _).comp hA
  exact hB.div ((A.line c).frame.line_analytic (s,q) ⟨hs,hq⟩) (hne (s,q))

end ProjectiveTwistorEinsteinGerms.Cards

end
