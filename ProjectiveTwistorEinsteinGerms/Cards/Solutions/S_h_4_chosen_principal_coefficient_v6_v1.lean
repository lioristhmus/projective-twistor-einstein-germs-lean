module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_chosen_principal_coefficient_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_representative_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem angular_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem cone_open {V : Set H3ModQ} (ho : IsOpen V) :
    IsOpen (opModToH3Set (h1SymbolCone V)) := by
  have he : opModToH3Set (h1SymbolCone V) = {p : H3ModPt | p.1 ∈ V ∧ p.2 ≠ 0} := by
    ext p
    change ((![p.1 0, p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ _
    rw [angular_eta]
    rfl
  rw [he]
  exact (ho.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private theorem restrict_rep {V S : Set H3ModQ} (ho : IsOpen V) (hs : V ⊆ S)
    {v : OpModSec} (hv : opModIsAnalytic 0 (h1SymbolCone S) v) :
    opModIsAnalytic 0 (h1SymbolCone V) v := by
  have h : h1SymbolCone V ⊆ h1SymbolCone S := fun _ hp => ⟨hs hp.1, hp.2⟩
  have h' : opModToH3Set (h1SymbolCone V) ⊆ opModToH3Set (h1SymbolCone S) := fun _ hp => h hp
  exact ⟨fun k hk p hp => hv.1 k hk p (h hp), cone_open ho,
    fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono h',
      fun p hp c hc => (hv.2.2.2.2.1 r).2 p (h' hp) c hc⟩,
    fun K hK hKV => hv.2.2.2.2.2 K hK (hKV.trans h')⟩

private theorem generator_analytic {V : Set H3ModQ} (ho : IsOpen V) :
    opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd], cone_open ho,
    fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

-- The inverse data and the restricted forward chart use the same maps.
private theorem invert_at_mark {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {q₀ : ℂ × ℂ} {W : Set H3ModQ} {s t : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {op : F1ZSym → F1ZSym} {D Dinv : OpModSec → OpModSec}
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hUOp : ∀ j, O.UOp j ⊆ f1ConicSector) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hSt : H1ChosenStraighteningV1 O x i q₀ W s t Φ op D Dinv)
    (q : ℂ × ℂ) (hq : (![q.1, q.2] : H3ModQ) ∈ W) :
    ∃ (V : Set H3ModQ) (u v : ℝ) (A : H1ChosenStraighteningPhaseInverseV1 V u v Φ),
      V ⊆ W ∧ H1ChosenStraighteningV1 O x i q V u v Φ op D Dinv ∧
      A.U ⊆ O.UOp i ∧ Nonempty (H1ChosenStraighteningOperatorInverseV1 A op) := by
  have hqSt : H1ChosenStraighteningV1 O x i q W s t Φ op D Dinv :=
    ⟨hSt.1, hSt.2.1, hq, hSt.2.2.2⟩
  obtain ⟨V, u, v, U, ψ, opInv, hV, hu, hv, hVo, hConn, hqV, hu0, hv0, hDom, hUo, hUc,
    hU, _, hAn, hAnInv, hMap, hMapInv, hLeft, hRight, hScale, hInvScale, hLiouville,
    hAxis, hOp, hOpInv, hOpLeft, hOpRight, _⟩ :=
    hInv hUOp hStd i q W s t Φ op D Dinv hqSt
  let A : H1ChosenStraighteningPhaseInverseV1 V u v Φ :=
    ⟨U, ψ, hUo, hUc, hAnInv, hMap, hMapInv, hLeft, hRight, hInvScale⟩
  refine ⟨V, u, v, A, hV, ?_, hU, ⟨⟨opInv, hOp, hOpInv, hOpLeft, hOpRight⟩⟩⟩
  obtain ⟨_, _, _, _, _, _, _, hMaps, _, _, _, hSheaf, hMod⟩ := hqSt
  have hTube : h3Tube V u v ⊆ h3Tube W s t :=
    fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hu,
      hp.2.2.2.1.trans_le hv, hp.2.2.2.2.trans_le hv⟩
  refine ⟨hVo, hConn, hqV, hu0, hv0, hDom, hAn, hMaps.mono_left hTube, hScale,
    hLiouville, hAxis, ?_, ?_⟩
  · intro X Y h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact hSheaf X Y h₁ h₂ h₃ h₄ h₅ (h₆.trans hTube) h₇
  · intro B hB hBV
    obtain ⟨hEq, hAdd, hSm, hAna, hI, hAction⟩ := hMod B hB (hBV.trans hV)
    refine ⟨hEq, hAdd, hSm, hAna, hI, ?_⟩
    intro N a b ha ha' hb hb' ho hc hN hm
    exact hAction N a b ha (ha'.trans hu) hb (hb'.trans hv) ho hc hN hm

-- Choose the identity chart inside the domain of the representative.
-- Thus we will never need to extend a local representative to all of W.
private theorem compare_at_mark {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {q₀ : ℂ × ℂ} {W : Set H3ModQ} {s t : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {op : F1ZSym → F1ZSym} {D Dinv : OpModSec → OpModSec}
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hRep : T_h_1_chosen_straightening_representative_v1)
    (hUOp : ∀ j, O.UOp j ⊆ f1ConicSector) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hId : ∀ (q : ℂ × ℂ) (V : Set H3ModQ),
      IsOpen V → IsPreconnected V → (![q.1, q.2] : H3ModQ) ∈ V →
      IsCompact (closure V) →
      (∀ z ∈ closure V, ((z 0, z 1), (1 : ℂ)) ∈ O.modDom x i) →
      ∃ r θ φ st, H1ChosenStraighteningV1 O x i q V r θ φ st id id)
    (hSt : H1ChosenStraighteningV1 O x i q₀ W s t Φ op D Dinv)
    (S : Set H3ModQ) (ho : IsOpen S) (hS : S ⊆ W) (q : H3ModQ) (hq : q ∈ S) :
    ∃ r > 0, ∃ c : ℂ, c ≠ 0 ∧
      ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v → ∀ p ∈ h1SymbolCone (Metric.ball q r),
        opModPrincipal 0 (D v) p.1 p.2 = c * opModPrincipal 0 v p.1 p.2 := by
  obtain ⟨a, ha, haS⟩ := Metric.isOpen_iff.mp ho q hq
  let B := Metric.ball q (a / 2)
  have hK : IsCompact (closure B) :=
    (isCompact_closedBall q (a / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hBS : closure B ⊆ S := by
    intro z hz
    have hz' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
    exact haS (Metric.mem_ball.mpr (hz'.trans_lt (half_lt_self ha)))
  have hqB : (![q 0, q 1] : H3ModQ) ∈ B := by
    rw [angular_eta]
    exact Metric.mem_ball_self (half_pos ha)
  have hqW : (![q 0, q 1] : H3ModQ) ∈ W := hS (hBS (subset_closure hqB))
  obtain ⟨r, θ, φ, st, hI⟩ :=
    hId (q 0, q 1) B Metric.isOpen_ball (convex_ball _ _).isPreconnected hqB hK
      (fun z hz => hSt.2.2.2.2.2.1 z (hS (hBS hz)) 1 one_ne_zero)
  obtain ⟨V, u, v, A, hVB, hA, hAU, ⟨R⟩⟩ :=
    invert_at_mark hInv hUOp hStd hI (q 0, q 1) hqB
  obtain ⟨Y, u', v', T, _, hT, _, ⟨L⟩⟩ :=
    invert_at_mark hInv hUOp hStd hSt (q 0, q 1) hqW
  obtain ⟨b, hb, _, c, hc, hcV⟩ :=
    hRep i (q 0, q 1) V Y u v u' v' φ Φ st op id id D Dinv hStd hA hT A T hAU R L
  refine ⟨b, hb, c, hc, fun w hw p hp => ?_⟩
  have hVS : V ⊆ S := hVB.trans (subset_closure.trans hBS)
  apply hcV w (restrict_rep hA.1 hVS hw) p
  change p ∈ h1SymbolCone (Metric.ball (![q 0, q 1] : H3ModQ) b)
  rw [angular_eta]
  exact hp

/-- On the overlap the value at the generator detects the local factor.
Preconnectedness identifies these values, and the inverse law determines
the factor for the inverse on the very same representative domain. -/
theorem S_h_4_chosen_principal_coefficient_v6_v1
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hRep : T_h_1_chosen_straightening_representative_v1) :
    T_h_4_chosen_principal_coefficient_v6 := by
  intro ι O x hUOp hStd i hId q₀ W s t Φ op D Dinv hSt
  let f : H3ModQ → ℂ := fun q => opModPrincipal 0 (D opModGen0) (q 0, q 1) 1
  have hRead (S : Set H3ModQ) (ho : IsOpen S) (hS : S ⊆ W) (q : H3ModQ) (hq : q ∈ S) :
      f q ≠ 0 ∧ (∀ᶠ z in 𝓝 q, f q = f z) ∧
      ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v →
        ∀ p : (ℂ × ℂ) × ℂ, (![p.1.1, p.1.2] : H3ModQ) = q → p.2 ≠ 0 →
          opModPrincipal 0 (D v) p.1 p.2 = f q * opModPrincipal 0 v p.1 p.2 := by
    obtain ⟨r, hr, c, hc, h⟩ := compare_at_mark hInv hRep hUOp hStd hId hSt S ho hS q hq
    have hcf (z : H3ModQ) (hz : z ∈ Metric.ball q r) : f z = c := by
      have hz' : ((z 0, z 1), (1 : ℂ)) ∈ h1SymbolCone (Metric.ball q r) :=
        ⟨by change (![z 0, z 1] : H3ModQ) ∈ Metric.ball q r; rwa [angular_eta], one_ne_zero⟩
      have he := h opModGen0 (generator_analytic ho) _ hz'
      change f z = c * (1 : ℂ) at he
      exact he.trans (mul_one c)
    have hq' := hcf q (Metric.mem_ball_self hr)
    refine ⟨hq'.symm ▸ hc, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds q hr] with z hz
      exact hq'.trans (hcf z hz).symm
    · intro v hv p hp ht
      rw [hq']
      exact h v hv p ⟨by rw [hp]; exact Metric.mem_ball_self hr, ht⟩
  let a : H3ModQ := ![q₀.1, q₀.2]
  have ha : a ∈ W := hSt.2.2.1
  have hconst (q : H3ModQ) (hq : q ∈ W) : f q = f a := by
    apply hSt.2.1.induction₂ (fun y z => f y = f z) _ _ _ hq ha
    · exact fun z hz => ((hRead W hSt.1 Subset.rfl z hz).2.1).filter_mono nhdsWithin_le_nhds
    · exact fun _ _ _ _ _ _ h h' => h.trans h'
    · exact fun _ _ _ _ h => h.symm
  have hd := (hRead W hSt.1 Subset.rfl a ha).1
  refine ⟨f a, hd, ?_⟩
  intro S ho hS v hv p hp
  have hF (w : OpModSec) (hw : opModIsAnalytic 0 (h1SymbolCone S) w) :
      opModPrincipal 0 (D w) p.1 p.2 = f a * opModPrincipal 0 w p.1 p.2 := by
    rw [← hconst _ (hS hp.1)]
    exact (hRead S ho hS _ hp.1).2.2 w hw p rfl hp.2
  refine ⟨hF v hv, ?_⟩
  have he : h1SymbolCone S = {z ∈ O.modDom x i | (![z.1.1, z.1.2] : H3ModQ) ∈ S} := by
    ext z
    exact ⟨fun hz => ⟨hSt.2.2.2.2.2.1 _ (hS hz.1) z.2 hz.2, hz.1⟩,
      fun hz => ⟨hz.2, ((hStd.1 i).2 z hz.1).1⟩⟩
  have hMaps := hSt.2.2.2.2.2.2.2.2.2.2.2.2 S ho hS
  dsimp only at hMaps
  rw [← he] at hMaps
  have hDi := (hMaps.2.2.2.1 0 v hv).2
  have hRight : opModPrincipal 0 (D (Dinv v)) p.1 p.2 = opModPrincipal 0 v p.1 p.2 :=
    (hMaps.2.2.2.2.1 0 v hv).2 0 p hp
  rw [← hRight, hF (Dinv v) hDi, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards

end
