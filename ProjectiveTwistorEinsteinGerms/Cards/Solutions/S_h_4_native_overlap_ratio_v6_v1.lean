module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_overlap_ratio_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_pair_patch_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_inverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_overlap_tau_root_ratio_v1
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ


private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private theorem vector_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z :=
  funext fun k => by fin_cases k <;> rfl

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem h4c2_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hloc : ∀ q0 : ℂ × ℂ, (q0, (1 : ℂ)) ∈ W →
      ∃ (V_q : Set H3ModQ) (m_q : OpModSec),
        IsOpen V_q ∧ (![q0.1, q0.2] : H3ModQ) ∈ V_q ∧
        opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} m_q ∧
        opModEqOn ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) m m_q) :
    opModIsAnalytic d W m := by
  have hq1 : ∀ pt ∈ W, (pt.1, (1 : ℂ)) ∈ W := fun pt hpt => by
    have h1 := (hWc pt hpt).2 pt.2⁻¹ (inv_ne_zero (hWc pt hpt).1)
    rwa [inv_mul_cancel₀ (hWc pt hpt).1] at h1
  have hH3o : IsOpen (opModToH3Set W) :=
    hWo.preimage (Continuous.prodMk
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
      continuous_snd)
  have hH3c : h3ModIsConic (opModToH3Set W) := fun qt hqt c hc => (hWc _ hqt).2 c hc
  have hH3ne : ∀ qt ∈ opModToH3Set W, qt.2 ≠ 0 := fun qt hqt => (hWc _ hqt).1
  refine ⟨fun k hk pt hpt => ?_, hH3o, hH3c, hH3ne, fun r => ⟨?_, ?_⟩, fun K hKc hKsub => ?_⟩
  · obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc pt.1 (hq1 pt hpt)
    rw [heq k pt ⟨⟨hqV, (hWc pt hpt).1⟩, hpt⟩]
    exact hm_q.1 k hk pt ⟨hqV, (hWc pt hpt).1⟩
  · intro qt hqt
    obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hV_set : IsOpen (opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W)) :=
      ((h4c2_isOpen_opCone hVqo).inter hWo).preimage (Continuous.prodMk
        (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
        continuous_snd)
    have hqt_mem : qt ∈ opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hmq_an : AnalyticAt ℂ (h3ModPiece (opModToH3Form d m_q) r) qt :=
      (hm_q.2.2.2.2.1 r).1 qt hqt_mem.1
    refine hmq_an.congr ?_
    filter_upwards [hV_set.mem_nhds hqt_mem] with z hz
    exact (heq (d - r) _ hz).symm
  · intro qt hqt c hc
    obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hqt1 : ((qt.1 0, qt.1 1), qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hqt2 : ((qt.1 0, qt.1 1), c * qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, mul_ne_zero hc (hH3ne qt hqt)⟩, (hWc _ hqt).2 c hc⟩
    change m (d - r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - r) * m (d - r) (qt.1 0, qt.1 1) qt.2
    rw [heq (d - r) _ hqt2, heq (d - r) _ hqt1]
    exact (hm_q.2.2.2.2.1 r).2 qt hqt1.1 c hc
  · have hcov : ∀ qt ∈ K, ∃ (r_q : ℝ) (M_q A_q : ℝ), 0 < r_q ∧ 0 ≤ M_q ∧ 0 < A_q ∧
        ∀ r : ℕ, ∀ z ∈ K, z.1 ∈ Metric.ball qt.1 r_q →
          ‖opModToH3Form d m r z.1 z.2‖ ≤ M_q * A_q ^ r * (r.factorial : ℝ) := by
      intro qt hqtK
      have hqt := hKsub hqtK
      obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
      have hqv : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
      rw [hqv] at hqV
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hVqo qt.1 hqV
      let K_loc : Set H3ModPt := K ∩ (Metric.closedBall qt.1 (ε / 2) ×ˢ Set.univ)
      have hK_loc_c : IsCompact K_loc :=
        hKc.inter_right (Metric.isClosed_closedBall.prod isClosed_univ)
      have hK_loc_sub : K_loc ⊆ opModToH3Set {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} := by
        intro z ⟨hzK, hzB, _⟩
        have hzv : (![z.1 0, z.1 1] : H3ModQ) = z.1 := funext fun j => by fin_cases j <;> rfl
        refine ⟨?_, hH3ne z (hKsub hzK)⟩
        rw [hzv]
        exact hε_sub (Metric.closedBall_subset_ball (half_lt_self hε) hzB)
      obtain ⟨M_q, A_q, hMq, hAq, hGq⟩ := hm_q.2.2.2.2.2 K_loc hK_loc_c hK_loc_sub
      refine ⟨ε / 2, M_q, A_q, half_pos hε, hMq, hAq, fun r z hzK hzB => ?_⟩
      have hz_loc : z ∈ K_loc := ⟨hzK, Metric.ball_subset_closedBall hzB, trivial⟩
      have heq_z := heq (d - r) ((z.1 0, z.1 1), z.2) ⟨hK_loc_sub hz_loc, hKsub hzK⟩
      change ‖m (d - r) (z.1 0, z.1 1) z.2‖ ≤ _
      rw [heq_z]
      exact hGq r z hz_loc
    choose r_q M_q A_q hr_q hM_q hA_q hG_q using hcov
    by_cases hKne : K.Nonempty
    · let U_cov : K → Set H3ModPt := fun p => Metric.ball p.1.1 (r_q p.1 p.2) ×ˢ Set.univ
      have hfin := hKc.elim_finite_subcover U_cov
        (fun p => Metric.isOpen_ball.prod isOpen_univ)
        (fun qt hqt => Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hr_q qt hqt), trivial⟩)
      obtain ⟨t, ht⟩ := hfin
      have htne : t.Nonempty := by
        obtain ⟨qt0, hqt0⟩ := hKne
        have hmem := ht hqt0
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨p, hp, _⟩ := hmem
        exact ⟨p, hp⟩
      let M : ℝ := t.sup' htne (fun p => M_q p.1 p.2)
      let A : ℝ := t.sup' htne (fun p => A_q p.1 p.2)
      obtain ⟨p0, hp0⟩ := htne
      have hM0 : 0 ≤ M := (hM_q p0.1 p0.2).trans (Finset.le_sup' (f := fun p : K => M_q p.1 p.2) hp0)
      have hA0 : 0 < A := (hA_q p0.1 p0.2).trans_le (Finset.le_sup' (f := fun p : K => A_q p.1 p.2) hp0)
      refine ⟨M, A, hM0, hA0, fun r z hzK => ?_⟩
      have hmem := ht hzK
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨p, hp, hzB, _⟩ := hmem
      have hMp : M_q p.1 p.2 ≤ M := Finset.le_sup' (f := fun q : K => M_q q.1 q.2) hp
      have hAp : A_q p.1 p.2 ≤ A := Finset.le_sup' (f := fun q : K => A_q q.1 q.2) hp
      have hpow : (A_q p.1 p.2) ^ r ≤ A ^ r := pow_le_pow_left₀ (hA_q p.1 p.2).le hAp r
      calc ‖opModToH3Form d m r z.1 z.2‖
          ≤ M_q p.1 p.2 * (A_q p.1 p.2) ^ r * (r.factorial : ℝ) := hG_q p.1 p.2 r z hzK hzB
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by
            have hAn : 0 ≤ (A_q p.1 p.2) ^ r := pow_nonneg (hA_q p.1 p.2).le r
            gcongr
    · refine ⟨0, 1, le_refl 0, zero_lt_one, fun r z hzK => absurd ⟨z, hzK⟩ hKne⟩

private theorem allSemi {W V : Set H3ModQ} {r : ℝ} {ψ : F1ZSym → F1ZSym}
    {F : OpModSec → OpModSec} (ho : IsOpen V)
    (h : ∀ q ∈ V, ∃ T : Set H3ModQ, IsOpen T ∧ q ∈ T ∧ h4IsOpModSemiOn (h3Tube W r r)
      (h1SymbolCone W) (h1SymbolCone T) h4GermStdModAct h4GermStdModAct ψ F) :
    h4IsOpModSemiOn (h3Tube W r r) (h1SymbolCone W) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct ψ F := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d v w hv hw hEq k p hp
    obtain ⟨_,_,hs,h0⟩ := h _ hp.1
    exact h0.1 d v w hv hw hEq k p ⟨hs,hp.2⟩
  · intro d v w hv hw k p hp
    obtain ⟨_,_,hs,h0⟩ := h _ hp.1
    exact h0.2.1 d v w hv hw k p ⟨hs,hp.2⟩
  · intro d c v hv k p hp
    obtain ⟨_,_,hs,h0⟩ := h _ hp.1
    exact h0.2.2.1 d c v hv k p ⟨hs,hp.2⟩
  · intro d v hv
    apply h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone ho) (initial_cone_hom V)
    intro p hp
    obtain ⟨_,ot,hs,h0⟩ := h _ hp.1
    exact ⟨_,F v,ot,hs,h0.2.2.2.1 d v hv,fun _ _ _ => rfl⟩
  · intro m d P v hP hv k p hp
    obtain ⟨_,_,hs,h0⟩ := h _ hp.1
    exact h0.2.2.2.2 m d P v hP hv k p ⟨hs,hp.2⟩

private theorem move_scale (U : Set F1PhasePt) (hc : f1IsConic U)
    {y : P9Pt} {s : ℂ} (hs : s ≠ 0) (h : f1ContactToPhase y s ∈ U)
    {t : ℂ} (ht : t ≠ 0) : f1ContactToPhase y t ∈ U := by
  have hh := hc _ h (t / s) (div_ne_zero ht hs)
  rw [h4c2_f1ContactToPhase_smul,div_mul_cancel₀ _ hs] at hh
  exact hh

private theorem on_smaller_window {ι : Type} {X : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {u : ℂ × ℂ} {A V : Set H3ModQ} {r R : ℝ}
    {f : F1PhasePt → F1PhasePt} {k : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (st : H1ChosenStraighteningV1 X x i u A R R f k F G)
    (q : H3ModQ) (o : IsOpen V) (c : IsPreconnected V) (hq : q ∈ V)
    (hV : V ⊆ A) (hr : 0 < r) (hR : r ≤ R) :
    H1ChosenStraighteningV1 X x i (q 0,q 1) V r r f k F G := by
  obtain ⟨_,_,_,_,_,hd,ha,hm,hh,hl,hx,hk,hw⟩ := st
  have ht := monoTube hV hR hR
  refine ⟨o,c,by simpa only [vector_eta] using hq,hr,hr,fun b h => hd b (hV h),
    ha.mono ht,fun _ h => hm (ht h),fun z h => hh z (ht h),fun z h => hl z (ht h),
    fun z h => hx z ⟨ht h.1,h.2⟩,?_,?_⟩
  · intro U W ou cu hu ow cw hw' hmap
    exact hk U W ou cu hu ow cw (hw'.trans ht) hmap
  intro W ow hwV
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hw W ow (hwV.trans hV)
  exact ⟨h1,h2,h3,h4,h5,fun U r₁ r₂ h₁ h' h₂ h'' =>
    h6 U r₁ r₂ h₁ (h'.trans hR) h₂ (h''.trans hR)⟩

theorem S_h_4_native_overlap_ratio_v6_v1
    (pair : T_h_3_pair_patch_v5)
    (hRI : T_h_3_realized_inverse_v5)
    (hR : T_h_1_actual_overlap_tau_root_ratio_v1) :
    T_h_4_native_overlap_ratio_v6 := by
  intro D ι _ _ O p i j a b A B q Q J Y hat hy hd hph hstd hφ hfit hfit' hq hs χ Ξ ψ
    Vt Vs rs ot ht os hsq hs' axis hP sem
  obtain ⟨ha,pa,ava,az,at₀,hA⟩ := hfit
  obtain ⟨hb,pb,bvb,bz,bt₀,hB⟩ := hfit'
  have hnz (u : H3ModQ) (hu : u ∈ Vt) := (axis u hu).2
  let c := h3FibreRatioV5 Y p.2 i j A B J
  have main (T S : Set H3ModQ) (tO : IsOpen T) (tq : q ∈ T) (sO : IsOpen S) (sq : χ q ∈ S) :
      ∃ (X Z : Set H3ModQ), IsOpen X ∧ q ∈ X ∧ X ⊆ T ∩ A.V ∧
        IsOpen Z ∧ χ q ∈ Z ∧ Z ⊆ S ∩ B.V ∧
        let Wi := h1SymbolCone X
        let Wj := h1SymbolCone Z
        OpModOvPair Y p.2 i j Wj Wi ∧ OpModOvPair Y p.2 j i Wi Wj ∧
        (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q v)) ∧
        (∀ d v, opModIsAnalytic d Wj v →
          opModEqOn Wi (A.read (Y.tauMod p.2 i j (B.back v))) (opModSmul (c q) (Q v))) ∧
        (∀ d a v, opModIsAnalytic d Wj v → opModEqOn Wi (Q (opModSmul a v)) (opModSmul a (Q v))) ∧
        c q ≠ 0 ∧ ∀ u ∈ X, c u = c q := by
    obtain ⟨X,Z,xo,xc,xq,xs,zo,zc,zq,zs,_,map,_,_,_,_,_,ov,vo⟩ :=
      pair Y p.2 i j ((T ∩ A.V) ∩ Vt) ((S ∩ B.V) ∩ Vs) q hat hy hd hph
        ((tO.inter hA.1).inter ot) ((sO.inter hB.1).inter os)
        ⟨⟨tq,hq⟩,ht⟩ ⟨⟨sq,hs⟩,hsq⟩ (fun v hv => (axis v hv.2).1)
    have xt := xs.trans inter_subset_right
    have xu := xs.trans inter_subset_left
    have zv := zs.trans inter_subset_right
    have zu := zs.trans inter_subset_left
    let r := A.r
    let s := min B.r rs
    have ar : r ≤ A.r := le_rfl
    have bs : s ≤ B.r := min_le_left _ _
    have hrs : s ≤ rs := min_le_right _ _
    have hr : 0 < r := hA.2.2.2.1
    have hss : 0 < s := lt_min hB.2.2.2.1 hs'
    have xA := xu.trans inter_subset_right
    have xB := zu.trans inter_subset_right
    have ft := on_smaller_window hA q xo xc xq xA hr ar
    have fs := on_smaller_window hB (χ q) zo zc zq xB hss bs
    obtain ⟨T₀,t,_,_,_,huT,_⟩ := hRI O i a ha p pa X r r xo (xA.trans ava)
      hr (ar.trans az) hr (ar.trans at₀)
    obtain ⟨S₀,s₀,_,si,_,huS,_⟩ := hRI O j b hb p pb Z s s zo (xB.trans bvb)
      hss (bs.trans bz) hss (bs.trans bt₀)
    have atU (u) (h : u ∈ X) := sem _ (xt h) Z zo (map h) zv s hss hrs
    have hQ : h4IsOpModSemiOn (h3Tube Z s s) (h1SymbolCone Z) (h1SymbolCone X)
        h4GermStdModAct h4GermStdModAct ψ Q := allSemi xo (fun u h => (atU u h).2)
    let W : Set (Set F1PhasePt) :=
      {L | IsOpen L ∧ f1IsConic L ∧ L ⊆ Y.OOp i j ∧ MapsTo Ξ L S₀.U}
    let U := T₀.U ∩ ⋃₀ W
    have ou : IsOpen U := T₀.open_U.inter (isOpen_sUnion (fun _ h => h.1))
    have cu : f1IsConic U := by
      rintro z ⟨hz,h⟩ l hl
      obtain ⟨L,hL,w⟩ := mem_sUnion.mp h
      exact ⟨T₀.conic_U _ hz _ hl,mem_sUnion.mpr ⟨L,hL,hL.2.1 _ w _ hl⟩⟩
    have sub : U ⊆ Y.OOp i j := by
      intro z h
      obtain ⟨L,hL,w⟩ := mem_sUnion.mp h.2
      exact hL.2.2.1 w
    have toS : MapsTo Ξ U S₀.U := by
      intro z h
      obtain ⟨L,hL,w⟩ := mem_sUnion.mp h.2
      exact hL.2.2.2 w
    have op := hφ S₀.U U S₀.open_U S₀.conic_U huS ou cu sub toS
    have hLs : OpModDomLiftsInto Y p.2 j S₀.U (h1SymbolCone Z) := by
      refine ⟨S₀.open_U,S₀.conic_U,huS,h4c2_isOpen_opCone zo,initial_cone_hom Z,?_,?_⟩
      · intro w hw
        exact (hstd.2.1 j w.1 w.2).mpr ⟨hw.2,(hb.axis p pb _ (bvb (xB hw.1)) w.2 hw.2).1⟩
      intro w hw
      obtain ⟨hc,u,hu,e⟩ := hb.axis p pb _ (bvb (xB hw.1)) 1 one_ne_zero
      have e' := S₀.into_U (chosen_axis_mem hw.1 hss hss one_ne_zero).1
      erw [e] at e'
      exact ⟨hc,move_scale _ S₀.conic_U hu e' hw.2⟩
    have hLt : OpModDomLiftsInto Y p.2 i U (h1SymbolCone X) := by
      refine ⟨ou,cu,fun _ h => huT h.1,h4c2_isOpen_opCone xo,initial_cone_hom X,?_,?_⟩
      · intro w hw
        exact (hstd.2.1 i w.1 w.2).mpr ⟨hw.2,(ha.axis p pa _ (ava (xA hw.1)) w.2 hw.2).1⟩
      intro w hw
      obtain ⟨hc,u,hu,e⟩ := ha.axis p pa _ (ava (xA hw.1)) 1 one_ne_zero
      obtain ⟨L,lo,lc,ls,mem,go⟩ := (atU _ hw.1).1
      have hL : L ∈ W := by
        refine ⟨lo,lc,ls,?_⟩
        intro y h
        obtain ⟨z,hz,ez⟩ := go h
        exact ez ▸ S₀.into_U hz
      have hh : a.f p (![0,w.1.1,w.1.2], ![1,0,0]) ∈ U :=
        ⟨T₀.into_U (chosen_axis_mem hw.1 hr hr one_ne_zero).1,mem_sUnion.mpr ⟨L,hL,mem⟩⟩
      erw [e] at hh
      exact ⟨hc,move_scale _ cu hu hh hw.2⟩
    have hs₀ : h4IsOpModSemiOn (h3Tube Z s s) (h1SymbolCone Z) (h1SymbolCone X)
        h4GermStdModAct h4GermStdModAct (fun P => a.up p (Y.phiOp i j (s₀.inv P))) Q := by
      rw [si]
      exact hQ
    obtain ⟨d,dd,hv,hd₀,_⟩ := hR i j _ _ Z X s s r r _ _ _ _ B.read B.back A.read A.back
      hstd fs ft S₀ T₀ s₀ t U inter_subset_left hLs hLt ov vo sub toS op Q J hs₀
      (fun u hu => hnz u (xt hu)) (fun w hw => hP w ⟨xt hw.1,hw.2⟩)
    have read (u : H3ModQ) (hu : u ∈ X) : c u = d := by
      have eq : (![u 0,u 1] : H3ModQ) = u := by
        funext k; fin_cases k <;> rfl
      have r₀ := hd₀ ((u 0,u 1),1) ⟨eq.symm ▸ hu,one_ne_zero⟩
      change opModPrincipal 0 _ (u 0,u 1) 1 = d * J ![u 0,u 1] at r₀
      rw [eq] at r₀
      exact (div_eq_iff (hnz _ (xt hu))).mpr r₀
    refine ⟨X,Z,xo,xq,xu,zo,zq,zu,ov,vo,hQ.2.2.2.1,?_,hQ.2.2.1,?_,fun u hu =>
      (read u hu).trans (read q xq).symm⟩
    · rw [read q xq]; exact hv
    · rw [read q xq]; exact dd
  obtain ⟨X,_,xo,xq,_,_,_,_,_,_,_,_,_,nz,f⟩ := main univ univ isOpen_univ (mem_univ q)
    isOpen_univ (mem_univ _)
  have eq : (![q 0,q 1] : H3ModQ) = q := by funext k; fin_cases k <;> rfl
  have ej := hP ((q 0,q 1),1) ⟨eq.symm ▸ ht,one_ne_zero⟩
  change opModPrincipal 0 _ (q 0,q 1) 1 = J ![q 0,q 1] at ej
  rw [eq] at ej
  refine ⟨nz,Filter.eventually_of_mem (xo.mem_nhds xq) f,ej,hnz _ ht,?_⟩
  intro T S tO tq sO sq
  obtain ⟨U,W,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,_⟩ := main T S tO tq sO sq
  exact ⟨U,W,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
