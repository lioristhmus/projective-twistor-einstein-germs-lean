module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_comparison_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_rehit_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_old_edge_with_inverse_windows_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_prescribed_logs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_comparison_unit_truncation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_actual_diagonal_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_triple_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

/-- Helper: pullback a `f4FamilyIsAnalytic` family along an analytic parameter map `g : Ω' → Ω`. -/
private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

private theorem fixedOppositeRay (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {z : P9Pt} {q : F1PhasePt} (hz : CompactModelSkyOverlap i j z)
    (hq : q ∈ f1ConicSector) (hqz : f1PhaseToContact q = z) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    let z' := k5Transition i j z
    CompactModelSkyOverlap j i z' ∧ R q ∈ f1ConicSector ∧ f1PhaseToContact (R q) = z' ∧ S (R q) = q := by
  intro R S z'
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz.2.1
  have hMult := (hFlat.2.2.1 i j i z hz.2.1 hOv).2.2
  rw [(hFlat.1 i z).2.2] at hMult
  change k5Multiplier j i z' * k5Multiplier i j z = 1 at hMult
  have hn : k5Multiplier i j z ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hMult
    exact zero_ne_one hMult
  let t := (k5Multiplier i j z)⁻¹ * q.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hn) hq
  have hR : R q = f1ContactToPhase z' t := by
    change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
      ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
    rw [hqz]
  have hY : f1PhaseToContact (R q) = z' := by
    rw [hR]
    funext l
    fin_cases l
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hT : (R q).2 0 = t := by simp [hR,f1ContactToPhase]
  have hC : (k5Multiplier j i z')⁻¹ * t = q.2 0 := by
    change (k5Multiplier j i z')⁻¹ * ((k5Multiplier i j z)⁻¹ * q.2 0) = q.2 0
    rw [← mul_assoc,← mul_inv]
    rw [hMult,inv_one,one_mul]
  have hId : f1ContactToPhase z (q.2 0) = q := by
    rw [← hqz]
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  refine ⟨⟨hz.2.2,hOv,?_⟩,?_,hY,?_⟩
  · rw [hPt]
    exact hz.1
  · change (R q).2 0 ≠ 0
    rwa [hT]
  · change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
      ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
    rw [hY,hT,hC,hPt,hId]

private theorem s7CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]; rfl
  rw [hmk]
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k hk => ?_
  have hkn : k < N + 1 := Finset.mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) (WithBot.coe_lt_coe.mpr hkn)

private theorem s7JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot


private theorem negative_order (hF1 : T_f_1_local_model_v1) {N : ℕ} {D : Set F1PhasePt} {B : F1JetSym N}
    (hB : ∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n B)) (hI : f1JetInIdeal N D B) :
    (∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n (f1JetNeg N B))) ∧ f1JetInIdeal N D (f1JetNeg N B) := by
  have hCoeff (n : ℕ) : f1JetCoeff N n (f1JetNeg N B) = f1ZSmul (-1) (f1JetCoeff N n B) := by
    ext d y p
    unfold f1JetCoeff f1JetNeg f1ZSmul
    rw [map_neg, Polynomial.coeff_neg, neg_one_mul]
  refine ⟨fun n hn => ?_,fun d q hq => ?_⟩
  · rw [hCoeff]
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 D 1 _ _ (hB n hn)
  · rw [hCoeff]
    change (-1 : ℂ) * f1JetCoeff N 0 B d q.1 q.2 = 0
    rw [hI d q hq,mul_zero]

set_option maxHeartbeats 2300000 in
theorem S_9_7_actual_adjacent_comparison_windows_v1_v1
    (hVelocity : T_9_7_selected_actual_adjacent_rehit_velocity_v1)
    (hOld : T_9_7_selected_old_edge_with_inverse_windows_v4)
    (hLog : T_9_7_actual_adjacent_prescribed_logs_v1)
    (hTr : T_9_7_f7_adjacent_comparison_unit_truncation_v1)
    (hDiagonal : T_9_7_f7_actual_diagonal_comparison_v1)
    (hData : T_9_7_stored_oriented_analytic_triple_parents_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1) (hFlat : T_5_flat_charts_cocycle)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hFU : T_f_7_fund_unit_v1)
    (hBCH : T_f_1_jet_bch_v1) (hF1 : T_f_1_local_model_v1) :
    T_9_7_actual_adjacent_comparison_windows_v1 := by
  intro k P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y Z c ha hP hW hJ
    hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt hp hpRet hWit hActual hGraph hDensity
    Rs Re hRs hRe hRT isFwd hOrient hDiag
    Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd B_an μ b
  obtain ⟨Ω,O_par,O,O3_par,O3,O4,hΩ,hRet,hΩB,hO,_,_,hActualA,
    hDom,hZero,_,_,hBA,_⟩ :=
    hData P a W Bn ℓ ℓMax K Cc ha hP hW hBn Rs Re hRs hRe hRT isFwd hOrient hDiag
  have hpΩ := hRet hpRet
  let Mparam := ball (0 : ℂ) Re ×ˢ Ω
  have hμ : μ ∈ Mparam := by
    refine ⟨?_,hpΩ⟩
    change (1 : ℂ) ∈ ball 0 Re
    simpa [mem_ball_zero_iff] using hRe
  have hRs0 := zero_lt_one.trans hRs
  have h0 : (0 : ℂ) ∈ ball 0 Rs := mem_ball_self hRs0
  have hTc : 0 ≤ Bn.Tc := (mul_pos hRs0 (zero_lt_one.trans hRe)).le.trans hRT.le
  have hC := hCocycle P a W Bn ha hBn.1 p hp.2 0 (mem_closedBall_self hTc)
  have roundTrip (i j : K5Chart) (v : F1PhasePt) (hv : v ∈ O i j) (hRv : A₀ i j v ∈ O j i) :
      A₀ j i (A₀ i j v) = v := by
    have hh := (hDom i j).2.2.2.2.2 hv
    have hr := (hDom j i).2.2.2.2.2 hRv
    have hloc := (hActualA i j 0 h0 μ hμ v hh).1
    have hz := hZero i j p hpΩ hh
    have hz' := hZero j i p hpΩ hr
    have he := (hC.2.1 i j v ⟨(hDom i j).2.2.1 hh,by simpa only [zero_mul] using hloc⟩).2.1
    change A j i p 0 (A i j p 0 v) = v at he
    change A i j p 0 v = A₀ i j v at hz
    change A j i p 0 (A₀ i j v) = A₀ j i (A₀ i j v) at hz'
    rwa [hz,hz'] at he
  have hpBase := hFull.1.2.2 hp.1
  have hNormal (n : ℕ) : AnalyticAt ℂ (fun w : ℂ × MPt => (L n).toNormal w.1 w.2) (0,0) := by
    let i : K5Chart := (false,false)
    obtain ⟨δ₀,R₀,hδ₀,hR₀,hTube⟩ := ((hFR.1.1.1.2.2.2 p hpBase).1 n).1
    have hz : (0 : P9Pt) ∈ (E.stage n p).chart i :=
      hTube i (by simpa [k5Tube] using And.intro hδ₀ (zero_lt_one.trans hR₀))
    have hFlat : ft2RayBase i (0 : P9Pt) = 0 := by ext e; simp [ft2RayBase,ft2Coord]
    have hn := (hActual n i 0 hz).2.2.2.2.2.2.2.2.1
    rwa [hFlat] at hn
  have hPhysical (N : ℕ) (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
      ∀ᶠ y in 𝓝 z, jetTruncVec N (fun ε => (L N).chartToPhysical ε i y) =
        jetTruncVec N (fun ε => (L (N+1)).chartToPhysical ε i y) := by
    have hVel (n : ℕ) (i : K5Chart) (z : P9Pt) (hz : z ∈ (E.stage n p).chart i) :
      (L n).chartToPhysical 0 i z = generationFlatToPhysical z ∧
      (L n).physicalHitTime 0 i z = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).physicalHitTime v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).chartToPhysical v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).projectedVelocityScale v.1 i v.2) (0,z) :=
      let h := hActual n i z hz
      ⟨h.2.2.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩
    exact (hVelocity P a E₀ E Ucan δ Rcan F W J N p (L N) (L (N+1)) (Aphys N) (Aphys (N+1))
      (S N) (S (N+1)) (Y N) (Y (N+1)) hP hRep ha hOn hFR₀ hFR hShrink hNear hFull hp.1 hW hJ
      (hWit N) (hWit (N+1)) (hGraph N) (hDensity N) (hNormal N) (hNormal (N+1))
      (hVel N) (hVel (N+1)) i z hz).mono (fun _ hy => hy.2.2.2.2.1)
  have hOldTower (N : ℕ) := hOld P a E F W J N p (L N) (Aphys N) (S N) (Y N)
    hP hW hJ hFR hFull hp.1 (hWit N) (hActual N)
  let I := fun n => Classical.choose (hOldTower n)
  have hI (n : ℕ) := Classical.choose_spec (hOldTower n)
  refine ⟨I,?_⟩
  intro Φ Ψ H V Admits AdmitsEdge Prescribed i j z hDir hz q hq hqz
  obtain ⟨hz',hRq,hRqz,_⟩ := fixedOppositeRay hFlat i j hz hq hqz
  let R := A₀ i j
  let R' := A₀ j i
  have hOq : q ∈ O i j := hO i j ⟨hq,hqz.symm ▸ hz⟩
  have hORq : R q ∈ O j i := hO j i ⟨hRq,hRqz.symm ▸ hz'⟩
  have hOdata (i j : K5Chart) : IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ f1ConicSector :=
    ⟨(hDom i j).2.2.2.1,(hDom i j).2.2.2.2.1,
      (hDom i j).2.2.2.2.2.trans (hDom i j).2.2.1⟩
  have selected (n : ℕ) :=
    hI n i j z hDir hz q hq hqz (O i j) (O j i) (hOdata i j).1 (hOdata j i).1
      (hOdata i j).2.1 (hOdata j i).2.1 (hOdata i j).2.2 (hOdata j i).2.2 hOq hORq
  let Dom n := Classical.choose (selected n)
  let G n := Classical.choose (Classical.choose_spec (selected n))
  let Xold n := Classical.choose (Classical.choose_spec (Classical.choose_spec (selected n)))
  have cert (n : ℕ) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (selected n)))
  refine ⟨Xold,?_⟩
  intro N X₀ X₁ Xr₀ Xr₁ Comp Diagonal
  let D₀ := Dom N
  let D₁ := Dom (N+1)
  let G₀ := G N
  let G₁ := G (N+1)
  obtain ⟨hoD₀,hcD₀,hqD₀,hD₀,_,hoG₀,hG₀,hMO₀,hRqG₀,_,_,hX₀,hXI₀,_,hExp₀,_,hWin₀,_⟩ := cert N
  obtain ⟨hoD₁,hcD₁,hqD₁,hD₁,_,hoG₁,hG₁,hMO₁,hRqG₁,_,_,hX₁,hXI₁,_,hExp₁,_,hWin₁,_⟩ := cert (N+1)
  obtain ⟨U₀,V₀,t,u,hq₀,hU₀,hV₀,hi₀,hj₀⟩ := hWin₀
  obtain ⟨U₁,V₁,t',u',hq₁,hU₁,hV₁,hi₁,hj₁⟩ := hWin₁
  let Ubase := U₀ ∩ U₁
  let Mbase := h5PhaseOver G₀ ∩ h5PhaseOver G₁
  have hUa : IsOpen Ubase ∧ f1IsConic Ubase :=
    ⟨hi₀.1.inter hi₁.1, fun v hv scale hscale => ⟨hi₀.2.1 v hv.1 scale hscale,hi₁.2.1 v hv.2 scale hscale⟩⟩
  have hG₀a := hGood.1 G₀ hoG₀
  have hG₁a := hGood.1 G₁ hoG₁
  have hMa : IsOpen Mbase ∧ f1IsConic Mbase :=
    ⟨hG₀a.1.inter hG₁a.1,fun v hv scale hscale => ⟨hG₀a.2 v hv.1 scale hscale,hG₁a.2 v hv.2 scale hscale⟩⟩
  have hUb : Ubase ⊆ O i j := fun v hv => hD₀ (hU₀ hv.1)
  have hMb : Mbase ⊆ O j i := fun v hv => hMO₀ hv.1
  have hMs : Mbase ⊆ h5PhaseOver ((E.stage (N+1) p).overlap j i) :=
    fun v hv => ⟨hv.2.1,hG₁ hv.2.2⟩
  have hActs := hLog P a E F Bn X N p (L N) (L (N+1)) (Aphys N) (Aphys (N+1))
    (S N) (S (N+1)) (Y N) (Y (N+1)) hFR hFull hExt hp
    (hWit N) (hWit (N+1)) (hActual N) (hActual (N+1)) (hPhysical N) i j hDir
  let zv := k5Transition i j z
  let Ti := fun (n : ℕ) (i : K5Chart) (u : ℂ × F1PhasePt) => Φ n i u.1 u.2
  let Ii := fun (n : ℕ) (i : K5Chart) z (u : ℂ × F1PhasePt) => Ψ n i z u.1 u.2
  have reduceWindow {n i z t} {B D : Set F1PhasePt} (ho : IsOpen D) (hc : f1IsConic D)
      (h : D ⊆ B)
      (ha : IsOpen B ∧ f1IsConic B ∧ 0 < t ∧
        (∀ a ∈ ball (0 : ℂ) t, ∀ v ∈ B, Ii n i z (a,Ti n i (a,v)) = v ∧
          Ti n i (a,Ii n i z (a,v)) = v) ∧
        (∀ v ∈ B, Ti n i (0,v) = v ∧ Ii n i z (0,v) = v) ∧
        AnalyticOnNhd ℂ (Ti n i) (ball (0 : ℂ) t ×ˢ B) ∧
        AnalyticOnNhd ℂ (Ii n i z) (ball (0 : ℂ) t ×ˢ B) ∧ f1JetIsUnitary n n B (V n i z) ∧
        ∃ K : F1JetSym n, (∀ k ≤ n, f1ZIsAnalytic 1 B (f1JetCoeff n k K)) ∧
          f1JetInIdeal n B K ∧ f1JetEqOn n B (f1JetExp n K) (V n i z)) :
      0 < t ∧ AnalyticOnNhd ℂ (Ti n i) (ball (0 : ℂ) t ×ˢ D) ∧
        AnalyticOnNhd ℂ (Ii n i z) (ball (0 : ℂ) t ×ˢ D) ∧
        (∀ a ∈ ball (0 : ℂ) t, ∀ w ∈ D, Ii n i z (a,Ti n i (a,w)) = w) ∧
        (∀ w ∈ D, Ti n i (0,w) = w ∧ Ii n i z (0,w) = w) ∧
        ∃ K : F1JetSym n, (∀ k ≤ n, f1ZIsAnalytic 1 D (f1JetCoeff n k K)) ∧
          f1JetInIdeal n D K ∧ f1JetEqOn n D (f1JetExp n K) (V n i z) := by
    obtain ⟨_,_,ht,hInv,hZero,hF,hI,_,K,hKa,hKi,hKe⟩ := ha
    exact ⟨ht,fun v hv => hF v ⟨hv.1,h hv.2⟩,fun v hv => hI v ⟨hv.1,h hv.2⟩,
      fun a ha w hw => (hInv a ha w (h hw)).1,fun w hw => hZero w (h hw),K,
      fun k hk => selectedTriple_analytic_mono ho hc h (hKa k hk),
      fun e w hw => hKi e w (h hw),fun d w hw => hKe d w (h hw)⟩
  obtain ⟨U,M,hoU,hcU,hqU,hUU,hoM,hcM,hRqM,hMM,hMap,hBack,hLocal,hLocal',hX,hXr⟩ :=
    hActs q Ubase Mbase hUa.1 hUa.2 hMa.1 hMa.2 (hUb.trans (hOdata i j).2.2) hMs
      ⟨hq₀,hq₁⟩ ⟨hRqG₀,hRqG₁⟩ (hqz.symm ▸ hz.1) (hRqz.symm ▸ hz'.1)
      (fun v hv hRv => roundTrip i j v (hUb hv) (hMb hRv))
      (fun v hv hRv => roundTrip j i v (hMb hv) (hUb hRv))
      (Ii N i z) (Ii (N+1) i z) (Ii N j zv) (Ii (N+1) j zv) t t' u u'
      (reduceWindow hUa.1 hUa.2 (fun _ hv => hv.1) hi₀)
      (reduceWindow hUa.1 hUa.2 (fun _ hv => hv.2) hi₁)
      (reduceWindow hMa.1 hMa.2 (fun _ hv => hV₀ hv.1) hj₀)
      (reduceWindow hMa.1 hMa.2 (fun _ hv => hV₁ hv.2) hj₁)
      X₀ X₁
      (fun k hk => selectedTriple_analytic_mono hUa.1 hUa.2 (fun _ hv => hU₀ hv.1) (hX₀ k hk))
      (fun e v hv => hXI₀ e v (hU₀ hv.1))
      (fun k hk => selectedTriple_analytic_mono hUa.1 hUa.2 (fun _ hv => hU₁ hv.2) (hX₁ k hk))
      (fun e v hv => hXI₁ e v (hU₁ hv.2))
      (fun e v hv => hExp₀ e v (hU₀ hv.1))
      (fun e v hv => hExp₁ e v (hU₁ hv.2))
  have hUlo : U ⊆ D₀ := fun _ hv => hU₀ (hUU hv).1
  have hUhi : U ⊆ D₁ := fun _ hv => hU₁ (hUU hv).2
  have hUO : U ⊆ O_par i j := hUU.trans (hUb.trans (hDom i j).2.2.2.2.2)
  have hMO : M ⊆ O_par j i := hMM.trans (hMb.trans (hDom j i).2.2.2.2.2)
  have hAA₀ (k) (hk : k ≤ N) := selectedTriple_analytic_mono hoU hcU hUlo (hX₀ k hk)
  have hAA₁ (k) (hk : k ≤ N+1) := selectedTriple_analytic_mono hoU hcU hUhi (hX₁ k hk)
  have hII₀ : f1JetInIdeal N U X₀ := fun e v hv => hXI₀ e v (hUlo hv)
  have hII₁ : f1JetInIdeal (N+1) U X₁ := fun e v hv => hXI₁ e v (hUhi hv)
  have hExtOrd {n : ℕ} {X : F1JetSym n}
      (hA : ∀ k ≤ n, f1ZIsAnalytic 1 U (f1JetCoeff n k X)) (hI : f1JetInIdeal n U X) :
      (∀ k ≤ n, f1ZIsAnalytic 1 M (f1JetCoeff n k (f1JetExtend n (r j i) X))) ∧
      f1JetInIdeal n M (f1JetExtend n (r j i) X) := by
    have he (k : ℕ) (hk : k ≤ n) :
        f1JetCoeff n k (f1JetExtend n (r j i) X) = r j i (f1JetCoeff n k X) := by
      ext d y p
      exact s7JetCoeff_ofCoeffs n k hk _ d y p
    refine ⟨fun k hk => ?_,fun d v hv => ?_⟩
    · rw [he k hk]
      exact (hLocal'.2.2.2.2.1 1 _ (hA k hk)).1
    · rw [he 0 (Nat.zero_le _)]
      have hz : f1ZSmul 0 f1ZZero = f1ZZero := by ext d y p; simp [f1ZSmul,f1ZZero]
      have hz' := hLocal'.2.2.2.1 0 f1ZZero d v hv
      rw [hz] at hz'
      exact (hLocal'.1 (f1JetCoeff n 0 X) f1ZZero (fun e w hw => hI e w hw) d v hv).trans (by simpa only [f1ZSmul,zero_mul] using hz')
  have hR₀ := hExtOrd hAA₀ hII₀
  have hR₁ := hExtOrd hAA₁ hII₁
  have hRneg₀ := negative_order hF1 hR₀.1 hR₀.2
  have hRneg₁ := negative_order hF1 hR₁.1 hR₁.2
  have gen (i j : K5Chart) (D : Set F1PhasePt) (ho : IsOpen D) (hc : f1IsConic D)
      (hD : D ⊆ O_par i j) : ∀ k, f1ZIsAnalytic 1 D (b i j k) := by
    have hμA : AnalyticOnNhd ℂ (fun a : ℂ => (a,μ)) (ball (0 : ℂ) Rs) :=
      fun a _ => analyticAt_id.prod analyticAt_const
    have hGen := s6Family_restrict
      (s6Family_comp (hBA i j).1 isOpen_ball hμA (fun _ ha => ⟨ha,hμ⟩))
      isOpen_ball Subset.rfl ho hc hD
    exact fun k => ((hFU.1 N Rs D (fun a => B_an i j a μ) hRs0
      (hD.trans (hDom i j).2.2.1) hGen
      (fun s hs d q hq => (hBA i j).2 s hs μ hμ d q (hD hq))).1 k).1
  have hDG (n : ℕ) (i : K5Chart) (z : P9Pt) (D : Set F1PhasePt)
      (ho : IsOpen D) (hc : f1IsConic D) (hV : f1JetIsUnitary n n D (V n i z)) :
      Diagonal n i z D := by
    exact hDiagonal n D i (V n i z) isFwd
      (fun i j s => B_fwd i j s μ) (fun i j s => Φ_rel i j s μ) (fun i j s => Ψ_rel i j s μ) ho hc hV
  have restrictUnitary {n : ℕ} {D₁ D₂ : Set F1PhasePt} {V : F1JetSym n}
      (h : D₁ ⊆ D₂) (hV : f1JetIsUnitary n n D₂ V) : f1JetIsUnitary n n D₁ V :=
    ⟨fun d v hv => hV.1 d v (h hv),fun d v hv => hV.2 d v (h hv)⟩
  have hu₀ := restrictUnitary (show U ⊆ U₀ from fun _ h => (hUU h).1) hi₀.2.2.2.2.2.2.2.1
  have hu₁ := restrictUnitary (show U ⊆ U₁ from fun _ h => (hUU h).2) hi₁.2.2.2.2.2.2.2.1
  have hm₀ := restrictUnitary (show M ⊆ V₀ from fun _ h => hV₀ (hMM h).1) hj₀.2.2.2.2.2.2.2.1
  have hm₁ := restrictUnitary (show M ⊆ V₁ from fun _ h => hV₁ (hMM h).2) hj₁.2.2.2.2.2.2.2.1
  have hAneg₀ := negative_order hF1 hAA₀ hII₀
  have hAneg₁ := negative_order hF1 hAA₁ hII₁
  have hWindow₀ : AdmitsEdge N i j z U M :=
    ⟨U₀,V₀,t,u,(fun _ hv => (hUU hv).1), (fun _ hv => hV₀ (hMM hv).1),
      ⟨hi₀.1,hi₀.2.1,hi₀.2.2.1,hi₀.2.2.2.1,hi₀.2.2.2.2.1,hi₀.2.2.2.2.2.1,hi₀.2.2.2.2.2.2.1⟩,
      hj₀.1,hj₀.2.1,hj₀.2.2.1,hj₀.2.2.2.1,hj₀.2.2.2.2.1,hj₀.2.2.2.2.2.1,hj₀.2.2.2.2.2.2.1⟩
  have hWindow₁ : AdmitsEdge (N+1) i j z U M :=
    ⟨U₁,V₁,t',u',(fun _ hv => (hUU hv).2), (fun _ hv => hV₁ (hMM hv).2),
      ⟨hi₁.1,hi₁.2.1,hi₁.2.2.1,hi₁.2.2.2.1,hi₁.2.2.2.2.1,hi₁.2.2.2.2.2.1,hi₁.2.2.2.2.2.2.1⟩,
      hj₁.1,hj₁.2.1,hj₁.2.2.1,hj₁.2.2.2.1,hj₁.2.2.2.2.1,hj₁.2.2.2.2.2.1,hj₁.2.2.2.2.2.2.1⟩
  refine ⟨U,M,hoU,hcU,hqU,hoM,hcM,hRqM,hUO.trans (hDom i j).2.2.1,
    hMO.trans (hDom j i).2.2.1,hMap,hBack,
    fun e v hv => hExp₀ e v (hUlo hv),fun e v hv => hExp₁ e v (hUhi hv),
    hAA₀,hII₀,hAA₁,hII₁,hWindow₀,hWindow₁,
    hDG N i z U hoU hcU hu₀,hDG (N+1) i z U hoU hcU hu₁,
    hDG N j zv M hoM hcM hm₀,hDG (N+1) j zv M hoM hcM hm₁,hX,hXr,?_,?_⟩
  · exact (hTr N U (b i j) (b i j) (f1JetNeg N X₀) (f1JetNeg (N+1) X₁) hoU hcU
      (gen i j U hoU hcU hUO) (fun _ _ _ _ _ => rfl)
      hAneg₀.1 hAneg₀.2 hAneg₁.1 hAneg₁.2
      (fun d v hv => by rw [hBCH.2.2.2.2.1]; exact congrArg Neg.neg (hX d v hv))).2
  · have hNeg₀ := negative_order hF1 hRneg₀.1 hRneg₀.2
    have hNeg₁ := negative_order hF1 hRneg₁.1 hRneg₁.2
    exact (hTr N M (b j i) (b j i) (f1JetNeg N Xr₀) (f1JetNeg (N+1) Xr₁) hoM hcM
      (gen j i M hoM hcM hMO) (fun _ _ _ _ _ => rfl)
      hNeg₀.1 hNeg₀.2 hNeg₁.1 hNeg₁.2
      (fun d v hv => by rw [hBCH.2.2.2.2.1]; exact congrArg Neg.neg (hXr d v hv))).2

end ProjectiveTwistorEinsteinGerms.Cards

end
