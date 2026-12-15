module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_shared_actual_f7_anchored_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_f7_anchored_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_repeated_f7_exact_triple_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_single_vertex_f7_diagonal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1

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

private theorem fixedRoundTrip (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hz : f1PhaseToContact q ∈ k5Overlap i j) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    S (R q) = q := by
  intro R S
  let z := f1PhaseToContact q
  let z' := k5Transition i j z
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz
  have hMult := (hFlat.2.2.1 i j i z hz hOv).2.2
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
    rfl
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
    change f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
    ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
  rw [hY,hT,hC,hPt,hId]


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

private theorem oppositePreimage (hGood : T_9_7_flat_phase_good_sector_v1) (a b : K5Chart) (P Q : Set F1PhasePt)
    (hoP : IsOpen P) (hoQ : IsOpen Q) (hcP : f1IsConic P) (hcQ : f1IsConic Q)
    (hP : P ⊆ f1ConicSector) (hQ : Q ⊆ f1ConicSector) :
    let F := f1ContactSymplect (k5Transition a b) (k5Multiplier a b)
    IsOpen (P ∩ F ⁻¹' Q) ∧ f1IsConic (P ∩ F ⁻¹' Q) := by
  intro F
  refine ⟨?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    have hC := (hGood.2.2 a b v (hP hv.1) (hQ hv.2)).2
    have hHere : ∀ᶠ w in 𝓝 v, w ∈ P := hoP.mem_nhds hv.1
    exact hHere.and (hC.eventually (hoQ.mem_nhds hv.2))
  · intro v hv c hc
    refine ⟨hcP _ hv.1 c hc,?_⟩
    change F (v.1,c • v.2) ∈ Q
    rw [show F (v.1,c • v.2) = ((F v).1,c • (F v).2) from hGood.2.1 a b v c hc]
    exact hcQ _ hv.2 c hc

private theorem clockCoeffOfCoeffs (hBasic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (b : ℕ → F1ZSym) :
    f1JetCoeff N r (f1JetOfCoeffs N b) = b r := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial N)
  change c (∑ k ∈ Finset.range (N+1), b k d y p • parameter N ^ k) = _
  rw [map_sum c]
  rw [Finset.sum_eq_single r]
  · change jetCoeff N (b r d y p • parameter N ^ r) r = b r d y p
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 r r hr, ite_eq_left rfl]
    simp
  · intro k hk hkr
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    change jetCoeff N (b k d y p • parameter N ^ k) r = 0
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 k r hkN,
      ite_eq_right (Ne.symm hkr), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim


private theorem vertexOfCoeffs (N : ℕ) (P : F1JetSym N) :
    f1JetOfCoeffs N (fun k => f1JetCoeff N k P) = P := by
  ext d y p
  unfold f1JetOfCoeffs f1JetCoeff
  have hdeg : (coefficientPolynomial N (P d y p)).natDegree < N + 1 := by
    by_cases hz : coefficientPolynomial N (P d y p) = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt N _)
  have hsum : coefficientPolynomial N (P d y p) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((coefficientPolynomial N (P d y p)).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N (P d y p)) (N + 1) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs => rw [← coefficientPolynomial_represents N (P d y p), hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Algebra.smul_def]
  rfl

private theorem s1JetEqOn_iff_coeff (N : ℕ) {U : Set F1PhasePt} {P Q : F1JetSym N} :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq
    unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    rw [← vertexOfCoeffs N P, ← vertexOfCoeffs N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) d q hq]


private theorem vertexAdjoint_congr (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {m : ℤ}
    {P Q : F1JetSym N} (h : f1JetEqOn N U P Q) :
    f1JetEqOn N U (f1JetAdjoint N m P) (f1JetAdjoint N m Q) := by
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc m
  refine (s1JetEqOn_iff_coeff N).2 fun k hk => ?_
  unfold f1JetAdjoint
  rw [clockCoeffOfCoeffs hBasic N k hk,clockCoeffOfCoeffs hBasic N k hk]
  exact hAdj _ _ ((s1JetEqOn_iff_coeff N).1 h k hk)


private theorem liftEdgeEquality (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {D V : Set F1PhasePt}
    {r : F1ZSym → F1ZSym} {R : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (ho : IsOpen D) (hR : f1IsLocalOpMap V D r R)
    (X : F1JetSym N) {P Q : F1JetSym N} (hPQ : f1JetEqOn N V P Q) :
    f1JetEqOn N D (f1FiniteOverlapMap N r X 0 P) (f1FiniteOverlapMap N r X 0 Q) := by
  have hExt := (hBCH.2.2.2.1 N V D r R hR).1 P Q hPQ
  have refl (A : F1JetSym N) : f1JetEqOn N D A A := fun _ _ _ => rfl
  exact hBCH.1.1 N D ho (N+0) N _ _ _ _
    (hBCH.1.1 N D ho N 0 _ _ _ _ (refl (f1JetExp N X)) hExt)
    (refl (f1JetExp N (f1JetNeg N X)))

private theorem tripleCompareEq (hBCH : T_f_1_jet_bch_v1) (hF1 : T_f_1_local_model_v1)
    (hBasic : T_5_jet_coeff_basic) {N : ℕ} {D V : Set F1PhasePt}
    {r : F1ZSym → F1ZSym} {R : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (ho : IsOpen D) (hc : f1IsConic D) (hR : f1IsLocalOpMap V D r R)
    (X Cold : F1JetSym N) {Y₁ Y₂ Y₃ W₁ W₂ W₃ : F1JetSym N}
    (h₁ : f1JetEqOn N D Y₁ W₁) (h₂ : f1JetEqOn N V Y₂ W₂) (h₃ : f1JetEqOn N D Y₃ W₃) :
    f1JetEqOn N D (f4FiniteTripleChange N (f1FiniteOverlapMap N r X 0) Y₁ Y₂ Y₃ Cold)
      (f4FiniteTripleChange N (f1FiniteOverlapMap N r X 0) W₁ W₂ W₃ Cold) := by
  have refl : f1JetEqOn N D Cold Cold := fun _ _ _ => rfl
  have hh := liftEdgeEquality hBCH ho hR X h₂
  exact hBCH.1.1 N D ho 0 0 _ _ _ _
    (hBCH.1.1 N D ho 0 0 _ _ _ _ (hBCH.1.1 N D ho 0 0 _ _ _ _ h₁ hh) refl)
    (vertexAdjoint_congr hF1 hBasic ho hc h₃)

set_option maxHeartbeats 7200000 in
theorem S_9_7_shared_actual_f7_anchored_v1_v1
    (hAnchor : T_9_7_actual_f7_anchored_units_v1)
    (hDistinct : T_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2)
    (hRepeated : T_9_7_actual_repeated_f7_exact_triple_v2)
    (hDiagonal : T_9_7_actual_single_vertex_f7_diagonal_v1)
    (hCore : T_9_7_compact_model_chart_core_v1) (hFlat : T_5_flat_charts_cocycle)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic) (hJE : T_f_7_jet_equiv_v1) :
    T_9_7_shared_actual_f7_anchored_v1 := by
  intro k P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc p L Aphys S Y Z c
    ha hP hW hJ hRep hOn hFR₀ hFR hShrink hNear hFull hBn hSame hpRet hWit hActual hGraph hDensity
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd φ_an B_an μ b
    Comp Φ Here Vtx WithWindow From
  have hStored := hSame
  obtain ⟨X,_,hRetB,hExt,_⟩ := hStored
  obtain ⟨Wtab,hDiagW,hTr,hGlue⟩ := hAnchor P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y
    ha hP hW hJ hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt (hRetB hpRet) hpRet hWit
    hActual hGraph hDensity Rs Re hRs hRe hRT isFwd hOrient hDiag
  refine ⟨Wtab,hDiagW,hTr,hGlue,?_⟩
  intro C_an Affine Retains Repeated
  let Ψ := fun n (I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt) i z ε =>
    f1ContactSymplect (fun w => I i z (ε,w)) (fun w => (c n i ε (I i z (ε,w)))⁻¹)
  let Admits := fun n (I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt) i z (D : Set F1PhasePt) (s : ℝ) =>
    IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
      (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
        Ψ n I i z a (Φ n i a v) = v ∧ Φ n i a (Ψ n I i z a v) = v) ∧
      (∀ v ∈ D, Φ n i 0 v = v ∧ Ψ n I i z 0 v = v) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ n i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ n I i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
  let Windows := fun n I i j z (U : Set F1PhasePt) =>
    ∃ (D₁ D₂ : Set F1PhasePt) (s₁ s₂ : ℝ),
      U ⊆ D₁ ∧ MapsTo (A₀ i j) U D₂ ∧
      Admits n I i z D₁ s₁ ∧ Admits n I j (k5Transition i j z) D₂ s₂
  let Unit := fun n I i j z => f1JetProd n n n (Vtx n (Φ n i) (Ψ n I i z))
    (f1JetExtend n (r i j) (f1JetProd n n n
          (f1JetExp n (f1JetNeg n (f1JetSkewOfLog n ((E.stage n p).logCoeff i j))))
          (f1JetAdjoint n n (Vtx n (Φ n j) (Ψ n I j (k5Transition i j z))))))
  let ComesFrom := fun n I i j z (q : F1PhasePt) (U : Set F1PhasePt) (B : F1JetSym n) =>
    (P.independent i j ∧ f1JetEqOn n U (f1JetExp n B) (Unit n I i j z) ∧ Windows n I i j z U) ∨
    (P.independent j i ∧ ∃ (D : Set F1PhasePt) (X : F1JetSym n),
      IsOpen D ∧ f1IsConic D ∧ A₀ i j q ∈ D ∧
      B = f1JetNeg n (f1JetExtend n (r i j) X) ∧
      f1JetEqOn n D (f1JetExp n X) (Unit n I j i (k5Transition i j z)) ∧
      (∀ k ≤ n, f1ZIsAnalytic 1 D (f1JetCoeff n k X)) ∧ f1JetInIdeal n D X ∧
      Windows n I j i (k5Transition i j z) D)
  have toHere {n I i z D s} (h : Admits n I i z D s) : Here (Φ n i) (Ψ n I i z) D s := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro v hv
    refine ⟨(h.2.2.2.2.1 v hv).2,?_⟩
    have hA := h.2.2.2.2.2.2 (0,v) ⟨mem_ball_self h.2.2.1,hv⟩
    have hB : AnalyticAt ℂ (fun a : ℂ => (a,v)) 0 := analyticAt_id.prod analyticAt_const
    exact (hA.comp (f := fun a : ℂ => (a,v)) hB).continuousAt
  have mkWindow {n I i j z U B} (hWin : Windows n I i j z U)
      (hExp : f1JetEqOn n U (f1JetExp n B) (Unit n I i j z)) : WithWindow n i j U B := by
    obtain ⟨Di,Dj,ti,tj,hDi,hDj,hAi,hAj⟩ := hWin
    exact ⟨Di,Dj,ti,tj,Ψ n I i z,Ψ n I j (k5Transition i j z),hDi,hDj,toHere hAi,toHere hAj,hExp⟩
  have fromLocal {n I i j z q U B}
      (hB : ∀ k ≤ n, f1ZIsAnalytic 1 U (f1JetCoeff n k B))
      (hBI : f1JetInIdeal n U B) (hC : ComesFrom n I i j z q U B) : From n i j q U B := by
    rcases hC with ⟨hd,hE,hWin⟩ | ⟨hd,D,B',ho,hc,hq,hE,hE',hBA,hBI',hWin⟩
    · exact Or.inl ⟨hd,hB,hBI,mkWindow hWin hE⟩
    · exact Or.inr ⟨hd,D,B',ho,hc,hq,hE,hBA,hBI',mkWindow hWin hE'⟩
  have refOn (i j : K5Chart) (D V : Set F1PhasePt) (hoD : IsOpen D) (hcD : f1IsConic D)
      (hoV : IsOpen V) (hcV : f1IsConic V) (hD : D ⊆ f1ConicSector) (hV : V ⊆ f1ConicSector)
      (hMap : MapsTo (A₀ i j) D V) :
      f1IsLocalOpMap V D (r i j) (fun f q => f (h5TrialRefPhase i j q)) := by
    have hK (q : F1PhasePt) (hq : q ∈ D) :=
      (hGood.2.2 i j q (hD hq) (hV (hMap hq))).1
    exact (hRef.2.1 i j V D hoV hoD hcV hcD hV
      (fun q hq => by rw [hReference i j q (hD hq) (hK q hq)]; exact hMap hq)
      (fun q hq hn => (hK q hq).1 hn)).1
  have diagRef (i : K5Chart) (D : Set F1PhasePt) (hoD : IsOpen D) (hcD : f1IsConic D)
      (hD : D ⊆ f1ConicSector) :
      f1IsLocalOpMap D D (r i i) (fun f q => f (h5TrialRefPhase i i q)) :=
    (hRef.2.1 i i D D hoD hoD hcD hcD hD
      (fun v hv => by simpa [h5TrialRefPhase] using hv)
      (fun _ _ hn => (hn rfl).elim)).1
  have keeps {n : ℕ} {D V : Set F1PhasePt} {W₀ W₁ : F1JetSym n}
      (hoD : IsOpen D) (hcD : f1IsConic D) (hsub : D ⊆ V)
      (hA : ∀ k ≤ n, f1ZIsAnalytic 0 V (f1JetCoeff n k W₀))
      (hN : f1JetIsNormalizedUnit n V W₀) (hU : f1JetIsUnitary n 0 V W₀)
      (hEq : f1JetEqOn n D W₁ W₀) : Retains n D W₁ := by
    have hAna (k : ℕ) (hk : k ≤ n) : f1ZIsAnalytic 0 D (f1JetCoeff n k W₁) :=
      hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 D 0 _ _
        (selectedTriple_analytic_mono hoD hcD hsub (hA k hk))
        (fun d q hq => congrArg (fun v : JetAlgebra n => (coefficientPolynomial n v).coeff k) ((hEq d q hq).symm))
    have hNorm : f1JetIsNormalizedUnit n D W₁ :=
      ⟨fun d hd q hq => (hEq d q hq).trans (hN.1 d hd q (hsub hq)),
        fun q hq => (hEq 0 q hq).trans (hN.2 q (hsub hq))⟩
    have hAd := vertexAdjoint_congr hF1 hBasic hoD hcD (m := 0) hEq
    have hUni : f1JetIsUnitary n 0 D W₁ :=
      ⟨fun d q hq => (hBCH.1.1 n D hoD 0 0 _ _ _ _ hAd hEq d q hq).trans (hU.1 d q (hsub hq)),
        fun d q hq => (hBCH.1.1 n D hoD 0 0 _ _ _ _ hEq hAd d q hq).trans (hU.2 d q (hsub hq))⟩
    exact ⟨hNorm,hUni,hAna,(hJE.2.1 n D W₁ hoD hcD hAna hNorm hUni).2⟩
  have affineRestrict {i j D V} (h : D ⊆ V) (ho : IsOpen D) (hc : f1IsConic D)
      (hA : Affine i j V) : Affine i j D := by
    intro s hs Y c b Hg
    obtain ⟨hAn,hCls,hLog,hEq⟩ := hA s hs
    exact ⟨selectedTriple_analytic_mono ho hc h hAn,⟨fun d hd q hq => hCls.1 d hd q (h hq),fun q hq => hCls.2 q (h hq)⟩,
      fun q hq => hLog (h hq),fun q hq => hEq q (h hq)⟩
  have restrictFrom {n i j q U U' B} (ho : IsOpen U') (hc : f1IsConic U')
      (hU : U' ⊆ U) (h : From n i j q U B) : From n i j q U' B := by
    rcases h with ⟨hd,hA,hI,Di,Dj,ti,tj,Ψi,Ψj,hDi,hDj,hAi,hAj,hExp⟩ | h
    · exact Or.inl ⟨hd,fun k hk => selectedTriple_analytic_mono ho hc hU (hA k hk),
        (fun d q hq => hI d q (hU hq)),Di,Dj,ti,tj,Ψi,Ψj,hU.trans hDi,
        (fun _ hq => hDj (hU hq)),hAi,hAj,fun d q hq => hExp d q (hU hq)⟩
    · exact Or.inr h
  have hSector : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
    have h := hGood.1 (Set.univ : Set P9Pt) isOpen_univ
    have he : {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} = f1ConicSector := by
      ext q
      simp
    change IsOpen {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} ∧
      f1IsConic {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} at h
    rwa [he] at h
  have transferRepeat (n : ℕ) (D V M : Set F1PhasePt) (M₀ : (F1PhasePt → ℂ) → F1PhasePt → ℂ) (i j l : K5Chart)
      (X₁ X₂ X₃ Y₁ Y₂ Y₃ W₁ W₂ W₃ : F1JetSym n)
      (hoD : IsOpen D) (hcD : f1IsConic D) (hD : D ⊆ V)
      (hLoc : f1IsLocalOpMap M D (r i j) M₀)
      (h₁ : f1JetEqOn n D Y₁ W₁) (h₂ : f1JetEqOn n M Y₂ W₂) (h₃ : f1JetEqOn n D Y₃ W₃)
      (hEq : Repeated n V i j l X₁ X₂ X₃ Y₁ Y₂ Y₃) :
      Repeated n D i j l X₁ X₂ X₃ W₁ W₂ W₃ := by
    have hC := tripleCompareEq hBCH hF1 hBasic hoD hcD hLoc X₁
      (f1FiniteTripleUnit n (r i j) X₁ X₂ X₃) h₁ h₂ h₃
    exact ⟨fun d q hq => hEq.1 d q (hD hq),fun d q hq => hEq.2.1 d q (hD hq),
      fun d q hq => (hEq.2.2 d q (hD hq)).trans (hC d q hq)⟩
  refine ⟨?_,?_,?_⟩
  · intro n i j l z hij hjl hil hzj hzl q hq hqz qj zj
    obtain ⟨I,hI⟩ := hDistinct P a E F W J Bn ℓ ℓMax K Cc n p (L n) (Aphys n) (S n) (Y n)
      ha hP hW hJ hFR hFull hpRet hBn hSame (hWit n) (hActual n)
      Rs Re hRs hRe hRT isFwd hOrient hDiag
    obtain ⟨U₀,M₀,T,V₁,V₂,V₃,X₁,X₂,X₃,hoU₀,hcU₀,hqU₀,hoM₀,hcM₀,hqM₀,
      _,_,_,_,_,_,_,hOrig₁,hOrig₂,hOrig₃,hXA₁,hXI₁,hXA₂,hXI₂,hXA₃,hXI₃,_,_,
      hColdN,hColdU,hN₁,hU₁,hN₂,hU₂,hN₃,hU₃,hA₁,hA₂,hA₃,_,_,hAff,_,hExact,_,_,_⟩ :=
      hI i j l z hij hjl hil hzj hzl q hq hqz
    have hF₁ : From n i j q U₀ X₁ := fromLocal (I := I) (z := z) hXA₁ hXI₁ hOrig₁
    have hF₂ : From n j l qj M₀ X₂ := fromLocal (I := I) (z := zj) hXA₂ hXI₂ hOrig₂
    have hF₃ : From n i l q U₀ X₃ := fromLocal (I := I) (z := z) hXA₃ hXI₃ hOrig₃
    obtain ⟨_,hqj,hqjz,_⟩ := fixedOppositeRay hFlat i j hzj hq hqz
    let chart := fun b : Bool => if b then l else j
    have hCore' := (hCore.2 Bool i chart).2 z ⟨hzj.1,fun b => by cases b <;> assumption⟩
    have hJL : CompactModelSkyOverlap j l zj := (hCore' false true).1
    obtain ⟨D₁,hoD₁,hcD₁,hqD₁,hD₁,hE₁⟩ :=
      hGlue n i j z q hij hzj hq hqz U₀ X₁ hoU₀ hcU₀ hqU₀ hF₁
    obtain ⟨D₂,hoD₂,hcD₂,hqD₂,hD₂,hE₂⟩ :=
      hGlue n j l zj qj hjl hJL hqj hqjz M₀ X₂ hoM₀ hcM₀ hqM₀ hF₂
    obtain ⟨D₃,hoD₃,hcD₃,hqD₃,hD₃,hE₃⟩ :=
      hGlue n i l z q hil hzl hq hqz U₀ X₃ hoU₀ hcU₀ hqU₀ hF₃
    let Seed := (D₁ ∩ D₃) ∩ f1ConicSector
    let M := D₂ ∩ f1ConicSector
    let U := Seed ∩ (A₀ i j) ⁻¹' M
    have hS₀ : IsOpen Seed ∧ f1IsConic Seed :=
      ⟨(hoD₁.inter hoD₃).inter hSector.1,fun v hv t ht =>
        ⟨⟨hcD₁ v hv.1.1 t ht,hcD₃ v hv.1.2 t ht⟩,hSector.2 v hv.2 t ht⟩⟩
    have hM : IsOpen M ∧ f1IsConic M :=
      ⟨hoD₂.inter hSector.1,fun v hv t ht => ⟨hcD₂ v hv.1 t ht,hSector.2 v hv.2 t ht⟩⟩
    have hU : IsOpen U ∧ f1IsConic U :=
      oppositePreimage hGood i j Seed M hS₀.1 hM.1 hS₀.2 hM.2 (fun _ hv => hv.2) (fun _ hv => hv.2)
    have hUU : U ⊆ U₀ := fun _ hv => hD₁ hv.1.1.1
    have hMM : M ⊆ M₀ := fun _ hv => hD₂ hv.1
    have hqU : q ∈ U := ⟨⟨⟨hqD₁,hqD₃⟩,hq⟩,hqD₂,hqj⟩
    have hLoc := refOn i j U M hU.1 hU.2 hM.1 hM.2 (fun _ hv => hv.1.2) (fun _ hv => hv.2)
      (fun _ hv => hv.2)
    have eq₁ : f1JetEqOn n U (Wtab n i j z q) (Comp n i j X₁) := fun d v hv => hE₁ d v hv.1.1.1
    have eq₂ : f1JetEqOn n M (Wtab n j l zj qj) (Comp n j l X₂) := fun d v hv => hE₂ d v hv.1
    have eq₃ : f1JetEqOn n U (Wtab n i l z q) (Comp n i l X₃) := fun d v hv => hE₃ d v hv.1.1.2
    have hColdN' : f1JetIsNormalizedUnit n U (f1FiniteTripleUnit n (r i j) X₁ X₂ X₃) :=
      ⟨fun d hd q hq => hColdN.1 d hd q (hUU hq),fun q hq => hColdN.2 q (hUU hq)⟩
    have hColdU' : f1JetIsUnitary n 0 U (f1FiniteTripleUnit n (r i j) X₁ X₂ X₃) :=
      ⟨fun d q hq => hColdU.1 d q (hUU hq),fun d q hq => hColdU.2 d q (hUU hq)⟩
    have hChange := tripleCompareEq hBCH hF1 hBasic hU.1 hU.2 hLoc X₁
      (f1FiniteTripleUnit n (r i j) X₁ X₂ X₃) eq₁ eq₂ eq₃
    exact ⟨U,M,X₁,X₂,X₃,hU.1,hU.2,hqU,hM.1,hM.2,⟨hqD₂,hqj⟩,(fun _ hv => hv.2),
      restrictFrom hU.1 hU.2 hUU hF₁,restrictFrom hM.1 hM.2 hMM hF₂,restrictFrom hU.1 hU.2 hUU hF₃,
      hColdN',hColdU',keeps hU.1 hU.2 hUU hA₁ hN₁ hU₁ eq₁,keeps hM.1 hM.2 hMM hA₂ hN₂ hU₂ eq₂,
      keeps hU.1 hU.2 hUU hA₃ hN₃ hU₃ eq₃,
      affineRestrict hUU hU.1 hU.2 hAff.1,affineRestrict hMM hM.1 hM.2 hAff.2.1,
      affineRestrict hUU hU.1 hU.2 hAff.2.2,fun d v hv => (hExact d v (hUU hv)).trans ((hChange d v hv).symm)⟩
  · intro n i j z hij hInd hz q hq hqz qj zj
    obtain ⟨I,hI⟩ := hRepeated P a E F W J Bn ℓ ℓMax K Cc n p (L n) (Aphys n) (S n) (Y n)
      ha hP hW hJ hFR hFull hpRet hBn hSame (hWit n) (hActual n)
      Rs Re hRs hRe hRT isFwd hOrient hDiag
    obtain ⟨U₀,M₀,Ui,Uj,X,hoU₀,hcU₀,hqU₀,hoM₀,hcM₀,hqM₀,_,_,_,_,_,_,hMap₀,_,hExp,hXA,hXI,
      hWin,_,hWi,hWj,hN₁,hU₁,hN₂,hU₂,hA₁,hA₂,hAff,_,_,_,hC₁,hC₂,hC₃,hC₄,hC₅,hC₆,_,hInverse⟩ :=
      hI i j z hInd hz q hq hqz
    obtain ⟨Di,Dj,ti,tj,hDi,hDj,hAi,hAj⟩ := hWin
    have hWin' : WithWindow n i j U₀ X :=
      mkWindow (I := I) (z := z) ⟨Di,Dj,ti,tj,hDi,(fun _ hv => hDj (hMap₀ hv)),hAi,hAj⟩ hExp
    have hF₁ : From n i j q U₀ X := Or.inl ⟨hInd,hXA,hXI,hWin'⟩
    let Xr := f1JetNeg n (f1JetExtend n (r j i) X)
    obtain ⟨hzj,hqj,hqjz,hqRound⟩ := fixedOppositeRay hFlat i j hz hq hqz
    have hqR : A₀ j i qj = q := hqRound
    have hqUrev : A₀ j i qj ∈ U₀ := by rwa [hqR]
    have hF₂ : From n j i qj M₀ Xr :=
      Or.inr ⟨hInd,U₀,X,hoU₀,hcU₀,hqUrev,rfl,hXA,hXI,hWin'⟩
    obtain ⟨D₁,hoD₁,hcD₁,hqD₁,hD₁,hE₁⟩ :=
      hGlue n i j z q hij hz hq hqz U₀ X hoU₀ hcU₀ hqU₀ hF₁
    obtain ⟨D₂,hoD₂,hcD₂,hqD₂,hD₂,hE₂⟩ :=
      hGlue n j i zj qj hij.symm hzj hqj hqjz M₀ Xr hoM₀ hcM₀ hqM₀ hF₂
    let Ui' := D₁ ∩ f1ConicSector
    let Uj' := D₂ ∩ f1ConicSector
    let U := Ui' ∩ (A₀ i j) ⁻¹' Uj'
    let M := Uj' ∩ (A₀ j i) ⁻¹' Ui'
    have hi : IsOpen Ui' ∧ f1IsConic Ui' :=
      ⟨hoD₁.inter hSector.1,fun v hv t ht => ⟨hcD₁ v hv.1 t ht,hSector.2 v hv.2 t ht⟩⟩
    have hj : IsOpen Uj' ∧ f1IsConic Uj' :=
      ⟨hoD₂.inter hSector.1,fun v hv t ht => ⟨hcD₂ v hv.1 t ht,hSector.2 v hv.2 t ht⟩⟩
    have hU := oppositePreimage hGood i j Ui' Uj' hi.1 hj.1 hi.2 hj.2 (fun _ h => h.2) (fun _ h => h.2)
    have hM := oppositePreimage hGood j i Uj' Ui' hj.1 hi.1 hj.2 hi.2 (fun _ h => h.2) (fun _ h => h.2)
    have hqU : q ∈ U := ⟨⟨hqD₁,hq⟩,hqD₂,hqj⟩
    have hqM : qj ∈ M := by
      refine ⟨⟨hqD₂,hqj⟩,?_⟩
      change A₀ j i qj ∈ Ui'
      rw [hqR]
      exact ⟨hqD₁,hq⟩
    have hUS : U ⊆ f1ConicSector := fun _ hv => hv.1.2
    have hMS : M ⊆ f1ConicSector := fun _ hv => hv.1.2
    have hMap : MapsTo (A₀ i j) U M := by
      intro v hv
      refine ⟨hv.2,?_⟩
      change A₀ j i (A₀ i j v) ∈ Ui'
      have he := fixedRoundTrip hFlat i j (hUS hv) ((hGood.2.2 i j v (hUS hv) hv.2.2).1)
      rw [show A₀ j i (A₀ i j v) = v from he]
      exact hv.1
    have hBack : MapsTo (A₀ j i) M U := by
      intro v hv
      refine ⟨hv.2,?_⟩
      change A₀ i j (A₀ j i v) ∈ Uj'
      have he := fixedRoundTrip hFlat j i (hMS hv) ((hGood.2.2 j i v (hMS hv) hv.2.2).1)
      rw [show A₀ i j (A₀ j i v) = v from he]
      exact hv.1
    have hUU : U ⊆ U₀ := fun _ hv => hD₁ hv.1.1
    have hMM : M ⊆ M₀ := fun _ hv => hD₂ hv.1.1
    have hF := refOn i j U M hU.1 hU.2 hM.1 hM.2 hUS hMS hMap
    have hR := refOn j i M U hM.1 hM.2 hU.1 hU.2 hMS hUS hBack
    have hI' := diagRef i U hU.1 hU.2 hUS
    have hJ' := diagRef j M hM.1 hM.2 hMS
    let Zd : F1JetSym n := fun _ _ _ => 0
    have eq₁ : f1JetEqOn n U (Comp n i j X) (Wtab n i j z q) := fun d v hv => (hE₁ d v hv.1.1).symm
    have eq₂ : f1JetEqOn n M (Comp n j i Xr) (Wtab n j i zj qj) := fun d v hv => (hE₂ d v hv.1.1).symm
    have eqᵢ : f1JetEqOn n U (Comp n i i Zd) (Wtab n i i z q) := by
      rw [hDiagW n i z q]
      exact fun d v hv => hWi d v (hUU hv)
    have eqⱼ : f1JetEqOn n M (Comp n j j Zd) (Wtab n j j zj qj) := by
      rw [hDiagW n j zj qj]
      exact fun d v hv => hWj d v (hMM hv)
    have exactInv : f1JetEqOn n U (f1FiniteOverlapMap n (r i j) X 0 (Wtab n j i zj qj))
        (f1JetAdjoint n 0 (Wtab n i j z q)) := by
      have he := liftEdgeEquality hBCH hU.1 hF X eq₂
      have hA := vertexAdjoint_congr hF1 hBasic hU.1 hU.2 (m := 0) eq₁
      exact fun d q hq => ((he d q hq).symm.trans (hInverse d q (hUU hq))).trans (hA d q hq)
    exact ⟨U,M,X,hU.1,hU.2,hqU,hM.1,hM.2,hqM,hMap,hBack,
      restrictFrom hU.1 hU.2 hUU hF₁,restrictFrom hM.1 hM.2 hMM hF₂,
      keeps hU.1 hU.2 hUU hA₁ hN₁ hU₁ (fun d v hv => (eq₁ d v hv).symm),
      keeps hM.1 hM.2 hMM hA₂ hN₂ hU₂ (fun d v hv => (eq₂ d v hv).symm),
      affineRestrict hUU hU.1 hU.2 hAff.1,affineRestrict hMM hM.1 hM.2 hAff.2,
      transferRepeat n U U₀ U _ i i j Zd X X _ _ _ _ _ _ hU.1 hU.2 hUU hI' eqᵢ eq₁ eq₁ hC₁,
      transferRepeat n U U₀ M _ i j j X Zd X _ _ _ _ _ _ hU.1 hU.2 hUU hF eq₁ eqⱼ eq₁ hC₂,
      transferRepeat n U U₀ M _ i j i X Xr Zd _ _ _ _ _ _ hU.1 hU.2 hUU hF eq₁ eq₂ eqᵢ hC₃,
      transferRepeat n M M₀ M _ j j i Zd Xr Xr _ _ _ _ _ _ hM.1 hM.2 hMM hJ' eqⱼ eq₂ eq₂ hC₄,
      transferRepeat n M M₀ U _ j i i Xr Zd Xr _ _ _ _ _ _ hM.1 hM.2 hMM hR eq₂ eqᵢ eq₂ hC₅,
      transferRepeat n M M₀ U _ j i j Xr X Zd _ _ _ _ _ _ hM.1 hM.2 hMM hR eq₂ eq₁ eqⱼ hC₆,exactInv⟩
  · intro n i z hz q hq hqz
    obtain ⟨I,U₀,t,hoU₀,hcU₀,hqU₀,ht,hΦ,hΨ,hInv,hZero,hUni,hExp,hOld,hWi,hCO,hCA,hCE⟩ :=
      hDiagonal P a E F W J Bn ℓ ℓMax K Cc n p (L n) (Aphys n) (S n) (Y n)
        ha hP hW hJ hFR hFull hpRet hBn (hWit n) (hActual n) Rs Re hRs hRe hRT isFwd hOrient hDiag
        i z hz q hq hqz
    let U := U₀ ∩ f1ConicSector
    have hoU : IsOpen U := hoU₀.inter hSector.1
    have hcU : f1IsConic U := fun v hv t ht => ⟨hcU₀ v hv.1 t ht,hSector.2 v hv.2 t ht⟩
    let Zd : F1JetSym n := fun _ _ _ => 0
    have eqᵢ : f1JetEqOn n U (Comp n i i Zd) (Wtab n i i z q) := by
      rw [hDiagW n i z q]
      exact fun d v hv => hWi d v hv.1
    have hLoc := diagRef i U hoU hcU (fun _ h => h.2)
    exact ⟨I,U₀,U,t,hoU₀,hcU₀,hoU,hcU,⟨hqU₀,hq⟩,(fun _ h => h.1),
      ht,hΦ,hΨ,hInv,hZero,hUni,hExp,hOld,transferRepeat n U U₀ U _ i i i Zd Zd Zd _ _ _ _ _ _ hoU hcU (fun _ h => h.1)
        hLoc eqᵢ eqᵢ eqᵢ ⟨hCO,hCA,hCE⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
