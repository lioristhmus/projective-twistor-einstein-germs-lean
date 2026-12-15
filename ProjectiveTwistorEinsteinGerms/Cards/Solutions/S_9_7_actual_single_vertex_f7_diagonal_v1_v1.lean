module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_single_vertex_f7_diagonal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_two_actions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_triple_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_analytic_repeated_triple_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_actual_diagonal_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_amplitude_local_symbol_monoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

private theorem tripleExpZero (hBCH : T_f_1_jet_bch_v1) (N : ℕ)
    (U : Set F1PhasePt) (ho : IsOpen U) (hc : f1IsConic U) :
    f1JetEqOn N U (f1JetExp N (fun _ _ _ => 0)) (f1JetOne N) := by
  intro d q hq
  unfold f1JetExp
  rw [Finset.sum_eq_single 0]
  · simp [f1JetPow]
  · intro k _ hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hZero := hBCH.1.2.2.2.2.2.1 N U ho hc 1 (k * 1)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q hq
    change _ • f1JetProd N 1 (k * 1) (fun _ _ _ => 0)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q.1 q.2 = 0
    rw [hZero,smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim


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

private theorem s7JetEqOn_iff_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq; unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    have hpoly : coefficientPolynomial N (P d q.1 q.2) = coefficientPolynomial N (Q d q.1 q.2) := by
      ext k
      by_cases hk : k ≤ N
      · exact h k hk d q hq
      · have hdegP : (coefficientPolynomial N (P d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (P d q.1 q.2)
          by_cases hz : coefficientPolynomial N (P d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        have hdegQ : (coefficientPolynomial N (Q d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (Q d q.1 q.2)
          by_cases hz : coefficientPolynomial N (Q d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← coefficientPolynomial_represents N (P d q.1 q.2),
      ← coefficientPolynomial_represents N (Q d q.1 q.2), hpoly]

set_option maxHeartbeats 2400000 in
theorem S_9_7_actual_single_vertex_f7_diagonal_v1_v1
    (hVertex : T_9_7_selected_finite_vertex_two_actions_v1)
    (hData : T_9_7_stored_oriented_analytic_triple_parents_v1)
    (hRepeat : T_9_7_f7_analytic_repeated_triple_jets_v1)
    (hDiagonal : T_9_7_f7_actual_diagonal_comparison_v1)
    (hMon : T_9_7_finite_amplitude_local_symbol_monoid_v1)
    (hBCH : T_f_1_jet_bch_v1) (hF1 : T_f_1_local_model_v1)
    (hRef : T_h_5_k5_reference_family_v1) (hFlat : T_5_flat_charts_cocycle) :
    T_9_7_actual_single_vertex_f7_diagonal_v1 := by
  intro k P a E F W0 J Bn ℓ ℓMax K Cc N p L Aphys S Y C D Z c ha hP hW hJ hFR hFull hp hBn hWit hH
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A Φ_rel Ψ_rel H_rel B_fwd φ_an B_an μ i z hz q hq hqz
  let A₀ := fun i j => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  have hpF := hFull.1.2.1 hp
  have hBase := hFull.1.2.2 hpF
  have hStage := (hFR.1.1.1.2.2.2 p hBase).1 N
  obtain ⟨δ,R,hδ,hR,hchart⟩ := hStage.1
  have hzC : z ∈ C.chart i := hchart i (by
    obtain ⟨⟨h0,h1,h3⟩,h2,h4⟩ := hz
    exact ⟨by simpa [h0] using hδ,by simpa [h1] using hδ,by simpa [h3] using hδ,
      h2.trans_lt hR,h4.trans_lt hR⟩)
  obtain ⟨I,hI⟩ := hVertex P a E F N p L Aphys S Y hFR hFull hpF hWit (by
    intro i z hz
    obtain ⟨hChart,hPoint,hTime0,_,hTime,hHit,hSlope,hScale,hNor,hNor0,hG,hM⟩ := hH i z hz
    exact ⟨hChart,hPoint,hTime0,hTime,hHit,hSlope,hScale,hNor,hNor0,hG,hM⟩) i z hzC
  obtain ⟨Ω,O_par,O,O3_par,O3,O4,_,hRet,_,_,h3,_,_,hDom,_,_,_,_,hDescent,hAtlas,_,_,_,_,_⟩ :=
    hData P a W0 Bn ℓ ℓMax K Cc ha hP hW hBn Rs Re hRs hRe hRT isFwd hOrient hDiag
  let M := ball (0 : ℂ) Re ×ˢ Ω
  have hμ : μ ∈ M := by
    refine ⟨?_,hRet hp⟩
    change (1 : ℂ) ∈ ball 0 Re
    simpa [mem_ball_zero_iff] using hRe
  have hzD : CompactModelSkyOverlap i i z := ⟨hz,(hFlat.1 i z).1,(hFlat.1 i z).2.1.symm ▸ hz⟩
  let U₀ := O3 i i i
  have hqU₀ : q ∈ U₀ := h3 i i i ⟨hq,hqz.symm ▸ ⟨hzD,hzD⟩⟩
  have hD₀ := hAtlas.2.2.1 i i i
  have hUs : U₀ ⊆ f1ConicSector := hD₀.2.2.1.trans
    ((hDom i i).2.2.2.2.2.trans (hDom i i).2.2.1)
  obtain ⟨t,ht,D₀,U,hoD,hcD,hqD,hD,hoU,hcU,hqU,hU,_,hA,hIA,hInv,hZero,_,hV0,_⟩ :=
    (hI q hq hqz).2.2 U₀ hD₀.1 hD₀.2.1 hUs hqU₀
  refine ⟨I,U,t,?_⟩
  intro Φ Ψ H V X old b W C_old C_an
  have hV : f1JetIsUnitary N N U V :=
    ⟨fun d v hv => hV0.1 d v (hU hv),fun d v hv => hV0.2 d v (hU hv)⟩
  have hDiagonalUse := hDiagonal N U i V isFwd (fun i j s => B_fwd i j s μ)
    (fun i j s => Φ_rel i j s μ) (fun i j s => Ψ_rel i j s μ) hoU hcU hV
  have hExp : f1JetEqOn N U (f1JetExp N X) (f1JetOne N) := tripleExpZero hBCH N U hoU hcU
  have hNeg : f1JetNeg N X = X := by funext d v w; simp [X,f1JetNeg]
  have hExpm : f1JetEqOn N U (f1JetExp N (f1JetNeg N X)) (f1JetOne N) := by rw [hNeg]; exact hExp
  have extendId (F : F1JetSym N) : f1JetEqOn N U (f1JetExtend N (r i i) F) F := by
    change f1JetEqOn N U (f1JetExtend N (h5K5RefOp i i) F) F
    rw [hRef.1 i]
    refine (s7JetEqOn_iff_coeff N U _ _).2 fun n hn e v hv => ?_
    unfold f1JetExtend
    rw [s7JetCoeff_ofCoeffs N n hn]
    rfl
  let Bound := fun m (F : F1JetSym N) => ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n F)
  have ofEq {m : ℤ} {P Q : F1JetSym N} (hP : Bound m P) (he : f1JetEqOn N U P Q) :
      Bound m Q := fun n hn =>
    hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U m _ _ (hP n hn)
      (fun d q hq => congrArg (fun a : JetAlgebra N => (coefficientPolynomial N a).coeff n) (he d q hq))
  obtain ⟨hOne,hProd,hAdj,G,hInst,cls,star,hClsOne,hClsMul,hClsEq,hClsAdj,hStarMul,hStarStar⟩ :=
    hMon N U hoU hcU
  let _ : Monoid G := hInst
  have hCap : (0 : ℤ) ≤ N := by omega
  have hOneCap : Bound N (f1JetOne N) :=
    fun n hn => hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U 0 N hCap _ (hOne n hn)
  let Upos := f1JetExp N X
  let Uneg := f1JetExp N (f1JetNeg N X)
  have hPos := ofEq hOneCap (fun d v hv => (hExp d v hv).symm)
  have hMinus := ofEq hOneCap (fun d v hv => (hExpm d v hv).symm)
  have hPos1 : cls N Upos hPos = 1 := ((hClsEq N 0 _ _ hPos hOne).mpr hExp).trans hClsOne
  have hMinus1 : cls N Uneg hMinus = 1 := ((hClsEq N 0 _ _ hMinus hOne).mpr hExpm).trans hClsOne
  have hOld (m : ℤ) (Q : F1JetSym N) (hQ : Bound m Q) : f1JetEqOn N U (old m Q) Q := by
    let QT := f1JetExtend N (r i i) Q
    let QA := f1JetProd N N m Upos QT
    have hQT := ofEq hQ (fun d v hv => (extendId Q d v hv).symm)
    have hQA : Bound (N+m) QA := hProd N m _ _ hPos hQT
    have hQB : Bound ((N+m)+N) (old m Q) := hProd (N+m) N _ _ hQA hMinus
    have hQTcls : cls m QT hQT = cls m Q hQ := (hClsEq m m _ _ hQT hQ).mpr (extendId Q)
    apply (hClsEq ((N+m)+N) m _ _ hQB hQ).mp
    calc
      cls ((N+m)+N) (old m Q) hQB = cls (N+m) QA hQA * cls N Uneg hMinus :=
        hClsMul (N+m) N QA Uneg hQA hMinus
      _ = (cls N Upos hPos * cls m QT hQT) * cls N Uneg hMinus := by rw [hClsMul N m Upos QT hPos hQT]
      _ = cls m Q hQ := by rw [hPos1,hMinus1,hQTcls,one_mul,mul_one]
  let ExtPlus := f1JetExtend N (r i i) Upos
  let Front := f1JetProd N N N Upos ExtPlus
  have hEP : Bound N ExtPlus := ofEq hPos (fun d v hv => (extendId Upos d v hv).symm)
  have hEP1 : cls N ExtPlus hEP = 1 := ((hClsEq N N _ _ hEP hPos).mpr (extendId Upos)).trans hPos1
  have hFrA : Bound ((N:ℤ)+N) Front := hProd N N _ _ hPos hEP
  have hFr1 : cls ((N:ℤ)+N) Front hFrA = 1 :=
    (hClsMul N N Upos ExtPlus hPos hEP).trans (by rw [hPos1,hEP1,mul_one])
  have hOrder : (N:ℤ)+N = 2*N := by ring
  have hFrA' : Bound (2*N) Front := hOrder ▸ hFrA
  have hFr1' : cls (2*N) Front hFrA' = 1 :=
    ((hClsEq _ _ _ _ hFrA' hFrA).mpr (fun _ _ _ => rfl)).trans hFr1
  have hCOA' : Bound (2*N + N) C_old := hProd (2*N) N _ _ hFrA' hMinus
  have hCO : f1JetEqOn N U C_old (f1JetOne N) := by
    apply (hClsEq (2*N+N) 0 _ _ hCOA' hOne).mp
    exact (hClsMul (2*N) N Front Uneg hFrA' hMinus).trans (by rw [hFr1',hMinus1,hClsOne,mul_one])
  let E_cl := fun i j a (μ : Eμ) =>
    f4OrientedClassicalAction isFwd (fun u v f q => f (A₀ u v q))
      (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j a
  let chartDom := fun i : K5Chart => {q ∈ f1ConicSector | f1PhaseToContact q ∈ Bn.D.chart i}
  let C' := fun i j l a μ => f4NegUnitZ (fun τ =>
    f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
      (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
  have hφdiag (i : K5Chart) (a : ℂ) (m : ℤ) (P : F1ZSym) : φ_an i i a μ m P = P := by
    change f4OrientedOverlapMap isFwd h5K5RefOp _ _ _ i i a m P = P
    rw [f4OrientedOverlapMap,ite_eq_left rfl,hRef.1 i]
    rfl
  have hRep := hRepeat K5Chart Eμ N Rs M μ chartDom O_par O O3_par O3 O4 r φ_an B_an C' E_cl hμ
    hAtlas.1 (fun i j l => (hAtlas.2.2.1 i j l).2.2.2) hDescent
    (fun i j l => ⟨(hAtlas.2.2.1 i j l).1,(hAtlas.2.2.1 i j l).2.1,(hAtlas.2.2.1 i j l).2.2.1⟩)
    hφdiag i i i (Or.inl rfl)
  have hCA : f1JetEqOn N U (f4ParamJet N 0 C_an) (f1JetOne N) :=
    fun d v hv => hRep d v (hD (hU hv))
  have hW1 : f1JetEqOn N U W (f1JetOne N) := hDiagonalUse.2
  have hWA : Bound 0 W := ofEq hOne (fun d v hv => (hW1 d v hv).symm)
  have hWA1 : cls 0 W hWA = 1 := ((hClsEq 0 0 _ _ hWA hOne).mpr hW1).trans hClsOne
  let WO := old 0 W
  have hWOEq : f1JetEqOn N U WO W := hOld 0 W hWA
  have hWOA : Bound 0 WO := ofEq hWA (fun d v hv => (hWOEq d v hv).symm)
  have hWO1 : cls 0 WO hWOA = 1 := ((hClsEq 0 0 _ _ hWOA hWA).mpr hWOEq).trans hWA1
  have hOldA : Bound 0 C_old := ofEq hOne (fun d v hv => (hCO d v hv).symm)
  have hOld1 : cls 0 C_old hOldA = 1 := ((hClsEq 0 0 _ _ hOldA hOne).mpr hCO).trans hClsOne
  have hStarOne : star 1 = 1 := by
    have h := hStarMul 1 (star 1)
    rw [one_mul,hStarStar,one_mul] at h
    exact h.symm
  let WS := f1JetAdjoint N 0 W
  have hWSA : Bound 0 WS := hAdj 0 W hWA
  have hWS1 : cls 0 WS hWSA = 1 := by
    change cls 0 (f1JetAdjoint N 0 W) (hAdj 0 W hWA) = 1
    rw [(hClsAdj 0 W hWA).symm,hWA1,hStarOne]
  let KW := f1JetProd N 0 0 W WO
  let KL := f1JetProd N 0 0 KW C_old
  let KJ := f4FiniteTripleChange N (old 0) W W W C_old
  have hKW : Bound 0 KW := hProd 0 0 W WO hWA hWOA
  have hKL : Bound 0 KL := hProd 0 0 KW C_old hKW hOldA
  have hKJ : Bound 0 KJ := hProd 0 0 KL WS hKL hWSA
  have hKWe : cls 0 KW hKW = 1 := (hClsMul 0 0 W WO hWA hWOA).trans (by rw [hWA1,hWO1,mul_one])
  have hKLe : cls 0 KL hKL = 1 := (hClsMul 0 0 KW C_old hKW hOldA).trans (by rw [hKWe,hOld1,mul_one])
  have hKJe : cls 0 KJ hKJ = 1 := (hClsMul 0 0 KL WS hKL hWSA).trans (by rw [hKLe,hWS1,mul_one])
  have hK : f1JetEqOn N U KJ (f1JetOne N) := (hClsEq 0 0 _ _ hKJ hOne).mp (hKJe.trans hClsOne.symm)
  exact ⟨hoU,hcU,hqU,ht,hA,hIA,hInv,hZero,hV,hDiagonalUse.1,hOld,hW1,hCO,hCA,
    fun d v hv => (hCA d v hv).trans (hK d v hv).symm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
