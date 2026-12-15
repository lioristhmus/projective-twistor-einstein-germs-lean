module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_prescribed_logs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_chosen_vertex_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_prescribed_old_log_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_stage_log_skew_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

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

private theorem s7JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  unfold f1JetCoeff f1JetSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

private def amplitudeFiltration (N : ℕ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ n ≤ N, f1ZIsAnalytic (n : ℤ) U (f1JetCoeff N n P)

private theorem s7JetCoeff_finset_sum {ι : Type} (s : Finset ι) (N k : ℕ) (F : ι → F1JetSym N)
    (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (fun d y p => ∑ i ∈ s, F i d y p) d y p =
      ∑ i ∈ s, f1JetCoeff N k (F i) d y p := by
  unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]


private theorem exponential_order (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {B : F1JetSym N}
    (hB : ∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B)) (hI : f1JetInIdeal N U B) :
    amplitudeFiltration N U (f1JetExp N B) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPow := hBCH.2.1.1 N 1 U ho hc B hB hI
  intro n hn
  unfold f1JetExp
  have he : f1JetCoeff N n (fun d y p =>
      ∑ j ∈ Finset.range (N+1), ((j.factorial : ℂ))⁻¹ • f1JetPow N 1 B j d y p) =
      fun d y p => ∑ j ∈ Finset.range (N+1), f1ZSmul ((j.factorial : ℂ))⁻¹
        (f1JetCoeff N n (f1JetPow N 1 B j)) d y p := by
    ext d y p
    rw [s7JetCoeff_finset_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact s7JetCoeff_smul N n _ _ d y p
  rw [he]
  refine hZA.2.2.2.2.2.2.1 ℕ (Finset.range (N+1)) U ho hc n _ (fun j _ => ?_)
  refine hZA.2.2.2.2.1 U n _ _ ?_
  by_cases hj : j ≤ n
  · exact hZA.2.2.1 U (j * 1) n (by exact_mod_cast (show j*1 ≤ n by simpa using hj)) _ ((hPow j).1 n hn)
  · exact hZA.2.2.2.2.2.2.2.2.2.1 U n _ _ (hZA.1 U ho hc n)
      (fun e q hq => ((hPow j).2 n (by omega) hn e q hq).symm)

private theorem adjoint_order (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P : F1JetSym N}
    (hP : amplitudeFiltration N U P) :
    amplitudeFiltration N U (f1JetAdjoint N N P) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hOrder := hF1.2.2.2.2.2.2.2.2.2.1.2.1
  intro n hn
  have he : f1JetCoeff N n (f1JetAdjoint N N P) =
      f1ZAdjoint N (f1JetCoeff N n P) := by
    ext d y p
    exact s7JetCoeff_ofCoeffs N n hn _ d y p
  rw [he]
  exact hZA.2.2.2.2.2.2.2.2.2.1 U n _ _
    (hZA.2.2.2.2.2.2.2.2.1 U n _ (hP n hn))
    (fun e z hz => (hOrder U ho hc n N (by exact_mod_cast hn) _ (hP n hn).1 e z hz).symm)

private theorem to_of_drop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  ext r y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m-(r : ℤ) ≤ m),
    show (m - (m - (r : ℤ))).toNat = r by omega]

private theorem skew_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {H₁ H₂ : F1PhasePt → ℂ} (hH : EqOn H₁ H₂ U) :
    f1ZEqOn U (f1OfDrop 1 (f1SkewLift H₁)) (f1OfDrop 1 (f1SkewLift H₂)) := by
  let P₁ := f1OfDrop 1 (f1DropQ0 H₁)
  let P₂ := f1OfDrop 1 (f1DropQ0 H₂)
  have hP : f1ZEqOn U P₁ P₂ := by
    intro d q hq
    by_cases h : d ≤ 1
    · simp [P₁,P₂,f1OfDrop,f1DropQ0,h,hH hq]
    · simp [P₁,P₂,f1OfDrop,h]
  have hS := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc 1 P₁ P₂ hP
  intro d q hq
  by_cases h : d ≤ 1
  · have hP' := hP d q hq
    dsimp only [P₁,P₂,f1OfDrop] at hP'
    rw [ite_eq_left h,ite_eq_left h] at hP'
    have hS' := hS d q hq
    unfold f1ZAdjoint at hS'
    dsimp only [P₁,P₂] at hS'
    simp only [to_of_drop,f1OfDrop,h,↓reduceIte] at hS'
    unfold f1OfDrop f1SkewLift
    rw [ite_eq_left h,ite_eq_left h,hP',hS']
  · simp [f1OfDrop,h]


private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem selectedTriple_local_restrict
    {U₀ U V₀ V : Set F1PhasePt} {r : F1ZSym → F1ZSym}
    {E₀ E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hU : U ⊆ U₀) (hV : V₀ ⊆ V)
    (hoU : IsOpen U) (hcU : f1IsConic U) (hoV₀ : IsOpen V₀) (hcV₀ : f1IsConic V₀)
    (hE : ∀ f, EqOn (E₀ f) (E f) U)
    (hLocal : f1IsLocalOpMap V₀ U₀ r E₀) : f1IsLocalOpMap V U r E := by
  obtain ⟨hEq,hOne,hAdd,hScale,hSym,hProd,hAdj⟩ := hLocal
  let restrictAnalytic := fun {m : ℤ} {F : F1ZSym} =>
    selectedTriple_analytic_mono (m := m) (P := F) hoV₀ hcV₀ hV
  exact ⟨fun P Q he d q hq => hEq P Q (fun e w hw => he e w (hV hw)) d q (hU hq),
    fun d q hq => hOne d q (hU hq),
    fun P Q d q hq => hAdd P Q d q (hU hq),
    fun c P d q hq => hScale c P d q (hU hq),
    fun m P hP => let h := hSym m P (restrictAnalytic hP)
      ⟨selectedTriple_analytic_mono hoU hcU hU h.1, fun q hq => (h.2 q (hU hq)).trans (hE _ hq)⟩,
    fun m n P Q hP hQ d q hq => hProd m n P Q (restrictAnalytic hP) (restrictAnalytic hQ) d q (hU hq),
    fun m P hP d q hq => hAdj m P (restrictAnalytic hP) d q (hU hq)⟩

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

set_option maxHeartbeats 2900000 in
theorem S_9_7_actual_adjacent_prescribed_logs_v1_v1
    (hVertex : T_9_7_actual_adjacent_chosen_vertex_units_v1) (hPrefix : T_9_7_f7_adjacent_prescribed_old_log_v1)
    (hLog : T_9_7_corrected_stage_log_skew_v1) (hGood : T_9_7_flat_phase_good_sector_v1)
    (hPhase : T_9_7_h5_fixed_reference_phase_v1) (hRef : T_h_5_k5_reference_family_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) : T_9_7_actual_adjacent_prescribed_logs_v1 := by
  intro k P a E F B X N p L L' A A' S S' Y Y' C D C' D' Z Z' c c'
    hFR hFull hExt hp hWit hWit' hActual hActual' hPhysical i j hDir R R' r s T T' Vtx VtxWindow
    q U₀ M₀ hoU₀ hcU₀ hoM₀ hcM₀ hsU₀ hsM₀ hq hRq hSky hSky' hLeft hRight
    I I' K K' t t' u u' hU₀ hU₀hi hM₀ hM₀hi Raw Raw' P₀ P₁ Q₀ Q₁ X₀ X₁ hX₀ hXI₀ hX₁ hXI₁ hOld₀ hOld₁
  have hSM₀ : M₀ ⊆ f1ConicSector := fun _ h => (hsM₀ h).1
  have vertex_order {n : ℕ} {O : Set F1PhasePt} {J F : ℂ × F1PhasePt → F1PhasePt} {t : ℝ}
      (ho : IsOpen O) (hc : f1IsConic O) (h : VtxWindow n O F J t) :
      amplitudeFiltration n O (Vtx n F J) := by
    obtain ⟨K,hKa,hKi,hKe⟩ := h.2.2.2.2.2
    intro k hk
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 O k _ _
      (exponential_order hF1 hBCH ho hc hKa hKi k hk)
      (fun d q hq => congrArg (fun v : JetAlgebra n => (coefficientPolynomial n v).coeff k) (hKe d q hq))
  have hPA := vertex_order hoU₀ hcU₀ hU₀
  have hMA := vertex_order hoM₀ hcM₀ hM₀
  have cap {U : Set F1PhasePt} {V : F1JetSym N} (h : amplitudeFiltration N U V) :
      ∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k V) :=
    fun k hk => hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U k N (by exact_mod_cast hk) _ (h k hk)
  have hWits := hVertex P a E F B X N p L L' A A' S S' Y Y' hFR hFull hExt hp
    hWit hWit' hActual hActual' hPhysical
  obtain ⟨U₁,hoU₁,hcU₁,hq₁,hU₁,hPTr,_⟩ := hWits i (f1PhaseToContact q) hSky q (hsU₀ hq) rfl
    U₀ I I' t t' hoU₀ hcU₀ hq ⟨hU₀.1,hU₀.2.1,hU₀.2.2.1,hU₀.2.2.2.1,hU₀.2.2.2.2.1⟩
    ⟨hU₀hi.1,hU₀hi.2.1,hU₀hi.2.2.1,hU₀hi.2.2.2.1,hU₀hi.2.2.2.2.1⟩ (cap hPA)
  obtain ⟨M₁,hoM₁,hcM₁,hRq₁,hM₁,hMTr,hQTr⟩ := hWits j (f1PhaseToContact (R q)) hSky' (R q) (hSM₀ hRq) rfl
    M₀ K K' u u' hoM₀ hcM₀ hRq ⟨hM₀.1,hM₀.2.1,hM₀.2.2.1,hM₀.2.2.2.1,hM₀.2.2.2.2.1⟩
    ⟨hM₀hi.1,hM₀hi.2.1,hM₀hi.2.2.1,hM₀hi.2.2.2.1,hM₀hi.2.2.2.2.1⟩ (cap hMA)
  let U := U₁ ∩ R ⁻¹' M₁
  let M := M₁ ∩ R' ⁻¹' U₁
  have hsU₁ := hU₁.trans hsU₀
  have hsM₁ := hM₁.trans hSM₀
  obtain ⟨hoU,hcU⟩ := oppositePreimage hGood i j U₁ M₁ hoU₁ hoM₁ hcU₁ hcM₁ hsU₁ hsM₁
  obtain ⟨hoM,hcM⟩ := oppositePreimage hGood j i M₁ U₁ hoM₁ hoU₁ hcM₁ hcU₁ hsM₁ hsU₁
  have hMap : MapsTo R U M := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change R' (R v) ∈ U₁
    rw [hLeft v (hU₁ hv.1) (hM₁ hv.2)]
    exact hv.1
  have hMap' : MapsTo R' M U := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change R (R' v) ∈ M₁
    rw [hRight v (hM₁ hv.1) (hU₁ hv.2)]
    exact hv.1
  have hqU : q ∈ U := ⟨hq₁,hRq₁⟩
  have hu : U ⊆ U₀ := fun _ h => hU₁ h.1
  have hm : M ⊆ M₀ := fun _ h => hM₁ h.1
  have hSecU := hu.trans hsU₀
  have hSecM := hm.trans hSM₀
  have hf (v : F1PhasePt) (hv : v ∈ U) := (hGood.2.2 i j v (hSecU hv) (hSecM (hMap hv))).1
  have hg (v : F1PhasePt) (hv : v ∈ M) := (hGood.2.2 j i v (hSecM hv) (hSecU (hMap' hv))).1
  have hLoc₀ := (hRef.2.1 i j M U hoM hoU hcM hcU hSecM
    (fun v hv => by rw [hPhase i j v (hSecU hv) (hf v hv)]; exact hMap hv)
    (fun v hv h => (hf v hv).1 h)).1
  have hLoc₁ := (hRef.2.1 j i U M hoU hoM hcU hcM hSecU
    (fun v hv => by rw [hPhase j i v (hSecM hv) (hg v hv)]; exact hMap' hv)
    (fun v hv h => (hg v hv).1 h)).1
  have hLoc := selectedTriple_local_restrict (Subset.rfl : U ⊆ U) (Subset.rfl : M ⊆ M) hoU hcU hoM hcM
    (fun f v hv => congrArg f (hPhase i j v (hSecU hv) (hf v hv))) hLoc₀
  have hBack := selectedTriple_local_restrict (Subset.rfl : M ⊆ M) (Subset.rfl : U ⊆ U) hoM hcM hoU hcU
    (fun f v hv => congrArg f (hPhase j i v (hSecM hv) (hg v hv))) hLoc₁
  have hp0 := hFull.1.2.2 hp.1
  have hStep := (hFR.1.1.1.2.2.2 p hp0).2.2.2.2.2.2.2 N
  have hMhi := hm.trans hsM₀
  have hMlo : M ⊆ h5PhaseOver (C.overlap j i) := fun v hv => ⟨(hMhi hv).1,hStep.1 j i (hMhi hv).2⟩
  obtain ⟨_,_,hB,hBI,_,_,_⟩ := hLog P a E hFR.1.1 p hp0 N i j
  obtain ⟨_,_,hB',hB'I,_,_,_⟩ := hLog P a E hFR.1.1 p hp0 (N+1) i j
  have hBneg := negative_order hF1 (fun n hn => selectedTriple_analytic_mono hoM hcM hMlo (hB n hn))
    (fun e q hq => hBI e q (hMlo hq))
  have hB'neg := negative_order hF1 (fun n hn => selectedTriple_analytic_mono hoM hcM hMhi (hB' n hn))
    (fun e q hq => hB'I e q (hMhi hq))
  have hRawTr : f1JetEqOn N M (f1JetTrunc N Raw') Raw := by
    unfold Raw Raw'
    rw [hBCH.2.2.2.2.1]
    intro d v hv
    apply congrArg Neg.neg
    unfold f1JetSkewOfLog f1JetTrunc f1JetScalarTrunc
    change ∑ n ∈ Finset.range (N+1), f1JetCoeff (N+1) n (f1JetOfCoeffs (N+1) (fun k =>
      if k = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (f1HomLift (C'.logCoeff i j k))))) d v.1 v.2
      • parameter N ^ n = _
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [s7JetCoeff_ofCoeffs (N+1) n (by have h := Finset.mem_range.mp hn; omega)]
    apply congrArg (fun x : ℂ => x • parameter N ^ n)
    by_cases hz : n = 0
    · simp [hz]
    · simp only [hz,↓reduceIte]
      apply skew_congr hF1 hoM hcM _ d v hv
      intro y hy
      unfold f1HomLift
      rw [hStep.2.2.1 i j hDir (f1PhaseToContact y) (hMhi hy).2 n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  have hPA' : amplitudeFiltration N U P₀ := fun k hk => selectedTriple_analytic_mono hoU hcU hu (hPA k hk)
  have hQA' : amplitudeFiltration N M Q₀ := fun k hk =>
    selectedTriple_analytic_mono hoM hcM hm (adjoint_order hF1 hoM₀ hcM₀ hMA k hk)
  have hh := hPrefix N U M r (fun f v => f (R v)) P₀ Q₀ Raw X₀ P₁ Q₁ Raw' X₁
    hoU hcU hoM hcM hLoc hPA' hQA' hBneg.1 hBneg.2 hB'neg.1 hB'neg.2
    (fun k hk => selectedTriple_analytic_mono hoU hcU hu (hX₀ k hk)) (fun d v hv => hXI₀ d v (hu hv))
    (fun k hk => selectedTriple_analytic_mono hoU hcU hu (hX₁ k hk)) (fun d v hv => hXI₁ d v (hu hv))
    (fun d v hv => hPTr d v hv.1) (fun d v hv => hQTr d v hv.1) hRawTr
    (fun d v hv => hOld₀ d v (hu hv)) (fun d v hv => hOld₁ d v (hu hv))
  exact ⟨U,M,hoU,hcU,hqU,hu,hoM,hcM,hMap hqU,hm,hMap,hMap',hLoc,hBack,hh.1,hh.2 s _ hBack⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
