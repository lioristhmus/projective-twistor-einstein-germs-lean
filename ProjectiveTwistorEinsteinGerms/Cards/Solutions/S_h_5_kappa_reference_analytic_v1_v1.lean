module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_kappa_reference_analytic_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private def swapIndex : Fin 3 → Fin 3 := ![1,0,2]

private def swapCoord : F1Coord →L[ℂ] F1Coord :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (swapIndex i)

private def swapPhase : F1PhasePt →L[ℂ] F1PhasePt :=
  (swapCoord.comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
    (swapCoord.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))

private theorem swapPhase_eq (q : F1PhasePt) : swapPhase q = h5KappaRefPhase q := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [swapPhase,swapCoord,h5KappaRefPhase,swapIndex]

private theorem swapPhase_hom (c : ℂ) (q : F1PhasePt) :
    h5KappaRefPhase (q.1,c • q.2) = ((h5KappaRefPhase q).1,c • (h5KappaRefPhase q).2) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase]

private def s1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v


private theorem s1DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s1DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s1DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s1DirD v f) U :=
  fun q hq => s1DirD_analyticAt v (hf q hq)

private theorem s1DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s1DirD v f) (s1DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s1DirD_comm (v w : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    s1DirD v (s1DirD w f) q = s1DirD w (s1DirD v f) q := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) : s1DirD a (s1DirD b f) q = fderiv ℂ (fderiv ℂ f) q a b := by
    unfold s1DirD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w


private theorem s1DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact s1DirD_analyticOnNhd v ih

private theorem s1DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s1DirD v)^[n] f) ((s1DirD v)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact s1DirD_congr v hU ih hq


private theorem s1DirD_comm_iter_right (v w : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (s1DirD v ((s1DirD w)^[n] f)) ((s1DirD w)^[n] (s1DirD v f)) U := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := s1DirD_comm v w ((s1DirD_iter_analyticOnNhd w n hf) q hq)
    rw [h1]
    exact s1DirD_congr w hU ih hq

private theorem s1DirD_iter_comm (v w : F1PhasePt) (m n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((s1DirD v)^[m] ((s1DirD w)^[n] f)) ((s1DirD w)^[n] ((s1DirD v)^[m] f)) U := by
  induction m with
  | zero => intro q _; rfl
  | succ m ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr v hU ih hq]
    exact s1DirD_comm_iter_right v w n hU (s1DirD_iter_analyticOnNhd v m hf) hq

private theorem swapDirY (i : Fin 3) : swapPhase (s1DirY i) = s1DirY (swapIndex i) := by
  rw [swapPhase_eq]
  fin_cases i <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [h5KappaRefPhase,s1DirY,swapIndex]

private theorem swapDirP (i : Fin 3) : swapPhase (s1DirP i) = s1DirP (swapIndex i) := by
  rw [swapPhase_eq]
  fin_cases i <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [h5KappaRefPhase,s1DirP,swapIndex]

private theorem dirPull (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f (h5KappaRefPhase q)) :
    s1DirD v (f ∘ h5KappaRefPhase) q = s1DirD (swapPhase v) f (h5KappaRefPhase q) := by
  have hphase : h5KappaRefPhase = swapPhase := funext (fun z => (swapPhase_eq z).symm)
  rw [hphase] at hf ⊢
  unfold s1DirD
  have h := (hf.differentiableAt.hasFDerivAt.comp q (swapPhase.hasFDerivAt (x := q))).fderiv
  rw [h]
  rfl

private theorem iterPull (v : F1PhasePt) (n : ℕ) {U V : Set F1PhasePt} (hV : IsOpen V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((s1DirD v)^[n] (f ∘ h5KappaRefPhase))
      (((s1DirD (swapPhase v))^[n] f) ∘ h5KappaRefPhase) V := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    rw [s1DirD_congr v hV ih hq]
    change s1DirD v (_ ∘ h5KappaRefPhase) q =
      (s1DirD (swapPhase v))^[n+1] f (h5KappaRefPhase q)
    rw [Function.iterate_succ_apply']
    exact dirPull v (s1DirD_iter_analyticOnNhd (swapPhase v) n hf _ (hm hq))

private def swapMulti (a : Fin 3 → ℕ) : Fin 3 → ℕ := fun i => a (swapIndex i)

private theorem mixedPull (v w u : F1PhasePt) (hv : swapPhase v = w)
    (hw : swapPhase w = v) (hu : swapPhase u = u)
    (a b c : ℕ) {U V : Set F1PhasePt} (hU : IsOpen U) (hV : IsOpen V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn
      ((s1DirD u)^[c] ((s1DirD w)^[b] ((s1DirD v)^[a] (f ∘ h5KappaRefPhase))))
      (((s1DirD u)^[c] ((s1DirD w)^[a] ((s1DirD v)^[b] f))) ∘ h5KappaRefPhase) V := by
  have ha := iterPull v a hV hm hf
  rw [hv] at ha
  have hb := iterPull w b hV hm (s1DirD_iter_analyticOnNhd w a hf)
  rw [hw] at hb
  have hc := iterPull u c hV hm (s1DirD_iter_analyticOnNhd v b (s1DirD_iter_analyticOnNhd w a hf))
  rw [hu] at hc
  have hx := s1DirD_iter_congr u c hV ((s1DirD_iter_congr w b hV ha).trans hb)
  have hvw := s1DirD_iter_congr u c hU (s1DirD_iter_comm v w b a hU hf)
  intro q hq
  exact ((hx.trans hc) hq).trans (hvw (hm hq))

private theorem iterYPull (a : Fin 3 → ℕ) {U V : Set F1PhasePt} (hU : IsOpen U) (hV : IsOpen V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY a (f ∘ h5KappaRefPhase)) (f1IterY (swapMulti a) f ∘ h5KappaRefPhase) V :=
  mixedPull (s1DirY 0) (s1DirY 1) (s1DirY 2) (swapDirY 0) (swapDirY 1) (swapDirY 2)
    (a 0) (a 1) (a 2) hU hV hm hf

private theorem iterPPull (a : Fin 3 → ℕ) {U V : Set F1PhasePt} (hU : IsOpen U) (hV : IsOpen V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterP a (f ∘ h5KappaRefPhase)) (f1IterP (swapMulti a) f ∘ h5KappaRefPhase) V :=
  mixedPull (s1DirP 0) (s1DirP 1) (s1DirP 2) (swapDirP 0) (swapDirP 1) (swapDirP 2)
    (a 0) (a 1) (a 2) hU hV hm hf

private theorem swapMultiFact (a : Fin 3 → ℕ) : f1MultiFact (swapMulti a) = f1MultiFact a := by
  change (a 1).factorial * (a 0).factorial * (a 2).factorial = _
  unfold f1MultiFact
  rw [mul_comm (a 1).factorial (a 0).factorial]

private theorem multiRect (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum k g =
      ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (k+1),
        if a+b ≤ k then g ![a,b,k-a-b] else 0 := by
  unfold f1MultiSum
  refine Finset.sum_congr rfl fun a ha => ?_
  have ak := Finset.mem_range.mp ha
  let g' (b : ℕ) := if a+b ≤ k then g ![a,b,k-a-b] else 0
  change (∑ b ∈ Finset.range (k+1-a), g ![a,b,k-a-b]) = ∑ b ∈ Finset.range (k+1), g' b
  calc
    _ = ∑ b ∈ Finset.range (k+1-a), g' b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have bk := Finset.mem_range.mp hb
      exact (ite_eq_left (by omega)).symm
    _ = _ := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
      have bk : ¬ b < k+1-a := fun h => hb (Finset.mem_range.mpr h)
      exact ite_eq_right (by omega)

private theorem multiSwap (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum k (g ∘ swapMulti) = f1MultiSum k g := by
  rw [multiRect,multiRect,Finset.sum_comm (s := Finset.range (k+1)) (t := Finset.range (k+1))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : k-a-b = k-b-a := by omega
  by_cases hab : a+b ≤ k
  · rw [ite_eq_left hab, ite_eq_left (by omega : b+a ≤ k)]
    apply congrArg g
    funext i
    fin_cases i <;> simp [swapMulti,swapIndex,h]
  · rw [ite_eq_right hab, ite_eq_right (by omega : ¬ b+a ≤ k)]

private def pullDrop (P : F1DropSym) : F1DropSym :=
  fun r y p => f1Piece P r (h5KappaRefPhase (y,p))

private theorem piecePull (P : F1DropSym) (r : ℕ) :
    f1Piece (pullDrop P) r = f1Piece P r ∘ h5KappaRefPhase := rfl

private theorem dropPullProduct {U V : Set F1PhasePt} (hU : IsOpen U) (hV : IsOpen V)
    (hm : Set.MapsTo h5KappaRefPhase V U) (P Q : F1DropSym)
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (hQ : ∀ r, AnalyticOnNhd ℂ (f1Piece Q r) U)
    (k : ℕ) {q : F1PhasePt} (hq : q ∈ V) :
    f1Piece (f1DropProd (pullDrop P) (pullDrop Q)) k q =
      f1Piece (pullDrop (f1DropProd P Q)) k q := by
  change f1DropProd (pullDrop P) (pullDrop Q) k q.1 q.2 =
    f1DropProd P Q k (h5KappaRefPhase q).1 (h5KappaRefPhase q).2
  unfold f1DropProd
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← multiSwap (k-r-s)]
  refine congrArg (f1MultiSum (k-r-s)) (funext fun a => ?_)
  dsimp only [Function.comp_apply]
  change _ * f1IterP a (f1Piece (pullDrop P) r) q * f1IterY a (f1Piece (pullDrop Q) s) q =
    _ * f1IterP (swapMulti a) (f1Piece P r) (h5KappaRefPhase q) *
      f1IterY (swapMulti a) (f1Piece Q s) (h5KappaRefPhase q)
  rw [piecePull,piecePull,iterPPull a hU hV hm (hP r) hq,iterYPull a hU hV hm (hQ s) hq,
    swapMultiFact]
  rfl

private theorem negPull (f : F1PhasePt → ℂ) :
    f1NegMom (f ∘ h5KappaRefPhase) = f1NegMom f ∘ h5KappaRefPhase := by
  funext q
  simp only [f1NegMom,Function.comp_apply]
  congr 1
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase]

private theorem negAnalytic {U : Set F1PhasePt} (hc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1NegMom f) U := by
  let L := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
    (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
  intro q hq
  have hz : (q.1,-q.2) ∈ U := by simpa using hc q hq (-1) (by norm_num)
  change AnalyticAt ℂ (f ∘ (L : F1PhasePt → F1PhasePt)) q
  have hLf : AnalyticAt ℂ f (L q) := hf _ hz
  exact hLf.comp (L.analyticAt q)

private theorem yAnalytic (a : Fin 3 → ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY a f) U :=
  s1DirD_iter_analyticOnNhd (s1DirY 2) (a 2)
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (a 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (a 0) hf))

private theorem pCongr (a : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (h : Set.EqOn f g U) : Set.EqOn (f1IterP a f) (f1IterP a g) U :=
  s1DirD_iter_congr (s1DirP 2) (a 2) hU
    (s1DirD_iter_congr (s1DirP 1) (a 1) hU (s1DirD_iter_congr (s1DirP 0) (a 0) hU h))

private theorem dropPullAdjoint {U V : Set F1PhasePt} (hU : IsOpen U) (hV : IsOpen V)
    (hc : f1IsConic U) (hm : Set.MapsTo h5KappaRefPhase V U) (P : F1DropSym)
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ V) :
    f1Piece (f1DropAdjoint (pullDrop P)) k q =
      f1Piece (pullDrop (f1DropAdjoint P)) k q := by
  change f1DropAdjoint (pullDrop P) k q.1 q.2 =
    f1DropAdjoint P k (h5KappaRefPhase q).1 (h5KappaRefPhase q).2
  unfold f1DropAdjoint
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [← multiSwap (k-r)]
  refine congrArg (f1MultiSum (k-r)) (funext fun a => ?_)
  dsimp only [Function.comp_apply]
  change _ * f1IterP a (f1IterY a (f1NegMom (f1Piece (pullDrop P) r))) q =
    _ * f1IterP (swapMulti a) (f1IterY (swapMulti a) (f1NegMom (f1Piece P r))) (h5KappaRefPhase q)
  rw [piecePull,negPull,swapMultiFact]
  have hf := negAnalytic hc (hP r)
  rw [pCongr a hV (iterYPull a hU hV hm hf) hq]
  exact congrArg (fun z : ℂ => ((f1MultiFact a : ℂ))⁻¹ * z)
    (iterPPull a hU hV hm (yAnalytic (swapMulti a) hf) hq)

private theorem toDropPull (m : ℤ) (P : F1ZSym) :
    f1ToDrop m (h5KappaRefOp P) = pullDrop (f1ToDrop m P) := rfl

private theorem analyticPull {U V : Set F1PhasePt} (hm : Set.MapsTo h5KappaRefPhase V U)
    {f : F1PhasePt → ℂ} (h : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (f ∘ h5KappaRefPhase) V := by
  intro q hq
  have e : h5KappaRefPhase = swapPhase := funext fun z => (swapPhase_eq z).symm
  rw [e]
  have ha := h _ (hm hq)
  rw [e] at ha
  exact ha.comp (swapPhase.analyticAt q)

private theorem homogPull {U V : Set F1PhasePt} (hm : Set.MapsTo h5KappaRefPhase V U)
    {d : ℤ} {f : F1PhasePt → ℂ} (h : f1IsHomog d U f) : f1IsHomog d V (f ∘ h5KappaRefPhase) := by
  intro q hq c hc
  exact (congrArg f (swapPhase_hom c q)).trans (h _ (hm hq) c hc)

private theorem compactImage {V : Set F1PhasePt} (K : Set F1PhasePt) (hK : IsCompact K)
    {U : Set F1PhasePt} (hm : Set.MapsTo h5KappaRefPhase V U) (hv : K ⊆ V) :
    IsCompact (h5KappaRefPhase '' K) ∧ h5KappaRefPhase '' K ⊆ U := by
  have hcont : Continuous h5KappaRefPhase := by
    rw [← show (swapPhase : F1PhasePt → F1PhasePt) = h5KappaRefPhase from funext swapPhase_eq]
    exact swapPhase.continuous
  refine ⟨hK.image hcont,?_⟩
  rintro x ⟨q,hq,rfl⟩
  exact hm (hv hq)

private theorem symbolAnalytic {U V : Set F1PhasePt} (hV : IsOpen V) (hc : f1IsConic V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V (h5KappaRefOp P) := by
  refine ⟨fun d hd q hq => hP.1 d hd _ (hm hq),hV,hc,?_,?_⟩
  · intro r
    rw [toDropPull,piecePull]
    exact ⟨analyticPull hm (hP.2.2.2.1 r).1,homogPull hm (hP.2.2.2.1 r).2⟩
  · intro K hK hKV
    have hIm := compactImage K hK hm hKV
    obtain ⟨M,A,hM,hA,hb⟩ := hP.2.2.2.2 _ hIm.1 hIm.2
    exact ⟨M,A,hM,hA,fun r q hq => hb r _ ⟨q,hq,rfl⟩⟩

private theorem familyAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U V : Set F1PhasePt} (hV : IsOpen V) (hc : f1IsConic V)
    (hm : Set.MapsTo h5KappaRefPhase V U) {m : ℤ} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Ω V (fun μ => h5KappaRefOp (P μ)) := by
  refine ⟨⟨hP.1.1,hV,hc,fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hm hq),?_⟩,?_⟩
  · intro r
    refine ⟨?_,fun μ hμ => homogPull hm ((hP.1.2.2.2.2 r).2 μ hμ)⟩
    let L := (ContinuousLinearMap.fst ℂ E F1PhasePt).prod
      (swapPhase.comp (ContinuousLinearMap.snd ℂ E F1PhasePt))
    intro x hx
    have e (z : E × F1PhasePt) : L z = (z.1,h5KappaRefPhase z.2) :=
      Prod.ext rfl (swapPhase_eq z.2)
    have ha := ((hP.1.2.2.2.2 r).1 (x.1,h5KappaRefPhase x.2) ⟨hx.1,hm hx.2⟩)
    rw [← e x] at ha
    have ha' := ha.comp (L.analyticAt x)
    convert ha' using 1
    funext z
    simp only [Function.comp_apply,e,h5KappaRefOp,f1ZPiece]
  · intro S K hS hSΩ hK hKV
    have hIm := compactImage K hK hm hKV
    obtain ⟨M,A,hM,hA,hb⟩ := hP.2 S _ hS hSΩ hIm.1 hIm.2
    exact ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r q hq => (hb μ hμ).2.2 r _ ⟨q,hq,rfl⟩⟩⟩

private theorem ofDropEval (m d : ℤ) (P : F1DropSym) (q : F1PhasePt) :
    f1OfDrop m P d q.1 q.2 = if d ≤ m then f1Piece P (m-d).toNat q else 0 := rfl

theorem S_h_5_kappa_reference_analytic_v1_v1 : T_h_5_kappa_reference_analytic_v1 := by
  intro U V hU hV hc hm
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro P Q h d q hq
    exact h d _ (hm hq)
  · intro d q _
    rfl
  · intro P Q d q _
    rfl
  · intro c P d q _
    rfl
  · intro m P hP
    exact ⟨symbolAnalytic hV hc hm hP,fun _ _ => rfl⟩
  · intro m n P Q hP hQ d q hq
    unfold f1ZProd
    rw [toDropPull,toDropPull]
    change f1OfDrop (m+n) _ d (h5KappaRefPhase q).1 (h5KappaRefPhase q).2 =
      f1OfDrop (m+n) _ d q.1 q.2
    rw [ofDropEval,ofDropEval]
    split_ifs
    · exact (dropPullProduct hU hV hm _ _ (fun r => (hP.2.2.2.1 r).1)
        (fun r => (hQ.2.2.2.1 r).1) _ hq).symm
    · rfl
  · intro m P hP d q hq
    unfold f1ZAdjoint
    rw [toDropPull]
    change f1OfDrop m _ d (h5KappaRefPhase q).1 (h5KappaRefPhase q).2 = f1OfDrop m _ d q.1 q.2
    rw [ofDropEval,ofDropEval]
    split_ifs
    · exact (dropPullAdjoint hU hV hP.2.2.1 hm _ (fun r => (hP.2.2.2.1 r).1) _ hq).symm
    · rfl
  · intro E _ _ Ω m P h
    exact familyAnalytic hV hc hm h

end ProjectiveTwistorEinsteinGerms.Cards
end
