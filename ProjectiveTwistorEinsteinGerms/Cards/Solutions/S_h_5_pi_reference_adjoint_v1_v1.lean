module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_adjoint_mixed_powers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_expansion_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology BigOperators
open Filter Set
private abbrev AG (q : F1PhasePt) := D1AnalyticGerm q
private def yd (i : Fin 3) : F1PhasePt := (Pi.single i 1,0)
private def pd (i : Fin 3) : F1PhasePt := (0,Pi.single i 1)
private def dd (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) := fderiv ℂ f q v

private theorem anDir {q : F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f q) (v : F1PhasePt) : AnalyticAt ℂ (dd v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem anMix {q : F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (h5AdjMix f) q := by
  have h (i : Fin 3) : AnalyticAt ℂ (dd (yd i) (dd (pd i) f)) q :=
    anDir (anDir hf (pd i)) (yd i)
  unfold h5AdjMix
  rw [show (fun q => ∑ i : Fin 3, f1DY i (f1DP i f) q) =
      (fun u => dd (yd 0) (dd (pd 0) f) u + dd (yd 1) (dd (pd 1) f) u +
        dd (yd 2) (dd (pd 2) f) u) from funext fun u => Fin.sum_univ_three _]
  exact ((h 0).add (h 1)).add (h 2)

private theorem anIter (F : (F1PhasePt → ℂ) → F1PhasePt → ℂ) {q : F1PhasePt}
    (han : ∀ f, AnalyticAt ℂ f q → AnalyticAt ℂ (F f) q)
    (k : ℕ) {f : F1PhasePt → ℂ} (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (F^[k] f) q := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact han _ ih

private def eval (q : F1PhasePt) : AG q →ₗ[ℂ] ℂ where
  toFun g := g.val.liftOn (fun f => f q) (fun _ _ h => h.self_of_nhds)
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  map_smul' c a := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    rfl

private def GD (q v : F1PhasePt) : Module.End ℂ (AG q) where
  toFun g := d1_analyticGerm_directional g v
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    change d1_analyticGerm_mk (dd v (fun u => f u + g u)) (anDir (hf.add hg) v) =
      d1_analyticGerm_mk (fun u => dd v f u + dd v g u) ((anDir hf v).add (anDir hg v))
    rw [d1_analyticGerm_mk_eq]
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with u hu hv
    unfold dd
    rw [fderiv_fun_add hu.differentiableAt hv.differentiableAt]
    rfl
  map_smul' c a := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    change d1_analyticGerm_mk (dd v (fun u => c * f u)) (anDir (analyticAt_const.mul hf) v) =
      d1_analyticGerm_mk (fun u => c * dd v f u) (analyticAt_const.mul (anDir hf v))
    rw [d1_analyticGerm_mk_eq]
    filter_upwards [hf.eventually_analyticAt] with u hu
    unfold dd
    rw [(hu.differentiableAt.hasFDerivAt.const_mul c).fderiv]
    rfl

private def GM (q : F1PhasePt) (i : Fin 3) : Module.End ℂ (AG q) :=
  GD q (yd i) * GD q (pd i)

private theorem applyGM (q : F1PhasePt) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (GM q 0 + (GM q 1 + GM q 2)) (d1_analyticGerm_mk f hf) =
      d1_analyticGerm_mk (h5AdjMix f) (anMix hf) := by
  have hshape : h5AdjMix f = fun u =>
      dd (yd 0) (dd (pd 0) f) u +
        (dd (yd 1) (dd (pd 1) f) u + dd (yd 2) (dd (pd 2) f) u) := by
    funext u
    rw [h5AdjMix, Fin.sum_univ_three]
    change dd (yd 0) (dd (pd 0) f) u + dd (yd 1) (dd (pd 1) f) u +
      dd (yd 2) (dd (pd 2) f) u = _
    exact add_assoc _ _ _
  change d1_analyticGerm_mk _ ((anDir (anDir hf (pd 0)) (yd 0)).add
    ((anDir (anDir hf (pd 1)) (yd 1)).add (anDir (anDir hf (pd 2)) (yd 2)))) = _
  rw [d1_analyticGerm_mk_eq]
  exact (Eventually.of_forall (congrFun hshape.symm))

private theorem powGerm {q : F1PhasePt} (L : Module.End ℂ (AG q))
    (F : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (han : ∀ f, AnalyticAt ℂ f q → AnalyticAt ℂ (F f) q)
    (eq : ∀ f (hf : AnalyticAt ℂ f q),
      L (d1_analyticGerm_mk f hf) = d1_analyticGerm_mk (F f) (han f hf))
    (k : ℕ) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (L^k) (d1_analyticGerm_mk f hf) = d1_analyticGerm_mk (F^[k] f) (anIter F han k hf) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, eq]
    apply (d1_analyticGerm_mk_eq _ _).2
    exact Eventually.of_forall (congrFun (Function.iterate_succ_apply' F k f).symm)

private theorem powGD {q : F1PhasePt} (v : F1PhasePt)
    (k : ℕ) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (GD q v ^ k) (d1_analyticGerm_mk f hf) =
      d1_analyticGerm_mk ((dd v)^[k] f) (anIter (dd v) (fun _ h => anDir h v) k hf) :=
  powGerm (GD q v) (dd v) (fun _ h => anDir h v) (fun _ _ => rfl) k f hf

private abbrev Dmix (q : F1PhasePt) : Module.End ℂ (AG q) :=
  GM q 0 + (GM q 1 + GM q 2)

private abbrev dP := f1DP 2
private def negP (q : F1PhasePt) : F1PhasePt := (q.1,-q.2)

private theorem toOf (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem anRef {q : F1PhasePt} (hz : q.1 2 ≠ 0) :
    AnalyticAt ℂ h5PiRefPhase q := by
  have y (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have p (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have h₁ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).1) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 0).div (y 2) hz
    · exact (y 1).div (y 2) hz
    · exact (y 2).inv hz
  have h₂ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).2) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 2).mul (p 0)
    · exact (y 2).mul (p 1)
    · exact (y 2).neg.mul (((y 0).mul (p 0)).add ((y 1).mul (p 1)) |>.add ((y 2).mul (p 2)))
  exact h₁.prod h₂

private theorem anPull {q : F1PhasePt} (hz : q.1 2 ≠ 0) {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f (h5PiRefPhase q)) (b : ℕ) :
    AnalyticAt ℂ (h5PiAdjPull b f) q :=
  ((((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q).pow b).mul
    (hf.comp (anRef hz))

private theorem domNear {U : Set F1PhasePt} (hU : IsOpen U) {q : F1PhasePt}
    (hq : q ∈ h5PiAdjDom U) : ∀ᶠ u in 𝓝 q, u ∈ h5PiAdjDom U :=
  (((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous.continuousAt.eventually_ne hq.1).and
    ((anRef hq.1).continuousAt.eventually_mem (hU.mem_nhds hq.2))

private theorem anNeg {q : F1PhasePt} {f : F1PhasePt → ℂ} (h : AnalyticAt ℂ f (negP q)) :
    AnalyticAt ℂ (f1NegMom f) q := by
  let L : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
  exact h.comp (L.analyticAt q)

private theorem momSign (q : F1PhasePt) : h5PiRefPhase (negP q) = negP (h5PiRefPhase q) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [negP,h5PiRefPhase]
    ring

private theorem analyticFinite {ι : Type} {s : Finset ι} {q : F1PhasePt}
    {f : ι → F1PhasePt → ℂ} (h : ∀ i∈s, AnalyticAt ℂ (f i) q) :
    AnalyticAt ℂ (fun v => ∑ i∈s, f i v) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem mkSum {ι : Type} {s : Finset ι} {q : F1PhasePt}
    {f : ι → F1PhasePt → ℂ} (h : ∀ i, AnalyticAt ℂ (f i) q) :
    d1_analyticGerm_mk (fun v => ∑ i∈s, f i v) (analyticFinite (fun i _ => h i)) =
      ∑ i∈s, d1_analyticGerm_mk (f i) (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    rfl

private theorem evalMixed (q : F1PhasePt) {f : F1PhasePt → ℂ} (hf : AnalyticAt ℂ f q) (k : ℕ) :
    eval q ((Dmix q^k) (d1_analyticGerm_mk f hf)) = h5AdjMix^[k] f q := by
  rw [powGerm (Dmix q) h5AdjMix (fun _ h => anMix h) (applyGM q)]
  rfl

private theorem modes (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    ∀ s b : ℕ,
      AnalyticOnNhd ℂ (h5AdjMix^[s] (dP^[b] f)) U ∧
      f1IsHomog (d-(s : ℤ)-(b : ℤ)) U (h5AdjMix^[s] (dP^[b] f)) := by
  have right (b : ℕ) : AnalyticOnNhd ℂ (dP^[b] f) U ∧ f1IsHomog (d-(b : ℤ)) U (dP^[b] f) := by
    induction b with
    | zero => simpa using And.intro hf hh
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      rw [show d-((b+1 : ℕ) : ℤ) = (d-(b : ℤ))-1 by omega]
      exact (mix U hU hC _ _ ih.1 ih.2).1 2
  intro s b
  induction s with
  | zero => simpa using right b
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    rw [show d-((s+1 : ℕ) : ℤ)-(b : ℤ) = (d-(s : ℤ)-(b : ℤ))-1 by omega]
    exact (mix U hU hC _ _ ih.1 ih.2).2.1

private theorem dPMode (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    (s b : ℕ) :
    Set.EqOn (dP (h5AdjMix^[s] (dP^[b] f))) (h5AdjMix^[s] (dP^[b+1] f)) U := by
  induction s with
  | zero => simp [Function.iterate_succ_apply']; exact fun _ _ => rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply']
    intro q hq
    have h := modes mix hU hC d hf hh s b
    have he := (mix U hU hC _ _ h.1 h.2).2.2.1 hq
    change h5AdjMix (dP (h5AdjMix^[s] (dP^[b] f))) q =
      dP (h5AdjMix (h5AdjMix^[s] (dP^[b] f))) q at he
    rw [← he]
    unfold h5AdjMix
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : dP (h5AdjMix^[s] (dP^[b] f)) =ᶠ[𝓝 q] h5AdjMix^[s] (dP^[b+1] f) :=
      Filter.mem_of_superset (hU.mem_nhds hq) ih
    let g := dP (h5AdjMix^[s] (dP^[b] f))
    let h := h5AdjMix^[s] (dP^[b+1] f)
    have ep : fderiv ℂ g =ᶠ[𝓝 q] fderiv ℂ h := e.fderiv
    have eP : f1DP i g =ᶠ[𝓝 q] f1DP i h :=
      ep.fun_comp (fun L : F1PhasePt →L[ℂ] ℂ => L (pd i))
    have eD : fderiv ℂ (f1DP i g) q = fderiv ℂ (f1DP i h) q := eP.fderiv_eq
    calc
      _ = f1DY i (f1DP i g) q := rfl
      _ = f1DY i (f1DP i h) q := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (yd i)) eD
      _ = _ := by
        dsimp only [h]
        rw [Function.iterate_succ_apply' dP b f]
        rfl

private theorem pullMode (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    ∃ (G : ℕ → ℕ → AG q),
      (∀ s b, eval q (G s b) = h5PiAdjPull b (h5AdjMix^[s] (dP^[b] f)) q) ∧
      (∀ b, G 0 b = d1_analyticGerm_mk (h5PiAdjPull b (dP^[b] f))
        (anPull hq.1 ((modes mix hU hC d hf hh 0 b).1 _ hq.2) b)) ∧
      ∀ s b, Dmix q (G s b) =
        G (s+1) b + (2*(s : ℂ)+(b : ℂ)-2*((d+1 : ℤ) : ℂ)) • G s (b+1) := by
  let F (s b : ℕ) := h5AdjMix^[s] (dP^[b] f)
  have ha (s b : ℕ) : AnalyticAt ℂ (h5PiAdjPull b (F s b)) q :=
    anPull hq.1 ((modes mix hU hC d hf hh s b).1 _ hq.2) b
  let G (s b : ℕ) := d1_analyticGerm_mk (h5PiAdjPull b (F s b)) (ha s b)
  refine ⟨G,fun _ _ => rfl,fun _ => rfl,?_⟩
  intro s b
  show Dmix q (d1_analyticGerm_mk _ (ha s b)) = _
  rw [applyGM]
  have hs : h5AdjMix (F s b) = F (s+1) b := (Function.iterate_succ_apply' h5AdjMix s _).symm
  have h := modes mix hU hC d hf hh s b
  let A := 2*(s : ℂ)+(b : ℂ)-2*((d+1 : ℤ) : ℂ)
  change d1_analyticGerm_mk _ (anMix (ha s b)) =
    d1_analyticGerm_mk (fun u => h5PiAdjPull b (F (s+1) b) u +
      A * h5PiAdjPull (b+1) (F s (b+1)) u)
      ((ha (s+1) b).add (analyticAt_const.mul (ha s (b+1))))
  rw [d1_analyticGerm_mk_eq]
  filter_upwards [domNear hU hq] with u hu
  rw [(mix U hU hC _ _ h.1 h.2).2.2.2 b hu, hs]
  have he := dPMode mix hU hC d hf hh s b hu.2
  change f1DP 2 (h5AdjMix^[s] (dP^[b] f)) (h5PiRefPhase u) =
    F s (b+1) (h5PiRefPhase u) at he
  simp only [h5PiAdjPull, he]
  dsimp [A]
  push_cast
  ring

private abbrev DropData (U : Set F1PhasePt) (m : ℤ) (P : F1DropSym) :=
  ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m-(r : ℤ)) U (f1Piece P r)

private def sign (e : ℤ) : ℂ := (-1 : ℂ)^e

private theorem signNeg (U : Set F1PhasePt) (e : ℤ) {f : F1PhasePt → ℂ}
    (hh : f1IsHomog e U f) {q : F1PhasePt} (hq : q ∈ U) :
    f1NegMom f q = sign e * f q := by
  simpa [sign,f1NegMom] using hh q hq (-1 : ℂ) (by norm_num)

private theorem zpows (e : ℤ) (b : ℕ) (z : ℂ) :
    (-z)^b * sign (e-(b : ℤ)) = z^b * sign e := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  have hb : ((-1 : ℂ)^b) ≠ 0 := pow_ne_zero _ hn
  unfold sign
  rw [zpow_sub₀ hn,zpow_natCast,div_eq_mul_inv,show -z = (-1)*z by ring,mul_pow]
  field_simp [hb]

private theorem refAn {U : Set F1PhasePt} (m : ℤ) {P : F1DropSym}
    (hP : DropData U m P) {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) (k : ℕ) :
    AnalyticAt ℂ (f1Piece (h5PiRefDrop m P) k) q := by
  have az : AnalyticAt ℂ (fun u : F1PhasePt => u.1 2) q :=
    ((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  unfold f1Piece h5PiRefDrop
  apply analyticFinite (f := fun r u => (-u.1 2)^(k-r) *
    h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) *
      (dP^[k-r] (f1Piece P r)) (h5PiRefPhase u))
  intro r _
  exact (((az.neg.pow _).mul analyticAt_const).mul
    ((anIter dP (fun _ h => anDir h (pd 2)) _ ((hP r).1 _ hq.2)).comp (anRef hq.1)))

private theorem domNeg {U : Set F1PhasePt} (hC : f1IsConic U) {q : F1PhasePt}
    (hq : q ∈ h5PiAdjDom U) : negP q ∈ h5PiAdjDom U := by
  refine ⟨hq.1,?_⟩
  rw [momSign]
  simpa [negP] using hC _ hq.2 (-1 : ℂ) (by norm_num)

private theorem adjAsMix (powers : T_h_5_adjoint_mixed_powers_v1)
    (P : F1DropSym) (k : ℕ) {q : F1PhasePt}
    (hP : ∀ r, AnalyticAt ℂ (f1Piece P r) (negP q)) :
    f1Piece (f1DropAdjoint P) k q =
      ∑ r ∈ Finset.range (k+1),
        (((k-r).factorial : ℂ)⁻¹) * h5AdjMix^[k-r] (f1NegMom (f1Piece P r)) q := by
  unfold f1Piece f1DropAdjoint
  exact Finset.sum_congr rfl fun r _ => powers q _ (anNeg (hP r)) (k-r)

private theorem adjSourceGerm (powers : T_h_5_adjoint_mixed_powers_v1)
    (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) {P : F1DropSym} (hP : DropData U m P)
    (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    ∃ ha : AnalyticAt ℂ (f1Piece (f1DropAdjoint P) k) q,
      d1_analyticGerm_mk (f1Piece (f1DropAdjoint P) k) ha =
        ∑ r ∈ Finset.range (k+1),
          (sign (m-(r : ℤ)) / ((k-r).factorial : ℂ)) •
            d1_analyticGerm_mk (h5AdjMix^[k-r] (f1Piece P r))
              ((modes mix hU hC _ (hP r).1 (hP r).2 (k-r) 0).1 _ hq) := by
  let F (r : ℕ) := h5AdjMix^[k-r] (f1Piece P r)
  let c (r : ℕ) := sign (m-(r : ℤ)) / ((k-r).factorial : ℂ)
  have ah r : AnalyticAt ℂ (F r) q := (modes mix hU hC _ (hP r).1 (hP r).2 (k-r) 0).1 _ hq
  have hsum : AnalyticAt ℂ (fun u => ∑ r ∈ Finset.range (k+1), c r * F r u) q :=
    analyticFinite fun r _ => analyticAt_const.mul (ah r)
  have he : f1Piece (f1DropAdjoint P) k =ᶠ[𝓝 q]
      fun u => ∑ r ∈ Finset.range (k+1), c r * F r u := by
    filter_upwards [hU.mem_nhds hq] with u hu
    have hneg : negP u ∈ U := by simpa [negP] using hC _ hu (-1 : ℂ) (by norm_num)
    rw [adjAsMix powers P k (fun r => (hP r).1 _ hneg)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have eq : f1NegMom (f1Piece P r) =ᶠ[𝓝 u] fun v => sign (m-(r:ℤ)) * f1Piece P r v :=
      Filter.mem_of_superset (hU.mem_nhds hu) (by
        intro v hv
        exact signNeg U _ (hP r).2 hv)
    have h₁ := anNeg ((hP r).1 _ hneg)
    have h₂ := (analyticAt_const.mul ((hP r).1 _ hu) :
      AnalyticAt ℂ (fun v => sign (m-(r:ℤ)) * f1Piece P r v) u)
    have eg := (d1_analyticGerm_mk_eq h₁ h₂).2 eq
    have ep := congrArg (fun x => eval u ((Dmix u^(k-r)) x)) eg
    change eval u ((Dmix u^(k-r)) (d1_analyticGerm_mk _ h₁)) =
      eval u ((Dmix u^(k-r)) ((sign (m-(r:ℤ))) •
        d1_analyticGerm_mk (f1Piece P r) ((hP r).1 _ hu))) at ep
    rw [map_smul, map_smul, evalMixed, evalMixed] at ep
    rw [ep]
    dsimp [c,F]
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  refine ⟨hsum.congr he.symm,?_⟩
  calc
    _ = d1_analyticGerm_mk (fun u => ∑ r ∈ Finset.range (k+1), c r * F r u) hsum :=
      (d1_analyticGerm_mk_eq _ _).2 he
    _ = _ := mkSum (f := fun r u => c r * F r u)
      (fun r => analyticAt_const.mul (ah r))

private theorem refNegGerm (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) {P : F1DropSym} (hP : DropData U m P)
    (k : ℕ) {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    ∃ ha : AnalyticAt ℂ (f1NegMom (f1Piece (h5PiRefDrop m P) k)) q,
      d1_analyticGerm_mk (f1NegMom (f1Piece (h5PiRefDrop m P) k)) ha =
        ∑ r ∈ Finset.range (k+1),
          (sign (m-(r : ℤ)) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r)) •
            d1_analyticGerm_mk (h5PiAdjPull (k-r) (dP^[k-r] (f1Piece P r)))
              (anPull hq.1 ((modes mix hU hC _ (hP r).1 (hP r).2 0 (k-r)).1 _ hq.2) _) := by
  have ha := anNeg (refAn m hP (domNeg hC hq) k)
  let F r := h5PiAdjPull (k-r) (dP^[k-r] (f1Piece P r))
  let c (r : ℕ) := sign (m-(r : ℤ)) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r)
  have ah r : AnalyticAt ℂ (F r) q :=
    anPull hq.1 ((modes mix hU hC _ (hP r).1 (hP r).2 0 (k-r)).1 _ hq.2) _
  have hsum : AnalyticAt ℂ (fun u => ∑ r ∈ Finset.range (k+1), c r * F r u) q :=
    analyticFinite fun r _ => analyticAt_const.mul (ah r)
  have he : f1NegMom (f1Piece (h5PiRefDrop m P) k) =ᶠ[𝓝 q]
      fun u => ∑ r ∈ Finset.range (k+1), c r * F r u := by
    filter_upwards [domNear hU hq] with u hu
    change f1Piece (h5PiRefDrop m P) k (negP u) = _
    unfold f1Piece h5PiRefDrop
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmode := (modes mix hU hC _ (hP r).1 (hP r).2 0 (k-r)).2
    have hneg := signNeg U _ hmode hu.2
    simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero] at hneg
    change (f1DP 2)^[k-r] (f1Piece P r) (negP (h5PiRefPhase u)) =
      sign (m-(r : ℤ)-((k-r : ℕ) : ℤ)) *
        (f1DP 2)^[k-r] (f1Piece P r) (h5PiRefPhase u) at hneg
    rw [momSign,hneg]
    let B := h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r)
    let V := (f1DP 2)^[k-r] (f1Piece P r) (h5PiRefPhase u)
    change (-u.1 2)^(k-r) * B * (sign (m-(r : ℤ)-((k-r : ℕ) : ℤ)) * V) =
      sign (m-(r : ℤ)) * B * (u.1 2^(k-r) * V)
    calc
      _ = ((-u.1 2)^(k-r) * sign (m-(r : ℤ)-((k-r : ℕ) : ℤ))) * (B * V) := by ring
      _ = _ := by rw [zpows]; ring
  refine ⟨ha,?_⟩
  calc
    _ = d1_analyticGerm_mk (fun u => ∑ r ∈ Finset.range (k+1), c r * F r u) hsum :=
      (d1_analyticGerm_mk_eq ha hsum).2 he
    _ = _ := mkSum (f := fun r u => c r * F r u)
      (fun r => analyticAt_const.mul (ah r))

private theorem triangle {V : Type} [AddCommMonoid V] (k : ℕ) (F : ℕ → ℕ → V) :
    (∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1), F r (l-r)) =
      ∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1-r), F r s := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2,x.1-x.2⟩) (fun x hx => ?_)
    (fun x hx y hy eq => ?_) (fun y hy => ?_) (fun x _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · have ha := congrArg Sigma.fst eq
    have hb := congrArg (fun p : Sigma (fun _ : ℕ => ℕ) => p.2) eq
    change x.2 = y.2 at ha
    change x.1 - x.2 = y.1 - y.2 at hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    have h₁ : x.1 = y.1 := by omega
    cases x; cases y
    simp_all
  · simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨y.1+y.2,y.1⟩,?_ ,?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rcases y with ⟨a,b⟩
      simp

private theorem modeSwap (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    (s b : ℕ) :
    EqOn (dP^[b] (h5AdjMix^[s] f)) (h5AdjMix^[s] (dP^[b] f)) U := by
  induction b with
  | zero => exact fun _ _ => rfl
  | succ b ih =>
    simp only [Function.iterate_succ_apply']
    intro q hq
    have e : dP^[b] (h5AdjMix^[s] f) =ᶠ[𝓝 q] h5AdjMix^[s] (dP^[b] f) :=
      Filter.mem_of_superset (hU.mem_nhds hq) ih
    calc
      _ = dP (h5AdjMix^[s] (dP^[b] f)) q :=
        congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (pd 2)) e.fderiv_eq
      _ = _ := by
        simpa only [Function.iterate_succ_apply'] using dPMode mix hU hC d hf hh s b hq

private def commonCoeff (m : ℤ) (P : F1DropSym) (k : ℕ) (q : F1PhasePt) : ℂ :=
  ∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1-r),
    sign (m-(r : ℤ)) *
      (((-1 : ℂ)^(k-r-s) *
        h5PiBinom ((m : ℂ)-(r : ℂ)+1-(s : ℂ)) (k-r-s)) / (s.factorial : ℂ)) *
      h5PiAdjPull (k-r-s) (h5AdjMix^[s] (dP^[k-r-s] (f1Piece P r))) q

private theorem adjRefCommon (powers : T_h_5_adjoint_mixed_powers_v1)
    (mix : T_h_5_pi_adjoint_mixed_chain_v1) (expansion : T_h_5_pi_adjoint_expansion_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) {P : F1DropSym} (hP : DropData U m P) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    f1Piece (f1DropAdjoint (h5PiRefDrop m P)) k q = commonCoeff m P k q := by
  let F (r b : ℕ) := h5PiAdjPull b (dP^[b] (f1Piece P r))
  let a (r : ℕ) : ℤ := m-(r : ℤ)+1
  let c (r b : ℕ) := sign (m-(r : ℤ)) * h5PiBinom (a r : ℂ) b
  have aF (r b : ℕ) : AnalyticAt ℂ (F r b) q :=
    anPull hq.1 ((modes mix hU hC _ (hP r).1 (hP r).2 0 b).1 _ hq.2) b
  rw [adjAsMix powers (h5PiRefDrop m P) k
    (fun r => refAn m hP (domNeg hC hq) r)]
  have eq :
      (∑ l ∈ Finset.range (k+1), ((k-l).factorial : ℂ)⁻¹ *
        h5AdjMix^[k-l] (f1NegMom (f1Piece (h5PiRefDrop m P) l)) q) =
      ∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1),
        c r (l-r) * ((k-l).factorial : ℂ)⁻¹ *
          eval q ((Dmix q^(k-l)) (d1_analyticGerm_mk (F r (l-r)) (aF r (l-r)))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨ha, he⟩ := refNegGerm mix hU hC m hP l hq
    rw [← evalMixed q ha, he, map_sum, map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul,map_smul]
    dsimp [c,a,F]
    push_cast
    simp [mul_comm,mul_assoc]
  rw [eq]
  have eq' :
      (∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1),
        c r (l-r) * ((k-l).factorial : ℂ)⁻¹ *
          eval q ((Dmix q^(k-l)) (d1_analyticGerm_mk (F r (l-r)) (aF r (l-r))))) =
      ∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1),
        c r (l-r) * ((k-r-(l-r)).factorial : ℂ)⁻¹ *
          eval q ((Dmix q^(k-r-(l-r))) (d1_analyticGerm_mk (F r (l-r)) (aF r (l-r)))) := by
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => ?_
    have e : k-r-(l-r) = k-l := by simp only [Finset.mem_range] at hl hr; omega
    rw [e]
  rw [eq', triangle k (fun r b => c r b * ((k-r-b).factorial : ℂ)⁻¹ *
    eval q ((Dmix q^(k-r-b)) (d1_analyticGerm_mk (F r b) (aF r b))))]
  unfold commonCoeff
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨G, hEval, hFirst, hStep⟩ := pullMode mix hU hC (m-(r : ℤ)) (hP r).1 (hP r).2 hq
  let n := k-r
  have hN : k+1-r = n+1 := by
    simp only [Finset.mem_range] at hr
    dsimp [n]
    omega
  rw [hN]
  have H := congrArg (eval q) (expansion (AG q) (Dmix q) G (a r) hStep n)
  simp only [map_sum,map_smul,smul_eq_mul] at H
  calc
    _ = sign (m-(r : ℤ)) *
        ∑ b ∈ Finset.range (n+1),
          (h5PiBinom (a r : ℂ) b / ((n-b).factorial : ℂ)) *
            eval q ((Dmix q^(n-b)) (G 0 b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hFirst]
      dsimp [c,F,n]
      ring
    _ = _ := by
      rw [H,Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hEval]
      dsimp [a,n]
      push_cast
      ring

private theorem refAdjCommon (powers : T_h_5_adjoint_mixed_powers_v1)
    (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) {P : F1DropSym} (hP : DropData U m P) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    f1Piece (h5PiRefDrop m (f1DropAdjoint P)) k q = commonCoeff m P k q := by
  let θ := h5PiRefPhase q
  unfold f1Piece h5PiRefDrop
  have eq (l : ℕ) :
      dP^[k-l] (f1Piece (f1DropAdjoint P) l) θ =
        ∑ r ∈ Finset.range (l+1),
          (sign (m-(r : ℤ)) / ((l-r).factorial : ℂ)) *
            h5AdjMix^[l-r] (dP^[k-l] (f1Piece P r)) θ := by
    obtain ⟨ha, he⟩ := adjSourceGerm powers mix hU hC m hP l hq.2
    let L := GD θ (pd 2)^(k-l)
    calc
      _ = eval θ (L (d1_analyticGerm_mk (f1Piece (f1DropAdjoint P) l) ha)) := by
        dsimp [L]
        rw [powGD]
        rfl
      _ = _ := by
        rw [he,map_sum,map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul,map_smul]
        simp only [smul_eq_mul]
        congr 1
        have hf := (modes mix hU hC _ (hP r).1 (hP r).2 (l-r) 0).1 _ hq.2
        calc
          _ = dP^[k-l] (h5AdjMix^[l-r] (f1Piece P r)) θ :=
            congrArg (eval θ) (powGD (pd 2) (k-l) _ hf)
          _ = _ := modeSwap mix hU hC _ (hP r).1 (hP r).2 (l-r) (k-l) hq.2
  change (∑ l ∈ Finset.range (k+1), (-q.1 2)^(k-l) *
    h5PiBinom ((m : ℂ)-(l : ℂ)+1) (k-l) * dP^[k-l] (f1Piece (f1DropAdjoint P) l) θ) = _
  simp_rw [eq, Finset.mul_sum]
  have e :
      (∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1),
        (-q.1 2)^(k-l) * h5PiBinom ((m : ℂ)-(l : ℂ)+1) (k-l) *
          ((sign (m-(r : ℤ)) / ((l-r).factorial : ℂ)) *
            h5AdjMix^[l-r] (dP^[k-l] (f1Piece P r)) θ)) =
      ∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1),
        sign (m-(r : ℤ)) *
          (((-1 : ℂ)^(k-r-(l-r)) *
            h5PiBinom ((m : ℂ)-(r : ℂ)+1-((l-r : ℕ) : ℂ)) (k-r-(l-r))) /
            ((l-r).factorial : ℂ)) *
          h5PiAdjPull (k-r-(l-r)) (h5AdjMix^[l-r] (dP^[k-r-(l-r)] (f1Piece P r))) q := by
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => ?_
    have hle : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have e₁ : k-r-(l-r) = k-l := by omega
    have e₂ : (m : ℂ)-(r : ℂ)+1-((l-r : ℕ) : ℂ) = (m : ℂ)-(l : ℂ)+1 := by
      rw [Nat.cast_sub hle]; ring
    rw [e₁,e₂]
    unfold h5PiAdjPull
    rw [show -q.1 2 = (-1) * q.1 2 by ring,mul_pow]
    ring
  rw [e]
  exact triangle k (fun r s => sign (m-(r : ℤ)) *
    (((-1 : ℂ)^(k-r-s) * h5PiBinom ((m : ℂ)-(r : ℂ)+1-(s : ℂ)) (k-r-s)) /
      (s.factorial : ℂ)) *
    h5PiAdjPull (k-r-s) (h5AdjMix^[s] (dP^[k-r-s] (f1Piece P r))) q)

theorem S_h_5_pi_reference_adjoint_v1_v1
    (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    (powers : T_h_5_adjoint_mixed_powers_v1)
    (expansion : T_h_5_pi_adjoint_expansion_v1) : T_h_5_pi_reference_adjoint_v1 := by
  intro U m P h d q hq
  have hP : DropData U m (f1ToDrop m P) := h.2.2.2
  unfold h5PiRefOp f1ZAdjoint
  simp only [toOf]
  by_cases hd : d ≤ m
  · rw [f1OfDrop, ite_eq_left hd, f1OfDrop, ite_eq_left hd]
    exact (adjRefCommon powers mix expansion h.1 h.2.1 m hP _ hq).trans
      (refAdjCommon powers mix h.1 h.2.1 m hP _ hq).symm
  · simp [f1OfDrop,hd]

end ProjectiveTwistorEinsteinGerms.Cards
end
