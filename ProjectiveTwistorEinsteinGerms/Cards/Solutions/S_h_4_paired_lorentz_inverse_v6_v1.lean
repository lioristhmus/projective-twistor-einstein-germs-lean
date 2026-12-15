module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_lorentz_inverse_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_homogeneous_quantized_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_lorentz_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6500000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators Classical

-- Use the order-independent H.4 inner action and the same adjoint
-- involution as for the H.3 overlap inverse.
private lemma s34c_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma drop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma adjoint_invol_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u) :
    f1ZEqOn V (f1ZAdjoint 0 (f1ZAdjoint 0 u)) u := by
  have hI := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.1
  intro d q hq
  simp only [f1ZAdjoint,drop_ofDrop,f1OfDrop]
  split_ifs with hd
  · rw [hI (0-d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : 0 - ((0 - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hu.1 d (not_le.mp hd) q hq).symm

private lemma adjoint_first_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u)
    (hstar : f1ZIsAnalytic 0 V (f1ZAdjoint 0 u)) (hU1 : f1FirstUnitClass V u) :
    f1FirstUnitClass V (f1ZAdjoint 0 u) := by
  have hP := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.2.2.1
  refine ⟨hstar.1,fun q hq => ?_⟩
  simp only [f1ZAdjoint,f1OfDrop,le_refl,↓reduceIte,sub_self,Int.toNat_zero]
  rw [hP q hq,zpow_zero,one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private lemma local_comp {A B C : Set F1PhasePt}
    {f g : F1ZSym → F1ZSym} {α β : F1PhasePt → F1PhasePt}
    (hf : f1IsLocalOpMap A B f (fun h p => h (α p)))
    (hg : f1IsLocalOpMap B C g (fun h p => h (β p)))
    (hβ : MapsTo β C B) :
    f1IsLocalOpMap A C (g ∘ f) (fun h p => h (α (β p))) := by
  refine ⟨fun P Q h => hg.1 _ _ (hf.1 P Q h),?_,?_,?_,?_,?_,?_⟩
  · exact fun d q hq => (hg.1 _ _ hf.2.1 d q hq).trans (hg.2.1 d q hq)
  · exact fun P Q d q hq =>
      (hg.1 _ _ (hf.2.2.1 P Q) d q hq).trans (hg.2.2.1 _ _ d q hq)
  · exact fun c P d q hq =>
      (hg.1 _ _ (hf.2.2.2.1 c P) d q hq).trans (hg.2.2.2.1 _ _ d q hq)
  · intro m P hP
    have hF := hf.2.2.2.2.1 m P hP
    have hG := hg.2.2.2.2.1 m (f P) hF.1
    exact ⟨hG.1,fun p hp => (hG.2 p hp).trans (hF.2 (β p) (hβ hp))⟩
  · intro m n P Q hP hQ d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
      (hg.2.2.2.2.2.1 m n _ _ (hf.2.2.2.2.1 m P hP).1 (hf.2.2.2.2.1 n Q hQ).1 d q hq)
  · intro m P hP d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.2 m P hP) d q hq).trans
      (hg.2.2.2.2.2.2 m _ (hf.2.2.2.2.1 m P hP).1 d q hq)

private lemma normalizedStar (model : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {C : F1ZSym} (unit : g5IsNormalizedUnitary V C) :
    g5IsNormalizedUnitary V (f1ZAdjoint 0 C) := by
  have star := model.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 V 0 C unit.1
  have prod := model.2.2.2.2.2.2.2.2.2.2.2.1 V unit.1.2.1 0 0
  have inv := adjoint_invol_zero model unit.1
  exact ⟨star,adjoint_first_zero model unit.1 star unit.2.1,
    s34c_f1ZEqOn_trans (prod _ _ _ _ inv (fun _ _ _ => rfl)) unit.2.2.2,
    s34c_f1ZEqOn_trans (prod _ _ _ _ (fun _ _ _ => rfl) inv) unit.2.2.1⟩
private lemma literalRoundtrip_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

-- Restriction and reflection on actual conic products.
private lemma conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (conjVec_invol p.1) (star_star p.2)
private lemma conjPhase_cont : Continuous g5ConjPhasePt := (conjVec_cont.comp continuous_fst).prodMk (conjVec_cont.comp continuous_snd)
private lemma conjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp only [f1ConjPhaseSet, Set.mem_ofPred_eq, conjVec_invol]
private lemma conjPhaseSet_open {U : Set F1PhasePt} (h : IsOpen U) : IsOpen (f1ConjPhaseSet U) := h.preimage conjPhase_cont
private lemma conjPhaseSet_conic {U : Set F1PhasePt} (h : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  show (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [show conjVec (c • q.2) = star c • conjVec q.2 from funext fun l => by simp [conjVec]]
  exact h (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
private lemma restrictJoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ' : IsOpen Ω') (hSubΩ : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hSubU : U' ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hP.1.2.2.2.1 p (hSubΩ hp) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun p hp q hq c hc => (hP.1.2.2.2.2 r).2 p (hSubΩ hp) q (hSubU hq) c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSubΩ) hKc (hKsub.trans hSubU)⟩

private lemma s32c1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s32c1_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) = ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, s32c1_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, s32c1_phaseToContact_smul q ht] <;> ring

private lemma correctedLocal (model : T_f_1_local_model_v1)
    (ad : T_h_4a_closed_star_and_contracts_v1)
    {A B : Set F1PhasePt} {s : F1PhasePt → F1PhasePt} {r : F1ZSym → F1ZSym} {Z : F1ZSym}
    (sb : B ⊆ f1ConicSector) (u : g5IsNormalizedUnitary B Z)
    (raw : f1IsSheafLocalOpMap A B r s) :
    f1IsSheafLocalOpMap A B (h4AdUnit B (f1ZAdjoint 0 Z) ∘ r) s := by
  have w := normalizedStar model u
  have act := ad.2.2.1 _ _ u.1.2.1 u.1.2.2.1 sb w.1 w.2.1 w.2.2.1 w.2.2.2
  intro U V o c su p t sv m
  exact local_comp (raw U V o c su p t sv m)
    (act.1 V V p t sv p t sv (fun _ hv => hv)) (fun _ hv => hv)

-- Correct the reflected map by its own square. The adjoint on the
-- other side is used only to cancel that map on the left.
private lemma cancellation (model : T_f_1_local_model_v1)
    (ad : T_h_4a_closed_star_and_contracts_v1)
    {A B : Set F1PhasePt} {s g : F1PhasePt → F1PhasePt} {r k : F1ZSym → F1ZSym}
    {Z T : F1ZSym} (sa : A ⊆ f1ConicSector) (sb : B ⊆ f1ConicSector)
    (u : g5IsNormalizedUnitary A T) (v : g5IsNormalizedUnitary B Z)
    (raw : f1IsSheafLocalOpMap A B r s) (dir : f1IsSheafLocalOpMap B A k g)
    (a : ∀ X, IsOpen X → f1IsConic X → X ⊆ A →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (k (r P)) (g5Ad T m P))
    (b : ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ B →
      ∀ m P, f1ZIsAnalytic m Y P → f1ZEqOn Y (r (k P)) (g5Ad Z m P)) :
    let j := h4AdUnit B (f1ZAdjoint 0 Z) ∘ r
    (∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ B →
      ∀ m P, f1ZIsAnalytic m Y P → f1ZEqOn Y (j (k P)) P) ∧
    ∀ X Y, IsOpen X → f1IsConic X → X ⊆ A → IsOpen Y → f1IsConic Y → Y ⊆ B →
      MapsTo s Y X → ∀ m P, f1ZIsAnalytic m X P →
        f1ZEqOn Y (j P) (g5Ad (f1ZAdjoint 0 Z) m (r P)) ∧
        f1ZEqOn Y (r P) (g5Ad Z m (j P)) ∧
        (MapsTo g X Y → f1ZEqOn X (k (j P)) P) := by
  intro j
  have w := normalizedStar model v
  have wr := normalizedStar model u
  have f := ad.2.2.1 _ _ v.1.2.1 v.1.2.2.1 sb v.1 v.2.1 v.2.2.1 v.2.2.2
  have h := ad.2.2.1 _ _ v.1.2.1 v.1.2.2.1 sb w.1 w.2.1 w.2.2.1 w.2.2.2
  have l := ad.2.2.1 _ _ u.1.2.1 u.1.2.2.1 sa u.1 u.2.1 u.2.2.1 u.2.2.2
  have d := ad.2.2.1 _ _ u.1.2.1 u.1.2.2.1 sa wr.1 wr.2.1 wr.2.2.1 wr.2.2.2
  constructor
  · intro Y oy cy sy m P hP
    have e := s34c_f1ZEqOn_trans (b Y oy cy sy m P hP)
      (s34c_f1ZEqOn_symm (f.2 Y m P oy cy sy hP).1)
    exact s34c_f1ZEqOn_trans ((h.1 Y Y oy cy sy oy cy sy (fun _ hx => hx)).1 _ _ e)
      (f.2 Y m P oy cy sy hP).2.1
  intro X Y ox cx sx oy cy sy rs m P hP
  have rP := ((raw X Y ox cx sx oy cy sy rs).2.2.2.2.1 m P hP).1
  have jP := ((correctedLocal model ad sb v raw X Y ox cx sx oy cy sy rs).2.2.2.2.1 m P hP).1
  have undo : f1ZEqOn Y (h4AdUnit B Z (j P)) (r P) := (f.2 Y m _ oy cy sy rP).2.2
  have e := (f.2 Y m _ oy cy sy jP).1
  refine ⟨(h.2 Y m _ oy cy sy rP).1,s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm undo) e,?_⟩
  intro mg
  have kk := dir Y X oy cy sy ox cx sx mg
  have kP := (kk.2.2.2.2.1 m _ jP).1
  have eq := s34c_f1ZEqOn_trans (b Y oy cy sy m _ jP)
    (s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm e) undo)
  have ds := d.1 X X ox cx sx ox cx sx (fun _ hx => hx)
  have same := ds.1 _ _ (kk.1 _ _ eq)
  have rev (R) (hR : f1ZIsAnalytic m X R) :
      f1ZEqOn X (h4AdUnit A (f1ZAdjoint 0 T) (k (r R))) R := by
    have ur := l.2 X m R ox cx sx hR
    exact s34c_f1ZEqOn_trans (ds.1 _ _
      (s34c_f1ZEqOn_trans (a X ox cx sx m R hR) (s34c_f1ZEqOn_symm ur.1))) ur.2.1
  exact s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm (rev _ kP))
    (s34c_f1ZEqOn_trans same (rev _ hP))

private lemma conjPhase_twice (x : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt x) = x :=
  Prod.ext (conjVec_invol x.1) (conjVec_invol x.2)

private lemma conjScale (x : F1PhasePt) (t : ℂ) :
    g5ConjPhasePt (x.1,t • x.2) = ((g5ConjPhasePt x).1,star t • (g5ConjPhasePt x).2) :=
  Prod.ext rfl (funext fun i => by simp [g5ConjPhasePt,conjVec])

private lemma realY (l : Fin 3) : f1ZConj (f1ZCoordY l) = f1ZCoordY l := by
  funext d x y
  simp [f1ZConj,f1ZCoordY,f1OfDrop,f1DropQ0,conjVec,apply_ite star]

private lemma realP (l : Fin 3) : f1ZConj (f1ZCoordP l) = f1ZCoordP l := by
  funext d x y
  simp [f1ZConj,f1ZCoordP,f1OfDrop,f1DropQ0,conjVec,apply_ite star]

private lemma lift_scale (y : P9Pt) (t : ℂ) :
    f1ContactToPhase y t = ((f1ContactToPhase y 1).1,t • (f1ContactToPhase y 1).2) :=
  Prod.ext rfl (funext fun i => by fin_cases i <;> simp [f1ContactToPhase])

-- The square unit, its adjoint, and all the corrected coordinate
-- tests live on one fixed conic product.
private lemma correctedTests
    (model : T_f_1_local_model_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (sc : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    {h : ℕ} {Ω : Set (H1PassiveParameterV1 h)} {B : Set F1PhasePt}
    {Z : H1PassiveParameterV1 h → F1ZSym}
    (o : IsOpen Ω) (ob : IsOpen B) (cb : f1IsConic B) (sb : B ⊆ f1ConicSector)
    (a : f4FamilyIsAnalytic 0 Ω B Z) (u : ∀ p ∈ Ω, g5IsNormalizedUnitary B (Z p))
    (R : H1PassiveParameterV1 h → F1ZSym)
    (ze : ∀ p ∈ Ω, Z p = f1ZConj (R (h4ConjParamV1 p)))
    (astar : f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω) (f1ConjPhaseSet B)
      (fun p => f1ZAdjoint 0 (R p)))
    {m : ℤ} {P : H1PassiveParameterV1 h → F1ZSym} (hp : f4FamilyIsAnalytic m Ω B P) :
    f4FamilyIsAnalytic m Ω B (fun p => h4AdUnit B (f1ZAdjoint 0 (Z p)) (P p)) := by
  have b := sc.1.1 0 Ω _ _ o astar
  rw [conjPhaseSet_invol] at b
  have fs : f4FamilyIsAnalytic 0 Ω B (fun p => f1ZAdjoint 0 (Z p)) := by
    apply literalRoundtrip_family_congr b
    intro p h₀
    rw [ze p h₀]
    have e := lin.2.2.2.2.2.2.2.2.2.1 0 _ _ (show f1ZIsAnalytic 0 (f1ConjPhaseSet B)
        (R (h4ConjParamV1 p)) from by
      have hh := (u p h₀).1
      rw [ze p h₀] at hh
      have r := lin.2.2.2.2.2.2.2.1 0 _ _ hh
      have rr : ∀ L, f1ZConj (f1ZConj L) = L := fun L => by
        funext d y v; simp [f1ZConj,conjVec_invol]
      rw [rr] at r
      exact r)
    rw [conjPhaseSet_invol] at e
    exact e
  have fss : f4FamilyIsAnalytic 0 Ω B (fun p => f1ZAdjoint 0 (f1ZAdjoint 0 (Z p))) :=
    literalRoundtrip_family_congr a (fun p h₀ => s34c_f1ZEqOn_symm (adjoint_invol_zero model (u p h₀).1))
  exact sc.2.2.1 Ω B _ o ob cb sb fs fss (fun p h₀ => normalizedStar model (u p h₀)) _ _ hp

/-- Extract the two actual sheaf maps on their square sets, reflect
the second coordinate tests, and correct them before applying the
contact germ construction in the reverse direction. -/
theorem S_h_4_paired_lorentz_inverse_v6_v1
    (germ : T_h_4_homogeneous_quantized_germ_v6)
    (paired : T_h_4_paired_lorentz_origin_v6)
    (ad : T_h_4a_closed_star_and_contracts_v1)
    (model : T_f_1_local_model_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (sc : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1) :
    T_h_4_paired_lorentz_inverse_v6 := by
  intro h ι V E U₀ C₀ α β _ _ _ _ _ _ _ a₀ Tin Rrad D₀ L₀ O₀ sites H₀ f₁ K₀ Ω₀ ε n
    C₁ C₂ side₁ side₂ i D j O' g s k k' Za Zb A B back
  obtain ⟨ret,_,fb,units,_⟩ := paired H₀ f₁ K₀ Ω₀ ε C₁ C₂ side₁ side₂ i
  have ji : C₂.chartSwap j = i := ret
  obtain ⟨o,_,_,_,_,_,_,objects,_,sq₁,_,_,_,tests₁,_,_,op₁,_⟩ := side₁.2.2.2.1
  obtain ⟨o',_,_,_,_,_,_,_,_,sq₂,_,_,_,tests₂,ana₂,_,op₂,_⟩ := side₂.2.2.2.1
  have bar (p : D) (hp : p ∈ Ω₀) : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₀ := by
    change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₀
    rwa [conjParam_invol]
  have da (p : D) (hp : p ∈ Ω₀) := (sq₁ j).2.2.2.2 p hp
  have db (p : D) (hp : p ∈ Ω₀) := (sq₂ i).2.2.2.2 _ (bar p hp)
  have oa : IsOpen A := (sq₁ j).1
  have ca : f1IsConic A := (sq₁ j).2.1
  have sa : A ⊆ f1ConicSector := (sq₁ j).2.2.1
  have ob : IsOpen B := conjPhaseSet_open (sq₂ i).1
  have cb : f1IsConic B := conjPhaseSet_conic (sq₂ i).2.1
  have sb : B ⊆ f1ConicSector := by
    intro q hq
    have hn : star (q.2 0) ≠ 0 := (sq₂ i).2.2.1 hq
    exact star_ne_zero.mp hn
  let Q := fun p : D => (O' p).UOp i
  let R := fun p : D => (C₁.R p).UOp j
  have aq (p : D) (hp : p ∈ Ω₀) : A ⊆ R p :=
    fun _ hx => (interior_subset (da p hp hx)).1.1
  have bq (p : D) (hp : p ∈ Ω₀) : B ⊆ Q p :=
    fun _ hx => (interior_subset (db p hp hx)).1.1
  have mg (p : D) (hp : p ∈ Ω₀) : MapsTo (g p) A (Q p) := by
    intro x hx
    have e := (interior_subset (da p hp hx)).1.2.2.2
    rw [ji] at e
    exact e
  have ms (p : D) (hp : p ∈ Ω₀) : MapsTo (s p) B (R p) := by
    intro x hx
    have e := (interior_subset (db p hp hx)).1.2.2.2
    simp only [conjParam_invol] at e
    exact e
  have left (p : D) (hp : p ∈ Ω₀) : LeftInvOn (s p) (g p) A := by
    intro x hx
    have e := (interior_subset (da p hp hx)).2.2
    rw [ji] at e
    exact (congrArg g5ConjPhasePt e).trans (conjPhase_twice x)
  have right (p : D) (hp : p ∈ Ω₀) : LeftInvOn (g p) (s p) B := by
    intro x hx
    have e := (interior_subset (db p hp hx)).2.2
    simp only [conjParam_invol,conjVec_invol] at e
    exact e
  have fwd (p : D) (hp : p ∈ Ω₀) : f1IsSheafLocalOpMap (Q p) A (k p) (g p) := by
    intro X Y ox cx ix oy cy iy m
    apply ((op₁ p hp).1 i).1 X Y ox cx ix oy cy _ m
    intro x hx
    have e := (interior_subset (da p hp (iy hx))).1
    rw [ji] at e
    exact e
  have rev (p : D) (hp : p ∈ Ω₀) : f1IsSheafLocalOpMap (R p) B (k' p) (s p) := by
    have f := ((op₂ _ (bar p hp)).1 j).1
    simp only [ji,conjParam_invol] at f
    have e := lin.2.2.2.2.2.2.1 _ _ _ _ f
    change f1IsSheafLocalOpMap (f1ConjPhaseSet (f1ConjPhaseSet ((C₁.R p).UOp j))) _ _ _ at e
    rw [conjPhaseSet_invol] at e
    intro X Y ox cx ix oy cy iy m
    apply e X Y ox cx ix oy cy _ m
    intro y hy
    have hy' := (interior_subset (db p hp (iy hy))).1
    simp only [conjParam_invol] at hy'
    exact hy'
  have loc (p : D) (hp : p ∈ Ω₀) : f1IsSheafLocalOpMap B A (k p) (g p) :=
    fun X Y a b c d e f m => fwd p hp X Y a b (c.trans (bq p hp)) d e f m
  have raw (p : D) (hp : p ∈ Ω₀) : f1IsSheafLocalOpMap A B (k' p) (s p) :=
    fun X Y a b c d e f m => rev p hp X Y a b (c.trans (aq p hp)) d e f m
  have backloc (p : D) (hp : p ∈ Ω₀) : f1IsSheafLocalOpMap (R p) B (back p) (s p) :=
    correctedLocal model ad sb (units p hp).2.1 (rev p hp)
  have sq (p : D) (hp : p ∈ Ω₀) (X) (ox : IsOpen X) (cx : f1IsConic X) (ix : X ⊆ A) :
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (k p (k' p P)) (g5Ad (Za p) m P) := by
    have e := ((op₁ p hp).2.1 j).2 X X ox cx (ix.trans (aq p hp)) ox cx
      (ix.trans (da p hp)) Subset.rfl
    simp only [ji] at e
    exact e
  have sq' (p : D) (hp : p ∈ Ω₀) := (units p hp).2.2.2.2.2
  have cancel (p : D) (hp : p ∈ Ω₀) :=
    cancellation model ad sa sb (units p hp).1 (units p hp).2.1 (raw p hp)
      (loc p hp) (sq p hp) (sq' p hp)
  have hg (p : D) (_hp : p ∈ Ω₀) (x) (_hx : x ∈ A) (t : ℂ) (ht : t ≠ 0) :
      g p (x.1,t • x.2) = ((g p x).1,t • (g p x).2) :=
    s32c1_opCompPhaseMap_smul _ _ _ _ x ht
  have hs (p : D) (_hp : p ∈ Ω₀) (x) (_hx : x ∈ B) (t : ℂ) (ht : t ≠ 0) :
      s p (x.1,t • x.2) = ((s p x).1,t • (s p x).2) := by
    dsimp only [s]
    rw [conjScale, s32c1_opCompPhaseMap_smul _ _ _ _ _ (star_ne_zero.mpr ht),conjScale,star_star]
  have ia : A ⊆ C₁.U_tgt i := by
    have e := (sq₁ j).2.2.2.1
    rw [ji] at e
    exact e
  have ib : C₂.U_sq i ⊆ C₂.U_tgt j := (sq₂ i).2.2.2.1
  have ag := germ Ω₀ A B Q g k o oa ca sa ob cb sb
    (fun p hp => ⟨((objects p hp).2.1.1.1 i).1,((objects p hp).2.1.1.1 i).2,
      bq p hp,mg p hp,fwd p hp⟩) hg
    (fun l => ⟨restrictJoint o Subset.rfl oa ca ia ((tests₁ i).1 l).1,
      restrictJoint o Subset.rfl oa ca ia ((tests₁ i).1 l).2⟩)
  have astar : f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω₀) (f1ConjPhaseSet B)
      (fun p => f1ZAdjoint 0 (C₂.ZOp p i)) := by
    rw [show f1ConjPhaseSet B = C₂.U_sq i from conjPhaseSet_invol _]
    exact (ana₂ i).2.2.1
  have cor := @correctedTests model lin sc h Ω₀ B Zb o ob cb sb fb
    (fun p hp => (units p hp).2.1) (fun p => C₂.ZOp p i) (fun _ _ => rfl) astar
  have tests (l : Fin 3) : f4FamilyIsAnalytic 0 Ω₀ B (fun p => back p (f1ZCoordY l)) ∧
      f4FamilyIsAnalytic 1 Ω₀ B (fun p => back p (f1ZCoordP l)) := by
    dsimp only [back,Function.comp_apply,k']
    simp only [realY,realP]
    exact ⟨cor (sc.1.1 _ _ _ _ o (restrictJoint o' Subset.rfl (sq₂ i).1 (sq₂ i).2.1 ib
        ((tests₂ j).1 l).1)),
      cor (sc.1.1 _ _ _ _ o (restrictJoint o' Subset.rfl (sq₂ i).1 (sq₂ i).2.1 ib
        ((tests₂ j).1 l).2))⟩
  have ar := germ Ω₀ B A R s back o ob cb sb oa ca sa
    (fun p hp => ⟨((objects p hp).1.1.1 j).1,((objects p hp).1.1.1 j).2,
      aq p hp,ms p hp,backloc p hp⟩) hs tests
  refine ⟨ji,⟨o,oa,ob,ca,cb,ag.1,ar.1,hg,hs,
    fun p hp x hx m => ⟨left p hp hx,ag.2 s ar.1 hs left right p hp x hx m⟩,
    fun p hp x hx m => ⟨right p hp hx,ar.2 g ag.1 hg right left p hp x hx m⟩,
    loc,fun p hp X Y a b c d e f m => backloc p hp X Y a b (c.trans (aq p hp)) d e f m,
    fun p hp Y X oy cy iy ox cx ix f r =>
      ⟨(cancel p hp).1 Y oy cy iy,
       fun m P hP => ((cancel p hp).2 X Y ox cx ix oy cy iy r m P hP).2.2 f⟩⟩,?_⟩
  intro p hp
  refine ⟨left p hp,right p hp,?_,sq p hp,fun Y oy cy iy m P hP =>
    ⟨sq' p hp Y oy cy iy m P hP,(cancel p hp).1 Y oy cy iy m P hP⟩,(cancel p hp).2⟩
  intro a b z hcore t ht q
  have e := side₁.2.2.2.2.2.2.2 p hp j a b z hcore
  have e₁ := e.2.1
  have e₂ := e.2.2.1
  rw [ji] at e₂
  let y := atlasCoord (C₁.R p).phiY ((C₁.R p).Q 0 a b z) j
  have hA : f1ContactToPhase y 1 ∈ A := e₁
  have hB : g p (f1ContactToPhase y 1) ∈ B := e₂.1
  change f1ContactToPhase y t ∈ A ∧ g p (f1ContactToPhase y t) ∈ B
  rw [lift_scale y t,hg p hp _ hA t ht]
  exact ⟨ca _ hA t ht,cb _ hB t ht⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
