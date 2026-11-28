module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_all_ordered_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_ordered_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_read_comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

def S_5_contact_repair_all_ordered_faces_v1.chart (i : Fin 4) : P1P1Chart := (wChartAt i).swap

theorem S_5_contact_repair_all_ordered_faces_v1.num_at (i : Fin 4) : contactRepairFaceNumber (chart i) = i := by fin_cases i <;> rfl

theorem S_5_contact_repair_all_ordered_faces_v1.at_num (s : P1P1Chart) : chart (contactRepairFaceNumber s) = s := by
  obtain ⟨x,y⟩ := s; cases x <;> cases y <;> rfl

theorem S_5_contact_repair_all_ordered_faces_v1.selfD {R s t z} (h : z ∈ p1p1Overlap R s t) : z ∈ p1p1Overlap R s s :=
  ⟨⟨h.1.1,fun he => (he rfl).elim⟩,h.2.1,fun he => (he rfl).elim⟩

theorem S_5_contact_repair_all_ordered_faces_v1.three {R s t u z} (h : z ∈ p1p1Overlap R s t) (k : z ∈ p1p1Overlap R s u) :
    z ∈ p1p1Overlap3 R s t u :=
  ⟨⟨h.1.1,fun a => a.elim h.1.2 k.1.2⟩,h.2.1,fun a => a.elim h.2.2 k.2.2⟩

theorem S_5_contact_repair_all_ordered_faces_v1.four {R s t u v z} (h : z ∈ p1p1Overlap R s t) (k : z ∈ p1p1Overlap R s u)
    (l : z ∈ p1p1Overlap R s v) : z ∈ p1p1Overlap4 R s t u v :=
  ⟨⟨h.1.1,fun a => a.elim h.1.2 (Or.elim · k.1.2 l.1.2)⟩,
    h.2.1,fun a => a.elim h.2.2 (Or.elim · k.2.2 l.2.2)⟩

theorem S_5_contact_repair_all_ordered_faces_v1.holCoord (R : ℝ) (s t : P1P1Chart) (hR : 0 < R) :
    DifferentiableOn ℂ (p1p1Coord s t) (p1p1Overlap R s t) := by
  have f (a b : Bool) (g : ℂ × ℂ → ℂ) (hg : Differentiable ℂ g)
      (h : ∀ z ∈ p1p1Overlap R s t, a ≠ b → R⁻¹ < ‖g z‖) :
      DifferentiableOn ℂ (fun z => p1FactorCoord a b (g z)) (p1p1Overlap R s t) := by
    by_cases he : a=b
    · simpa [p1FactorCoord,he] using hg.differentiableOn
    · simpa [p1FactorCoord,he,Pi.inv_def] using hg.differentiableOn.inv
        (fun z hz => norm_pos_iff.mp ((inv_pos.mpr hR).trans (h z hz he)))
  exact (f _ _ Prod.fst differentiable_fst (fun _ h => h.1.2)).prodMk
    (f _ _ Prod.snd differentiable_snd (fun _ h => h.2.2))

theorem S_5_contact_repair_all_ordered_faces_v1.holMult (a b : ℕ) (s t : P1P1Chart) : Differentiable ℂ (p1p1Mult a b s t) := by
  have factor (k : ℕ) (i j : Bool) (f : ℂ × ℂ → ℂ) (hf : Differentiable ℂ f) :
      Differentiable ℂ (fun z => p1FactorMult k i j (f z)) := by
    by_cases eq : i = j
    · simpa only [p1FactorMult,ite_eq_left eq] using (differentiable_const (𝕜 := ℂ) (c := (1:ℂ)) :
        Differentiable ℂ (fun _ : ℂ × ℂ => (1:ℂ)))
    · simpa only [p1FactorMult,ite_eq_right eq,zpow_natCast] using hf.fun_pow k
  exact (factor a s.1 t.1 Prod.fst differentiable_fst).fun_mul (factor b s.2 t.2 Prod.snd differentiable_snd)

theorem S_5_contact_repair_all_ordered_faces_v1.main
    (H : T_5_cech_ordered_faces)
    (tr : T_5_cech_overlap_transport)
    (compose : T_p1p1_cech_read_comp)     (a b : ℕ) (R : ℝ) (hr : 1 < R)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (v : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (he : IsP1P1Cochain2 R e) (de : IsP1P1Cocycle2 a b R e)
    (hv : ∀ i j, contactRepairFaceNumber i < contactRepairFaceNumber j → DifferentiableOn ℂ (v i j) (p1p1Overlap R i j))
    (faces : ∀ i j k, contactRepairFaceNumber i < contactRepairFaceNumber j →
      contactRepairFaceNumber j < contactRepairFaceNumber k → ∀ p ∈ p1p1Overlap3 R i j k,
      e i j k p = p1p1CechDelta1 a b v i j k p) :
    let c := fun i j p => if i = j then e i i i p else if contactRepairFaceNumber i < contactRepairFaceNumber j
      then v i j p else e i j i p + e i i i p - p1p1Read a b i j (v j i) p
    IsP1P1Cochain1 R c ∧ ∀ i j k p, p ∈ p1p1Overlap3 R i j k →
      e i j k p = p1p1CechDelta1 a b c i j k p := by
  intro c
  have win (i j : P1P1Chart) (lt : contactRepairFaceNumber i < contactRepairFaceNumber j) :
      c i j = v i j := by
    have ne : i ≠ j := fun h => (ne_of_lt lt) (congrArg contactRepairFaceNumber h)
    funext p; simp only [c,ite_eq_right ne,ite_eq_left lt]
  constructor
  · intro i j
    have diag := (he i i i).mono (fun p (hp : p ∈ p1p1Overlap R i j) => three (selfD hp) (selfD hp))
    by_cases eq : i = j
    · subst j; simpa [c] using diag
    by_cases lt : contactRepairFaceNumber i < contactRepairFaceNumber j
    · rw [win _ _ lt]; exact hv i j lt
    have neq : contactRepairFaceNumber i ≠ contactRepairFaceNumber j := fun h => eq
      ((at_num i).symm.trans ((congrArg chart h).trans (at_num j)))
    have down := (he i j i).mono (fun p (hp : p ∈ p1p1Overlap R i j) => three hp (selfD hp))
    have ref := (hv j i (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm neq))).comp
      (holCoord R i j (zero_lt_one.trans hr)) (fun p hp => (tr R i j i p hr hp (selfD hp)).1)
    have read := (holMult a b i j).differentiableOn.fun_mul ref
    simpa only [c,ite_eq_right eq,ite_eq_right lt,p1p1Read,Function.comp_def] using (down.fun_add diag).fun_sub read
  · intro s t u z hz
    let J : Set (Fin 4) := {i | z ∈ p1p1Overlap R s (chart i)}
    let p := fun i => p1p1Coord s (chart i) z
    let M := fun i => p1p1Mult a b s (chart i) z
    let E := fun i j k => M i * e (chart i) (chart j) (chart k) (p i)
    let C := fun i j => M i * c (chart i) (chart j) (p i)
    let err := fun i j k => E i j k - (C j k - C i k + C i j)
    have loc (i j : Fin 4) (hi : i ∈ J) (hj : j ∈ J) := tr R s (chart i) (chart j) z hr hi hj
    have read (i j : Fin 4) (hi : i ∈ J) (hj : j ∈ J) (f : ℂ × ℂ → ℂ) :
        M i * p1p1Read a b (chart i) (chart j) f (p i) = M j * f (p j) :=
      compose a b R s (chart i) (chart j) f z (three hi hj)
    have diag (i) : C i i = E i i i := by simp [C,E,c]
    have van : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, err i j k = 0 := by
      apply H J err
      · intro i hi j hj k hk l hl
        have h := de _ _ _ _ (p i) (four (loc i j hi hj).1 (loc i k hi hk).1 (loc i l hi hl).1)
        change p1p1Read _ _ _ _ _ _ - _ + _ - _ = 0 at h
        have eq := congrArg (fun v => M i * v) h
        simp only [mul_sub,mul_add,mul_zero,read i j hi hj] at eq
        change E j k l - E i k l + E i j l - E i j k = 0 at eq
        dsimp only [err]; linear_combination eq
      · intro i _; simp [err,diag]
      · intro i hi j hj hlt
        have neq : chart i ≠ chart j := fun h => (ne_of_gt hlt) (by simpa only [num_at] using congrArg contactRepairFaceNumber h)
        have inc : contactRepairFaceNumber (chart j) < contactRepairFaceNumber (chart i) := by simpa only [num_at]
        have rev : C i j = E i j i + E i i i - C j i := by
          change M i * c _ _ _ = _ + _ - M j * c _ _ _
          rw [win _ _ inc]
          simp only [c,ite_eq_right neq,ite_eq_right (not_lt.mpr inc.le),mul_add,mul_sub,read i j hi hj,E]
        dsimp only [err]; rw [rev,diag]; ring
      · intro i hi j hj k hk hij hjk
        have ij : contactRepairFaceNumber (chart i) < contactRepairFaceNumber (chart j) := by simpa only [num_at]
        have jk : contactRepairFaceNumber (chart j) < contactRepairFaceNumber (chart k) := by simpa only [num_at]
        have h := faces _ _ _ ij jk (p i) (three (loc i j hi hj).1 (loc i k hi hk).1)
        have eq := congrArg (fun v => M i * v) h
        simp only [p1p1CechDelta1,mul_sub,mul_add,read i j hi hj] at eq
        apply sub_eq_zero.mpr
        simpa only [E,C,win _ _ ij,win _ _ jk,win _ _ (ij.trans jk)] using eq
    have st : z ∈ p1p1Overlap R s t := ⟨⟨hz.1.1,fun h => hz.1.2 (.inl h)⟩,hz.2.1,fun h => hz.2.2 (.inl h)⟩
    have su : z ∈ p1p1Overlap R s u := ⟨⟨hz.1.1,fun h => hz.1.2 (.inr h)⟩,hz.2.1,fun h => hz.2.2 (.inr h)⟩
    have atp (i) (h : z ∈ p1p1Overlap R s i) : contactRepairFaceNumber i ∈ J := by simpa [J,at_num] using h
    have eq := sub_eq_zero.mp (van _ (atp s (selfD st)) _ (atp t st) _ (atp u su))
    simpa only [E,C,p,M,at_num,p1p1CechDelta1,p1p1Read,p1p1Mult,p1FactorMult,p1p1Coord,
      p1FactorCoord,ite_true,one_mul,mul_one,Prod.mk.eta] using eq

theorem S_5_contact_repair_all_ordered_faces_v1 (h1 : T_5_cech_ordered_faces) (h2 : T_5_cech_overlap_transport) (h3 : T_p1p1_cech_read_comp) : T_5_contact_repair_all_ordered_faces :=
  @S_5_contact_repair_all_ordered_faces_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
