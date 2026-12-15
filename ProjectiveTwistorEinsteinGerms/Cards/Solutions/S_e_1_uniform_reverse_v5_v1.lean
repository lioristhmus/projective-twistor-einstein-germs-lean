module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_uniform_reverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_inverse_defect_jets_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Intersect the two parameter neighbourhoods before choosing a relatively
compact one. A strict reduction in both chart radii bounds the actual
cochain even for an unbounded input. The family estimate on constant
extensions then gives an operator bound for each input separately.
Use composition of jets on the joint parameter and chart space to change
the evaluation point, and the equality on open overlaps to reduce the
coboundary formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem reverse_box {d D : ℝ} (hd : 0 < d) (hD : d < D) :
    IsOpen (e1QuotientBox d (21/20)) ∧
    IsCompact (closure (e1QuotientBox d (21/20))) ∧
    closure (e1QuotientBox d (21/20)) ⊆ e1QuotientBox D (11/10) := by
  have op (i : Fin 3) (a : ℝ) : IsOpen {z : Fin 3 → ℂ | ‖z i‖ < a} :=
    isOpen_lt (continuous_apply i).norm continuous_const
  have cl (i : Fin 3) (a : ℝ) : IsClosed {z : Fin 3 → ℂ | ‖z i‖ ≤ a} :=
    isClosed_le (continuous_apply i).norm continuous_const
  have hh : closure (e1QuotientBox d (21/20)) ⊆
      {z : Fin 3 → ℂ | ‖z 0‖ ≤ d ∧ ‖z 1‖ ≤ d ∧ ‖z 2‖ ≤ 21/20} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩)
      ((cl 0 d).inter ((cl 1 d).inter (cl 2 (21/20))))
  refine ⟨(op 0 d).inter ((op 1 d).inter (op 2 (21/20))), ?_, ?_⟩
  · refine (isCompact_closedBall (0 : Fin 3 → ℂ) (d + 2)).of_isClosed_subset isClosed_closure ?_
    intro z hz
    obtain ⟨h₀,h₁,h₂⟩ := hh hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ d + 2)]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> linarith
  · intro z hz
    obtain ⟨h₀,h₁,h₂⟩ := hh hz
    exact ⟨h₀.trans_lt hD,h₁.trans_lt hD,h₂.trans_lt (by norm_num)⟩

private theorem reverse_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Set X} (hc : IsCompact D) (f : Bool → X → ℂ)
    (hf : ∀ a, AnalyticOnNhd ℂ (f a) D) :
    ∃ B : ℝ, 0 < B ∧ ∀ a, ∀ x ∈ D, ‖f a x‖ ≤ B := by
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuousOn (hf false).continuousOn
  obtain ⟨n,hn⟩ := hc.exists_bound_of_continuousOn (hf true).continuousOn
  exact ⟨max 1 (max m n),lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a x hx => by
    cases a
    · exact (hm x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hn x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem reverse_trans {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {n : ℕ} {p : P} {f g h : P → ℂ} (a : h5JetEq n p f g) (b : h5JetEq n p g h) :
    h5JetEq n p f h :=
  ⟨a.1,b.2.1,fun j hj => (a.2.2 j hj).trans (b.2.2 j hj)⟩

private theorem reverse_move {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (jet : T_h_5_finite_analytic_jets_v1)
    {n : ℕ} {p : P} {z z' : P → (Fin 3 → ℂ)} (he : h5JetEq n p z z')
    (f : P × (Fin 3 → ℂ) → ℂ) (hf : AnalyticAt ℂ f (p,z p)) :
    h5JetEq n p (fun u => f (u,z u)) (fun u => f (u,z' u)) := by
  let : CompleteSpace P := FiniteDimensional.complete ℂ P
  have hi : h5JetEq n p id id := ⟨analyticAt_id,analyticAt_id, fun _ _ => rfl⟩
  have hpair := (jet P P (Fin 3 → ℂ)).2.2.2.2 n p id id z z' hi he
  exact (jet P (P × (Fin 3 → ℂ)) ℂ).2.2.2.1 n p _ _ f f hpair
    ⟨hf,hf,fun _ _ => rfl⟩

private theorem reverse_slice {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {A : Set P} {D : Set (Fin 3 → ℂ)} {p : P} (hp : p ∈ A)
    {f : P × (Fin 3 → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (A ×ˢ D)) :
    AnalyticOnNhd ℂ (fun z => f (p,z)) D := by
  intro z hz
  have h : AnalyticAt ℂ (fun x : Fin 3 → ℂ => (p,x)) z :=
    analyticAt_const.prod analyticAt_id
  exact (hf (p,z) ⟨hp,hz⟩).comp_of_eq h rfl

set_option maxHeartbeats 1000000 in
theorem S_e_1_uniform_reverse_v5_v1 (family : T_e_5_filtration_families)
    (jets : T_e_5_inverse_defect_jets_v5) (jet : T_h_5_finite_analytic_jets_v1) :
    T_e_1_uniform_reverse_v5 := by
  intro P _ _ _ I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h kp ret v cob admissible K hk hki
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  have hh := family.2.1 P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  obtain ⟨A,R,D,_,C,ha,hka,hai,hr,hri,pD,hde,_,pc,box,range,hf⟩ := hh.2.2.2.2 K hk hki
  obtain ⟨J,F,hj,hkj,_,pF,_,_,_,hjf⟩ :=
    jets P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h K hk hki
  obtain ⟨L,hL,hkl,hla⟩ := exists_compact_between hk (ha.inter hj) (subset_inter hka hkj)
  let W := interior L
  have hw : IsOpen W := isOpen_interior
  have hcl : closure W ⊆ L := closure_minimal interior_subset hL.isClosed
  have hc : IsCompact (closure W) := hL.of_isClosed_subset isClosed_closure hcl
  have hca : closure W ⊆ A := hcl.trans (hla.trans inter_subset_left)
  have hwa : W ⊆ A := subset_closure.trans hca
  have hwj : W ⊆ J := interior_subset.trans (hla.trans inter_subset_right)
  let d := min D F / 2
  have pd : 0 < d := half_pos (lt_min pD pF)
  have hd : d < min D F := half_lt_self (lt_min pD pF)
  have hdD : d < D := hd.trans_le (min_le_left _ _)
  have hdF : d < F := hd.trans_le (min_le_right _ _)
  let Q := e1QuotientBox d (21/20)
  obtain ⟨hoq,hcq,hqd⟩ := reverse_box pd hdD
  have qD : Q ⊆ e1QuotientBox D (11/10) := subset_closure.trans hqd
  have qF : Q ⊆ e1QuotientBox F (11/10) := subset_closure.trans (reverse_box pd hdF).2.2
  have hv (b) (hb : admissible b) (a : Bool) :
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => v w.1 (b w.1) a w.2)
        (closure W ×ˢ closure Q) :=
    ((hf b hb).2.1 a).mono (prod_mono hca hqd)
  have hbnd (b) (hb : admissible b) :
      ∃ B : ℝ, 0 < B ∧ ∀ p ∈ closure W, ∀ a, ∀ z ∈ closure Q, ‖v p (b p) a z‖ ≤ B := by
    obtain ⟨B,pB,hB⟩ := reverse_bound (hc.prod hcq)
      (fun a w => v w.1 (b w.1) a w.2) (hv b hb)
    exact ⟨B,pB,fun p hp a z hz => hB a (p,z) ⟨hp,hz⟩⟩
  refine ⟨W,R,d,C,hw,hkl,hc,hca.trans hai,hr,hri,pd,hdD.trans hde,pc,
    fun a => hqd.trans (box a), fun p hp z hz hq hq' =>
      range p (hwa hp) z hz (qD hq) (qD hq'),?_,?_,?_⟩
  · intro p hp b hb
    let B := fun _ : P => b
    have hB : admissible B := fun w hw' =>
      (hb w.2 hw'.2).comp ((ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ)).analyticAt w)
    obtain ⟨M,pM,hM⟩ := hbnd B hB
    have hpf := hf B hB
    refine ⟨reverse_slice (hwa hp) hpf.1,
      fun a => (reverse_slice (hwa hp) (hpf.2.1 a)).mono qD,
      fun z hz hq hq' => hpf.2.2.1 p (hwa hp) z hz (qD hq) (qD hq'),
      ⟨M,pM,fun a z hz => hM p (subset_closure hp) a z (subset_closure hz)⟩,?_⟩
    intro m pm hm a z hz
    apply hpf.2.2.2.2 m pm _ p (hwa hp) a z (qD hz)
    intro u hu x hx ζ hlo hhi
    have hx' : x ∈ ball (0 : Point) ε :=
      closedBall_subset_ball (half_lt_self (pD.trans hde)) hx
    exact hm _ (((h.2.2.2.2.2.1 u (hai hu)).2.2.2.2.2.2 x hx' ζ hlo hhi).1)
  · intro b hb
    exact ⟨(hf b hb).1.mono (prod_mono hwa (Subset.refl R)),hv b hb,
      fun p hp z hz hq hq' => (hf b hb).2.2.1 p (hwa hp) z hz (qD hq) (qD hq'),hbnd b hb⟩
  · intro p hp N b c hb hc' hbc z z' he hz
    have h₁ := hjf p (hwj hp) N b c hb hc' hbc z he.1 (qF hz)
    refine ⟨fun a => reverse_trans (h₁.1 a)
      (reverse_move jet he (fun w => v w.1 (c w.1) a w.2)
        (hv c hc' a (p,z p) ⟨subset_closure hp,subset_closure hz⟩)),?_⟩
    intro hzo hφz
    have hzR := range p (hwa hp) (z p) hzo (qD hz) (qD hφz)
    have hzi := hri hzR
    have h₂ := h₁.2 hzi (qF hφz)
    have hkpc := (hf c hc').1 (p,z p) ⟨hwa hp,hzR⟩
    have hret := reverse_trans h₂.1
      (reverse_move jet he (fun w => ret w.1 (c w.1) w.2)
        (hkpc.fun_sub (hc' (p,z p) ⟨hai (hwa hp),hzi⟩)))
    refine ⟨reverse_trans h₂.2 (reverse_move jet he (fun w => kp w.1 (c w.1) w.2) hkpc),
      hret,reverse_trans hret ?_⟩
    have heq : z p = z' p := (jet P (Fin 3 → ℂ) ℂ).1 N p z z' he
    have hz'i : z' p ∈ O_in := heq ▸ hzi
    have hz'q : z' p ∈ Q := heq ▸ hz
    have hz'φ : φ p false true (z' p) ∈ Q := heq ▸ hφz
    have hpair : AnalyticAt ℂ (fun u => (u,z' u)) p := analyticAt_id.prod he.2.1
    have hφ := h.2.2.2.2.2.2.2.2.2.2.1
    have hφ' : AnalyticAt ℂ (fun u => φ u false true (z' u)) p :=
      (hφ (p,z' p) ⟨hai (hwa hp),hz'i⟩).comp_of_eq hpair rfl
    refine (jet P ℂ ℂ).2.1 N p _ _ hret.2.1 ?_
    filter_upwards [hw.mem_nhds hp,
      he.2.1.continuousAt.preimage_mem_nhds (h.2.2.2.2.1.mem_nhds hz'i),
      he.2.1.continuousAt.preimage_mem_nhds (hoq.mem_nhds hz'q),
      hφ'.continuousAt.preimage_mem_nhds (hoq.mem_nhds hz'φ)] with u hu hz₀ hz₁ hz₂
    have hzu := (h.2.2.2.2.2.1 u (hai (hwa hu))).2.2.2.2.1 hz₀
    exact (hf c hc').2.2.1 u (hwa hu) (z' u) hzu (qD hz₁) (qD hz₂)

end ProjectiveTwistorEinsteinGerms.Cards
end
