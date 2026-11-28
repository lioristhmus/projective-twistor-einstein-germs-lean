module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_full_radius_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_scalar_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology FixedTangent MvPolynomial

private theorem dm {b c : ℝ} (h : b ≤ c) : p1p1ChartDomain b ⊆ p1p1ChartDomain c :=
  fun _ hz => ⟨⟨hz.1.1.trans_le h,False.elim⟩,hz.2.1.trans_le h,False.elim⟩

private theorem om {b c : ℝ} (hb : 0 < b) (h : b ≤ c) (s t : P1P1Chart) :
    p1p1Overlap b s t ⊆ p1p1Overlap c s t := by
  intro z hz
  have hi : c⁻¹ ≤ b⁻¹ := (inv_le_inv₀ (hb.trans_le h) hb).mpr h
  exact ⟨⟨hz.1.1.trans_le h,fun he => hi.trans_lt (hz.1.2 he)⟩,
    hz.2.1.trans_le h,fun he => hi.trans_lt (hz.2.2 he)⟩

private theorem domain_open (b : ℝ) : IsOpen (p1p1ChartDomain b) := by
  have h : p1p1ChartDomain b = {z : ℂ × ℂ | ‖z.1‖ < b} ∩ {z : ℂ × ℂ | ‖z.2‖ < b} := by
    ext z
    simp [p1p1ChartDomain,p1p1Domain]
  rw [h]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)

theorem S_5_weighted_full_radius_lift_v1 (small : T_5_weighted_scalar_lift)
    (ho : T_5_weighted_overlap) (hH : T_p1p1_cech_H0) : T_5_weighted_full_radius_lift := by
  classical
  intro R m r hR hr
  let B := {b : ℝ // 1 < b ∧ b < R}
  have h0 (b : B) : (0,0) ∈ p1p1ChartDomain b.val := by
    simp [p1p1ChartDomain,p1p1Domain,zero_lt_one.trans b.property.1]
  let s₀ : P1P1Chart := (false,false)
  have prim (b : B) : ∃ u, WScalar0 b.val m u ∧ WLifts b.val u r ∧ u s₀ (0,0) = 0 := by
    obtain ⟨v,hv,hd⟩ := small R b.val m r b.property.1 b.property.2 hr
    let u : WChart0 := fun s z => v s z - v s₀ (0,0)
    have hu : WScalar0 b.val m u := by
      refine ⟨?_,fun s z hz => (d5Hom m).sub_mem (hv.2 s z hz) (hv.2 _ _ (h0 b))⟩
      intro e s
      simpa [u] using (hv.1 e s).fun_sub (differentiableOn_const ((v s₀ (0,0)).coeff e))
    refine ⟨u,hu,?_,sub_self _⟩
    intro s t z hz
    change (_ - v s₀ (0,0)) - (_ - v s₀ (0,0)) = r s t z
    simpa [wDelta] using hd s t z hz
  choose U hU hd hbase using prim
  have agree (b c : B) (hbc : b.val ≤ c.val) (s : P1P1Chart) (z : ℂ × ℂ)
      (hz : z ∈ p1p1ChartDomain b.val) : U b s z = U c s z := by
    apply MvPolynomial.ext
    intro e
    let g (s : P1P1Chart) (z : ℂ × ℂ) := (U b s z).coeff e - (U c s z).coeff e
    have hol : IsP1P1Cochain0 b.val g :=
      fun s => ((hU b).1 e s).fun_sub (((hU c).1 e s).mono (dm hbc))
    have coc : IsP1P1Cocycle0 0 0 b.val g := by
      intro s t z hz
      have h₁ := congrArg (fun p : D5Poly => p.coeff e) (hd b s t z hz)
      have h₂ := congrArg (fun p : D5Poly => p.coeff e) (hd c s t z (om (zero_lt_one.trans b.property.1) hbc s t hz))
      simp [wDelta] at h₁ h₂
      simp [g,p1p1CechDelta0,p1p1Read,p1p1Mult,p1FactorMult]
      linear_combination h₁ - h₂
    obtain ⟨C,h⟩ := hH 0 0 b.val g b.property.1 hol coc
    have ha := h s z hz
    have hb := h s₀ (0,0) (h0 b)
    simp [g,p1p1PolyChart,hbase] at ha hb
    exact sub_eq_zero.mp (ha.trans hb.symm)
  have radius (z : ℂ × ℂ) (hz : z ∈ p1p1ChartDomain R) : ∃ b : B, z ∈ p1p1ChartDomain b.val := by
    have h : max 1 (max ‖z.1‖ ‖z.2‖) < R := max_lt hR (max_lt hz.1.1 hz.2.1)
    obtain ⟨c,hc,hcR⟩ := exists_between h
    rw [max_lt_iff,max_lt_iff] at hc
    exact ⟨⟨c,hc.1,hcR⟩,⟨hc.2.1,False.elim⟩,hc.2.2,False.elim⟩
  let u : WChart0 := fun s z => if h : z ∈ p1p1ChartDomain R then U (radius z h).choose s z else 0
  have res (b : B) (s z) (hz : z ∈ p1p1ChartDomain b.val) : u s z = U b s z := by
    have h := dm (le_of_lt b.property.2) hz
    simp only [u,dite_eq_left h]
    rcases le_total (radius z h).choose.val b.val with h1|h2
    · exact agree _ _ h1 _ _ (radius z h).choose_spec
    · exact (agree _ _ h2 _ _ hz).symm
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro e s z hz
    obtain ⟨b,hb⟩ := radius z hz
    have heq : (fun q => (u s q).coeff e) =ᶠ[𝓝 z] fun q => (U b s q).coeff e := by
      filter_upwards [(domain_open b.val).mem_nhds hb] with q hq
      rw [res b s q hq]
    exact (((hU b).1 e s).differentiableAt ((domain_open b.val).mem_nhds hb)).congr_of_eventuallyEq heq |>.differentiableWithinAt
  · intro s z hz
    obtain ⟨b,hb⟩ := radius z hz
    rw [res b s z hb]
    exact (hU b).2 s z hb
  · intro s t z h
    obtain ⟨b,h₁,h₂,hz⟩ := (ho R s t z hR h).2.2.2.2
    let c : B := ⟨b,h₁,h₂⟩
    obtain ⟨hsource,htarget,_⟩ := ho b s t z h₁ hz
    change u t (p1p1Coord s t z) - u s z = _
    rw [res c t _ htarget,res c s _ hsource]
    exact hd c s t z hz

end ProjectiveTwistorEinsteinGerms.Cards
