module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_mutual_angular_positions_v5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

private lemma coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {i j : ι} (he : AtlasSame O phi p q)
    (hi : AtlasInChart O p i) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord phi p i ∈ O i j ∧
    phi i j (atlasCoord phi p i) = atlasCoord phi q j := by
  have htr := hAt.2.2.2.2.2.2.1 p.1 q.1 j p.2 he.1 (by rw [he.2]; exact hj)
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have ho := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact htr.1)
  exact ⟨htr.1,ho.1,by rw [← ho.2,hinv,← htr.2,he.2]; rfl⟩

private lemma factor {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    (a ≠ b → z ≠ 0) ∧ p1FactorCoord a b z = w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨h,hz,rfl⟩
  · simp [p1FactorCoord]
  exact ⟨fun _ => hz,by simp [p1FactorCoord,h]⟩

private lemma axis {V : Set H3ModQ} {z t : ℝ} {v : H3ModQ}
    (hv : v ∈ V) (hz : 0 < z) (ht : 0 < t) :
    ((![0,v 0,v 1], ![1,0,0]) : F1PhasePt) ∈ h3Tube V z t := by
  have he : (![v 0,v 1] : H3ModQ) = v := by funext i; fin_cases i <;> rfl
  refine ⟨one_ne_zero,?_,by simpa using hz,by simpa using ht,by simpa using ht⟩
  change (![v 0,v 1] : H3ModQ) ∈ V
  rwa [he]

private lemma scaling (z : P9Pt) (u t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase z u = ((f1ContactToPhase z t).1, (u / t) • (f1ContactToPhase z t).2) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,div_mul_cancel₀ _ ht]

private lemma proj (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

theorem S_h_3_mutual_angular_positions_v5_v1 : T_h_3_mutual_angular_positions_v5 := by
  intro D ι _ _ O i j a b p v w X α β g ax x y scale hat hc hs cov ha hb ma mb va wb hvi hwj same
  have ea := axis va ha.pos ha.slope
  have eb := axis wb hb.pos hb.slope
  have mx := ha.maps p ma ea
  have my := hb.maps p mb eb
  obtain ⟨hi,u,hu,hx⟩ := ha.axis p ma v va 1 one_ne_zero
  obtain ⟨hj,t,ht,hy⟩ := hb.axis p mb w wb 1 one_ne_zero
  let d := X.Q p.2 α.1 α.2 (v 0,v 1)
  let e := X.Q p.2 β.1 β.2 (w 0,w 1)
  have hde : AtlasSame X.OY X.phiY d e := hs _ _ _ _ _ _ same
  obtain ⟨hdj,hov,hcoord⟩ := coords hat hde hi hj
  let z := atlasCoord X.phiY d i
  let c := X.cY i j z
  have hcn : c ≠ 0 := by
    have h := hc.1.2.2 i j i _ hov (hat.2.2.2.2.1 i j hov)
    rw [hc.1.2.1 i _ ((hat.2.1 i j).2 hov)] at h
    intro hn
    change X.cY i j (atlasCoord X.phiY d i) = 0 at hn
    rw [hn,mul_zero] at h
    exact zero_ne_one h
  have hxi : x = f1ContactToPhase z u := hx
  have hyj : y = f1ContactToPhase (atlasCoord X.phiY e j) t := hy
  let l := (c⁻¹ * u) / t
  have ln : l ≠ 0 := div_ne_zero (mul_ne_zero (inv_ne_zero hcn) hu) ht
  have gx : g x = (y.1,l • y.2) := by
    rw [hxi,hyj]
    unfold g f1ContactSymplect
    rw [proj z hu]
    change f1ContactToPhase (X.phiY i j (atlasCoord X.phiY d i)) (c⁻¹ * u) = _
    rw [hcoord]
    exact scaling _ _ _ ht
  have hxold : x ∈ X.OOp i j := by rw [hxi]; exact cov d _ hu hi hdj
  have le : b.r p (g x) = ((ax w).1, l • (ax w).2) := by
    rw [gx,hb.pair.scales' p mb y my l ln]
    have ey : b.r p y = ax w := (hb.pair.regular p mb (ax w) eb my).1
    rw [ey]
  have hl : scale = l := by
    unfold scale
    rw [le]
    change l * 1 = l
    exact mul_one l
  have he : p1p1Coord α β (v 0,v 1) = (w 0,w 1) :=
    Prod.ext (factor same.1).2 (factor same.2).2
  rw [hl]
  refine ⟨⟨hvi,(factor same.1).1,(factor same.2).1,hi,hdj,cov d 1 one_ne_zero hi hdj,?_⟩,
    ea,eb,⟨hxold,mx⟩,my,ln,gx,?_,le⟩
  · change (p1p1Coord α β (v 0,v 1),(1 : ℂ)) ∈ X.modDom p.2 j
    rwa [he]
  · rw [gx]
    exact hb.pair.cone' y my l ln

end ProjectiveTwistorEinsteinGerms.Cards
end
