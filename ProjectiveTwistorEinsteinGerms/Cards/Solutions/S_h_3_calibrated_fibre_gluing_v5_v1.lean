module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_calibrated_fibre_gluing_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_fibre_charts_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quadric_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_germ_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_germ_ratio_cocycle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_glue_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

open Metric

theorem S_h_3_calibrated_fibre_gluing_v5_v1
    (fibre : T_h_3_fixed_fibre_charts_v5)
    (cone : T_h_3_quadric_cover_v5)
    (ratio : T_h_3_fibre_germ_comparison_v5)
    (cocycle : T_h_3_germ_ratio_cocycle_v5)
    (glue : T_h_3_fibre_glue_v5) :
    T_h_3_calibrated_fibre_gluing_v5 := by
  classical
  intro D ι I _ _ _ O p lab N core η Y angle same x ha hs hq hφ h₂ h₃ hu
    hStd hn hc he hfull
  obtain ⟨α,inst,slot,A,V,H,all⟩ :=
    fibre O p lab N core η hu hStd hn hc he hfull
  let lab' := lab ∘ slot
  let σ := angle ∘ slot
  have covers (i) : IsOpen (V i) ∧ IsPreconnected (V i) ∧ (V i).Nonempty :=
    ⟨(H i).2.1,(H i).2.2.1,(H i).2.2.2.1⟩
  obtain ⟨Z,hZ,cov,cont,member,pos⟩ := cone σ V covers all
  let S := fun i => f1SkyConeSet ∩ Z i
  let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
  have fit (i) := (H i).1
  have mem (i) (z) (h : z ∈ S i) : q i z ∈ (A i).V :=
    (H i).2.2.2.2.1 (member i z h).2
  have cor (i) (z) (h : z ∈ S i) : (p,q i z) ∈ core (slot i) :=
    (H i).2.2.2.2.2 _ (member i z h).2
  have eq (i j) (z) (hz : z ∈ S i ∩ S j) :
      h3FibreMoveV5 Y (lab' i) (lab' j) (q i z) = q j z := (pos i j z hz).2
  refine ⟨α,inst,slot,A,Z,fun i => ⟨fit i,(hZ i).1,(hZ i).2.1,(hZ i).2.2,cont i,
    fun z h => ⟨(member i z h).1,mem i z h,cor i z h⟩⟩,cov,eq,?_⟩
  intro T J meets hedge htr c solves
  let Q := fun i j z => T (slot i) (slot j) (q i z)
  let JJ := fun i j => J (slot i) (slot j)
  have overlap (i j) (z) (hz : z ∈ S i ∩ S j) :
      meets (slot i) (slot j) (q i z) (q j z) :=
    ⟨cor i z hz.1,cor j z hz.2,(pos i j z hz).1⟩
  have read (i j) (z) (hz : z ∈ S i ∩ S j) (R) (hR :
      H3FibreEdgeV5 O p (lab' i) (lab' j) (N (slot i)) (N (slot j)) (q i z) R (JJ i j)) :
      H3FibreGermRatioV5 Y x (lab' i) (lab' j) (A i) (A j) (q i z) R (JJ i j) :=
    ratio O p _ _ _ _ _ _ _ _ _ ha hs hStd.2.1 h₂ hStd (hφ _ _) (fit i) (fit j)
      (mem i z hz.1) (by rw [eq i j z hz]; exact mem j z hz.2) hR
  have germ (i j) (z) (hz : z ∈ S i ∩ S j) :=
    read i j z hz (Q i j z) (hedge _ _ _ _ (overlap i j z hz))
  have mul (i j k) (z) (hz : z ∈ S i ∩ S j ∩ S k) : c i j z * c j k z = c i k z := by
    have ij := hz.1
    have jk : z ∈ S j ∩ S k := ⟨hz.1.2,hz.2⟩
    have ik : z ∈ S i ∩ S k := ⟨hz.1.1,hz.2⟩
    have e := eq i j z ij
    have h := htr _ _ _ _ _ _ (overlap i j z ij) (overlap j k z jk) (overlap i k z ik)
    have v := cocycle O p (lab' i) (lab' j) (lab' k) _ _ _ _ _ _
      (q i z) (Q i j z) (Q j k z) (Q i k z) (JJ i j) (JJ j k) (JJ i k)
      hq hStd (h₃ _ _ _) (fit i) (fit j) (fit k)
      (by rw [e,eq j k z jk,eq i k z ik]) (germ i j z ij)
      (by rw [e]; exact germ j k z jk) (germ i k z ik) h
    rw [e] at v
    exact v
  refine ⟨germ,mul,?_⟩
  intro o r hr
  obtain ⟨b,hb,hnz,act,unique,rel⟩ := glue Y x Z o lab' A q Q JJ hZ cov cont germ mul r hr
  exact ⟨b,hb,hnz,act,unique,fun i j z hz R hR => rel i j z hz R (read i j z hz R hR)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
