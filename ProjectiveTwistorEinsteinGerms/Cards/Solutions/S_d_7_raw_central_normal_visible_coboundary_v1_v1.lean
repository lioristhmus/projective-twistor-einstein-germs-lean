module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_normal_visible_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_normal_cover_primitives

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CategoryTheory TopologicalSpace Opposite

set_option maxHeartbeats 140000 in
theorem S_d_7_raw_central_normal_visible_coboundary_v1_v1
    (hvanish : T_d_7_raw_central_normal_cover_primitives) :
    T_d_7_raw_central_normal_visible_coboundary_v1 := by
  classical
  intro ι seed I U hcover G C hC hsum
  obtain ⟨N, M, e, hM, hrest, hprim⟩ := hvanish ι seed
  let D (i j : I) : N.obj.obj (op (U i ⊓ U j)) :=
    (e (U i ⊓ U j)).symm ⟨C i j, (hM _ _).mpr (hC i j)⟩
  have hD (i j : I) : (e (U i ⊓ U j) (D i j)).val = C i j := by
    exact congrArg Subtype.val ((e (U i ⊓ U j)).apply_symm_apply _)
  have hrestrict (V W : Opens SkySpinPoint) (h : V ≤ W)
      (s : N.obj.obj (op W)) a b z A :
      (e V (skyAbRestrict N.obj h s)).val a b z A =
        if skySpinChart a b z ∈ V ∧ AtlasInChart seed.O (seed.sky a b z) A
        then (e W s).val a b z A else 0 :=
    hrest V W h s a b z A
  have hcocycle (i j k : I) :
      let V := (U i ⊓ U j) ⊓ U k
      skyAbRestrict N.obj (V := V) inf_le_left (D i j) +
        skyAbRestrict N.obj (V := V) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (D j k) =
        skyAbRestrict N.obj (V := V) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (D i k) := by
    intro V
    apply (e V).injective
    rw [map_add]
    apply Subtype.ext
    funext a b z A
    change (e V (skyAbRestrict N.obj _ (D i j))).val a b z A +
        (e V (skyAbRestrict N.obj _ (D j k))).val a b z A =
      (e V (skyAbRestrict N.obj _ (D i k))).val a b z A
    rw [hrestrict, hrestrict, hrestrict, hD, hD, hD]
    by_cases hv : skySpinChart a b z ∈ V ∧ AtlasInChart seed.O (seed.sky a b z) A
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      exact hsum i j k a b z A hv.1.1.1 hv.1.1.2 hv.1.2 hv.2
    · simp only [ite_eq_right hv, add_zero]
  obtain ⟨s, hs⟩ := hprim I U hcover D hcocycle
  let B (i : I) := (e (U i) (-s i)).val
  refine ⟨B, fun i => (hM _ _).mp (e (U i) (-s i)).property, ?_⟩
  intro i j a b z A hi hj hA
  let V := U i ⊓ U j
  have hv : skySpinChart a b z ∈ V ∧ AtlasInChart seed.O (seed.sky a b z) A := ⟨⟨hi, hj⟩, hA⟩
  have h := congrArg (fun x => (e V x).val a b z A) (hs i j)
  change (e V (D i j)).val a b z A = (e V (skyAbRestrict N.obj _ (s j) -
    skyAbRestrict N.obj _ (s i))).val a b z A at h
  rw [map_sub] at h
  change (e V (D i j)).val a b z A =
    (e V (skyAbRestrict N.obj _ (s j))).val a b z A -
      (e V (skyAbRestrict N.obj _ (s i))).val a b z A at h
  rw [hD, hrestrict, hrestrict, ite_eq_left hv, ite_eq_left hv] at h
  let vi := (e (U i) (s i)).val a b z A
  let vj := (e (U j) (s j)).val a b z A
  have hb (k : I) : B k a b z A = -(e (U k) (s k)).val a b z A :=
    congrArg (fun u : M (U k) => u.val a b z A) (map_neg (e (U k)) (s k))
  calc
    C i j a b z A = vj - vi := h
    _ = -vi - -vj := by
      rw [sub_neg_eq_add, sub_eq_add_neg, add_comm]
    _ = B i a b z A - B j a b z A := congrArg₂ (· - ·) (hb i).symm (hb j).symm

end ProjectiveTwistorEinsteinGerms.Cards
