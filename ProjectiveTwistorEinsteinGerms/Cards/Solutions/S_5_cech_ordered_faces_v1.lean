module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_ordered_faces
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_cech_ordered_faces_v1 : T_5_cech_ordered_faces := by
  intro J e d diag rev asc
  have left (i : Fin 4) (hi : i ∈ J) (j : Fin 4) (hj : j ∈ J) : e i i j = 0 := by
    linear_combination d i hi i hi i hi j hj + diag i hi
  have right (i : Fin 4) (hi : i ∈ J) (j : Fin 4) (hj : j ∈ J) : e i j j = 0 := by
    linear_combination diag j hj - d i hi j hj j hj j hj
  have mid (i : Fin 4) (hi : i ∈ J) (j : Fin 4) (hj : j ∈ J) : e i j i = 0 := by
    rcases lt_trichotomy i j with h|h|h
    · linear_combination rev j hj i hi h - left i hi j hj + right i hi j hj - d i hi j hj i hi j hj
    · subst j
      exact diag i hi
    · exact rev i hi j hj h
  have sw1 (i : Fin 4) (hi : i ∈ J) (j : Fin 4) (hj : j ∈ J) (k : Fin 4) (hk : k ∈ J) (h : e j i k = 0) : e i j k = 0 := by
    linear_combination d i hi j hj i hi k hk - h + left i hi k hk + mid i hi j hj
  have sw2 (i : Fin 4) (hi : i ∈ J) (j : Fin 4) (hj : j ∈ J) (k : Fin 4) (hk : k ∈ J) (h : e i k j = 0) : e i j k = 0 := by
    linear_combination mid j hj k hk - h + right i hi j hj - d i hi j hj k hk j hj
  intro i hi j hj k hk
  rcases lt_trichotomy i j with ij|ij|ji
  · rcases lt_trichotomy j k with jk|jk|kj
    · exact asc i hi j hj k hk ij jk
    · subst k; exact right i hi j hj
    · rcases lt_trichotomy i k with ik|ik|ki
      · exact sw2 _ hi _ hj _ hk (asc i hi k hk j hj ik kj)
      · subst k; exact mid i hi j hj
      · exact sw2 _ hi _ hj _ hk (sw1 _ hi _ hk _ hj (asc k hk i hi j hj ki ij))
  · subst j; exact left i hi k hk
  · apply sw1 i hi j hj k hk
    rcases lt_trichotomy i k with ik|ik|ki
    · exact asc j hj i hi k hk ji ik
    · subst k; exact right j hj i hi
    · apply sw2 j hj i hi k hk
      rcases lt_trichotomy j k with jk|jk|kj
      · exact asc j hj k hk i hi jk ki
      · subst k; exact left j hj i hi
      · exact sw1 _ hj _ hk _ hi (asc k hk j hj i hi kj ji)

end ProjectiveTwistorEinsteinGerms.Cards
