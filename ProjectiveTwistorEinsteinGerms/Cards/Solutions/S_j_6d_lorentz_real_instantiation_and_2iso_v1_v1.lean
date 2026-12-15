module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d_lorentz_real_instantiation_and_2iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d1_off_origin_flag_and_pencil_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d2_lorentz_real_paired_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1

/-!
# Solution Card for Theorem J.6d Bridge (`S_j_6d_lorentz_real_instantiation_and_2iso_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6d_lorentz_real_instantiation_and_2iso_v1_v1`),
zero `S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*`/direct-Mathlib imports, zero division by `Λ`,
zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Polymorphic Conjunction Helpers & Local-Twistor Spin Helpers -/

private theorem j6d_drop6 {A1 A2 A3 A4 A5 A6 B : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ B) : B := h.2.2.2.2.2.2

private theorem j6d_drop8 {A1 A2 A3 A4 A5 A6 A7 A8 B : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ B) : B := h.2.2.2.2.2.2.2.2

private theorem j6d_drop10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 B : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ B) : B :=
  h.2.2.2.2.2.2.2.2.2.2

private theorem j6d_drop12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 B : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ B) : B :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem j6d_elim12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 B C : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ B)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → B → C) : C :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem j6d_tail4_of_12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 B C : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ B)
    (k : A9 → A10 → A11 → A12 → B → C) : C :=
  k h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem j6d_arr_proj {A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 R : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ B1 ∧ B2 ∧ B3 ∧ B4 ∧ B5 ∧ B6 ∧ R) :
    B1 ∧ B2 ∧ B3 ∧ B6 :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem j6d_and4_map {A1 A2 A3 A4 B C : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ B) (f : B → C) : A1 ∧ A2 ∧ A3 ∧ A4 ∧ C :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, f h.2.2.2.2⟩

private theorem j6d_and16_intro
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 B : Prop}
    (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8)
    (a9 : A9) (a10 : A10) (a11 : A11) (a12 : A12) (a13 : A13) (a14 : A14) (a15 : A15) (a16 : A16)
    (b : B) :
    A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ B :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, b⟩

private theorem j6d_beta_and_map
    {A1 A2 Skip A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23
      A24 A25 A26 A27 A28 A29 A30 A31 B C : Prop}
    (h : A1 ∧ A2 ∧ Skip ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧
      A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ A24 ∧ A25 ∧ A26 ∧ A27 ∧ A28 ∧
      A29 ∧ A30 ∧ A31 ∧ B)
    (f : A1 → A7 → A19 → A29 → B → C) :
    A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧
      A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ A24 ∧ A25 ∧ A26 ∧ A27 ∧ A28 ∧
      A29 ∧ A30 ∧ A31 ∧ C := by
  rcases h with ⟨a1, a2, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, b⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
    f a1 a7 a19 a29 b⟩

private theorem j6d_alpha_and_map
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 B C : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧
      A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ B)
    (f : A2 → A4 → A10 → A21 → B → C) :
    A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧
      A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ C := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19, a20, a21, a22, a23, b⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19, a20, a21, a22, a23, f a2 a4 a10 a21 b⟩

private theorem j6d_ex2_elim
    {α1 : Sort*} {α2 : α1 → Sort*} {P : ∀ a1, α2 a1 → Prop} {G : Prop}
    (h : ∃ a1 a2, P a1 a2) (k : ∀ a1 a2, P a1 a2 → G) : G := by
  rcases h with ⟨a1, a2, hp⟩; exact k a1 a2 hp

private theorem j6d_ex4_elim
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {P : ∀ a1 a2 a3, α4 a1 a2 a3 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4, P a1 a2 a3 a4) (k : ∀ a1 a2 a3 a4, P a1 a2 a3 a4 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, hp⟩; exact k a1 a2 a3 a4 hp

private theorem j6d_ex5_elim
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {P : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5) (k : ∀ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, a5, hp⟩; exact k a1 a2 a3 a4 a5 hp

private theorem j6d_ex6_elim
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {P : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6)
    (k : ∀ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, hp⟩; exact k a1 a2 a3 a4 a5 a6 hp

private theorem j6d_ex8_elim
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {α7 : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Sort*}
    {α8 : ∀ a1 a2 a3 a4 a5 a6, α7 a1 a2 a3 a4 a5 a6 → Sort*}
    {P : ∀ a1 a2 a3 a4 a5 a6 a7, α8 a1 a2 a3 a4 a5 a6 a7 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7 a8, P a1 a2 a3 a4 a5 a6 a7 a8)
    (k : ∀ a1 a2 a3 a4 a5 a6 a7 a8, P a1 a2 a3 a4 a5 a6 a7 a8 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, hp⟩; exact k a1 a2 a3 a4 a5 a6 a7 a8 hp

private theorem j6d_ex4_intro
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {P : ∀ a1 a2 a3, α4 a1 a2 a3 → Prop}
    (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3) (hp : P a1 a2 a3 a4) :
    ∃ a1 a2 a3 a4, P a1 a2 a3 a4 := ⟨a1, a2, a3, a4, hp⟩

private theorem j6d_ex6_intro
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {P : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Prop}
    (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3)
    (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (hp : P a1 a2 a3 a4 a5 a6) :
    ∃ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6 := ⟨a1, a2, a3, a4, a5, a6, hp⟩

private theorem j6d_ex7_intro
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {α7 : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Sort*}
    {P : ∀ a1 a2 a3 a4 a5 a6, α7 a1 a2 a3 a4 a5 a6 → Prop}
    (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3)
    (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6)
    (hp : P a1 a2 a3 a4 a5 a6 a7) :
    ∃ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7 := ⟨a1, a2, a3, a4, a5, a6, a7, hp⟩

private theorem j6d_ex8_intro
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {α7 : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Sort*}
    {α8 : ∀ a1 a2 a3 a4 a5 a6, α7 a1 a2 a3 a4 a5 a6 → Sort*}
    {P : ∀ a1 a2 a3 a4 a5 a6 a7, α8 a1 a2 a3 a4 a5 a6 a7 → Prop}
    (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3)
    (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6)
    (a8 : α8 a1 a2 a3 a4 a5 a6 a7) (hp : P a1 a2 a3 a4 a5 a6 a7 a8) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8, P a1 a2 a3 a4 a5 a6 a7 a8 := ⟨a1, a2, a3, a4, a5, a6, a7, a8, hp⟩

private theorem j6d_ex6_map
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {P Q : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6)
    (f : ∀ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6 → Q a1 a2 a3 a4 a5 a6) :
    ∃ a1 a2 a3 a4 a5 a6, Q a1 a2 a3 a4 a5 a6 := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, hp⟩; exact ⟨a1, a2, a3, a4, a5, a6, f a1 a2 a3 a4 a5 a6 hp⟩

private theorem j6d_ex7_map
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {α7 : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Sort*}
    {P Q : ∀ a1 a2 a3 a4 a5 a6, α7 a1 a2 a3 a4 a5 a6 → Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7)
    (f : ∀ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7 → Q a1 a2 a3 a4 a5 a6 a7) :
    ∃ a1 a2 a3 a4 a5 a6 a7, Q a1 a2 a3 a4 a5 a6 a7 := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, hp⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, f a1 a2 a3 a4 a5 a6 a7 hp⟩

private theorem j6d_ex8_map
    {α1 : Sort*} {α2 : α1 → Sort*} {α3 : ∀ a1, α2 a1 → Sort*} {α4 : ∀ a1 a2, α3 a1 a2 → Sort*}
    {α5 : ∀ a1 a2 a3, α4 a1 a2 a3 → Sort*} {α6 : ∀ a1 a2 a3 a4, α5 a1 a2 a3 a4 → Sort*}
    {α7 : ∀ a1 a2 a3 a4 a5, α6 a1 a2 a3 a4 a5 → Sort*}
    {α8 : ∀ a1 a2 a3 a4 a5 a6, α7 a1 a2 a3 a4 a5 a6 → Sort*}
    {P Q : ∀ a1 a2 a3 a4 a5 a6 a7, α8 a1 a2 a3 a4 a5 a6 a7 → Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7 a8, P a1 a2 a3 a4 a5 a6 a7 a8)
    (f : ∀ a1 a2 a3 a4 a5 a6 a7 a8, P a1 a2 a3 a4 a5 a6 a7 a8 → Q a1 a2 a3 a4 a5 a6 a7 a8) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8, Q a1 a2 a3 a4 a5 a6 a7 a8 := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, hp⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, f a1 a2 a3 a4 a5 a6 a7 a8 hp⟩

private theorem j6d_proj_2_19 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19) :
    A2 ∧ A19 :=
  ⟨h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem j6d_proj_6_7_of_9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9) : A6 ∧ A7 :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private theorem j6d_canModel_ind {Λ : ℂ} {gE : MetricField} {κ_can : Type} [Fintype κ_can]
    {n_can : ℕ} {S_can : RayTuple κ_can} {C_can : CalibratedAffineTuple κ_can}
    {Q_can : IndependentOperatorTuple (Fin n_can)}
    {ht : CalibratedAffineHom κ_can (Fin n_can)} {hf : CalibratedAffineHom (Fin n_can) κ_can}
    (hCan : J6CanonicalModel Λ gE S_can C_can Q_can ht hf) :
    IsIndependentOperatorObjectV2 Λ Q_can :=
  (j6d_drop6 hCan).1

private theorem j6d_relLT_eq_one_of_spin
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {ι κ : Type} {c1 c2 : OpPhysicalComparison ι κ} (hsp : c1.spin = c2.spin) :
    j3RelativeLTMatrix c1 c2 = 1 := by
  unfold j3RelativeLTMatrix j3InducedLTMatrix
  rw [hsp, Matrix.mul_nonsing_inv _ (by rw [(hi3.2.2.2.1.2.2.1 c2.spin).2.2]; exact isUnit_one)]

private theorem j6d_central_spin_flip
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {ι κ : Type} {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {c_top c_flip : OpPhysicalComparison ι κ} {s0 : FullSpinGroup.Spin}
    (htop_sp : c_top.spin = s0) (hflip : c_flip.spin = FullSpinGroup.central * s0) :
    c_flip.spin ≠ c_top.spin ∧
    j3RelativeLTMatrix c_top c_flip = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    ¬ OpPhysicalHomEquivV2 O₁ O₂ c_top c_flip := by
  have hRel : j3RelativeLTMatrix c_top c_flip = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    unfold j3RelativeLTMatrix j3InducedLTMatrix
    rw [hflip, htop_sp, hi3.2.2.2.1.2.1 FullSpinGroup.central s0,
      hi3.2.2.2.1.2.2.2.2.2.2.2.2.1, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (by rw [(hi3.2.2.2.1.2.2.1 s0).2.2]; exact isUnit_one),
      Matrix.mul_one]
  have hne : c_flip.spin ≠ c_top.spin := fun heq => by
    have h1 : j3RelativeLTMatrix c_top c_flip = 1 := j6d_relLT_eq_one_of_spin hi3 heq.symm
    rw [hRel] at h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  exact ⟨hne, hRel, fun ⟨_, hPf⟩ => hne hPf.1.2.symm⟩

private theorem j6d_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem j6d_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h3 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h3.1, by rw [← h3.2, h1.2, h2.2]⟩

private theorem j6d_holoLineBundle_inv {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {c : ι → ι → (Fin n → ℂ) → ℂ} (hA : IsHoloAtlas n U O φ) (hL : IsHoloLineBundle U O φ c)
    {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) :
    c j i (φ i j y) * c i j y = 1 ∧ c i j y ≠ 0 := by
  have hcoc := hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at hcoc
  exact ⟨hcoc, fun hz => by rw [hz, mul_zero] at hcoc; exact zero_ne_one hcoc⟩

private theorem j6d_calAff_germEq_symm {ι κ : Type} {Λ : ℂ}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Λ C1) {h1 h2 : CalibratedAffineHom ι κ}
    (hEq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) :
    CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  have hA1 := hC1.1.1; have hL1 := hC1.1.2.1.1; have hT1 := hC1.2.2.2.1
  rcases hEq with ⟨hbase, W, hW, hIn, hMap, hUS⟩
  refine ⟨hbase.symm, W, hW, fun p hp => ⟨(hIn p hp).2, (hIn p hp).1⟩,
    fun p q hp => (hMap p q hp).symm, ?_⟩
  intro i2 i1 j y2 y1 hy2 hy1 hWin2 hSame21 hj2 hj1
  have hSame12 := j6d_atlasSame_symm hA1 hSame21
  have hWin1 : AtlasIn C1.O C1.phi W (i1, y1) := by
    rcases hWin2 with ⟨q, hq, hqW⟩; exact ⟨q, j6d_atlasSame_trans hA1 hSame12 hq, hqW⟩
  rcases hUS i1 i2 j y1 y2 hy1 hy2 hWin1 hSame12 hj1 hj2 with ⟨hu, hs⟩
  have hcoc := j6d_holoLineBundle_inv hA1 hL1 hSame12.1; rw [hSame12.2] at hcoc
  have ha0 := hT1.2.2 i1 i2 i1 y1 hSame12.1 (by rw [hSame12.2]; exact hSame21.1)
  rw [hT1.2.1 i1 y1 ((hA1.2.1 i1 i2).2 hSame12.1), hSame12.2] at ha0
  have ha_inv : C1.a i2 i1 y2 = -(C1.c i2 i1 y2)⁻¹ * C1.a i1 i2 y1 := by linear_combination -ha0
  have hc_inv : (C1.c i2 i1 y2)⁻¹ = C1.c i1 i2 y1 := inv_eq_of_mul_eq_one_right hcoc.1
  refine ⟨by rw [← hu]; linear_combination h2.unit i2 j y2 * hcoc.1, ?_⟩
  rw [← hu, ← hs, ha_inv, hc_inv, mul_inv]
  have hcancel : (C1.c i1 i2 y1)⁻¹ * C1.c i1 i2 y1 = 1 := inv_mul_cancel₀ hcoc.2
  linear_combination -(h2.unit i2 j y2)⁻¹ * C1.a i1 i2 y1 * hcancel

private theorem j6d_calAff_germEq_trans {ι κ : Type} {Λ : ℂ}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Λ C1) (hA2 : IsHoloAtlas 5 C2.U C2.O C2.phi)
    {h1 h2 h3 : CalibratedAffineHom ι κ}
    (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2)
    (h23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  have hA1 := hC1.1.1; have hL1 := hC1.1.2.1.1; have hT1 := hC1.2.2.2.1
  rcases h12 with ⟨hb12, W12, hW12, hIn12, hMap12, hUS12⟩
  rcases h23 with ⟨hb23, W23, hW23, hIn23, hMap23, hUS23⟩
  let W : ι → Set (Fin 5 → ℂ) := fun i =>
    {y ∈ C1.U i | AtlasIn C1.O C1.phi W12 (i, y) ∧ AtlasIn C1.O C1.phi W23 (i, y)}
  have hW_nbhd : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_, fun _ hy => hy.1⟩, fun p hp => ?_⟩
    · rcases hy.2.1 with ⟨⟨k1, z1⟩, hs1, hz1⟩; rcases hy.2.2 with ⟨⟨k2, z2⟩, hs2, hz2⟩
      have hO1 := (hA1.2.2.2.1 i k1).continuousOn.isOpen_inter_preimage (hA1.2.1 i k1).1 (hW12.1 k1).1
      have hO2 := (hA1.2.2.2.1 i k2).continuousOn.isOpen_inter_preimage (hA1.2.1 i k2).1 (hW23.1 k2).1
      exact Filter.mem_of_superset ((hO1.inter hO2).mem_nhds
        ⟨⟨hs1.1, by simpa [hs1.2] using hz1⟩, ⟨hs2.1, by simpa [hs2.2] using hz2⟩⟩) fun x hx =>
        ⟨(hA1.2.1 i k1).2 hx.1.1, ⟨(k1, C1.phi i k1 x), ⟨hx.1.1, rfl⟩, hx.1.2⟩,
          ⟨(k2, C1.phi i k2 x), ⟨hx.2.1, rfl⟩, hx.2.2⟩⟩
    · rcases hW12.2 p hp with ⟨q, hpq, hq12⟩; rcases hW23.2 p hp with ⟨q', hpq', hq23⟩
      exact ⟨q, hpq, (hW12.1 q.1).2 hq12,
        ⟨q, ⟨by rw [(hA1.2.2.1 q.1).1]; exact (hW12.1 q.1).2 hq12,
          (hA1.2.2.1 q.1).2 q.2 ((hW12.1 q.1).2 hq12)⟩, hq12⟩,
        ⟨q', j6d_atlasSame_trans hA1 (j6d_atlasSame_symm hA1 hpq) hpq', hq23⟩⟩
  have hWin12 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W12 p := fun p ⟨q, hpq, hqW⟩ => by
    rcases hqW.2.1 with ⟨r, hqr, hr⟩; exact ⟨r, j6d_atlasSame_trans hA1 hpq hqr, hr⟩
  have hWin23 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W23 p := fun p ⟨q, hpq, hqW⟩ => by
    rcases hqW.2.2 with ⟨r, hqr, hr⟩; exact ⟨r, j6d_atlasSame_trans hA1 hpq hqr, hr⟩
  refine ⟨hb12.trans hb23, W, hW_nbhd,
    fun p hp => ⟨(hIn12 p (hWin12 p hp)).1, (hIn23 p (hWin23 p hp)).2⟩,
    fun p q hp => (hMap12 p q (hWin12 p hp)).trans (hMap23 p q (hWin23 p hp)), ?_⟩
  intro i1 i3 j y1 y3 hy1 hy3 hWin1 hSame13 hj1 hj3
  have hf1_U : (h1.f (i1, y1)).2 ∈ C2.U (h1.f (i1, y1)).1 := (hA2.2.1 _ j).2 hj1
  have hMaps1 : AtlasMapsTo C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f (i1, y1) (h1.f (i1, y1)) :=
    ⟨(i1, y1), ⟨by rw [(hA1.2.2.1 i1).1]; exact (hA1.2.1 i1 i3).2 hSame13.1,
      (hA1.2.2.1 i1).2 y1 ((hA1.2.1 i1 i3).2 hSame13.1)⟩, hy1,
      ⟨by rw [(hA2.2.2.1 _).1]; exact hf1_U, (hA2.2.2.1 _).2 _ hf1_U⟩⟩
  rcases (hMap12 (i1, y1) (h1.f (i1, y1)) (hWin12 _ hWin1)).mp hMaps1 with ⟨⟨i2, y2⟩, hSame12, hy2, hSamef21⟩
  have hj2 : AtlasInChart C2.O (h2.f (i2, y2)) j := (hA2.2.2.2.2.2.2.1 _ _ j _ hSamef21.1 (by rw [hSamef21.2]; exact hj1)).1
  have hSame23 := j6d_atlasSame_trans hA1 (j6d_atlasSame_symm hA1 hSame12) hSame13
  have hWin2 : AtlasIn C1.O C1.phi W23 (i2, y2) := by
    rcases hWin23 _ hWin1 with ⟨q, h1q, hq⟩; exact ⟨q, j6d_atlasSame_trans hA1 (j6d_atlasSame_symm hA1 hSame12) h1q, hq⟩
  rcases hUS12 i1 i2 j y1 y2 hy1 hy2 (hWin12 _ hWin1) hSame12 hj1 hj2 with ⟨hu12, hs12⟩
  rcases hUS23 i2 i3 j y2 y3 hy2 hy3 hWin2 hSame23 hj2 hj3 with ⟨hu23, hs23⟩
  have hcoc_c := hL1.2.2 i1 i2 i3 y1 hSame12.1 (by rw [hSame12.2]; exact hSame23.1)
  have hcoc_a := hT1.2.2 i1 i2 i3 y1 hSame12.1 (by rw [hSame12.2]; exact hSame23.1)
  rw [hSame12.2] at hcoc_c hcoc_a
  exact ⟨by rw [← hcoc_c]; linear_combination C1.c i1 i2 y1 * hu23 + hu12,
         by rw [← hs12, ← hs23, ← hu23, mul_inv, hcoc_a]; ring⟩

private theorem j6d_op_skyCov {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l) :=
  (j6d_drop8 hO).1

private theorem j6d_op_calAff {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  (j6d_drop12 hO).1

private theorem j6d_op_locMod {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  (j6d_drop12 hO).2.1

private theorem j6d_op_coneData {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∃ (W : Set MPt) (h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      W ∈ 𝓝 (0 : MPt) ∧
      ∀ x ∈ W, O.coneFrame x ≠ 0 ∧
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x) ∧
        h x ((false, false), false) f1CalibratedConePt = O.coneFrame x := by
  rcases j6d_op_locMod hO with
    ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf, h, hh_iso, _, hh_cal⟩
  exact ⟨W, h, hWn, fun x hx => ⟨hcf x hx, hh_iso x hx, hh_cal x hx⟩⟩

private theorem j6d_localSkyModuleData_zero {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases j6d_op_skyCov hO with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (j6d_op_calAff hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases j6d_op_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (j6d_op_calAff hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private theorem j6d_coneIso_from_objects {ι κ : Type} {Lam : ℂ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hAn : AnalyticAt ℂ h.base 0) (h0 : h.base 0 = 0) :
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt),
        O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x) := by
  rcases j6d_op_coneData hO1 with ⟨W1, h1, hW1n, hc1⟩
  rcases j6d_op_coneData hO2 with ⟨W2, h2, hW2n, hc2⟩
  refine ⟨fun x I q => h2 (h.base x) I q / h1 x I q, ?_⟩
  filter_upwards [hW1n, hAn.continuousAt.preimage_mem_nhds (by rwa [h0])] with x hx1 hx2
  have h1c := hc1 x hx1; have h2c := hc2 (h.base x) hx2
  have h1i := h1c.2.1; have h2i := h2c.2.1
  refine ⟨h1c.1, h2c.1, ⟨fun I q hq => ?_, fun I q hq => div_ne_zero (h2i.2.1 I q hq) (h1i.2.1 I q hq),
    fun I J q hq => ?_⟩, by rw [h1c.2.2, h2c.2.2]; exact div_mul_cancel₀ _ h1c.1⟩
  · rcases h1i.1 I q hq with ⟨r1, hr1, hc1'⟩; rcases h2i.1 I q hq with ⟨r2, hr2, hc2'⟩
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hdy => by
      dsimp only; rw [hc2' y hy (hdy.trans_le (min_le_right _ _)), hc1' y hy (hdy.trans_le (min_le_left _ _))]⟩
  · have h1j := h1i.2.2 I J q hq; have h2j := h2i.2.2 I J q hq
    simp only [f1TrivialConeLocalSystem, mul_one] at h1j h2j
    rw [eq_div_of_mul_eq (h1i.2.1 J q hq.2) h1j.symm, eq_div_of_mul_eq (h2i.2.1 J q hq.2) h2j.symm]
    have h1I := h1i.2.1 I q hq.1; have h1J := h1i.2.1 J q hq.2; have h2J := h2i.2.1 J q hq.2
    calc h2 (h.base x) I q / h1 x I q * (h1 x I q / h1 x J q)
        = (h2 (h.base x) I q * h1 x I q) / (h1 x I q * h1 x J q) := div_mul_div_comm _ _ _ _
      _ = h2 (h.base x) I q / h1 x J q := by
            rw [mul_comm (h2 (h.base x) I q), mul_div_mul_left _ _ h1I]
      _ = (h2 (h.base x) I q * h2 (h.base x) J q) / (h2 (h.base x) J q * h1 x J q) := by
            rw [mul_comm (h2 (h.base x) J q), mul_div_mul_right _ _ h2J]
      _ = h2 (h.base x) I q / h2 (h.base x) J q * (h2 (h.base x) J q / h1 x J q) := (div_mul_div_comm _ _ _ _).symm

private theorem j6d_f1ContactSymplect_continuousOn {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) (j1 j2 : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY j1 j2) (O.cY j1 j2)) (O.OOp j1 j2) := by
  have hSub : O.OOp j1 j2 ⊆ f1ConicSector := (hO.1.2.1 j1 j2).2.2.trans (hO.2.2.2.2.1 j1).1
  have hMapO := (hO.2.2.2.2.2.1 j1 j2).1
  have hP2C : ContinuousOn f1PhaseToContact (O.OOp j1 j2) := continuousOn_pi.2 fun k => by
    fin_cases k
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hSub hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hSub hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
  have hA := (j6d_op_calAff hO).1.1
  have hL := (j6d_op_calAff hO).1.2.1.1
  have hPhi : ContinuousOn (fun q => O.phiY j1 j2 (f1PhaseToContact q)) (O.OOp j1 j2) :=
    (hA.2.2.2.1 j1 j2).continuousOn.comp hP2C hMapO
  have hcCont := (hL.1 j1 j2).continuousOn.comp hP2C hMapO
  have ht : ContinuousOn (fun q : F1PhasePt => (O.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) (O.OOp j1 j2) :=
    (hcCont.inv₀ fun q hq => (j6d_holoLineBundle_inv hA hL (hMapO hq)).2).mul ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun k => ?_) (continuousOn_pi.2 fun k => ?_)
  · fin_cases k
    · change ContinuousOn (fun q => O.phiY j1 j2 (f1PhaseToContact q) 0) (O.OOp j1 j2)
      exact (continuous_apply 0).continuousOn.comp hPhi (Set.mapsTo_univ _ _)
    · change ContinuousOn (fun q => O.phiY j1 j2 (f1PhaseToContact q) 1) (O.OOp j1 j2)
      exact (continuous_apply 1).continuousOn.comp hPhi (Set.mapsTo_univ _ _)
    · change ContinuousOn (fun q => O.phiY j1 j2 (f1PhaseToContact q) 4) (O.OOp j1 j2)
      exact (continuous_apply 4).continuousOn.comp hPhi (Set.mapsTo_univ _ _)
  · fin_cases k
    · change ContinuousOn (fun q : F1PhasePt => (O.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) (O.OOp j1 j2)
      exact ht
    · change ContinuousOn (fun q : F1PhasePt => ((O.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) * O.phiY j1 j2 (f1PhaseToContact q) 2) (O.OOp j1 j2)
      exact ht.mul ((continuous_apply 2).continuousOn.comp hPhi (Set.mapsTo_univ _ _))
    · change ContinuousOn (fun q : F1PhasePt => ((O.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) * O.phiY j1 j2 (f1PhaseToContact q) 3) (O.OOp j1 j2)
      exact ht.mul ((continuous_apply 3).continuousOn.comp hPhi (Set.mapsTo_univ _ _))

private theorem j6d_f1PhaseToContact_toPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem j6d_normalizedRepComparison_from_iso {Lam : ℂ} {ι κ α β : Type}
    [Fintype α] [Fintype β]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {c₁ c₂ : OpPhysicalComparison ι κ} {P : ι → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs}
    {Ct₁ : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => c₁.affHom.base 0) rt}
    {Ct₂ : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => c₂.affHom.base 0) rt}
    (hO₁ : IsIndependentOperatorObjectV2 Lam O₁) (hO₂ : IsIndependentOperatorObjectV2 Lam O₂)
    (hLoc₂ : h4HasLocalSkyModuleDataV1 O₂ (c₁.affHom.base 0))
    (hc₁ : IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ c₁ Cs Ct₁)
    (hc₂ : IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ c₂ Cs Ct₂)
    (hIso : OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P)
    (i₁ i₂ : ι) (j₁ j₂ : κ) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym)
    (hTOp : c₁.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij) :
    ∃ W_ov : Set F1PhasePt,
      (IsOpen W_ov ∧ f1IsConic W_ov ∧
        W_ov ⊆ opCompDov O₁ O₂ c₁.affHom i₁ i₂ j₁ j₂ ∩ opCompDov O₁ O₂ c₂.affHom i₁ i₂ j₁ j₂ ∧
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O₁.Q 0 ab1 ab2 z
          let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
          AtlasInChart O₁.OY p i₁ → AtlasInChart O₁.OY p i₂ →
          AtlasInChart O₂.OY p' j₁ → AtlasInChart O₂.OY p' j₂ →
          AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
          AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
          f1ContactToPhase (atlasCoord O₂.phiY p' j₁) t' ∈ W_ov) ∧
      J6NormalizedRepComparison W_ov (O₂.phiOp j₁ j₂)
        (c₂.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂) := by
  have hb12 : c₁.affHom.base 0 = c₂.affHom.base 0 := hIso.1.1.1.self_of_nhds
  rcases hIso with ⟨_, W_op, hWop_prop, hWop_cov, hP_prop, hOv_eq⟩
  let D1 := opCompDov O₁ O₂ c₁.affHom i₁ i₂ j₁ j₂
  let D2 := opCompDov O₁ O₂ c₂.affHom i₁ i₂ j₁ j₂
  let W_ov : Set F1PhasePt :=
    {q ∈ D1 ∩ D2 | q ∈ W_op i₁ j₁ ∧ f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) q ∈ W_op i₂ j₂}
  have hD1_an := (hc₁.2.2.2.2.2.1 i₁ i₂ j₁ j₂).1; have hD2_an := (hc₂.2.2.2.2.2.1 i₁ i₂ j₁ j₂).1
  have hWov_open : IsOpen W_ov := by
    have h1 := (hD1_an.2.1.inter hD2_an.2.1).inter (hWop_prop i₁ j₁).1
    have hcont : ContinuousOn (f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂)) ((D1 ∩ D2) ∩ W_op i₁ j₁) :=
      (j6d_f1ContactSymplect_continuousOn hO₂ j₁ j₂).mono fun _ hq => hq.1.1.1
    have hWov_eq : W_ov = ((D1 ∩ D2) ∩ W_op i₁ j₁) ∩
        f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) ⁻¹' W_op i₂ j₂ := by
      ext q; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hWov_eq]
    exact hcont.isOpen_inter_preimage h1 (hWop_prop i₂ j₂).1
  have hWov_conic : f1IsConic W_ov := fun q hq c hc => by
    have hsm : f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) (q.1, c • q.2) =
        ((f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) q).1,
          c • (f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) q).2) := by
      have hp : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
        funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
      ext k
      · simp [f1ContactSymplect, f1ContactToPhase, hp]
      · fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hp] <;> ring
    exact ⟨⟨hD1_an.2.2.1 q hq.1.1 c hc, hD2_an.2.2.1 q hq.1.2 c hc⟩,
      (hWop_prop i₁ j₁).2.1 q hq.2.1 c hc, by rw [hsm]; exact (hWop_prop i₂ j₂).2.1 _ hq.2.2 c hc⟩
  have hsub : W_ov ⊆ W_op i₁ j₁ := fun _ hq => hq.2.1
  have hP1 := hP_prop i₁ j₁
  have hUnit : g5IsNormalizedUnitary W_ov (P i₁ j₁) :=
    ⟨⟨fun d hd q hq => hP1.1.1 d hd q (hsub hq), hWov_open, hWov_conic,
      fun r => ⟨(hP1.1.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP1.1.2.2.2.1 r).2 q (hsub hq) c hc⟩,
      fun K hK hKV => hP1.1.2.2.2.2 K hK (hKV.trans hsub)⟩,
      ⟨fun d hd q hq => hP1.2.1.1 d hd q (hsub hq), fun q hq => hP1.2.1.2 q (hsub hq)⟩,
      fun d q hq => hP1.2.2.1 d q (hsub hq), fun d q hq => hP1.2.2.2.1 d q (hsub hq)⟩
  refine ⟨W_ov, ⟨hWov_open, hWov_conic, fun _ hq => hq.1, ?_⟩, hUnit, by rw [← hTOp]; exact hOv_eq i₁ i₂ j₁ j₂⟩
  have hA1 : IsHoloAtlas 5 O₁.UY O₁.OY O₁.phiY := (j6d_op_calAff hO₁).1.1
  have hA2 : IsHoloAtlas 5 O₂.UY O₂.OY O₂.phiY := (j6d_op_calAff hO₂).1.1
  have hA1_comp := hA1.2.2.2.2.2.2.1
  have hA2_maps := hA2.2.2.2.2.1
  have hA2_inv := hA2.2.2.2.2.2.1
  have hA2_comp := hA2.2.2.2.2.2.2.1
  have hL2 : IsHoloLineBundle O₂.UY O₂.OY O₂.phiY O₂.cY := (j6d_op_calAff hO₂).1.2.1.1
  rcases j6d_op_skyCov hO₁ with ⟨Wcov1, hWcov1_n, _, hWcov1⟩
  rcases hLoc₂ with ⟨Wcov2, hWcov2_n, _, _, hWcov2⟩
  intro ab1 ab2 z ab1' ab2' z' t' ht' p p' hp1 hp2 hp'1 hp'2 hm1 hm2
  let y1' := atlasCoord O₂.phiY p' j₁; let y2' := atlasCoord O₂.phiY p' j₂
  let q := f1ContactToPhase y1' t'
  have hO2_j1j2 : y1' ∈ O₂.OY j₁ j₂ ∧ O₂.phiY j₁ j₂ y1' = y2' := by
    have hy1_inv : O₂.phiY j₁ p'.1 y1' = p'.2 := hA2_inv p'.1 j₁ p'.2 hp'1
    have hs := hA2_comp j₁ p'.1 j₂ y1' (hA2_maps p'.1 j₁ hp'1) (by rw [hy1_inv]; exact hp'2)
    exact ⟨hs.1, by rw [← hs.2, hy1_inv]; rfl⟩
  have hc2_ne := (j6d_holoLineBundle_inv (j6d_op_calAff hO₂).1.1 hL2 hO2_j1j2.1).2
  have hsymp : f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) q =
      f1ContactToPhase y2' ((O₂.cY j₁ j₂ y1')⁻¹ * t') := by
    simp only [f1ContactSymplect, q, j6d_f1PhaseToContact_toPhase y1' ht', hO2_j1j2.2]; rfl
  have hDov_of : ∀ (c : OpPhysicalComparison ι κ)
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => c.affHom.base 0) rt},
      IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ c Cs Ct → c₁.affHom.base 0 = c.affHom.base 0 →
      AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c.affHom.Vsrc c.affHom.f p p' →
      q ∈ opCompDov O₁ O₂ c.affHom i₁ i₂ j₁ j₂ := by
    intro c Ct hc hb hm
    have hp'_eq : p' = O₂.Q (c.affHom.base 0) ab1' ab2' z' := congrArg (fun x => O₂.Q x ab1' ab2' z') hb
    have hVtgt1 : y1' ∈ c.affHom.Vtgt j₁ := by
      simpa only [← hp'_eq] using (hc.2.2.2.1 ab1' ab2' z' j₁ (by rwa [← hp'_eq])).1
    have hVtgt2 : y2' ∈ c.affHom.Vtgt j₂ := by
      simpa only [← hp'_eq] using (hc.2.2.2.1 ab1' ab2' z' j₂ (by rwa [← hp'_eq])).1
    rcases j6d_arr_proj hc.1 with ⟨hF_wd_all, hFInv_wd_all, hInvLR, hUnitProp⟩
    rcases hInvLR p p' hm with ⟨q0, hsq0, hq0V, hsfInv0⟩
    have hfInv_in : ∀ (i : ι) (j : κ) (y' : Fin 5 → ℂ), AtlasInChart O₁.OY p i →
        AtlasInChart O₂.OY p' j → y' = atlasCoord O₂.phiY p' j → y' ∈ c.affHom.Vtgt j →
        AtlasInChart O₁.OY (c.affHom.fInv (j, y')) i ∧
          atlasCoord O₁.phiY (c.affHom.fInv (j, y')) i = atlasCoord O₁.phiY p i := by
      intro i j y' hpi hp'j hy' hy'V
      have hs := j6d_atlasSame_trans hA1
        (hFInv_wd_all.1 (j, y') q0 hy'V hq0V
          (j6d_atlasSame_trans hA2 (j6d_atlasSame_symm hA2 ⟨hp'j, hy'.symm⟩) hsq0)) hsfInv0
      have h3 := hA1_comp _ _ i _ hs.1 (by rw [hs.2]; exact hpi)
      exact ⟨h3.1, by change O₁.phiY _ i _ = O₁.phiY _ i _; rw [← h3.2, hs.2]⟩
    have hIn1 := hfInv_in i₁ j₁ y1' hp1 hp'1 rfl hVtgt1
    have hIn2 := hfInv_in i₂ j₂ y2' hp2 hp'2 rfl hVtgt2
    have hu_ne : ∀ (i : ι) (j : κ), AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
        c.affHom.unit i j (atlasCoord O₁.phiY p i) ≠ 0 := by
      intro i j hpi hp'j
      rcases hm with ⟨p0, hsp0, hp0V, hsf0⟩
      have hyV := hc.2.2.1 ab1 ab2 z i hpi
      have hsf_i := j6d_atlasSame_trans hA2
        (hF_wd_all.1 _ _ hyV hp0V
          (j6d_atlasSame_trans hA1 (j6d_atlasSame_symm hA1 (p := p) (q := (i, atlasCoord O₁.phiY p i)) ⟨hpi, rfl⟩) hsp0)) hsf0
      exact (hUnitProp i _ j hyV
        (hA2_comp _ _ j _ hsf_i.1 (by rw [hsf_i.2]; exact hp'j)).1).1
    have ht2' : (O₂.cY j₁ j₂ y1')⁻¹ * t' ≠ 0 := mul_ne_zero (inv_ne_zero hc2_ne) ht'
    refine ⟨?_,
      by rw [j6d_f1PhaseToContact_toPhase y1' ht']; exact hVtgt1,
      by rw [j6d_f1PhaseToContact_toPhase y1' ht', hO2_j1j2.2]; exact hVtgt2,
      by rw [j6d_f1PhaseToContact_toPhase y1' ht']; exact hIn1.1,
      by rw [j6d_f1PhaseToContact_toPhase y1' ht', hO2_j1j2.2]; exact hIn2.1, ?_, ?_⟩
    · exact ((hWcov2 (c₁.affHom.base 0) (mem_of_mem_nhds hWcov2_n)).2.1 ab1' ab2' z' t' ht').2.1 j₁ j₂ hp'1 hp'2
    · have heq : opCompPhaseMap O₁ c.affHom i₁ j₁ q =
          f1ContactToPhase (atlasCoord O₁.phiY p i₁) (c.affHom.unit i₁ j₁ (atlasCoord O₁.phiY p i₁) * t') := by
        simp only [opCompPhaseMap, q, j6d_f1PhaseToContact_toPhase y1' ht', hIn1.2]; rfl
      rw [heq]; exact (hWcov1 0 (mem_of_mem_nhds hWcov1_n) ab1 ab2 z _ (mul_ne_zero (hu_ne i₁ j₁ hp1 hp'1) ht')).2.1 i₁ i₂ hp1 hp2
    · have heq : opCompPhaseMap O₁ c.affHom i₂ j₂ (f1ContactSymplect (O₂.phiY j₁ j₂) (O₂.cY j₁ j₂) q) =
          f1ContactToPhase (atlasCoord O₁.phiY p i₂) (c.affHom.unit i₂ j₂ (atlasCoord O₁.phiY p i₂) * ((O₂.cY j₁ j₂ y1')⁻¹ * t')) := by
        rw [hsymp]; simp only [opCompPhaseMap, j6d_f1PhaseToContact_toPhase y2' ht2', hIn2.2]; rfl
      rw [heq]; exact (hWcov1 0 (mem_of_mem_nhds hWcov1_n) ab1 ab2 z _ (mul_ne_zero (hu_ne i₂ j₂ hp2 hp'2) ht2')).1 i₂ hp2
  have hp'2_eq : p' = O₂.Q (c₂.affHom.base 0) ab1' ab2' z' := congrArg (fun x => O₂.Q x ab1' ab2' z') hb12
  refine ⟨⟨hDov_of c₁ hc₁ rfl hm1, hDov_of c₂ hc₂ hb12 hm2⟩, ?_, ?_⟩
  · exact hWop_cov i₁ j₁ ab1 ab2 z ab1' ab2' z' t' ht' hp1 hp'1 (hc₁.2.2.1 ab1 ab2 z i₁ hp1)
      (hc₂.2.2.1 ab1 ab2 z i₁ hp1) (hc₁.2.2.2.1 ab1' ab2' z' j₁ hp'1).1
      (by rw [hb12]; exact (hc₂.2.2.2.1 ab1' ab2' z' j₁ (by rwa [← hp'2_eq])).1) hm1 hm2
  · rw [hsymp]
    exact hWop_cov i₂ j₂ ab1 ab2 z ab1' ab2' z' ((O₂.cY j₁ j₂ y1')⁻¹ * t')
      (mul_ne_zero (inv_ne_zero hc2_ne) ht') hp2 hp'2 (hc₁.2.2.1 ab1 ab2 z i₂ hp2)
      (hc₂.2.2.1 ab1 ab2 z i₂ hp2) (hc₁.2.2.2.1 ab1' ab2' z' j₂ hp'2).1
      (by rw [hb12]; exact (hc₂.2.2.2.1 ab1' ab2' z' j₂ (by rwa [← hp'2_eq])).1) hm1 hm2


/-! ### Section 2: Modular Drivers for Part 2 (Unpacked Counit & Operator-Level 2-Isomorphisms) -/

private theorem j6d_unpack_counit
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hh4a : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (Lam : ℂ) {ι κ α β : Type} [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt)
    (hCounit : h4FixedRootChartSelectedPhysicalCounitV1 Lam O1 O2 1 (fun _ => 1) id id h g x_s x_t Cs Ct) :
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    ∃ (m₀ n₀ : ℕ) (ref₁ : Fin m₀ → ι) (ref₂ : Fin n₀ → κ)
      (U₁ : Fin m₀ → Set P9Pt) (U₂ : Fin n₀ → Set P9Pt)
      (R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁) (R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂),
      let CO₁ := opToCalibratedAffine R₁.object
      let CO₂ := opToCalibratedAffine R₂.object
      let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
      let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
      IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧ IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
      h₀.base = h.base ∧ g₀.base = g.base ∧
      ∃ (m n : ℕ) (ref1 : Fin m → Fin m₀) (ref2 : Fin n → Fin n₀)
        (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
        (R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1)
        (R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2)
        (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
        letI := fγ'
        letI := fδ'
        let retain1 : MPt → Fin m → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a
        let retain2 : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 a
        ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
          (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
          (cTo : OpPhysicalComparison (Fin m) (Fin n))
          (cFrom : OpPhysicalComparison (Fin n) (Fin m))
          (hTo0 : cTo.affHom.base 0 = 0) (hFrom0 : cFrom.affHom.base 0 = 0),
          let CO₁' := opToCalibratedAffine R1.object
          let CO₂' := opToCalibratedAffine R2.object
          IsOpFiniteRefinementV2 R₁.object R1.object ref1 ∧
          IsOpFiniteRefinementV2 R₂.object R2.object ref2 ∧
          h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
          cTo.spin = 1 ∧ cFrom.spin = 1 ∧
          cTo.affHom.base = h₀.base ∧ cFrom.affHom.base = g₀.base ∧
          IsCalibratedAffineComparison CO₁' CO₂' cTo.affHom ∧
          IsCalibratedAffineComparison CO₂' CO₁' cFrom.affHom ∧
          CalibratedAffinePhysicalArrowGermEq CO₁' CO₂'
            (cTo.affHom, 1) (h4CompAffHom CO₂ (h4CompAffHom CO₁ R1.fromHom h₀) R2.toHom, 1) ∧
          CalibratedAffinePhysicalArrowGermEq CO₂' CO₁'
            (cFrom.affHom, 1) (h4CompAffHom CO₁ (h4CompAffHom CO₂ R2.fromHom g₀) R1.toHom, 1) ∧
          CalibratedAffineComparisonGermEq CO₁' CO₁'
            (h4CompAffHom CO₂' cTo.affHom cFrom.affHom) (idCalibratedAffineHom CO₁') ∧
          CalibratedAffineComparisonGermEq CO₂' CO₂'
            (h4CompAffHom CO₁' cFrom.affHom cTo.affHom) (idCalibratedAffineHom CO₂') ∧
          IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1 (hTo0.symm ▸ N2) ∧
          IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2 (hFrom0.symm ▸ N1) ∧
          ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
            (outer : Fin p → Fin m) (mid : Fin p → Fin n)
            (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt)
            (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
            (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
            let cR : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
                fun a b q => cFrom.kOp (mid b) (outer b) (cTo.kOp (outer a) (mid b) q), TR,
                fun a b v => cFrom.FMod (mid b) (outer b) (cTo.FMod (outer a) (mid b) v)⟩
            let cS : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
                fun a b q => cTo.kOp (outer b) (mid b) (cFrom.kOp (mid a) (outer b) q), TS,
                fun a b v => cTo.FMod (outer b) (mid b) (cFrom.FMod (mid a) (outer b) v)⟩
            IsOpFiniteRefinementV2 R1.object R outer ∧ IsOpFiniteRefinementV2 R2.object S mid ∧
            IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
            IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
            IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
            ((∀ b c, h4IsRoundtripUnitOnV1
                (h4RoundtripPhaseSideV1 R1.object R2.object cTo.affHom cFrom.affHom W b c ∩
                  opCompPhaseMap R2.object cFrom.affHom c b ⁻¹'
                    h4RoundtripPhaseSideV1 R2.object R1.object cFrom.affHom cTo.affHom Z c b)
                (cFrom.kOp c b ∘ cTo.kOp b c) (P b c) ∧
                h4IsRoundtripUnitOnV1
                (h4RoundtripPhaseSideV1 R2.object R1.object cFrom.affHom cTo.affHom Z c b ∩
                  opCompPhaseMap R1.object cTo.affHom b c ⁻¹'
                    h4RoundtripPhaseSideV1 R1.object R2.object cTo.affHom cFrom.affHom W b c)
                (cTo.kOp b c ∘ cFrom.kOp c b) (Q b c)) ∧
              IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id (h4IdOpComparison R 1) ∧
              IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id (h4IdOpComparison S 1) ∧
              IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id cR ∧
              IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id cS ∧
              OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
              OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
              (∀ a b, UR a b = f1ZProd 0 0
                (cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
                  (f1ZAdjoint 0 (R2.object.COp (mid b) (mid b) (mid b)))
                  (f1ZAdjoint 0 (cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
                (P (outer b) (mid b))) ∧
              (∀ a b, US a b = f1ZProd 0 0
                (cTo.kOp (outer b) (mid b) (f1ZProd 0 0
                  (f1ZAdjoint 0 (R1.object.COp (outer b) (outer b) (outer b)))
                  (f1ZAdjoint 0 (cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
                (Q (outer b) (mid b)))) ∧
            OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) cR ∧
            OpPhysicalHomEquivV2 S S (h4IdOpComparison S 1) cS ∧
            j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
            j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1 :=
  j6d_ex8_map hCounit fun _ _ _ _ _ _ _ _ h1 =>
  j6d_and4_map h1 fun h1' =>
  j6d_ex8_elim h1' fun _ _ _ _ _ _ _ _ h2 =>
  j6d_ex8_elim (j6d_drop10 h2) fun m n ref1 ref2 U1 U2 R1 R2 h2a =>
  j6d_ex6_elim h2a fun hTo hFrom kTo kFrom TTo TFrom h3 =>
  j6d_elim12 h3 fun hRef1 hRef2 hQTo hQFrom hUTo hUFrom hBaseTo hBaseFrom hEqTo hEqFrom hRt1 hRt2 h3f =>
  j6d_ex6_elim h3f fun hTo0 hFrom0 γ' δ' fγ' fδ' h3g =>
  j6d_ex4_elim h3g fun N1 N2 _ _ h4 =>
  j6d_tail4_of_12 h4 fun hStd1 hStd2 hCmpTo hCmpFrom h4f =>
  j6d_ex2_elim h4f fun hMTo hMFrom h4g =>
  j6d_ex5_elim h4g.2.2 fun p R S outer mid h5 =>
  j6d_ex2_elim h5.2.2.2.2 fun W Z h5a =>
  j6d_ex6_elim h5a.2.2 fun P Q UR US TR TS h6 => by
    let _ := fγ'; let _ := fδ'
    let retain1 : MPt → Fin m → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a
    let retain2 : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 a
    let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 := hTo0.symm ▸ N2
    let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 := hFrom0.symm ▸ N1
    let F := Classical.choose (Classical.choose_spec hMTo)
    let H := Classical.choose (Classical.choose_spec hMFrom)
    let cTo : OpPhysicalComparison (Fin m) (Fin n) := ⟨hTo, 1, kTo, TTo, F⟩
    let cFrom : OpPhysicalComparison (Fin n) (Fin m) := ⟨hFrom, 1, kFrom, TFrom, H⟩
    have hRTo : IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1 Cto :=
      hh4a.1 R1.independent R2.independent hQTo hUTo (j6d_localSkyModuleData_zero R1.independent)
        (by rw [hTo0]; exact j6d_localSkyModuleData_zero R2.independent)
        (j6d_coneIso_from_objects R1.independent R2.independent hCmpTo.1 hTo0) hMTo
    have hRFrom : IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2 Cfrom :=
      hh4a.1 R2.independent R1.independent hQFrom hUFrom (j6d_localSkyModuleData_zero R2.independent)
        (by rw [hFrom0]; exact j6d_localSkyModuleData_zero R1.independent)
        (j6d_coneIso_from_objects R2.independent R1.independent hCmpFrom.1 hFrom0) hMFrom
    rcases j6d_proj_6_7_of_9 h6 with ⟨hIsoR, hIsoS⟩
    exact j6d_ex8_intro m n ref1 ref2 U1 U2 R1 R2
      (j6d_ex4_intro γ' δ' fγ' fδ'
        (j6d_ex6_intro N1 N2 cTo cFrom hTo0 hFrom0
          (j6d_and16_intro hRef1 hRef2 hStd1 hStd2 rfl rfl hBaseTo hBaseFrom
            hCmpTo hCmpFrom hEqTo hEqFrom hRt1 hRt2 hRTo hRFrom
            (j6d_ex7_intro p R S outer mid W Z
              (j6d_ex6_intro P Q UR US TR TS
                ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5a.1, h5a.2.1, h6,
                 ⟨UR, hIsoR⟩, ⟨US, hIsoS⟩,
                 j6d_relLT_eq_one_of_spin hi3 hIsoR.1.2, j6d_relLT_eq_one_of_spin hi3 hIsoS.1.2⟩)))))

private theorem j6d_arrowEq_of_comp {Λ : ℂ} {ι κ : Type}
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {h_comp h_dir : CalibratedAffineHom ι κ} {c_comp c_dir : OpPhysicalComparison ι κ}
    (hInd_O : IsIndependentOperatorObjectV2 Λ O) (hInd_Q : IsIndependentOperatorObjectV2 Λ Q)
    (hCompEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q) h_dir h_comp)
    (hEqComp : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q)
      (c_comp.affHom, c_comp.spin) (h_comp, 1))
    (hEqDir : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q)
      (c_dir.affHom, c_dir.spin) (h_dir, 1)) :
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q)
      (c_comp.affHom, c_comp.spin) (c_dir.affHom, c_dir.spin) :=
  let hCO := j6d_op_calAff hInd_O
  let hAQ := (j6d_op_calAff hInd_Q).1.1
  ⟨j6d_calAff_germEq_trans hCO hAQ (j6d_calAff_germEq_trans hCO hAQ hEqComp.1 (j6d_calAff_germEq_symm hCO hCompEq))
    (j6d_calAff_germEq_symm hCO hEqDir.1), hEqComp.2.trans hEqDir.2.symm⟩

private theorem j6d_2iso_from_arrowEq
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hh4f : T_h_4c2c_rooted_faithfulness_v1)
    {Λ : ℂ} {ι κ α' β' : Type} [Fintype α'] [Fintype β']
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {rs' : MPt → ι → H3ModQ → Prop} {rt' : MPt → κ → H3ModQ → Prop}
    {c_comp c_dir : OpPhysicalComparison ι κ}
    (hInd_O : IsIndependentOperatorObjectV2 Λ O) (hInd_Q : IsIndependentOperatorObjectV2 Λ Q)
    (hLocQ : h4HasLocalSkyModuleDataV1 Q (c_comp.affHom.base 0))
    (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O) (fun _ => (0 : MPt)) rs')
    (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q) (fun _ => c_comp.affHom.base 0) rt')
    (Ct_dir : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q) (fun _ => c_dir.affHom.base 0) rt')
    (hStd : h4RootSliceStandardAtV1 Ct_comp)
    (hCtEq : ∀ h0 : c_comp.affHom.base 0 = c_dir.affHom.base 0, h0 ▸ Ct_comp = Ct_dir)
    (hRcomp : IsRootedOpPhysicalComparisonV1 O Q ρ' E₂ φ₂ ψ₂ c_comp Cs' Ct_comp)
    (hRdir : IsRootedOpPhysicalComparisonV1 O Q ρ' E₂ φ₂ ψ₂ c_dir Cs' Ct_dir)
    (hArrowEq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q)
      (c_comp.affHom, c_comp.spin) (c_dir.affHom, c_dir.spin)) :
    ∃ P : ι → κ → F1ZSym,
      OpNormalizedCompIsoV2 O Q c_comp c_dir P ∧
      OpPhysicalHomEquivV2 O Q c_comp c_dir ∧
      j3RelativeLTMatrix c_comp c_dir = 1 ∧
      (∀ P' : ι → κ → F1ZSym, OpNormalizedCompIsoV2 O Q c_comp c_dir P' →
        ∃ W_eq : ι → κ → Set F1PhasePt,
          ((∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
            W_eq i j ⊆ opCompDtgt O Q c_comp.affHom i j ∩ opCompDtgt O Q c_dir.affHom i j) ∧
           (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
            t' ≠ 0 →
            let p := O.Q 0 ab1 ab2 z
            let p' := Q.Q (c_comp.affHom.base 0) ab1' ab2' z'
            AtlasInChart O.OY p i → AtlasInChart Q.OY p' j →
            atlasCoord O.phiY p i ∈ c_comp.affHom.Vsrc i →
            atlasCoord O.phiY p i ∈ c_dir.affHom.Vsrc i →
            atlasCoord Q.phiY p' j ∈ c_comp.affHom.Vtgt j →
            atlasCoord Q.phiY p' j ∈ c_dir.affHom.Vtgt j →
            AtlasMapsTo O.OY O.phiY Q.OY Q.phiY c_comp.affHom.Vsrc c_comp.affHom.f p p' →
            AtlasMapsTo O.OY O.phiY Q.OY Q.phiY c_dir.affHom.Vsrc c_dir.affHom.f p p' →
            f1ContactToPhase (atlasCoord Q.phiY p' j) t' ∈ W_eq i j)) ∧
          ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
      (∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
        c_comp.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
        ∃ W_ov : Set F1PhasePt,
          (IsOpen W_ov ∧ f1IsConic W_ov ∧
            W_ov ⊆ opCompDov O Q c_comp.affHom i₁ i₂ j₁ j₂ ∩ opCompDov O Q c_dir.affHom i₁ i₂ j₁ j₂ ∧
            ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
              t' ≠ 0 →
              let p := O.Q 0 ab1 ab2 z
              let p' := Q.Q (c_comp.affHom.base 0) ab1' ab2' z'
              AtlasInChart O.OY p i₁ → AtlasInChart O.OY p i₂ →
              AtlasInChart Q.OY p' j₁ → AtlasInChart Q.OY p' j₂ →
              AtlasMapsTo O.OY O.phiY Q.OY Q.phiY c_comp.affHom.Vsrc c_comp.affHom.f p p' →
              AtlasMapsTo O.OY O.phiY Q.OY Q.phiY c_dir.affHom.Vsrc c_dir.affHom.f p p' →
              f1ContactToPhase (atlasCoord Q.phiY p' j₁) t' ∈ W_ov) ∧
          J6NormalizedRepComparison W_ov (Q.phiOp j₁ j₂)
            (c_dir.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂)) := by
  rcases (hh4f.1 Cs' Ct_comp Ct_dir hInd_O hInd_Q hLocQ hStd hCtEq hRcomp hRdir).mpr hArrowEq with ⟨P, hP⟩
  exact ⟨P, hP, ⟨P, hP⟩, j6d_relLT_eq_one_of_spin hi3 hP.1.2,
    fun P' hP' => by
      rcases hh4f.2.1 Cs' Ct_comp hInd_O hInd_Q hRcomp hP hP' with ⟨W_eq, hWp, hWc⟩
      exact ⟨W_eq, ⟨fun i j => ⟨(hWp i j).1, (hWp i j).2.1, (hWp i j).2.2.1⟩, hWc⟩, fun i j => (hWp i j).2.2.2⟩,
    fun i₁ i₂ j₁ j₂ l_i U_ij V_ij hTOp =>
      j6d_normalizedRepComparison_from_iso hInd_O hInd_Q hLocQ hRcomp hRdir hP i₁ i₂ j₁ j₂ l_i U_ij V_ij hTOp⟩


/-! ### Main Theorem -/

/-- Solution card for `T_j_6d_lorentz_real_instantiation_and_2iso_v1`: unconditional real-Lorentz
curved paired-cocycle instantiation, explicit operator-level 2-isomorphism witnesses across `β_O`,
`α_A`, and full-spin naturality (preserving `FMod`, literal roundtrip composites, and central Spin
`(-1, -1)`), and off-origin raywise flag `ℓ ⊂ h` and curved pencil `j6TransportedPencilPlane`
covariance under `B i w` with full domain/sky-covering/holomorphy/ODE predicates. -/
theorem S_j_6d_lorentz_real_instantiation_and_2iso_v1_v1
    (hj6d1 : T_j_6d1_off_origin_flag_and_pencil_v1)
    (hj6d2 : T_j_6d2_lorentz_real_paired_cocycle_v1)
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hh4f : T_h_4c2c_rooted_faithfulness_v1)
    (hh4a : T_h_4c2c_rooted_comparison_assembly_and_id_v1) :
    T_j_6d_lorentz_real_instantiation_and_2iso_v1 := by
  unfold T_j_6d_lorentz_real_instantiation_and_2iso_v1
  intro ι_ray CurvedLorentzRealPackage UnpackedCounitLeg SkyCoversIso SkyCoversOv
  refine ⟨hj6d2,
    ⟨fun Lam _ _ _ _ _ _ O1 O2 h g x_s x_t _ _ Cs Ct _ _ hC =>
        j6d_unpack_counit hi3 hh4a Lam O1 O2 h g x_s x_t Cs Ct hC,
      ?_, ?_, ?_⟩, hj6d1⟩
  · intro Λ ι α _ O x_s rs Cs gE hBeta
    have hInd_O := hBeta.1.1
    exact j6d_ex6_map hBeta.2 fun _ fκ_can _ _ _ _ hb0 =>
      j6d_ex6_map hb0 fun Q_FO Q_can h_FO_to h_FO_from _ _ hb1 =>
      j6d_ex6_map hb1 fun _ _ h_Qtheta h_QthetaInv h_beta h_betaInv hb2 =>
      j6d_beta_and_map hb2 fun hCan hFO_to_base hQt_base hBeta_eq ⟨A_FO, A_can, _, _, hCou1, hCou2, hCou3⟩ => by
        let _ := fκ_can
        have hInd_Qcan := j6d_canModel_ind hCan
        exact ⟨j6d_unpack_counit hi3 hh4a Λ O Q_FO h_FO_to h_FO_from x_s (fun _ => 0) Cs A_FO hCou1,
          j6d_unpack_counit hi3 hh4a Λ Q_FO Q_can h_Qtheta h_QthetaInv (fun _ => 0) (fun _ => 0) A_FO A_can hCou2,
          j6d_unpack_counit hi3 hh4a Λ O Q_can h_beta h_betaInv x_s (fun _ => 0) Cs A_can hCou3,
          fun {α' β'} _ _ {rs' rt'} c_comp c_dir Cs' Ct_comp Ct_dir hStd hCtEq hRcomp hRdir hEqComp hEqDir =>
            j6d_2iso_from_arrowEq hi3 hh4f hInd_O hInd_Qcan
              (by rw [hEqComp.1.1.self_of_nhds]; change h4HasLocalSkyModuleDataV1 Q_can (h_Qtheta.base (h_FO_to.base 0))
                  rw [hFO_to_base, id_eq, hQt_base.self_of_nhds]; exact j6d_localSkyModuleData_zero hInd_Qcan)
              Cs' Ct_comp Ct_dir hStd hCtEq hRcomp hRdir
              (j6d_arrowEq_of_comp hInd_O hInd_Qcan hBeta_eq hEqComp hEqDir)⟩
  · intro Λ ι α _ O_A x_s rs Cs g_read g_A hAlpha
    have hInd_OA := hAlpha.1.1
    rcases hAlpha.2.2.2 with ⟨η_A, hη, ha_ex⟩
    exact ⟨η_A, hη,
      j6d_ex8_map ha_ex fun _ _ _ _ _ Q_read _ _ ha0 =>
      j6d_ex8_map ha0 fun _ fκ_gA _ _ _ Q_gA _ _ ha1 =>
      j6d_ex6_map ha1 fun h_beta h_betaInv h_CanEta h_CanEtaInv h_alpha h_alphaInv ha2 =>
      j6d_alpha_and_map ha2 fun hCan_gA hBeta_base hCanEta_base hAlpha_eq ⟨A_read, A_gA, _, _, hCou1, hCou2, hCou3⟩ => by
        let _ := fκ_gA
        have hInd_QgA := j6d_canModel_ind hCan_gA
        exact ⟨j6d_unpack_counit hi3 hh4a Λ O_A Q_read h_beta h_betaInv x_s (fun _ => 0) Cs A_read hCou1,
          j6d_unpack_counit hi3 hh4a Λ Q_read Q_gA h_CanEta h_CanEtaInv (fun _ => 0) (fun _ => 0) A_read A_gA hCou2,
          j6d_unpack_counit hi3 hh4a Λ O_A Q_gA h_alpha h_alphaInv x_s (fun _ => 0) Cs A_gA hCou3,
          fun {α' β'} _ _ {rs' rt'} c_comp c_dir Cs' Ct_comp Ct_dir hStd hCtEq hRcomp hRdir hEqComp hEqDir =>
            j6d_2iso_from_arrowEq hi3 hh4f hInd_OA hInd_QgA
              (by rw [hEqComp.1.1.self_of_nhds]; change h4HasLocalSkyModuleDataV1 Q_gA (h_CanEta.base (h_beta.base 0))
                  rw [hBeta_base.self_of_nhds, id_eq, hCanEta_base.self_of_nhds, hη.2.1]
                  exact j6d_localSkyModuleData_zero hInd_QgA)
              Cs' Ct_comp Ct_dir hStd hCtEq hRcomp hRdir
              (j6d_arrowEq_of_comp hInd_OA hInd_QgA hAlpha_eq hEqComp hEqDir)⟩⟩
  · intro Λ ι κ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp hInd₁ _ hNat
    exact j6d_ex7_map hNat.2.2.1 fun _ _ _ _ _ _ _ hn0 =>
      j6d_ex7_map hn0 fun _ _ fκ₂ _ _ _ Q_can₂ hn1 =>
      j6d_ex7_map hn1 fun _ _ _ _ _ _ _ hn2 => by
        let _ := fκ₂
        rcases j6d_proj_2_19 hn2 with ⟨hCan₂, hSqEq⟩
        have hInd_Q₂ := j6d_canModel_ind hCan₂
        refine ⟨hn2, j6d_localSkyModuleData_zero hInd_Q₂, ?_⟩
        intro α β _ _ rs rt c_top c_bot Cs Ct_top Ct_bot hLocTop hStd hCtEq hRtop hRbot hEqTop hEqBot
        have hCO₁ := j6d_op_calAff hInd₁; have hAQ₂ := (j6d_op_calAff hInd_Q₂).1.1
        have hArrowEq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine Q_can₂)
            (c_top.affHom, c_top.spin) (c_bot.affHom, c_bot.spin) :=
          ⟨j6d_calAff_germEq_trans hCO₁ hAQ₂ (j6d_calAff_germEq_trans hCO₁ hAQ₂ hEqTop.1 hSqEq.1)
            (j6d_calAff_germEq_symm hCO₁ hEqBot.1), hEqTop.2.trans hEqBot.2.symm⟩
        rcases j6d_2iso_from_arrowEq hi3 hh4f hInd₁ hInd_Q₂ hLocTop Cs Ct_top Ct_bot hStd hCtEq hRtop hRbot hArrowEq with
          ⟨P, hP, hEquiv, hRel1, hUniq, hRep⟩
        have htop_sp : c_top.spin = comp.spin := hEqTop.2
        have hbot_sp : c_bot.spin = comp.spin := hEqBot.2
        exact ⟨P, hP, hEquiv, htop_sp, hbot_sp,
          by simp [j3InducedLTMatrix, htop_sp], by simp [j3InducedLTMatrix, hbot_sp],
          hRel1, hUniq, hRep, fun _ hflip => j6d_central_spin_flip hi3 htop_sp hflip⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
