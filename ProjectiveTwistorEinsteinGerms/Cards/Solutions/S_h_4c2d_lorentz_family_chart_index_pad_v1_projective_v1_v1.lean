module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_pad_op_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1

/-!
# Proof of S3.4b1b (`S_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1_v1`)

Divisibility chart-index padding (`n₀ ∣ n`) for paired rooted real-structure family charts,
assembling `T_h_4c2d_lorentz_family_pad_op_aff_v1` (S3.4b1b1) and
`T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1` (S3.4b1b2).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Index Arithmetic, Padding, and Transport Lemmas -/

private def s34p_pi {n₀ n : ℕ} (hn₀ : 0 < n₀) (i : Fin n) : Fin n₀ := ⟨i.val % n₀, Nat.mod_lt _ hn₀⟩
private def s34p_i0 {n₀ n : ℕ} (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) : Fin n :=
  ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_dvd hn hdiv)⟩
private lemma s34p_pi_i0 {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) :
    s34p_pi hn₀ (s34p_i0 hn hdiv a) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

private lemma s34p_block_bound {n₀ n : ℕ} (hdiv : n₀ ∣ n)
    {b a : ℕ} (hb : b < n / n₀) (ha : a < n₀) : b * n₀ + a < n := by
  have h1 : (b + 1) * n₀ ≤ n / n₀ * n₀ := Nat.mul_le_mul_right n₀ (Nat.succ_le_of_lt hb)
  rw [Nat.add_mul, one_mul, Nat.div_mul_cancel hdiv] at h1
  omega

private def s34p_padIdx {n₀ n : ℕ} (hdiv : n₀ ∣ n) (a : Fin n₀) (b : Fin (n / n₀)) : Fin n :=
  ⟨b.val * n₀ + a.val, s34p_block_bound hdiv b.isLt a.isLt⟩

private lemma s34p_pi_padIdx {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (a : Fin n₀) (b : Fin (n / n₀)) :
    s34p_pi hn₀ (s34p_padIdx hdiv a b) = a := by
  apply Fin.ext
  change (b.val * n₀ + a.val) % n₀ = a.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]

private lemma s34p_div_lt {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (i : Fin n) : i.val / n₀ < n / n₀ :=
  (Nat.div_lt_iff_lt_mul hn₀).mpr (by rw [Nat.div_mul_cancel hdiv]; exact i.isLt)

private def s34p_padSwap {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (sw : Fin n₀ → Fin n₀) (i : Fin n) : Fin n :=
  ⟨(i.val / n₀) * n₀ + (sw (s34p_pi hn₀ i)).val, s34p_block_bound hdiv (s34p_div_lt hn₀ hdiv i) (sw _).isLt⟩

private lemma s34p_pi_padSwap {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (sw : Fin n₀ → Fin n₀) (i : Fin n) :
    s34p_pi hn₀ (s34p_padSwap hn₀ hdiv sw i) = sw (s34p_pi hn₀ i) := by
  apply Fin.ext
  change ((i.val / n₀) * n₀ + (sw (s34p_pi hn₀ i)).val) % n₀ = (sw _).val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (sw _).isLt]

private lemma s34p_padSwap_comp {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n)
    (sw1 sw2 : Fin n₀ → Fin n₀) (h : ∀ a, sw1 (sw2 a) = a) (i : Fin n) :
    s34p_padSwap hn₀ hdiv sw1 (s34p_padSwap hn₀ hdiv sw2 i) = i := by
  apply Fin.ext
  have hdiv2 : ((i.val / n₀) * n₀ + (sw2 (s34p_pi hn₀ i)).val) / n₀ = i.val / n₀ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₀, Nat.div_eq_of_lt (sw2 _).isLt, Nat.zero_add]
  change (((i.val / n₀) * n₀ + (sw2 (s34p_pi hn₀ i)).val) / n₀) * n₀ +
    (sw1 (s34p_pi hn₀ (s34p_padSwap hn₀ hdiv sw2 i))).val = i.val
  rw [hdiv2, s34p_pi_padSwap, h]
  have hdm := Nat.div_add_mod i.val n₀
  rw [Nat.mul_comm] at hdm
  exact hdm

private lemma s34p_padSwap_i0 {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (sw : Fin n₀ → Fin n₀) (a : Fin n₀) :
    s34p_padSwap hn₀ hdiv sw (s34p_i0 hn hdiv a) = s34p_i0 hn hdiv (sw a) := by
  apply Fin.ext
  change (a.val / n₀) * n₀ + (sw (s34p_pi hn₀ (s34p_i0 hn hdiv a))).val = (sw a).val
  rw [Nat.div_eq_of_lt a.isLt, Nat.zero_mul, Nat.zero_add, s34p_pi_i0 hn₀ hn hdiv a]

private lemma s34p_padIdx_zero {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) :
    s34p_padIdx hdiv a ⟨0, Nat.div_pos (Nat.le_of_dvd hn hdiv) hn₀⟩ = s34p_i0 hn hdiv a := by
  apply Fin.ext
  change 0 * n₀ + a.val = a.val
  rw [Nat.zero_mul, Nat.zero_add]

private lemma s34p_padIdx_eta {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (i : Fin n) :
    s34p_padIdx hdiv (s34p_pi hn₀ i) ⟨i.val / n₀, s34p_div_lt hn₀ hdiv i⟩ = i := by
  apply Fin.ext
  change (i.val / n₀) * n₀ + i.val % n₀ = i.val
  have hdm := Nat.div_add_mod i.val n₀
  rw [Nat.mul_comm] at hdm
  exact hdm

private def s34p_padTuple {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α)
    (O : IndependentOperatorTuple α₀) : IndependentOperatorTuple α where
  UOp := fun i => O.UOp (π i); OOp := fun i j => O.OOp (π i) (π j)
  O3Op := fun i j k => O.O3Op (π i) (π j) (π k); O4Op := fun i j k l => O.O4Op (π i) (π j) (π k) (π l)
  phiOp := fun i j => O.phiOp (π i) (π j); COp := fun i j k => O.COp (π i) (π j) (π k)
  UY := fun i => O.UY (π i); OY := fun i j => O.OY (π i) (π j); phiY := fun i j => O.phiY (π i) (π j)
  alphaY := fun i => O.alphaY (π i); cY := fun i j => O.cY (π i) (π j)
  u1Torsor := fun i j => O.u1Torsor (π i) (π j); u1Shift := fun i j => O.u1Shift (π i) (π j)
  Q := fun x a b z => (ι₀ (O.Q x a b z).1, (O.Q x a b z).2); tau := fun x a b z i => O.tau x a b z (π i)
  e0 := O.e0; beta0 := O.beta0; modPatch := fun i => O.modPatch (π i); modDom := fun x i => O.modDom x (π i)
  modAct := fun x i => O.modAct x (π i); tauMod := fun x i j => O.tauMod x (π i) (π j)
  rootTrans := fun i j => O.rootTrans (π i) (π j); rootSquareId := fun i j => O.rootSquareId (π i) (π j)
  baseCanonFactor := fun i j => O.baseCanonFactor (π i) (π j); totalCanonCocycle := fun i j => O.totalCanonCocycle (π i) (π j)
  coneLocSys := O.coneLocSys; coneFrame := O.coneFrame; skyFrame := fun x i => O.skyFrame x (π i)

private def s34p_padAff {α₀ α β₀ β : Type} (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α β where
  base := h.base; Vsrc := fun i => h.Vsrc (πα i); Vtgt := fun j => h.Vtgt (πβ j)
  f := fun p => (ι₀β (h.f (πα p.1, p.2)).1, (h.f (πα p.1, p.2)).2)
  fInv := fun q => (ι₀α (h.fInv (πβ q.1, q.2)).1, (h.fInv (πβ q.1, q.2)).2)
  unit := fun i j => h.unit (πα i) (πβ j); shift := fun i j => h.shift (πα i) (πβ j)

private def s34p_padComp {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α)
    (comp : OpPhysicalComparison α₀ α₀) : OpPhysicalComparison α α where
  affHom := s34p_padAff π ι₀ π ι₀ comp.affHom; spin := comp.spin
  kOp := fun i j => comp.kOp (π i) (π j); TOp := fun i₁ i₂ j₁ j₂ => comp.TOp (π i₁) (π i₂) (π j₁) (π j₂)
  FMod := fun i j => comp.FMod (π i) (π j)

/-! Down tuples: original chart data, padded sky family pushed forward by `π`. -/

private def s34p_ol {α₀ α : Type} (ι₀ : α₀ → α) (O : IndependentOperatorTuple α₀) :
    MPt → Bool → Bool → ℂ × ℂ → α × P9Pt :=
  fun x a b z => (ι₀ (O.Q x a b z).1, (O.Q x a b z).2)

private def s34p_dn {α₀ α : Type} (π : α → α₀) (O : IndependentOperatorTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × P9Pt) : IndependentOperatorTuple α₀ where
  UOp := O.UOp; OOp := O.OOp; O3Op := O.O3Op; O4Op := O.O4Op; phiOp := O.phiOp; COp := O.COp
  UY := O.UY; OY := O.OY; phiY := O.phiY; alphaY := O.alphaY; cY := O.cY
  u1Torsor := O.u1Torsor; u1Shift := O.u1Shift
  Q := fun x a b z => (π (Q' x a b z).1, (Q' x a b z).2); tau := O.tau
  e0 := O.e0; beta0 := O.beta0; modPatch := O.modPatch; modDom := O.modDom
  modAct := O.modAct; tauMod := O.tauMod; rootTrans := O.rootTrans; rootSquareId := O.rootSquareId
  baseCanonFactor := O.baseCanonFactor; totalCanonCocycle := O.totalCanonCocycle
  coneLocSys := O.coneLocSys; coneFrame := O.coneFrame; skyFrame := O.skyFrame

private def s34p_dnH {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀) (Lα : α₀ → α) (Lβ : β₀ → β)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α₀ β₀ where
  base := h.base; Vsrc := h.Vsrc; Vtgt := h.Vtgt
  f := fun p => (πβ (Lβ (h.f p).1), (h.f p).2)
  fInv := fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)
  unit := h.unit; shift := h.shift

private def s34p_dnHi {α₀ α β₀ : Type} (πα : α → α₀) (Lα : α₀ → α)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α₀ β₀ where
  base := h.base; Vsrc := h.Vsrc; Vtgt := h.Vtgt; f := h.f
  fInv := fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)
  unit := h.unit; shift := h.shift

private lemma s34p_dn_ol {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) : s34p_dn π O (s34p_ol ι₀ O) = O := by
  have hQ : (fun x a b z => (π (s34p_ol ι₀ O x a b z).1, (s34p_ol ι₀ O x a b z).2)) = O.Q :=
    funext fun x => funext fun a => funext fun b => funext fun z =>
      Prod.ext (hsec (O.Q x a b z).1) rfl
  exact congrArg (fun Q => IndependentOperatorTuple.mk O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    O.UY O.OY O.phiY O.alphaY O.cY O.u1Torsor O.u1Shift Q O.tau O.e0 O.beta0 O.modPatch O.modDom
    O.modAct O.tauMod O.rootTrans O.rootSquareId O.baseCanonFactor O.totalCanonCocycle
    O.coneLocSys O.coneFrame O.skyFrame) hQ

private lemma s34p_dnH_eq {α₀ α β₀ β : Type} {πα : α → α₀} {πβ : β → β₀} {Lα : α₀ → α}
    {Lβ : β₀ → β} (hα : ∀ a, πα (Lα a) = a) (hβ : ∀ b, πβ (Lβ b) = b)
    (h : CalibratedAffineHom α₀ β₀) : s34p_dnH πα πβ Lα Lβ h = h := by
  have hf : (fun p => (πβ (Lβ (h.f p).1), (h.f p).2)) = h.f :=
    funext fun p => Prod.ext (hβ (h.f p).1) rfl
  have hg : (fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)) = h.fInv :=
    funext fun q => Prod.ext (hα (h.fInv q).1) rfl
  exact congrArg₂ (fun f g => CalibratedAffineHom.mk h.base h.Vsrc h.Vtgt f g h.unit h.shift) hf hg

private lemma s34p_dnHi_eq {α₀ α β₀ : Type} {πα : α → α₀} {Lα : α₀ → α}
    (hα : ∀ a, πα (Lα a) = a) (h : CalibratedAffineHom α₀ β₀) : s34p_dnHi πα Lα h = h := by
  have hg : (fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)) = h.fInv :=
    funext fun q => Prod.ext (hα (h.fInv q).1) rfl
  exact congrArg (fun g => CalibratedAffineHom.mk h.base h.Vsrc h.Vtgt h.f g h.unit h.shift) hg

private lemma s34p_padPatch {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (a : α₀) : (s34p_padTuple π ι₀ O).modPatch (ι₀ a) = O.modPatch a :=
  congrArg O.modPatch (hsec a)

/-! Transfer of atlas data. -/

private lemma s34p_atlasInChart_Q {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : α) :
    AtlasInChart (s34p_padTuple π ι₀ O).OY ((s34p_padTuple π ι₀ O).Q x a b z) i ↔ AtlasInChart O.OY (O.Q x a b z) (π i) := by
  change (O.Q x a b z).2 ∈ O.OY (π (ι₀ (O.Q x a b z).1)) (π i) ↔ _; rw [hsec]; rfl

private lemma s34p_atlasCoord_Q {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : α) :
    atlasCoord (s34p_padTuple π ι₀ O).phiY ((s34p_padTuple π ι₀ O).Q x a b z) i = atlasCoord O.phiY (O.Q x a b z) (π i) := by
  change O.phiY (π (ι₀ (O.Q x a b z).1)) (π i) (O.Q x a b z).2 = _; rw [hsec]; rfl

private lemma s34p_atlasMapsTo_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    {O1 : α₀ → α₀ → Set P9Pt} {φ1 : α₀ → α₀ → P9Pt → P9Pt} {O2 : β₀ → β₀ → Set P9Pt} {φ2 : β₀ → β₀ → P9Pt → P9Pt}
    {V : α₀ → Set P9Pt} {f : α₀ × P9Pt → β₀ × P9Pt} (p : α × P9Pt) (q : β × P9Pt) :
    AtlasMapsTo (fun i j => O1 (πα i) (πα j)) (fun i j => φ1 (πα i) (πα j))
      (fun i j => O2 (πβ i) (πβ j)) (fun i j => φ2 (πβ i) (πβ j))
      (fun i => V (πα i)) (fun x => (ι₀β (f (πα x.1, x.2)).1, (f (πα x.1, x.2)).2)) p q ↔
    AtlasMapsTo O1 φ1 O2 φ2 V f (πα p.1, p.2) (πβ q.1, q.2) := by
  constructor
  · rintro ⟨p₀, hs, hv, h2⟩; refine ⟨(πα p₀.1, p₀.2), hs, hv, ?_⟩
    change (f (πα p₀.1, p₀.2)).2 ∈ O2 (πβ (ι₀β _)) (πβ q.1) ∧ φ2 (πβ (ι₀β _)) (πβ q.1) _ = q.2 at h2; rwa [hβ] at h2
  · rintro ⟨p₀, hs, hv, h2⟩; refine ⟨(ι₀α p₀.1, p₀.2), ?_, ?_, ?_⟩
    · change p.2 ∈ O1 (πα p.1) (πα (ι₀α p₀.1)) ∧ φ1 (πα p.1) (πα (ι₀α p₀.1)) p.2 = p₀.2; rw [hα]; exact hs
    · change p₀.2 ∈ V (πα (ι₀α p₀.1)); rw [hα]; exact hv
    · have e : (πα (ι₀α p₀.1), p₀.2) = p₀ := Prod.ext (hα _) rfl
      show (f (πα (ι₀α p₀.1), p₀.2)).2 ∈ O2 (πβ (ι₀β (f (πα (ι₀α p₀.1), p₀.2)).1)) (πβ q.1) ∧
        φ2 (πβ (ι₀β (f (πα (ι₀α p₀.1), p₀.2)).1)) (πβ q.1) (f (πα (ι₀α p₀.1), p₀.2)).2 = q.2
      rw [e, hβ]
      exact h2

private lemma s34p_mapsToPt {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : α₀ → α₀ → Set P9Pt) (φ1 : α₀ → α₀ → P9Pt → P9Pt) (O2 : β₀ → β₀ → Set P9Pt)
    (φ2 : β₀ → β₀ → P9Pt → P9Pt) (V : α₀ → Set P9Pt) (f : α₀ × P9Pt → β₀ × P9Pt)
    (A : α₀) (y : P9Pt) (B : β₀) (y' : P9Pt) :
    AtlasMapsTo (fun i j => O1 (πα i) (πα j)) (fun i j => φ1 (πα i) (πα j))
      (fun i j => O2 (πβ i) (πβ j)) (fun i j => φ2 (πβ i) (πβ j))
      (fun i => V (πα i)) (fun x => (ι₀β (f (πα x.1, x.2)).1, (f (πα x.1, x.2)).2)) (ι₀α A, y) (ι₀β B, y') ↔
    AtlasMapsTo O1 φ1 O2 φ2 V f (A, y) (B, y') :=
  (s34p_atlasMapsTo_iff hα hβ (ι₀α A, y) (ι₀β B, y')).trans
    (by show AtlasMapsTo O1 φ1 O2 φ2 V f (πα (ι₀α A), y) (πβ (ι₀β B), y') ↔ _; rw [hα, hβ])

private lemma s34p_mapsToQQ {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (a b : Bool) (z : ℂ × ℂ) (x' : MPt) (a' b' : Bool) (z' : ℂ × ℂ) :
    AtlasMapsTo (s34p_padTuple πα ι₀α O1).OY (s34p_padTuple πα ι₀α O1).phiY
      (s34p_padTuple πβ ι₀β O2).OY (s34p_padTuple πβ ι₀β O2).phiY
      (s34p_padAff πα ι₀α πβ ι₀β h).Vsrc (s34p_padAff πα ι₀α πβ ι₀β h).f
      ((s34p_padTuple πα ι₀α O1).Q x a b z) ((s34p_padTuple πβ ι₀β O2).Q x' a' b' z') ↔
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q x a b z) (O2.Q x' a' b' z') :=
  s34p_mapsToPt hα hβ O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q x a b z).1 (O1.Q x a b z).2
    (O2.Q x' a' b' z').1 (O2.Q x' a' b' z').2

private lemma s34p_opCompPhaseMap_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompPhaseMap (s34p_padTuple πα ι₀α O1) (s34p_padAff πα ι₀α πβ ι₀β h) i j = opCompPhaseMap O1 h (πα i) (πβ j) := by
  show opCompPhaseMap O1 (s34p_dnHi πα ι₀α h) (πα i) (πβ j) = _
  rw [s34p_dnHi_eq hα]

private lemma s34p_opCompDtgt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompDtgt (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j =
      opCompDtgt O1 O2 h (πα i) (πβ j) := by
  show opCompDtgt O1 O2 (s34p_dnHi πα ι₀α h) (πα i) (πβ j) = _
  rw [s34p_dnHi_eq hα]

private lemma s34p_opCompDov_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompDov (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompDov O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) := by
  show opCompDov O1 O2 (s34p_dnHi πα ι₀α h) (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) = _
  rw [s34p_dnHi_eq hα]

private lemma s34p_opCompD3_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β) :
    opCompD3 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i₁ i₂ i₃ j₁ j₂ j₃ =
      opCompD3 O1 O2 h (πα i₁) (πα i₂) (πα i₃) (πβ j₁) (πβ j₂) (πβ j₃) := by
  show opCompD3 O1 O2 (s34p_dnHi πα ι₀α h) (πα i₁) (πα i₂) (πα i₃) (πβ j₁) (πβ j₂) (πβ j₃) = _
  rw [s34p_dnHi_eq hα]

private lemma s34p_opModDomLiftsInto_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) :
    OpModDomLiftsInto (s34p_padTuple π ι₀ O) x i U W ↔ OpModDomLiftsInto O x (π i) U W := by
  show OpModDomLiftsInto (s34p_dn π O (s34p_ol ι₀ O)) x (π i) U W ↔ _
  rw [s34p_dn_ol hsec O]

private lemma s34p_opModDomOv_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) :
    opModDomOv (s34p_padTuple π ι₀ O) x i j = opModDomOv O x (π i) (π j) := by
  show opModDomOv (s34p_dn π O (s34p_ol ι₀ O)) x (π i) (π j) = _
  rw [s34p_dn_ol hsec O]

private lemma s34p_ovPair_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) (W1 W2 : Set ((ℂ × ℂ) × ℂ)) :
    OpModOvPair (s34p_padTuple π ι₀ O) x i j W1 W2 ↔ OpModOvPair O x (π i) (π j) W1 W2 := by
  show OpModOvPair (s34p_dn π O (s34p_ol ι₀ O)) x (π i) (π j) W1 W2 ↔ _
  rw [s34p_dn_ol hsec O]

private lemma s34p_opCompModDtgt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDtgt (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDtgt O1 O2 h (πα i) (πβ j) := by
  show opCompModDtgt (s34p_dn πα O1 (s34p_ol ι₀α O1)) (s34p_dn πβ O2 (s34p_ol ι₀β O2))
    (s34p_dnH πα πβ ι₀α ι₀β h) (πα i) (πβ j) = _
  rw [s34p_dn_ol hα O1, s34p_dn_ol hβ O2, s34p_dnH_eq hα hβ h]

private lemma s34p_opCompModDsrc_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDsrc (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDsrc O1 O2 h (πα i) (πβ j) := by
  show opCompModDsrc (s34p_dn πα O1 (s34p_ol ι₀α O1)) (s34p_dn πβ O2 (s34p_ol ι₀β O2))
    (s34p_dnH πα πβ ι₀α ι₀β h) (πα i) (πβ j) = _
  rw [s34p_dn_ol hα O1, s34p_dn_ol hβ O2, s34p_dnH_eq hα hβ h]

private lemma s34p_opCompModDov_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompModDov (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompModDov O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) := by
  show opCompModDov (s34p_dn πα O1 (s34p_ol ι₀α O1)) (s34p_dn πβ O2 (s34p_ol ι₀β O2))
    (s34p_dnH πα πβ ι₀α ι₀β h) (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) = _
  rw [s34p_dn_ol hα O1, s34p_dn_ol hβ O2, s34p_dnH_eq hα hβ h]

private lemma s34p_opCompModDsrcV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDsrcV2 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDsrcV2 O1 O2 h (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34p_opCompModDsrc_eq hα hβ O1 O2 h i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34p_opCompModDtgt_eq hα hβ O1 O2 h i j) _)
      (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))

private lemma s34p_opCompModDtgtV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDtgtV2 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDtgtV2 O1 O2 h (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34p_opCompModDtgt_eq hα hβ O1 O2 h i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34p_opCompModDsrc_eq hα hβ O1 O2 h i j) _)
      (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))

private lemma s34p_opCompModDovV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompModDovV2 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompModDovV2 O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34p_opCompModDov_eq hα hβ O1 O2 h i₁ i₂ j₁ j₂) pt)
    (and_congr (Set.ext_iff.mp (s34p_opCompModDtgtV2_eq hα hβ O1 O2 h i₁ j₁) pt)
      (Set.ext_iff.mp (s34p_opCompModDtgtV2_eq hα hβ O1 O2 h i₂ j₂) _))

private lemma s34p_opCompModPair_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i : α) (j : β) (Ws Wt : Set ((ℂ × ℂ) × ℂ)) :
    OpCompModPair (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j Ws Wt ↔
      OpCompModPair O1 O2 h (πα i) (πβ j) Ws Wt :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (by rw [s34p_opCompModDsrcV2_eq hα hβ O1 O2 h i j]) (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (by rw [s34p_opCompModDtgtV2_eq hα hβ O1 O2 h i j])
      (forall₂_congr fun _ _ => exists_congr fun _ => and_congr Iff.rfl
        (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _)))))))

private lemma s34p_opCompModBiPair_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i : α) (j : β) (Ws Wt : Set ((ℂ × ℂ) × ℂ)) :
    OpCompModBiPair (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) i j Ws Wt ↔
      OpCompModBiPair O1 O2 h (πα i) (πβ j) Ws Wt :=
  and_congr (s34p_opCompModPair_iff hα hβ O1 O2 h i j Ws Wt)
    (forall₂_congr fun _ _ => exists_congr fun _ => and_congr Iff.rfl
      (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))

private lemma s34p_opRealDsq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (J : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opRealDsqV2 (s34p_padTuple π ι₀ O) (s34p_padAff π ι₀ π ι₀ J) sw j = opRealDsqV2 O J sw₀ (π j) := by
  have e1 : opRealDsqV2 (s34p_padTuple π ι₀ O) (s34p_padAff π ι₀ π ι₀ J) sw j =
      opRealDsqV2 O (s34p_dnHi π ι₀ J) (fun _ => π (sw j)) (π j) := rfl
  have e2 : opRealDsqV2 O J sw₀ (π j) = opRealDsqV2 O J (fun _ => sw₀ (π j)) (π j) := rfl
  rw [e1, e2, s34p_dnHi_eq hsec J, hsw]

private lemma s34p_opRealDmodSq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (J : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opRealDmodSqV2 (s34p_padTuple π ι₀ O) (s34p_padAff π ι₀ π ι₀ J) sw j = opRealDmodSqV2 O J sw₀ (π j) :=
  Set.ext fun pt => and_congr
    ((Set.ext_iff.mp (s34p_opCompModDtgtV2_eq hsec hsec (conjOpTuple O) O (conjCalibratedAffineHom J) (sw j) j) pt).trans
      (by rw [hsw]))
    (and_congr (s34p_atlasInChart_Q hsec O 0 _ _ _ j)
      (and_congr
        ((Set.ext_iff.mp (s34p_opCompModDsrcV2_eq hsec hsec (conjOpTuple O) O (conjCalibratedAffineHom J) j (sw j)) _).trans
          (by rw [hsw]))
        ((Set.ext_iff.mp (s34p_opRealDsq_eq hsec O J hsw j) _).trans
          (Iff.of_eq (congrArg (fun w => f1ContactToPhase w pt.2 ∈ opRealDsqV2 O J sw₀ (π j))
            (s34p_atlasCoord_Q hsec O 0 _ _ pt.1 j))))))

private lemma s34p_h4ModSrcPhaseAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModSrcPhaseAtV1 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModSrcPhaseAtV1 O1 O2 h x (πα i) (πβ j) := by
  show h4ModSrcPhaseAtV1 (s34p_dn πα O1 (s34p_ol ι₀α O1)) (s34p_dn πβ O2 (s34p_ol ι₀β O2))
    (s34p_dnH πα πβ ι₀α ι₀β h) x (πα i) (πβ j) = _
  rw [s34p_dn_ol hα O1, s34p_dn_ol hβ O2, s34p_dnH_eq hα hβ h]

private lemma s34p_h4ModTgtPhaseAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModTgtPhaseAtV1 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModTgtPhaseAtV1 O1 O2 h x (πα i) (πβ j) := by
  show h4ModTgtPhaseAtV1 (s34p_dn πα O1 (s34p_ol ι₀α O1)) (s34p_dn πβ O2 (s34p_ol ι₀β O2))
    (s34p_dnH πα πβ ι₀α ι₀β h) x (πα i) (πβ j) = _
  rw [s34p_dn_ol hα O1, s34p_dn_ol hβ O2, s34p_dnH_eq hα hβ h]

private lemma s34p_h4ModSrcAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModSrcAtV1 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModSrcAtV1 O1 O2 h x (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34p_h4ModSrcPhaseAt_eq hα hβ O1 O2 h x i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34p_h4ModTgtPhaseAt_eq hα hβ O1 O2 h x i j) _)
      (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))

private lemma s34p_h4ModTgtAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModTgtAtV1 (s34p_padTuple πα ι₀α O1) (s34p_padTuple πβ ι₀β O2) (s34p_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModTgtAtV1 O1 O2 h x (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34p_h4ModTgtPhaseAt_eq hα hβ O1 O2 h x i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34p_h4ModSrcPhaseAt_eq hα hβ O1 O2 h x i j) _)
      (s34p_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))

private lemma s34p_chosenStraight_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) (q0 : ℂ × ℂ) (V : Set H3ModQ) (rZ rTh : ℝ)
    (phi_st : F1PhasePt → F1PhasePt) (str : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec) :
    H1ChosenStraighteningV1 (s34p_padTuple π ι₀ O) x i q0 V rZ rTh phi_st str iso isoInv ↔
      H1ChosenStraighteningV1 O x (π i) q0 V rZ rTh phi_st str iso isoInv := by
  show H1ChosenStraighteningV1 (s34p_dn π O (s34p_ol ι₀ O)) x (π i) q0 V rZ rTh phi_st str iso isoInv ↔ _
  rw [s34p_dn_ol hsec O]


private lemma s34p_pi_surj {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n) :
    Function.Surjective (s34p_pi hn₀ (n := n)) :=
  fun a => ⟨s34p_i0 hn hdiv a, s34p_pi_i0 hn₀ hn hdiv a⟩

private lemma s34p_conjPad {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) :
    conjOpTuple (s34p_padTuple π ι₀ O) = s34p_padTuple π ι₀ (conjOpTuple O) := rfl

private lemma s34p_conjPadAff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (h : CalibratedAffineHom α₀ β₀) :
    conjCalibratedAffineHom (s34p_padAff πα ι₀α πβ ι₀β h) = s34p_padAff πα ι₀α πβ ι₀β (conjCalibratedAffineHom h) := rfl

private lemma s34p_germEq_congr {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h1 h2 h3 : CalibratedAffineHom ι κ} (H : CalibratedAffineComparisonGermEq C1 C2 h1 h2)
    (eb : h2.base = h3.base) (eV : h2.Vsrc = h3.Vsrc) (ef : h2.f = h3.f) (eu : h2.unit = h3.unit)
    (es : h2.shift = h3.shift) : CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  unfold CalibratedAffineComparisonGermEq at H ⊢
  rw [← eb, ← eV, ← ef, ← eu, ← es]
  exact H

private lemma s34p_compPad_f {α₀ α β₀ β ι₂ : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (C2 : CalibratedAffineTuple ι₂) (h12 : CalibratedAffineHom α₀ ι₂) (h23 : CalibratedAffineHom ι₂ β₀) :
    (s34p_padAff πα ι₀α πβ ι₀β (h4CompAffHom C2 h12 h23)).f =
      (h4CompAffHom C2 (s34p_padAff πα ι₀α id id h12) (s34p_padAff id id πβ ι₀β h23)).f := by
  funext p
  exact @apply_dite _ _ (fun x : β₀ × (Fin 5 → ℂ) => (ι₀β x.1, x.2)) _ (Classical.propDecidable _) _ _

private lemma s34p_pt_phiY {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34p_padTuple π ι₀ O).phiY i j = O.phiY (π i) (π j) := rfl
private lemma s34p_pt_cY {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34p_padTuple π ι₀ O).cY i j = O.cY (π i) (π j) := rfl
private lemma s34p_pt_phiOp {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34p_padTuple π ι₀ O).phiOp i j = O.phiOp (π i) (π j) := rfl
private lemma s34p_pt_COp {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j k : α) :
    (s34p_padTuple π ι₀ O).COp i j k = O.COp (π i) (π j) (π k) := rfl
private lemma s34p_pt_modPatch {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i : α) :
    (s34p_padTuple π ι₀ O).modPatch i = O.modPatch (π i) := rfl
private lemma s34p_pt_modAct {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) :
    (s34p_padTuple π ι₀ O).modAct x i = O.modAct x (π i) := rfl
private lemma s34p_pt_tauMod {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) :
    (s34p_padTuple π ι₀ O).tauMod x i j = O.tauMod x (π i) (π j) := rfl

private lemma s34p_opPairedRealDsq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α}
    (hsec : ∀ a, π (ι₀ a) = a) (O Obar : IndependentOperatorTuple α₀)
    (J Jbar : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opPairedRealDsqV1 (s34p_padTuple π ι₀ O) (s34p_padTuple π ι₀ Obar)
      (s34p_padAff π ι₀ π ι₀ J) (s34p_padAff π ι₀ π ι₀ Jbar) sw j =
    opPairedRealDsqV1 O Obar J Jbar sw₀ (π j) := by
  ext q
  simp only [opPairedRealDsqV1, s34p_conjPad, s34p_conjPadAff,
    s34p_opCompDtgt_eq hsec, s34p_opCompPhaseMap_eq hsec, hsw]

private lemma s34p_opPairedRealDmodSq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α}
    (hsec : ∀ a, π (ι₀ a) = a) (O Obar : IndependentOperatorTuple α₀)
    (J Jbar : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opPairedRealDmodSqV1 (s34p_padTuple π ι₀ O) (s34p_padTuple π ι₀ Obar)
      (s34p_padAff π ι₀ π ι₀ J) (s34p_padAff π ι₀ π ι₀ Jbar) sw j =
    opPairedRealDmodSqV1 O Obar J Jbar sw₀ (π j) :=
  Set.ext fun pt => and_congr
    ((Set.ext_iff.mp (s34p_opCompModDtgtV2_eq hsec hsec (conjOpTuple Obar) O (conjCalibratedAffineHom Jbar) (sw j) j) pt).trans
      (by rw [hsw]))
    (and_congr (s34p_atlasInChart_Q hsec O 0 _ _ _ j)
      (and_congr
        ((Set.ext_iff.mp (s34p_opCompModDsrcV2_eq hsec hsec (conjOpTuple O) Obar (conjCalibratedAffineHom J) j (sw j)) _).trans
          (by rw [hsw]))
        ((Set.ext_iff.mp (s34p_opPairedRealDsq_eq hsec O Obar J Jbar hsw j) _).trans
          (Iff.of_eq (congrArg (fun w => f1ContactToPhase w pt.2 ∈ opPairedRealDsqV1 O Obar J Jbar sw₀ (π j))
            (s34p_atlasCoord_Q hsec O 0 _ _ pt.1 j))))))

private lemma s34p_pad_oneSide
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1)
    (hRoot : T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1)
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (ref refBar : Fin n₀ → ι) (chartSwap chartSwapBar : Fin n₀ → Fin n₀)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₀))
    (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₀))
    (h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) ι)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) (Fin n₀))
    (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n₀ → Set F1PhasePt)
    (U_ov : Fin n₀ → Fin n₀ → Set F1PhasePt)
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n₀ → Fin n₀ → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₀) (Fin n₀))
    (V_mod V_mod_bar V_mid V_mid_bar V_sq : Fin n₀ → Set H3ModQ)
    (q0 : Fin n₀ → ℂ × ℂ) (rZ rTh : ℝ)
    (phi_st : H1PassiveParameterV1 k → Fin n₀ → F1PhasePt → F1PhasePt)
    (straight : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
    (iso isoInv isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
    (hCh : IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n₀ ref refBar chartSwap chartSwapBar
      R R_bar h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
      V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar
      τ_J τ_J_bar) :
    let π := s34p_pi hn₀ (n := n)
    let ι₀ := s34p_i0 hn hdiv
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n
      (fun i => ref (π i)) (fun i => refBar (π i))
      (s34p_padSwap hn₀ hdiv chartSwap) (s34p_padSwap hn₀ hdiv chartSwapBar)
      (fun p => s34p_padTuple π ι₀ (R p)) (fun p => s34p_padTuple π ι₀ (R_bar p))
      (fun p => s34p_padAff id id π ι₀ (h_to p)) (fun p => s34p_padAff id id π ι₀ (h_to_bar p))
      (fun p => s34p_padAff π ι₀ id id (h_from p)) J_aff_orig J_aff_orig_bar
      (fun p => s34p_padAff π ι₀ π ι₀ (J_aff p)) (fun p => s34p_padAff π ι₀ π ι₀ (J_aff_bar p))
      (fun i => U_tgt (π i)) (fun i => U_tgt_bar (π i))
      (fun i => U_sq (π i)) (fun i => U_sq_bar (π i))
      (fun i j => U_ov (π i) (π j))
      (fun p i => JOp p (π i)) (fun p i => JOp_bar p (π i))
      (fun p i j => TOp p (π i) (π j))
      (fun p i => ZOp p (π i)) (fun p i => ZOp_bar p (π i))
      (fun p i => jMod p (π i)) (fun p i => jMod_bar p (π i))
      (fun p => s34p_padComp π ι₀ (comp p))
      (fun i => V_mod (π i)) (fun i => V_mod_bar (π i))
      (fun i => V_mid (π i)) (fun i => V_mid_bar (π i)) (fun i => V_sq (π i))
      (fun i => q0 (π i)) rZ rTh
      (fun p i => phi_st p (π i)) (fun p i => straight p (π i))
      (fun p i => iso p (π i)) (fun p i => isoInv p (π i)) (fun p i => isoInv_bar p (π i))
      (fun p i => τ_J p (π i)) (fun p i => τ_J_bar p (π i)) := by
  let π := s34p_pi hn₀ (n := n)
  let ι₀ := s34p_i0 hn hdiv
  have hsec := s34p_pi_i0 hn₀ hn hdiv
  have hsw := s34p_pi_padSwap hn₀ hdiv chartSwap (n := n)
  have hswb := s34p_pi_padSwap hn₀ hdiv chartSwapBar (n := n)
  rcases hCh with ⟨hΩo, hΩsub, hΩbar, hSwInv, hPairAff, hrZ, hrTh, h0,
    h1_tgt, h1_sq, h1_cov, h1_ov, h1_ovCov, h2_J, h2_Z, h2_T, h3,
    h4_st, h4_cov, h4_tau, h4_mod, h5⟩
  refine ⟨hΩo, hΩsub, hΩbar,
    fun i => ⟨s34p_padSwap_comp hn₀ hdiv chartSwap chartSwapBar (fun a => (hSwInv a).1) i,
      s34p_padSwap_comp hn₀ hdiv chartSwapBar chartSwap (fun a => (hSwInv a).2) i⟩,
    hPairAff, hrZ, hrTh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) Pointwise operator objects, refinements, comparisons, and germ equivalences
    intro p hp
    have hp0 := h0 p hp
    have hOp := F.base.fibre p (F.param_subset (hΩsub hp))
    have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hConO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hTO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
    have hAR := hp0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hConR := hp0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hTR := hp0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
    have hCovR := hp0.1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    have hR_p := hPad.1 π ι₀ hsec (L p.1 p.2) (R p) hp0.1
    have hAR_p := hR_p.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hConR_p := hR_p.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hTR_p := hR_p.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
    refine ⟨hR_p, hPad.1 π ι₀ hsec (L p.1 p.2) (conjOpTuple (R_bar (h4ConjParamV1 p))) hp0.2.1,
      hPad.2.2.1 π ι₀ hsec (O p.1 p.2) (R p) ref hp0.2.2.1,
      hPad.2.2.1 π ι₀ hsec (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (R_bar (h4ConjParamV1 p)) refBar hp0.2.2.2.1,
      hp0.2.2.2.2.1, hp0.2.2.2.2.2.1,
      hPad.2.2.2.1 id id π ι₀ (fun _ => rfl) hsec (O p.1 p.2) (R p) (h_to p) hp0.2.2.2.2.2.2.1,
      hPad.2.2.2.1 π ι₀ id id hsec (fun _ => rfl) (R p) (O p.1 p.2) (h_from p) hp0.2.2.2.2.2.2.2.1,
      hPad.2.2.2.2.2.2.2.2.2 _ _ _ _ _ hAO hConO hTO
        (hPad.2.2.2.2.2.2.2.1 id id π ι₀ id id (fun _ => rfl) hsec (fun _ => rfl)
          (O p.1 p.2) (R p) (O p.1 p.2) (h_to p) (h_from p) hAR hAO hConO hTO
          hp0.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.1)
        hp0.2.2.2.2.2.2.2.2.1,
      hPad.2.2.2.2.2.2.2.2.2 _ _ _ _ _ hAR_p hConR_p hTR_p
        (hPad.2.2.2.2.2.2.2.2.2 _ _ _ _ _ hAR_p hConR_p hTR_p
          (hPad.2.2.2.2.2.2.2.1 π ι₀ id id π ι₀ hsec (fun _ => rfl) hsec
            (R p) (O p.1 p.2) (R p) (h_from p) (h_to p) hAO hAR hConR hTR
            hp0.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.1)
          (hPad.2.2.2.2.2.2.1 π ι₀ π ι₀ hsec hsec (R p) (R p) _ _ hp0.2.2.2.2.2.2.2.2.2.1))
        (hPad.2.2.2.2.2.2.2.2.1 π ι₀ hsec (R p) hAR hConR hTR hCovR),
      hPad.2.2.2.1 π ι₀ π ι₀ hsec hsec (R p) (conjOpTuple (R_bar (h4ConjParamV1 p))) (J_aff p) hp0.2.2.2.2.2.2.2.2.2.2.1,
      hPad.2.2.2.1 π ι₀ π ι₀ hsec hsec (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p)
        (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) hp0.2.2.2.2.2.2.2.2.2.2.2.1,
      hp0.2.2.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by
        -- `h4CompAffHom` with unpadded middle `O_p` and `conj(O_pbar)` agrees on `base, Vsrc, unit, shift` by `rfl`; `f` via `apply_dite`
        refine s34p_germEq_congr (hPad.2.2.2.2.2.2.1 π ι₀ π ι₀ hsec hsec (R p) (conjOpTuple (R_bar (h4ConjParamV1 p)))
          (J_aff p) _ hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl rfl ?_ rfl rfl
        have H := s34p_compPad_f (πα := π) (ι₀α := ι₀) (πβ := π) (ι₀β := ι₀)
          (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)))
          (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) (h_from p) (J_aff_orig p))
          (conjCalibratedAffineHom (h_to_bar (h4ConjParamV1 p)))
        exact H⟩
  · -- (1a) U_tgt
    intro i; have h := h1_tgt (π i)
    exact ⟨h.1, h.2.1, h.2.2.1, fun p hp => by
      simp only [s34p_conjPad, s34p_conjPadAff, s34p_opCompDtgt_eq hsec, hsw]; exact h.2.2.2 p hp⟩
  · -- (1b) U_sq
    intro j; have h := h1_sq (π j)
    exact ⟨h.1, h.2.1, h.2.2.1, by simp only [hswb]; exact h.2.2.2.1,
      fun p hp => by simp only [s34p_opPairedRealDsq_eq hsec _ _ _ _ hswb]; exact h.2.2.2.2 p hp⟩
  · -- (1c) B1 sky-tube coverage
    intro p hp a b z t ht
    obtain ⟨j₀, hj₀, hsq, htgt, hmp⟩ := h1_cov p hp a b z t ht
    refine ⟨s34p_i0 hn hdiv j₀, (s34p_atlasInChart_Q hsec (R p) 0 a b z _).mpr (by rw [hsec]; exact hj₀), ?_, ?_, ?_⟩
    · simp only [s34p_atlasCoord_Q hsec, hsec]; exact hsq
    · simp only [s34p_atlasCoord_Q hsec, hswb, hsec]; exact htgt
    · simp only [s34p_conjPad, s34p_conjPadAff, s34p_atlasCoord_Q hsec, s34p_opCompPhaseMap_eq hsec, hswb, hsec]
      exact hmp
  · -- (1d) U_ov
    intro i₁ i₂; have h := h1_ov (π i₁) (π i₂)
    exact ⟨h.1, h.2.1, h.2.2.1, fun p hp => by
      simp only [s34p_conjPad, s34p_conjPadAff, s34p_opCompDov_eq hsec, hsw]; exact h.2.2.2 p hp⟩
  · -- (1e) U_ov coverage
    intro p hp a b z t ht i₁ i₂ h1 h2
    have h1' := (s34p_atlasInChart_Q hsec (R p) 0 a b z _).mp h1
    have h2' := (s34p_atlasInChart_Q hsec (R p) 0 a b z _).mp h2
    rw [hsw] at h1' h2'
    simp only [s34p_atlasCoord_Q hsec, s34p_pt_phiY, s34p_pt_cY, hsw]
    exact h1_ovCov p hp a b z t ht (π i₁) (π i₂) h1' h2'
  · -- (2a) JOp analyticity
    intro i; have h := h2_J (π i)
    exact ⟨h.1, fun Vs Vt m P h1 h2 h3 h4 h5 h6 hMp =>
      h.2 Vs Vt m P h1 h2 h3 h4 h5 h6 (fun p hp => by
        simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompPhaseMap_eq hsec, hsw] using hMp p hp)⟩
  · -- (2b) ZOp analyticity
    intro j; simpa only [hswb] using h2_Z (π j)
  · -- (2c) TOp analyticity
    intro i₁ i₂; exact h2_T (π i₁) (π i₂)
  · -- (3) Paired complex operator equations
    intro p hp
    have h3p := h3 p hp
    refine ⟨fun i => by
        simp only [s34p_conjPad, s34p_conjPadAff, s34p_opCompDtgt_eq hsec, s34p_opCompPhaseMap_eq hsec,
          s34p_opPairedRealDsq_eq hsec _ _ _ _ hswb, hsw]
        exact h3p.1 (π i),
      fun j => by
        simp only [s34p_opPairedRealDsq_eq hsec _ _ _ _ hswb, hswb]; exact h3p.2.1 (π j),
      fun i₁ i₂ => by
        simp only [s34p_conjPad, s34p_conjPadAff, s34p_opCompDov_eq hsec, s34p_opCompPhaseMap_eq hsec,
          s34p_pt_phiY, s34p_pt_cY, s34p_pt_phiOp, hsw]
        exact h3p.2.2.1 (π i₁) (π i₂),
      fun i₁ i₂ i₃ => by
        simp only [s34p_conjPad, s34p_conjPadAff, s34p_opCompD3_eq hsec, s34p_pt_phiOp, s34p_pt_COp, hsw]
        exact h3p.2.2.2 (π i₁) (π i₂) (π i₃)⟩
  · -- (4a) Straightening & module square
    intro j; have h := h4_st (π j)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      fun p hp => ⟨(s34p_chosenStraight_iff hsec (R p) 0 j _ _ _ _ _ _ _ _).mpr (h.2.2.2.2.2.2.2.2.1 p hp).1,
        by simp only [s34p_opPairedRealDmodSq_eq hsec _ _ _ _ hswb]; exact (h.2.2.2.2.2.2.2.2.1 p hp).2⟩,
      by simpa only [hswb] using h.2.2.2.2.2.2.2.2.2⟩
  · -- (4b) Sky coverage of V_sq
    intro p hp a b z
    obtain ⟨j₀, q, hP, hq⟩ := h4_cov p hp a b z
    exact ⟨s34p_i0 hn hdiv j₀, q, by simp only [s34p_pt_modPatch, hsec]; exact hP, by simp only [hsec]; exact hq⟩
  · -- (4c) Acyclic τ_J
    intro i; simpa only [hsw] using h4_tau (π i)
  · -- (4d) Intrinsic framed module equations
    intro p hp
    have h4p := h4_mod p hp
    refine ⟨fun i =>
      ⟨fun Ws Wt hP => (h4p.1 (π i)).1 Ws Wt
          (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompModPair_iff hsec hsec, hsw] using hP),
       fun Us Ut Ws Wt hP hL1 hL2 hU hMp => by
         have H := (h4p.1 (π i)).2 Us Ut Ws Wt
           (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompModPair_iff hsec hsec, hsw] using hP)
           ((s34p_opModDomLiftsInto_iff hsec (conjOpTuple (R_bar (h4ConjParamV1 p))) 0 i Us Ws).mp hL1)
           (by simpa only [s34p_opModDomLiftsInto_iff hsec, hsw] using hL2)
           (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompDtgt_eq hsec, hsw] using hU)
           (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompPhaseMap_eq hsec, hsw] using hMp)
         simp only [s34p_pt_modAct, hsw]; exact H⟩,
      fun j Wsq hWsq hSub => by
        have H := h4p.2.1 (π j) Wsq hWsq (by simpa only [s34p_opPairedRealDmodSq_eq hsec _ _ _ _ hswb] using hSub)
        simp only [hswb]; exact H,
      fun i₁ i₂ Ws Wov hWs hWsSub hWov hWovSub hMp => by
        have H := h4p.2.2 (π i₁) (π i₂) Ws Wov hWs
          (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompModDsrcV2_eq hsec hsec, s34p_opModDomOv_eq hsec, hsw]
            using hWsSub) hWov
          (by simpa only [s34p_conjPad, s34p_conjPadAff, s34p_opCompModDovV2_eq hsec hsec, hsw] using hWovSub)
          (fun pt' hpt' q1 hA => hMp pt' hpt' q1 (by
            simp only [s34p_conjPad, s34p_conjPadAff, s34p_pt_modPatch, s34p_mapsToQQ hsec hsec, hsw]; exact hA))
        simp only [s34p_pt_modAct, s34p_pt_tauMod, hsw]; exact H⟩
  · -- (5) B3 root-atlas anchoring, paired comp, & real-slice IsRootedOpRealStructureV1 + s ≠ 1 rigidity
    intro p hp
    exact hRoot F f₁ n₀ n hn₀ hn hdiv ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar
      JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp p (h5 p hp)

/-! ### Section 5: Main Proof (`S_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1_v1`) -/

theorem S_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1_v1
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1)
    (hRoot : T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1) :
    T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω_m ρ_base ρ_bar
    n₀ n ref refBar chartSwap chartSwapBar R R_bar h_to h_to_bar h_from h_from_bar
    J_aff_orig J_aff_orig_bar J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar
    JOp JOp_bar TOp TOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar
    V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar q0 q0_bar rZ rTh rZ_bar rTh_bar
    phi_st phi_st_bar straight straight_bar iso isoInv iso_bar isoInv_bar τ_J τ_J_bar
    hn₀ hn hdiv hCh hChBar
  let π := s34p_pi hn₀ (n := n)
  let ι₀ := s34p_i0 hn hdiv
  have hsec := s34p_pi_i0 hn₀ hn hdiv
  refine ⟨fun i => ref (π i), fun i => refBar (π i),
    s34p_padSwap hn₀ hdiv chartSwap, s34p_padSwap hn₀ hdiv chartSwapBar,
    fun p => s34p_padTuple π ι₀ (R p), fun p => s34p_padTuple π ι₀ (R_bar p),
    fun p => s34p_padAff id id π ι₀ (h_to p), fun p => s34p_padAff id id π ι₀ (h_to_bar p),
    fun p => s34p_padAff π ι₀ id id (h_from p), fun p => s34p_padAff π ι₀ id id (h_from_bar p),
    fun p => s34p_padAff π ι₀ π ι₀ (J_aff p), fun p => s34p_padAff π ι₀ π ι₀ (J_aff_bar p),
    fun i => U_tgt (π i), fun i => U_tgt_bar (π i),
    fun i => U_sq (π i), fun i => U_sq_bar (π i),
    fun i j => U_ov (π i) (π j), fun i j => U_ov_bar (π i) (π j),
    fun p i => JOp p (π i), fun p i => JOp_bar p (π i),
    fun p i j => TOp p (π i) (π j), fun p i j => TOp_bar p (π i) (π j),
    fun p i => ZOp p (π i), fun p i => ZOp_bar p (π i),
    fun p i => jMod p (π i), fun p i => jMod_bar p (π i),
    fun p => s34p_padComp π ι₀ (comp p), fun p => s34p_padComp π ι₀ (comp_bar p),
    fun i => V_mod (π i), fun i => V_mod_bar (π i),
    fun i => V_mid (π i), fun i => V_mid_bar (π i),
    fun i => V_sq (π i), fun i => V_sq_bar (π i),
    fun i => q0 (π i), fun i => q0_bar (π i),
    fun p i => phi_st p (π i), fun p i => phi_st_bar p (π i),
    fun p i => straight p (π i), fun p i => straight_bar p (π i),
    fun p i => iso p (π i), fun p i => isoInv p (π i),
    fun p i => iso_bar p (π i), fun p i => isoInv_bar p (π i),
    fun p i => τ_J p (π i), fun p i => τ_J_bar p (π i),
    π, s34p_pi_surj hn₀ hn hdiv,
    s34p_pad_oneSide hPad hRoot F f₁ Ω_m ρ_base hn₀ hn hdiv ref refBar chartSwap chartSwapBar
      R R_bar h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
      V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar
      τ_J τ_J_bar hCh,
    s34p_pad_oneSide hPad hRoot F f₁ (h4ConjParamV1 ⁻¹' Ω_m) ρ_bar hn₀ hn hdiv refBar ref chartSwapBar chartSwap
      R_bar R h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
      U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar
      V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar rZ_bar rTh_bar phi_st_bar straight_bar
      iso_bar isoInv_bar isoInv τ_J_bar τ_J hChBar,
    fun i => ⟨rfl, rfl, rfl, rfl, rfl, rfl, s34p_pi_padSwap hn₀ hdiv chartSwap i, s34p_pi_padSwap hn₀ hdiv chartSwapBar i⟩,
    fun p a b z i => ⟨s34p_atlasInChart_Q hsec (R p) 0 a b z i, s34p_atlasCoord_Q hsec (R p) 0 a b z i,
      s34p_atlasInChart_Q hsec (R_bar p) 0 a b z i, s34p_atlasCoord_Q hsec (R_bar p) 0 a b z i⟩,
    fun _ => ⟨rfl, rfl, id, id⟩,
    fun _ _ => ⟨rfl, rfl⟩,
    fun p i j => ⟨s34p_opCompPhaseMap_eq (πβ := s34p_pi hn₀) (ι₀β := s34p_i0 hn hdiv) hsec
        (conjOpTuple (R_bar p)) (conjCalibratedAffineHom (J_aff_bar p)) i j,
      s34p_opCompPhaseMap_eq (πβ := s34p_pi hn₀) (ι₀β := s34p_i0 hn hdiv) hsec
        (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) i j⟩,
    fun Ω'' hCh'' => s34p_pad_oneSide hPad hRoot F f₁ Ω'' ρ_base hn₀ hn hdiv ref refBar chartSwap chartSwapBar
      R R_bar h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
      V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar
      τ_J τ_J_bar hCh'',
    fun Ω'' hCh'' => s34p_pad_oneSide hPad hRoot F f₁ Ω'' ρ_bar hn₀ hn hdiv refBar ref chartSwapBar chartSwap
      R_bar R h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
      U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar
      V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar rZ_bar rTh_bar phi_st_bar straight_bar
      iso_bar isoInv_bar isoInv τ_J_bar τ_J hCh'',
    by
      rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
