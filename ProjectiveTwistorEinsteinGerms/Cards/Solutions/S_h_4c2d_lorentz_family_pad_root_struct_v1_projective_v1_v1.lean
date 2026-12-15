module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_pad_op_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1

/-!
# Proof of S3.4b1b2 (`S_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1_v1`)

Transfers Clause (5) of `IsRootedOpRealFamilyChartV1Projective` (B3 root-atlas anchoring, paired
`IsRootedOpPhysicalComparisonV1`, and real-slice `IsRootedOpRealStructureV1` with `s ≠ 1`
framing rigidity) under divisibility chart-index padding `n₀ ∣ n`.

Equalities between padded and original domains are proved by passing through a "down" tuple
(original chart data with the padded sky family pushed forward by `π`), which agrees
definitionally with the padded tuple at `π`-indices; the section identity then identifies the
down tuple with the original one. Germ lines are padded along an explicit equation
`π i = k`, so that their frames stay definitionally unchanged.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Arithmetic and Pullback Primitives -/

private def s34r_pi {n₀ n : ℕ} (hn₀ : 0 < n₀) (i : Fin n) : Fin n₀ := ⟨i.val % n₀, Nat.mod_lt _ hn₀⟩
private def s34r_i0 {n₀ n : ℕ} (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) : Fin n :=
  ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_dvd hn hdiv)⟩
private lemma s34r_pi_i0 {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) :
    s34r_pi hn₀ (s34r_i0 hn hdiv a) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

private lemma s34r_block_bound {n₀ n : ℕ} (hdiv : n₀ ∣ n)
    {b a : ℕ} (hb : b < n / n₀) (ha : a < n₀) : b * n₀ + a < n := by
  have h1 : (b + 1) * n₀ ≤ n / n₀ * n₀ := Nat.mul_le_mul_right n₀ (Nat.succ_le_of_lt hb)
  rw [Nat.add_mul, one_mul, Nat.div_mul_cancel hdiv] at h1
  omega
private def s34r_padIdx {n₀ n : ℕ} (hdiv : n₀ ∣ n) (a : Fin n₀) (b : Fin (n / n₀)) : Fin n :=
  ⟨b.val * n₀ + a.val, s34r_block_bound hdiv b.isLt a.isLt⟩
private lemma s34r_pi_padIdx {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (a : Fin n₀) (b : Fin (n / n₀)) :
    s34r_pi hn₀ (s34r_padIdx hdiv a b) = a := by
  apply Fin.ext
  change (b.val * n₀ + a.val) % n₀ = a.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]
private lemma s34r_div_lt {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (i : Fin n) : i.val / n₀ < n / n₀ :=
  (Nat.div_lt_iff_lt_mul hn₀).mpr (by rw [Nat.div_mul_cancel hdiv]; exact i.isLt)
private def s34r_padSwap {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (sw : Fin n₀ → Fin n₀) (i : Fin n) : Fin n :=
  ⟨(i.val / n₀) * n₀ + (sw (s34r_pi hn₀ i)).val, s34r_block_bound hdiv (s34r_div_lt hn₀ hdiv i) (sw _).isLt⟩
private lemma s34r_pi_padSwap {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (sw : Fin n₀ → Fin n₀) (i : Fin n) :
    s34r_pi hn₀ (s34r_padSwap hn₀ hdiv sw i) = sw (s34r_pi hn₀ i) := by
  apply Fin.ext
  change ((i.val / n₀) * n₀ + (sw (s34r_pi hn₀ i)).val) % n₀ = (sw _).val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (sw _).isLt]
private lemma s34r_padSwap_comp {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n)
    (sw1 sw2 : Fin n₀ → Fin n₀) (h : ∀ a, sw1 (sw2 a) = a) (i : Fin n) :
    s34r_padSwap hn₀ hdiv sw1 (s34r_padSwap hn₀ hdiv sw2 i) = i := by
  apply Fin.ext
  have hdiv2 : ((i.val / n₀) * n₀ + (sw2 (s34r_pi hn₀ i)).val) / n₀ = i.val / n₀ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₀, Nat.div_eq_of_lt (sw2 _).isLt, Nat.zero_add]
  change (((i.val / n₀) * n₀ + (sw2 (s34r_pi hn₀ i)).val) / n₀) * n₀ +
    (sw1 (s34r_pi hn₀ (s34r_padSwap hn₀ hdiv sw2 i))).val = i.val
  rw [hdiv2, s34r_pi_padSwap, h]
  have hdm := Nat.div_add_mod i.val n₀
  rw [Nat.mul_comm] at hdm
  exact hdm
private lemma s34r_padSwap_i0 {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (sw : Fin n₀ → Fin n₀) (a : Fin n₀) :
    s34r_padSwap hn₀ hdiv sw (s34r_i0 hn hdiv a) = s34r_i0 hn hdiv (sw a) := by
  apply Fin.ext
  change (a.val / n₀) * n₀ + (sw (s34r_pi hn₀ (s34r_i0 hn hdiv a))).val = (sw a).val
  rw [Nat.div_eq_of_lt a.isLt, Nat.zero_mul, Nat.zero_add, s34r_pi_i0 hn₀ hn hdiv a]
private lemma s34r_padIdx_zero {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n) (a : Fin n₀) :
    s34r_padIdx hdiv a ⟨0, Nat.div_pos (Nat.le_of_dvd hn hdiv) hn₀⟩ = s34r_i0 hn hdiv a := by
  apply Fin.ext
  change 0 * n₀ + a.val = a.val
  rw [Nat.zero_mul, Nat.zero_add]
private lemma s34r_padIdx_eta {n₀ n : ℕ} (hn₀ : 0 < n₀) (hdiv : n₀ ∣ n) (i : Fin n) :
    s34r_padIdx hdiv (s34r_pi hn₀ i) ⟨i.val / n₀, s34r_div_lt hn₀ hdiv i⟩ = i := by
  apply Fin.ext
  change (i.val / n₀) * n₀ + i.val % n₀ = i.val
  have hdm := Nat.div_add_mod i.val n₀
  rw [Nat.mul_comm] at hdm
  exact hdm
private def s34r_padTuple {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α)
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
private def s34r_padAff {α₀ α β₀ β : Type} (πα : α → α₀) (ι₀α : α₀ → α) (πβ : β → β₀) (ι₀β : β₀ → β)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α β where
  base := h.base; Vsrc := fun i => h.Vsrc (πα i); Vtgt := fun j => h.Vtgt (πβ j)
  f := fun p => (ι₀β (h.f (πα p.1, p.2)).1, (h.f (πα p.1, p.2)).2)
  fInv := fun q => (ι₀α (h.fInv (πβ q.1, q.2)).1, (h.fInv (πβ q.1, q.2)).2)
  unit := fun i j => h.unit (πα i) (πβ j); shift := fun i j => h.shift (πα i) (πβ j)
private def s34r_padComp {α₀ α : Type} (π : α → α₀) (ι₀ : α₀ → α)
    (comp : OpPhysicalComparison α₀ α₀) : OpPhysicalComparison α α where
  affHom := s34r_padAff π ι₀ π ι₀ comp.affHom; spin := comp.spin
  kOp := fun i j => comp.kOp (π i) (π j); TOp := fun i₁ i₂ j₁ j₂ => comp.TOp (π i₁) (π i₂) (π j₁) (π j₂)
  FMod := fun i j => comp.FMod (π i) (π j)

/-! Down tuples: original chart data, padded sky family pushed forward by `π`. -/

private def s34r_ol {α₀ α : Type} (ι₀ : α₀ → α) (O : IndependentOperatorTuple α₀) :
    MPt → Bool → Bool → ℂ × ℂ → α × P9Pt :=
  fun x a b z => (ι₀ (O.Q x a b z).1, (O.Q x a b z).2)
private def s34r_dn {α₀ α : Type} (π : α → α₀) (O : IndependentOperatorTuple α₀)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → α × P9Pt) : IndependentOperatorTuple α₀ where
  UOp := O.UOp; OOp := O.OOp; O3Op := O.O3Op; O4Op := O.O4Op; phiOp := O.phiOp; COp := O.COp
  UY := O.UY; OY := O.OY; phiY := O.phiY; alphaY := O.alphaY; cY := O.cY
  u1Torsor := O.u1Torsor; u1Shift := O.u1Shift
  Q := fun x a b z => (π (Q' x a b z).1, (Q' x a b z).2); tau := O.tau
  e0 := O.e0; beta0 := O.beta0; modPatch := O.modPatch; modDom := O.modDom
  modAct := O.modAct; tauMod := O.tauMod; rootTrans := O.rootTrans; rootSquareId := O.rootSquareId
  baseCanonFactor := O.baseCanonFactor; totalCanonCocycle := O.totalCanonCocycle
  coneLocSys := O.coneLocSys; coneFrame := O.coneFrame; skyFrame := O.skyFrame
private def s34r_dnH {α₀ α β₀ β : Type} (πα : α → α₀) (πβ : β → β₀) (Lα : α₀ → α) (Lβ : β₀ → β)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α₀ β₀ where
  base := h.base; Vsrc := h.Vsrc; Vtgt := h.Vtgt
  f := fun p => (πβ (Lβ (h.f p).1), (h.f p).2)
  fInv := fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)
  unit := h.unit; shift := h.shift
private def s34r_dnHi {α₀ α β₀ : Type} (πα : α → α₀) (Lα : α₀ → α)
    (h : CalibratedAffineHom α₀ β₀) : CalibratedAffineHom α₀ β₀ where
  base := h.base; Vsrc := h.Vsrc; Vtgt := h.Vtgt; f := h.f
  fInv := fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)
  unit := h.unit; shift := h.shift
private lemma s34r_dn_ol {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) : s34r_dn π O (s34r_ol ι₀ O) = O := by
  have hQ : (fun x a b z => (π (s34r_ol ι₀ O x a b z).1, (s34r_ol ι₀ O x a b z).2)) = O.Q :=
    funext fun x => funext fun a => funext fun b => funext fun z =>
      Prod.ext (hsec (O.Q x a b z).1) rfl
  exact congrArg (fun Q => IndependentOperatorTuple.mk O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    O.UY O.OY O.phiY O.alphaY O.cY O.u1Torsor O.u1Shift Q O.tau O.e0 O.beta0 O.modPatch O.modDom
    O.modAct O.tauMod O.rootTrans O.rootSquareId O.baseCanonFactor O.totalCanonCocycle
    O.coneLocSys O.coneFrame O.skyFrame) hQ
private lemma s34r_dnH_eq {α₀ α β₀ β : Type} {πα : α → α₀} {πβ : β → β₀} {Lα : α₀ → α}
    {Lβ : β₀ → β} (hα : ∀ a, πα (Lα a) = a) (hβ : ∀ b, πβ (Lβ b) = b)
    (h : CalibratedAffineHom α₀ β₀) : s34r_dnH πα πβ Lα Lβ h = h := by
  have hf : (fun p => (πβ (Lβ (h.f p).1), (h.f p).2)) = h.f :=
    funext fun p => Prod.ext (hβ (h.f p).1) rfl
  have hg : (fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)) = h.fInv :=
    funext fun q => Prod.ext (hα (h.fInv q).1) rfl
  exact congrArg₂ (fun f g => CalibratedAffineHom.mk h.base h.Vsrc h.Vtgt f g h.unit h.shift) hf hg
private lemma s34r_dnHi_eq {α₀ α β₀ : Type} {πα : α → α₀} {Lα : α₀ → α}
    (hα : ∀ a, πα (Lα a) = a) (h : CalibratedAffineHom α₀ β₀) : s34r_dnHi πα Lα h = h := by
  have hg : (fun q => (πα (Lα (h.fInv q).1), (h.fInv q).2)) = h.fInv :=
    funext fun q => Prod.ext (hα (h.fInv q).1) rfl
  exact congrArg (fun g => CalibratedAffineHom.mk h.base h.Vsrc h.Vtgt h.f g h.unit h.shift) hg
private lemma s34r_padPatch {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (a : α₀) : (s34r_padTuple π ι₀ O).modPatch (ι₀ a) = O.modPatch a :=
  congrArg O.modPatch (hsec a)

/-! Transfer of atlas data. -/

private lemma s34r_atlasInChart_Q {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : α) :
    AtlasInChart (s34r_padTuple π ι₀ O).OY ((s34r_padTuple π ι₀ O).Q x a b z) i ↔ AtlasInChart O.OY (O.Q x a b z) (π i) := by
  change (O.Q x a b z).2 ∈ O.OY (π (ι₀ (O.Q x a b z).1)) (π i) ↔ _; rw [hsec]; rfl
private lemma s34r_atlasCoord_Q {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : α) :
    atlasCoord (s34r_padTuple π ι₀ O).phiY ((s34r_padTuple π ι₀ O).Q x a b z) i = atlasCoord O.phiY (O.Q x a b z) (π i) := by
  change O.phiY (π (ι₀ (O.Q x a b z).1)) (π i) (O.Q x a b z).2 = _; rw [hsec]; rfl
private lemma s34r_atlasMapsTo_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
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
private lemma s34r_mapsToPt {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : α₀ → α₀ → Set P9Pt) (φ1 : α₀ → α₀ → P9Pt → P9Pt) (O2 : β₀ → β₀ → Set P9Pt)
    (φ2 : β₀ → β₀ → P9Pt → P9Pt) (V : α₀ → Set P9Pt) (f : α₀ × P9Pt → β₀ × P9Pt)
    (A : α₀) (y : P9Pt) (B : β₀) (y' : P9Pt) :
    AtlasMapsTo (fun i j => O1 (πα i) (πα j)) (fun i j => φ1 (πα i) (πα j))
      (fun i j => O2 (πβ i) (πβ j)) (fun i j => φ2 (πβ i) (πβ j))
      (fun i => V (πα i)) (fun x => (ι₀β (f (πα x.1, x.2)).1, (f (πα x.1, x.2)).2)) (ι₀α A, y) (ι₀β B, y') ↔
    AtlasMapsTo O1 φ1 O2 φ2 V f (A, y) (B, y') :=
  (s34r_atlasMapsTo_iff hα hβ (ι₀α A, y) (ι₀β B, y')).trans
    (by show AtlasMapsTo O1 φ1 O2 φ2 V f (πα (ι₀α A), y) (πβ (ι₀β B), y') ↔ _; rw [hα, hβ])
private lemma s34r_mapsToQQ {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (a b : Bool) (z : ℂ × ℂ) (x' : MPt) (a' b' : Bool) (z' : ℂ × ℂ) :
    AtlasMapsTo (s34r_padTuple πα ι₀α O1).OY (s34r_padTuple πα ι₀α O1).phiY
      (s34r_padTuple πβ ι₀β O2).OY (s34r_padTuple πβ ι₀β O2).phiY
      (s34r_padAff πα ι₀α πβ ι₀β h).Vsrc (s34r_padAff πα ι₀α πβ ι₀β h).f
      ((s34r_padTuple πα ι₀α O1).Q x a b z) ((s34r_padTuple πβ ι₀β O2).Q x' a' b' z') ↔
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q x a b z) (O2.Q x' a' b' z') :=
  s34r_mapsToPt hα hβ O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q x a b z).1 (O1.Q x a b z).2
    (O2.Q x' a' b' z').1 (O2.Q x' a' b' z').2
private lemma s34r_opCompPhaseMap_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompPhaseMap (s34r_padTuple πα ι₀α O1) (s34r_padAff πα ι₀α πβ ι₀β h) i j = opCompPhaseMap O1 h (πα i) (πβ j) := by
  show opCompPhaseMap O1 (s34r_dnHi πα ι₀α h) (πα i) (πβ j) = _
  rw [s34r_dnHi_eq hα]
private lemma s34r_opCompDtgt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompDtgt (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j =
      opCompDtgt O1 O2 h (πα i) (πβ j) := by
  show opCompDtgt O1 O2 (s34r_dnHi πα ι₀α h) (πα i) (πβ j) = _
  rw [s34r_dnHi_eq hα]
private lemma s34r_opCompDov_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompDov (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompDov O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) := by
  show opCompDov O1 O2 (s34r_dnHi πα ι₀α h) (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) = _
  rw [s34r_dnHi_eq hα]
private lemma s34r_opCompD3_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀)
    (h : CalibratedAffineHom α₀ β₀) (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β) :
    opCompD3 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i₁ i₂ i₃ j₁ j₂ j₃ =
      opCompD3 O1 O2 h (πα i₁) (πα i₂) (πα i₃) (πβ j₁) (πβ j₂) (πβ j₃) := by
  show opCompD3 O1 O2 (s34r_dnHi πα ι₀α h) (πα i₁) (πα i₂) (πα i₃) (πβ j₁) (πβ j₂) (πβ j₃) = _
  rw [s34r_dnHi_eq hα]
private lemma s34r_opModDomLiftsInto_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) :
    OpModDomLiftsInto (s34r_padTuple π ι₀ O) x i U W ↔ OpModDomLiftsInto O x (π i) U W := by
  show OpModDomLiftsInto (s34r_dn π O (s34r_ol ι₀ O)) x (π i) U W ↔ _
  rw [s34r_dn_ol hsec O]
private lemma s34r_opModDomOv_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) :
    opModDomOv (s34r_padTuple π ι₀ O) x i j = opModDomOv O x (π i) (π j) := by
  show opModDomOv (s34r_dn π O (s34r_ol ι₀ O)) x (π i) (π j) = _
  rw [s34r_dn_ol hsec O]
private lemma s34r_ovPair_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) (W1 W2 : Set ((ℂ × ℂ) × ℂ)) :
    OpModOvPair (s34r_padTuple π ι₀ O) x i j W1 W2 ↔ OpModOvPair O x (π i) (π j) W1 W2 := by
  show OpModOvPair (s34r_dn π O (s34r_ol ι₀ O)) x (π i) (π j) W1 W2 ↔ _
  rw [s34r_dn_ol hsec O]
private lemma s34r_opCompModDtgt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDtgt (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDtgt O1 O2 h (πα i) (πβ j) := by
  show opCompModDtgt (s34r_dn πα O1 (s34r_ol ι₀α O1)) (s34r_dn πβ O2 (s34r_ol ι₀β O2))
    (s34r_dnH πα πβ ι₀α ι₀β h) (πα i) (πβ j) = _
  rw [s34r_dn_ol hα O1, s34r_dn_ol hβ O2, s34r_dnH_eq hα hβ h]
private lemma s34r_opCompModDsrc_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDsrc (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDsrc O1 O2 h (πα i) (πβ j) := by
  show opCompModDsrc (s34r_dn πα O1 (s34r_ol ι₀α O1)) (s34r_dn πβ O2 (s34r_ol ι₀β O2))
    (s34r_dnH πα πβ ι₀α ι₀β h) (πα i) (πβ j) = _
  rw [s34r_dn_ol hα O1, s34r_dn_ol hβ O2, s34r_dnH_eq hα hβ h]
private lemma s34r_opCompModDov_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompModDov (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompModDov O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) := by
  show opCompModDov (s34r_dn πα O1 (s34r_ol ι₀α O1)) (s34r_dn πβ O2 (s34r_ol ι₀β O2))
    (s34r_dnH πα πβ ι₀α ι₀β h) (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) = _
  rw [s34r_dn_ol hα O1, s34r_dn_ol hβ O2, s34r_dnH_eq hα hβ h]
private lemma s34r_opCompModDsrcV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDsrcV2 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDsrcV2 O1 O2 h (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34r_opCompModDsrc_eq hα hβ O1 O2 h i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34r_opCompModDtgt_eq hα hβ O1 O2 h i j) _)
      (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))
private lemma s34r_opCompModDtgtV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀) (i : α) (j : β) :
    opCompModDtgtV2 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j =
      opCompModDtgtV2 O1 O2 h (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34r_opCompModDtgt_eq hα hβ O1 O2 h i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34r_opCompModDsrc_eq hα hβ O1 O2 h i j) _)
      (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))
private lemma s34r_opCompModDovV2_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i₁ i₂ : α) (j₁ j₂ : β) :
    opCompModDovV2 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i₁ i₂ j₁ j₂ =
      opCompModDovV2 O1 O2 h (πα i₁) (πα i₂) (πβ j₁) (πβ j₂) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34r_opCompModDov_eq hα hβ O1 O2 h i₁ i₂ j₁ j₂) pt)
    (and_congr (Set.ext_iff.mp (s34r_opCompModDtgtV2_eq hα hβ O1 O2 h i₁ j₁) pt)
      (Set.ext_iff.mp (s34r_opCompModDtgtV2_eq hα hβ O1 O2 h i₂ j₂) _))
private lemma s34r_opCompModPair_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i : α) (j : β) (Ws Wt : Set ((ℂ × ℂ) × ℂ)) :
    OpCompModPair (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j Ws Wt ↔
      OpCompModPair O1 O2 h (πα i) (πβ j) Ws Wt :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (by rw [s34r_opCompModDsrcV2_eq hα hβ O1 O2 h i j]) (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (by rw [s34r_opCompModDtgtV2_eq hα hβ O1 O2 h i j])
      (forall₂_congr fun _ _ => exists_congr fun _ => and_congr Iff.rfl
        (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _)))))))
private lemma s34r_opCompModBiPair_iff {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (i : α) (j : β) (Ws Wt : Set ((ℂ × ℂ) × ℂ)) :
    OpCompModBiPair (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) i j Ws Wt ↔
      OpCompModBiPair O1 O2 h (πα i) (πβ j) Ws Wt :=
  and_congr (s34r_opCompModPair_iff hα hβ O1 O2 h i j Ws Wt)
    (forall₂_congr fun _ _ => exists_congr fun _ => and_congr Iff.rfl
      (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))
private lemma s34r_opRealDsq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (J : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opRealDsqV2 (s34r_padTuple π ι₀ O) (s34r_padAff π ι₀ π ι₀ J) sw j = opRealDsqV2 O J sw₀ (π j) := by
  have e1 : opRealDsqV2 (s34r_padTuple π ι₀ O) (s34r_padAff π ι₀ π ι₀ J) sw j =
      opRealDsqV2 O (s34r_dnHi π ι₀ J) (fun _ => π (sw j)) (π j) := rfl
  have e2 : opRealDsqV2 O J sw₀ (π j) = opRealDsqV2 O J (fun _ => sw₀ (π j)) (π j) := rfl
  rw [e1, e2, s34r_dnHi_eq hsec J, hsw]
private lemma s34r_opRealDmodSq_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (J : CalibratedAffineHom α₀ α₀) {sw₀ : α₀ → α₀} {sw : α → α}
    (hsw : ∀ i, π (sw i) = sw₀ (π i)) (j : α) :
    opRealDmodSqV2 (s34r_padTuple π ι₀ O) (s34r_padAff π ι₀ π ι₀ J) sw j = opRealDmodSqV2 O J sw₀ (π j) :=
  Set.ext fun pt => and_congr
    ((Set.ext_iff.mp (s34r_opCompModDtgtV2_eq hsec hsec (conjOpTuple O) O (conjCalibratedAffineHom J) (sw j) j) pt).trans
      (by rw [hsw]))
    (and_congr (s34r_atlasInChart_Q hsec O 0 _ _ _ j)
      (and_congr
        ((Set.ext_iff.mp (s34r_opCompModDsrcV2_eq hsec hsec (conjOpTuple O) O (conjCalibratedAffineHom J) j (sw j)) _).trans
          (by rw [hsw]))
        ((Set.ext_iff.mp (s34r_opRealDsq_eq hsec O J hsw j) _).trans
          (Iff.of_eq (congrArg (fun w => f1ContactToPhase w pt.2 ∈ opRealDsqV2 O J sw₀ (π j))
            (s34r_atlasCoord_Q hsec O 0 _ _ pt.1 j))))))
private lemma s34r_h4ModSrcPhaseAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModSrcPhaseAtV1 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModSrcPhaseAtV1 O1 O2 h x (πα i) (πβ j) := by
  show h4ModSrcPhaseAtV1 (s34r_dn πα O1 (s34r_ol ι₀α O1)) (s34r_dn πβ O2 (s34r_ol ι₀β O2))
    (s34r_dnH πα πβ ι₀α ι₀β h) x (πα i) (πβ j) = _
  rw [s34r_dn_ol hα O1, s34r_dn_ol hβ O2, s34r_dnH_eq hα hβ h]
private lemma s34r_h4ModTgtPhaseAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModTgtPhaseAtV1 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModTgtPhaseAtV1 O1 O2 h x (πα i) (πβ j) := by
  show h4ModTgtPhaseAtV1 (s34r_dn πα O1 (s34r_ol ι₀α O1)) (s34r_dn πβ O2 (s34r_ol ι₀β O2))
    (s34r_dnH πα πβ ι₀α ι₀β h) x (πα i) (πβ j) = _
  rw [s34r_dn_ol hα O1, s34r_dn_ol hβ O2, s34r_dnH_eq hα hβ h]
private lemma s34r_h4ModSrcAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModSrcAtV1 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModSrcAtV1 O1 O2 h x (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34r_h4ModSrcPhaseAt_eq hα hβ O1 O2 h x i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34r_h4ModTgtPhaseAt_eq hα hβ O1 O2 h x i j) _)
      (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))
private lemma s34r_h4ModTgtAt_eq {α₀ α β₀ β : Type} {πα : α → α₀} {ι₀α : α₀ → α} {πβ : β → β₀} {ι₀β : β₀ → β}
    (hα : ∀ a, πα (ι₀α a) = a) (hβ : ∀ b, πβ (ι₀β b) = b)
    (O1 : IndependentOperatorTuple α₀) (O2 : IndependentOperatorTuple β₀) (h : CalibratedAffineHom α₀ β₀)
    (x : MPt) (i : α) (j : β) :
    h4ModTgtAtV1 (s34r_padTuple πα ι₀α O1) (s34r_padTuple πβ ι₀β O2) (s34r_padAff πα ι₀α πβ ι₀β h) x i j =
      h4ModTgtAtV1 O1 O2 h x (πα i) (πβ j) :=
  Set.ext fun pt => and_congr (Set.ext_iff.mp (s34r_h4ModTgtPhaseAt_eq hα hβ O1 O2 h x i j) pt)
    (exists_congr fun _ => and_congr (Set.ext_iff.mp (s34r_h4ModSrcPhaseAt_eq hα hβ O1 O2 h x i j) _)
      (s34r_mapsToQQ hα hβ O1 O2 h _ _ _ _ _ _ _ _))
private lemma s34r_chosenStraight_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) (q0 : ℂ × ℂ) (V : Set H3ModQ) (rZ rTh : ℝ)
    (phi_st : F1PhasePt → F1PhasePt) (str : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec) :
    H1ChosenStraighteningV1 (s34r_padTuple π ι₀ O) x i q0 V rZ rTh phi_st str iso isoInv ↔
      H1ChosenStraighteningV1 O x (π i) q0 V rZ rTh phi_st str iso isoInv := by
  show H1ChosenStraighteningV1 (s34r_dn π O (s34r_ol ι₀ O)) x (π i) q0 V rZ rTh phi_st str iso isoInv ↔ _
  rw [s34r_dn_ol hsec O]
/-! ### Section 2: Root-Germ Equivalence, Root Atlas Padding, and Slice-Window Transport -/

private lemma s34r_symbolFiberRel_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
    (p : (ℂ × ℂ) × ℂ) (a b : H1SymbolSection W) :
    H1SymbolFiberRel (s34r_padTuple π ι₀ O) x i U W p a b ↔ H1SymbolFiberRel O x (π i) U W p a b := by
  have hSk : h1SymbolSkyLift (s34r_padTuple π ι₀ O) x i p = h1SymbolSkyLift O x (π i) p := by
    unfold h1SymbolSkyLift; rw [s34r_atlasCoord_Q hsec]; rfl
  constructor
  · intro h; cases h with
    | agree h1 => exact .agree h1 | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha (hSk ▸ hb)
  · intro h; cases h with
    | agree h1 => exact .agree h1 | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha (hSk.symm ▸ hb)
private lemma s34r_liftAt {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) {i : α} {k : α₀} (e : π i = k)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) :
    OpModDomLiftsInto (s34r_padTuple π ι₀ O) x i U W ↔ OpModDomLiftsInto O x k U W := by
  subst e; exact s34r_opModDomLiftsInto_iff hsec O x i U W
private lemma s34r_relAt {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) {i : α} {k : α₀} (e : π i = k)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) (a b : H1SymbolSection W) :
    H1SymbolFiberRel (s34r_padTuple π ι₀ O) x i U W p a b ↔ H1SymbolFiberRel O x k U W p a b := by
  subst e; exact s34r_symbolFiberRel_iff hsec O x i U W p a b
private def s34r_rootGermEquiv {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (x : MPt) {i : α} {k : α₀} (e : π i = k) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (s34r_padTuple π ι₀ O) x i p ≃ H1RootGermV1 O x k p := by
  have hQeq : ∀ U W (v w : H1SymbolSection W),
      (Quot.mk (H1SymbolFiberRel (s34r_padTuple π ι₀ O) x i U W p) v = Quot.mk _ w) ↔
      (Quot.mk (H1SymbolFiberRel O x k U W p) v = Quot.mk _ w) := fun U W v w =>
    ⟨fun h => congrArg (Quot.lift (Quot.mk _) fun a b hab => Quot.sound ((s34r_relAt hsec O x e U W p a b).mp hab)) h,
     fun h => congrArg (Quot.lift (Quot.mk _) fun a b hab => Quot.sound ((s34r_relAt hsec O x e U W p a b).mpr hab)) h⟩
  refine
    { toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, (s34r_liftAt hsec O x e r.U r.W).mp r.lift, r.at_point, r.rep⟩)
        fun a b ⟨U, W, hL, hp, h1, h2, h3, h4, v, w, ha, hb, he⟩ =>
          Quot.sound ⟨U, W, (s34r_liftAt hsec O x e U W).mp hL, hp, h1, h2, h3, h4, v, w, ha, hb, (hQeq U W v w).mp he⟩
      invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, (s34r_liftAt hsec O x e r.U r.W).mpr r.lift, r.at_point, r.rep⟩)
        fun a b ⟨U, W, hL, hp, h1, h2, h3, h4, v, w, ha, hb, he⟩ =>
          Quot.sound ⟨U, W, (s34r_liftAt hsec O x e U W).mpr hL, hp, h1, h2, h3, h4, v, w, ha, hb, (hQeq U W v w).mpr he⟩
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => Quot.inductionOn q fun _ => rfl }
private def s34r_padGermLine {B α₀ α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x : B → MPt} {i : α} {k : α₀} (e : π i = k) {X : Set B} {V : Set H3ModQ}
    {iso : B → OpModSec → OpModSec} (L : H1SlitProjectiveGermLineV1 (fun _ : B => O) x k X V iso) :
    H1SlitProjectiveGermLineV1 (fun _ : B => s34r_padTuple π ι₀ O) x i X V iso where
  frame := L.frame
  model := fun s hs p hp => (s34r_rootGermEquiv hsec O (x s) e p).trans (L.model s hs p hp)
  model_reads := fun s hs p hp v hv => L.model_reads s hs p hp
    ⟨v.U, v.W, (s34r_liftAt hsec O (x s) e v.U v.W).mp v.lift, v.at_point, v.rep⟩ hv
private def s34r_unpadGermLine {B α₀ α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x : B → MPt} {i : α} {k : α₀} (e : π i = k) {X : Set B} {V : Set H3ModQ}
    {iso : B → OpModSec → OpModSec} (L : H1SlitProjectiveGermLineV1 (fun _ : B => s34r_padTuple π ι₀ O) x i X V iso) :
    H1SlitProjectiveGermLineV1 (fun _ : B => O) x k X V iso where
  frame := L.frame
  model := fun s hs p hp => (s34r_rootGermEquiv hsec O (x s) e p).symm.trans (L.model s hs p hp)
  model_reads := fun s hs p hp v hv => L.model_reads s hs p hp
    ⟨v.U, v.W, (s34r_liftAt hsec O (x s) e v.U v.W).mpr v.lift, v.at_point, v.rep⟩ hv
private lemma s34r_squarePad {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x0 : MPt} {i1 i2 : α} {k1 k2 : α₀} (e1 : π i1 = k1) (e2 : π i2 = k2)
    {X1 X2 : Set MPt} {V1 V2 : Set H3ModQ} {iso1 iso2 : MPt → OpModSec → OpModSec}
    (L1 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) k1 X1 V1 iso1)
    (L2 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) k2 X2 V2 iso2)
    (H : h1HasActualRootSquareTransitionV1 L1 L2) :
    h1HasActualRootSquareTransitionV1 (s34r_padGermLine hsec e1 L1) (s34r_padGermLine hsec e2 L2) := by
  subst e1 e2
  intro s hs p hp
  exact H s hs p ((Set.ext_iff.mp (s34r_opModDomOv_eq hsec O x0 i1 i2) p).mp hp)

/-- The angular gluing law of a single pair of germ lines over a constant tuple. -/
private def s34r_AngOK {ι : Type} (O : IndependentOperatorTuple ι) (x0 : MPt) {i j : ι}
    {X1 X2 : Set MPt} {V1 V2 : Set H3ModQ} {iso1 iso2 : MPt → OpModSec → OpModSec}
    (L1 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) i X1 V1 iso1)
    (L2 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) j X2 V2 iso2) : Prop :=
  ∀ s (hsₐ : s ∈ X1) (hsᵦ : s ∈ X2) (Uₐ Uᵦ : Set F1PhasePt) (Wₐ Wᵦ : Set ((ℂ × ℂ) × ℂ)),
    OpModOvPair O x0 i j Wᵦ Wₐ →
    ∀ (Lₐ : OpModDomLiftsInto O x0 i Uₐ Wₐ) (Lᵦ : OpModDomLiftsInto O x0 j Uᵦ Wᵦ),
      Wₐ ⊆ h1SymbolCone V1 → Wᵦ ⊆ h1SymbolCone V2 →
      ∀ (pₐ pᵦ : (ℂ × ℂ) × ℂ), p1p1Coord (O.modPatch i) (O.modPatch j) pₐ.1 = pᵦ.1 →
        ∀ (hₐ : pₐ ∈ Wₐ) (hᵦ : pᵦ ∈ Wᵦ) (rₐ : pₐ ∈ h1SymbolCone V1) (rᵦ : pᵦ ∈ h1SymbolCone V2)
          (v : H1SymbolSection Wᵦ) (hv : opModIsAnalytic 0 Wₐ (O.tauMod x0 i j v.val)),
          h1GermAngularReadV1 L1 s hsₐ pₐ rₐ (Quot.mk _ ⟨Uₐ, Wₐ, Lₐ, hₐ, ⟨O.tauMod x0 i j v.val, hv⟩⟩) =
          O.rootTrans i j x0 (O.modPatch i).1 (O.modPatch i).2 pₐ.1 *
            h1GermAngularReadV1 L2 s hsᵦ pᵦ rᵦ (Quot.mk _ ⟨Uᵦ, Wᵦ, Lᵦ, hᵦ, v⟩)
private lemma s34r_angPad {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x0 : MPt} {i1 i2 : α} {k1 k2 : α₀} (e1 : π i1 = k1) (e2 : π i2 = k2)
    {X1 X2 : Set MPt} {V1 V2 : Set H3ModQ} {iso1 iso2 : MPt → OpModSec → OpModSec}
    (L1 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) k1 X1 V1 iso1)
    (L2 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ : MPt => x0) k2 X2 V2 iso2)
    (H : s34r_AngOK O x0 L1 L2) :
    s34r_AngOK (s34r_padTuple π ι₀ O) x0 (s34r_padGermLine hsec e1 L1) (s34r_padGermLine hsec e2 L2) := by
  subst e1 e2
  intro s hsa hsb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hco ha hb ra rb v hv
  exact H s hsa hsb Ua Ub Wa Wb ((s34r_ovPair_iff hsec O x0 i1 i2 Wb Wa).mp hOv)
    ((s34r_opModDomLiftsInto_iff hsec O x0 i1 Ua Wa).mp La) ((s34r_opModDomLiftsInto_iff hsec O x0 i2 Ub Wb).mp Lb)
    hWa hWb pa pb hco ha hb ra rb v hv
private def s34r_padRootAtlas {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γ : Type} [Fintype γ] {O : IndependentOperatorTuple (Fin n₀)} {x0 : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := γ × Fin (n / n₀))
      (fun _ : MPt => s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O) (fun _ : MPt => x0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O).modDom 0 c) where
  index := fun cb => s34r_padIdx hdiv (A.index cb.1) cb.2
  X := fun cb => A.X cb.1
  V := fun cb => A.V cb.1
  open_base := fun cb => A.open_base cb.1
  open_angle := fun cb => A.open_angle cb.1
  standard := fun cb => A.standard cb.1
  line := fun cb => s34r_padGermLine (s34r_pi_i0 hn₀ hn hdiv) (s34r_pi_padIdx hn₀ hdiv (A.index cb.1) cb.2) (A.line cb.1)
  lift := fun cb s hs => let ⟨U, hL⟩ := A.lift cb.1 s hs
    ⟨U, (s34r_liftAt (s34r_pi_i0 hn₀ hn hdiv) O x0 (s34r_pi_padIdx hn₀ hdiv (A.index cb.1) cb.2) U _).mpr hL⟩
  cover := fun s i q hq => let ⟨c, hci, hs, hqv⟩ := A.cover s (s34r_pi hn₀ i) q hq
    ⟨(c, ⟨i.val / n₀, s34r_div_lt hn₀ hdiv i⟩), by
      show s34r_padIdx hdiv (A.index c) ⟨i.val / n₀, s34r_div_lt hn₀ hdiv i⟩ = i
      rw [hci]; exact s34r_padIdx_eta hn₀ hdiv i, hs, hqv⟩
  flat := A.flat
  flat_iso := fun s ⟨cb, hs⟩ => A.flat_iso s ⟨cb.1, hs⟩
  square := fun cb1 cb2 => s34r_squarePad (s34r_pi_i0 hn₀ hn hdiv) (s34r_pi_padIdx hn₀ hdiv (A.index cb1.1) cb1.2)
    (s34r_pi_padIdx hn₀ hdiv (A.index cb2.1) cb2.2) (A.line cb1.1) (A.line cb2.1) (A.square cb1.1 cb2.1)
  angular := fun cb1 cb2 => s34r_angPad (s34r_pi_i0 hn₀ hn hdiv) (s34r_pi_padIdx hn₀ hdiv (A.index cb1.1) cb1.2)
    (s34r_pi_padIdx hn₀ hdiv (A.index cb2.1) cb2.2) (A.line cb1.1) (A.line cb2.1) (A.angular cb1.1 cb2.1)
private lemma s34r_padRootAtlas_read {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γ : Type} [Fintype γ] {O : IndependentOperatorTuple (Fin n₀)} {x0 : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c))
    (cb : γ × Fin (n / n₀)) (s : MPt) (hs : s ∈ A.X cb.1) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (A.V cb.1))
    (v : H1RootGermRepV1 (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O) x0 ((s34r_padRootAtlas hn₀ hn hdiv A).index cb) p) :
    h1GermAngularReadV1 ((s34r_padRootAtlas hn₀ hn hdiv A).line cb) s hs p hp (Quot.mk _ v) =
      h1GermAngularReadV1 (A.line cb.1) s hs p hp
        (Quot.mk _ ⟨v.U, v.W, (s34r_liftAt (s34r_pi_i0 hn₀ hn hdiv) O x0
          (s34r_pi_padIdx hn₀ hdiv (A.index cb.1) cb.2) v.U v.W).mp v.lift, v.at_point, v.rep⟩) := rfl
private lemma s34r_coneMono {V S T : Set H3ModQ} (h : V ⊆ S ∩ T) : h1SymbolCone V ⊆ h1SymbolCone T :=
  fun _ hp => ⟨(h hp.1).2, hp.2⟩
private lemma s34r_coneMono' {V T : Set H3ModQ} (h : V ⊆ T) : h1SymbolCone V ⊆ h1SymbolCone T :=
  fun _ hp => ⟨h hp.1, hp.2⟩
private lemma s34r_sky_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀)
    (x : MPt) {i : α} {a : α₀} (e : π i = a) : (s34r_padTuple π ι₀ O).skyFrame x i = O.skyFrame x a := by
  subst e; rfl
private lemma s34r_unit_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O1 : IndependentOperatorTuple α₀) (h : CalibratedAffineHom α₀ α₀) {i j : α} {a b : α₀}
    (ea : π i = a) (eb : π j = b) (z : ℂ × ℂ) :
    (s34r_padAff π ι₀ π ι₀ h).unit i j (atlasCoord (s34r_padTuple π ι₀ O1).phiY ((s34r_padTuple π ι₀ O1).Q 0
      ((s34r_padTuple π ι₀ O1).modPatch i).1 ((s34r_padTuple π ι₀ O1).modPatch i).2 z) i) =
      h.unit a b (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 z) a) := by
  subst ea eb; rw [s34r_atlasCoord_Q hsec]; rfl
private lemma s34r_cf_eq {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O1 O2 : IndependentOperatorTuple α₀) (h : CalibratedAffineHom α₀ α₀) {i j : α} {a b : α₀}
    (ea : π i = a) (eb : π j = b) (qs qt : ℂ × ℂ) :
    ((s34r_padAff π ι₀ π ι₀ h).unit i j (atlasCoord (s34r_padTuple π ι₀ O1).phiY ((s34r_padTuple π ι₀ O1).Q 0
      ((s34r_padTuple π ι₀ O1).modPatch i).1 ((s34r_padTuple π ι₀ O1).modPatch i).2 qs) i))⁻¹ *
      (s34r_padTuple π ι₀ O2).skyFrame ((s34r_padAff π ι₀ π ι₀ h).base 0) j qt / (s34r_padTuple π ι₀ O1).skyFrame 0 i qs =
    (h.unit a b (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 qs) a))⁻¹ *
      O2.skyFrame ((s34r_padAff π ι₀ π ι₀ h).base 0) b qt / O1.skyFrame 0 a qs := by
  rw [s34r_unit_eq hsec O1 h ea eb qs, s34r_sky_eq O2 _ eb, s34r_sky_eq O1 0 ea]

/-- The phase conjunct of a physical parent, transported along `π i = a`, `π j = b`. -/
private lemma s34r_phaseConj_iff {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O1 O2 : IndependentOperatorTuple α₀) (h : CalibratedAffineHom α₀ α₀) {i j : α} {a b : α₀}
    (ea : π i = a) (eb : π j = b) (phase phi1 phi2 : F1PhasePt → F1PhasePt) (pt ps : F1PhasePt) (zs zt : ℂ × ℂ) :
    (phase pt = ps ∧ opCompPhaseMap (s34r_padTuple π ι₀ O1) (s34r_padAff π ι₀ π ι₀ h) i j (phi2 pt) = phi1 ps ∧
      (∃ t_s : ℂ, t_s ≠ 0 ∧ phi1 ps = f1ContactToPhase (atlasCoord (s34r_padTuple π ι₀ O1).phiY
        ((s34r_padTuple π ι₀ O1).Q 0 ((s34r_padTuple π ι₀ O1).modPatch i).1 ((s34r_padTuple π ι₀ O1).modPatch i).2 zs) i) t_s) ∧
      (∃ t_t : ℂ, t_t ≠ 0 ∧ phi2 pt = f1ContactToPhase (atlasCoord (s34r_padTuple π ι₀ O2).phiY
        ((s34r_padTuple π ι₀ O2).Q ((s34r_padAff π ι₀ π ι₀ h).base 0) ((s34r_padTuple π ι₀ O2).modPatch j).1
          ((s34r_padTuple π ι₀ O2).modPatch j).2 zt) j) t_t)) ↔
    (phase pt = ps ∧ opCompPhaseMap O1 h a b (phi2 pt) = phi1 ps ∧
      (∃ t_s : ℂ, t_s ≠ 0 ∧ phi1 ps = f1ContactToPhase (atlasCoord O1.phiY
        (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 zs) a) t_s) ∧
      (∃ t_t : ℂ, t_t ≠ 0 ∧ phi2 pt = f1ContactToPhase (atlasCoord O2.phiY
        (O2.Q (h.base 0) (O2.modPatch b).1 (O2.modPatch b).2 zt) b) t_t)) := by
  subst ea eb
  rw [s34r_opCompPhaseMap_eq hsec, s34r_atlasCoord_Q hsec O1, s34r_atlasCoord_Q hsec O2]
  exact Iff.rfl

/-- Reading a single-root slice line through its defining atlas line. -/
private lemma s34r_singleRead {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x) retained)
    {a : γ} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i) (hs : x ∈ ({x} : Set MPt))
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (A.V a)) {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hpW : p ∈ W) (v : H1SymbolSection W) (hW : W ⊆ h1SymbolCone (A.V a)) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x hs p hp (Quot.mk _ ⟨U, W, L, hpW, v⟩) =
      (A.line a).frame.line (x, h1ProjectiveAngleV1 p) (opModPrincipal 0 (A.standard a x v.val) p.1 p.2) := by
  subst hi
  show (h4SingleRootSliceLineV1 A hx rfl).frame.line (x, h1ProjectiveAngleV1 p)
    ((h4SingleRootSliceLineV1 A hx rfl).model x hs p hp (Quot.mk _ ⟨U, W, L, hpW, v⟩)) = _
  rw [(h4SingleRootSliceLineV1 A hx rfl).model_reads x hs p hp ⟨U, W, L, hpW, v⟩ hW]
  rfl
private def s34r_padRetainedStr {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x : MPt} {i : α} {V : Set H3ModQ} {ph phInv : F1PhasePt → F1PhasePt}
    {iso isoInv : OpModSec → OpModSec} (S : H1RetainedPhysicalStraighteningV1 O x (π i) V ph phInv iso isoInv) :
    H1RetainedPhysicalStraighteningV1 (s34r_padTuple π ι₀ O) x i V ph phInv iso isoInv :=
  ⟨S.center, S.angular, S.contains, S.rZ, S.rTheta, S.straight,
   (s34r_chosenStraight_iff hsec O x i _ _ _ _ _ _ _ _).mpr S.chosen, S.phasePair, S.inverse_phase, S.operatorPair,
   (s34r_opModDomLiftsInto_iff hsec O x i _ _).mpr S.lift⟩
private def s34r_unpadRetainedStr {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O : IndependentOperatorTuple α₀} {x : MPt} {i : α} {V : Set H3ModQ} {ph phInv : F1PhasePt → F1PhasePt}
    {iso isoInv : OpModSec → OpModSec} (S : H1RetainedPhysicalStraighteningV1 (s34r_padTuple π ι₀ O) x i V ph phInv iso isoInv) :
    H1RetainedPhysicalStraighteningV1 O x (π i) V ph phInv iso isoInv :=
  ⟨S.center, S.angular, S.contains, S.rZ, S.rTheta, S.straight,
   (s34r_chosenStraight_iff hsec O x i _ _ _ _ _ _ _ _).mp S.chosen, S.phasePair, S.inverse_phase, S.operatorPair,
   (s34r_opModDomLiftsInto_iff hsec O x i _ _).mp S.lift⟩
private def s34r_liftParent {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O1 O2 : IndependentOperatorTuple α₀} {h : CalibratedAffineHom α₀ α₀} {k : α₀ → α₀ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k) :
    H4FinitePhysicalParentV1 (s34r_padTuple π ι₀ O1) (s34r_padTuple π ι₀ O2)
      (s34r_padAff π ι₀ π ι₀ h) (fun i j => k (π i) (π j)) :=
  ⟨ι₀ P.i, ι₀ P.j, P.center, by rw [s34r_h4ModTgtAt_eq hsec hsec, hsec, hsec]; exact P.center_dom,
   P.radius, P.source, P.forward, P.reverse, P.angle, P.angleInv, P.lam, P.J,
   P.phi1, P.phi1Inv, P.phi2, P.phi2Inv, P.phase, P.iso1, P.iso1Inv, P.iso2, P.iso2Inv, P.transport, P.transportInv, by
    have hsp := P.spec
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1,
      by rw [s34r_h4ModSrcAt_eq hsec hsec, hsec, hsec]; exact hsp.2.2.2.1,
      by rw [s34r_h4ModTgtAt_eq hsec hsec, hsec, hsec]; exact hsp.2.2.2.2.1,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      fun q hq => let h1 := hsp.2.2.2.2.2.2.2.1 q hq
        ⟨h1.1, h1.2.1, (s34r_mapsToQQ hsec hsec O1 O2 h _ _ _ _ _ _ _ _).mpr
          (by rw [s34r_padPatch hsec O1 P.i, s34r_padPatch hsec O2 P.j]; exact h1.2.2)⟩,
      hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1,
      by simp only [s34r_opCompPhaseMap_eq hsec, hsec]; exact hsp.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun q hq t ht => (s34r_phaseConj_iff hsec O1 O2 h (hsec P.i) (hsec P.j) P.phase P.phi1 P.phi2 _ _ _ _).mpr
        (hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq t ht),
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun V1 V2 h1 h1s h2 h2s hM =>
        let hh := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 h1 h1s h2 h2s hM
        ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun U1 U2 L1 L2 hU2 hMp => by
          have H := hh.2.2.2.2 U1 U2 ((s34r_liftAt hsec O1 0 (hsec P.i) U1 _).mp L1)
            ((s34r_liftAt hsec O2 (h.base 0) (hsec P.j) U2 _).mp L2)
            (by simpa only [s34r_opCompDtgt_eq hsec, hsec] using hU2)
            (by simpa only [s34r_opCompPhaseMap_eq hsec, hsec] using hMp)
          rw [← hsec P.i, ← hsec P.j] at H
          exact H⟩,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨s34r_padRetainedStr hsec (O := h4RecenterPointV1 O1 0) (i := ι₀ P.i) (by rw [hsec]; exact hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.some)⟩,
      ⟨s34r_padRetainedStr hsec (O := O2) (i := ι₀ P.j) (by rw [hsec]; exact hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.some)⟩,
      fun {Xs Xt Qs Qt As At} Cs Ct hs ht hQo1 hQo2 hAs hAt => by
        let hCs0 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O1) id P.i Xs Qs As := s34r_unpadGermLine hsec (hsec P.i) Cs
        let hCt0 : H1SlitProjectiveGermLineV1 (fun _ : MPt => O2) id P.j Xt Qt At := s34r_unpadGermLine hsec (hsec P.j) Ct
        have hRes := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hCs0 hCt0 hs ht hQo1 hQo2 hAs hAt
        refine ⟨hRes.1, fun q hq => ?_⟩
        have hRq := hRes.2 q hq
        refine ⟨hRq.1, hRq.2.1, fun u hu ps pt hps hpt ha hb Va Vb hVa hVas hVb hVbs hMp Us Ut Ls Lt hpsW hptW v hv => ?_⟩
        exact hRq.2.2 u hu ps pt hps hpt ha hb Va Vb hVa hVas hVb hVbs hMp Us Ut
          ((s34r_liftAt hsec O1 0 (hsec P.i) Us _).mp Ls) ((s34r_liftAt hsec O2 (h.base 0) (hsec P.j) Ut _).mp Lt)
          hpsW hptW v hv⟩⟩
private def s34r_projParent {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    {O1 O2 : IndependentOperatorTuple α₀} {h : CalibratedAffineHom α₀ α₀} {k : α₀ → α₀ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 (s34r_padTuple π ι₀ O1) (s34r_padTuple π ι₀ O2)
      (s34r_padAff π ι₀ π ι₀ h) (fun i j => k (π i) (π j))) :
    H4FinitePhysicalParentV1 O1 O2 h k :=
  ⟨π P.i, π P.j, P.center, by have := P.center_dom; rwa [s34r_h4ModTgtAt_eq hsec hsec] at this,
   P.radius, P.source, P.forward, P.reverse, P.angle, P.angleInv, P.lam, P.J,
   P.phi1, P.phi1Inv, P.phi2, P.phi2Inv, P.phase, P.iso1, P.iso1Inv, P.iso2, P.iso2Inv, P.transport, P.transportInv, by
    have hsp := P.spec
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1,
      by have := hsp.2.2.2.1; rwa [s34r_h4ModSrcAt_eq hsec hsec] at this,
      by have := hsp.2.2.2.2.1; rwa [s34r_h4ModTgtAt_eq hsec hsec] at this,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      fun q hq => let h1 := hsp.2.2.2.2.2.2.2.1 q hq
        ⟨h1.1, h1.2.1, (s34r_mapsToQQ hsec hsec O1 O2 h _ _ _ _ _ _ _ _).mp h1.2.2⟩,
      hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1,
      by have := hsp.2.2.2.2.2.2.2.2.2.2.1; simpa only [s34r_opCompPhaseMap_eq hsec] using this,
      hsp.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun q hq t ht => (s34r_phaseConj_iff hsec O1 O2 h (i := P.i) (j := P.j) rfl rfl P.phase P.phi1 P.phi2 _ _ _ _).mp
        (hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq t ht),
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun V1 V2 h1 h1s h2 h2s hM =>
        let hh := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 h1 h1s h2 h2s hM
        ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun U1 U2 L1 L2 hU2 hMp =>
          hh.2.2.2.2 U1 U2 ((s34r_opModDomLiftsInto_iff hsec O1 0 P.i U1 _).mpr L1)
            ((s34r_opModDomLiftsInto_iff hsec O2 (h.base 0) P.j U2 _).mpr L2)
            (by simpa only [s34r_opCompDtgt_eq hsec] using hU2)
            (by simpa only [s34r_opCompPhaseMap_eq hsec] using hMp)⟩,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨s34r_unpadRetainedStr hsec (O := h4RecenterPointV1 O1 0) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.some⟩,
      ⟨s34r_unpadRetainedStr hsec (O := O2) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.some⟩,
      fun {Xs Xt Qs Qt As At} Cs Ct hs ht hQo1 hQo2 hAs hAt => by
        have hRes := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (s34r_padGermLine hsec (i := P.i) rfl Cs) (s34r_padGermLine hsec (i := P.j) rfl Ct) hs ht hQo1 hQo2 hAs hAt
        exact ⟨hRes.1, fun q hq => ⟨(hRes.2 q hq).1, (hRes.2 q hq).2.1,
          fun u hu ps pt hps hpt ha hb Va Vb hVa hVas hVb hVbs hMp Us Ut Ls Lt hpsW hptW v hv =>
            (hRes.2 q hq).2.2 u hu ps pt hps hpt ha hb Va Vb hVa hVas hVb hVbs hMp Us Ut
              ((s34r_opModDomLiftsInto_iff hsec O1 0 P.i Us _).mpr Ls)
              ((s34r_opModDomLiftsInto_iff hsec O2 (h.base 0) P.j Ut _).mpr Lt) hpsW hptW v hv⟩⟩⟩⟩
private def s34r_liftWindow {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γs γt : Type} [Fintype γs] [Fintype γt] {O1 O2 : IndependentOperatorTuple (Fin n₀)}
    {h : CalibratedAffineHom (Fin n₀) (Fin n₀)} {k : Fin n₀ → Fin n₀ → F1ZSym → F1ZSym}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => h.base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    H4RootedPhysicalSliceWindowV1
      (h := s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) h)
      (k := fun i j => k (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (s34r_padRootAtlas hn₀ hn hdiv Cs) (s34r_padRootAtlas hn₀ hn hdiv Ct) :=
  ⟨s34r_liftParent (s34r_pi_i0 hn₀ hn hdiv) R.P,
   (R.s, ⟨0, Nat.div_pos (Nat.le_of_dvd hn hdiv) hn₀⟩), (R.t, ⟨0, Nat.div_pos (Nat.le_of_dvd hn hdiv) hn₀⟩),
   by change s34r_padIdx hdiv (Cs.index R.s) _ = s34r_i0 hn hdiv R.P.i; rw [R.source_index]; exact s34r_padIdx_zero hn₀ hn hdiv R.P.i,
   by change s34r_padIdx hdiv (Ct.index R.t) _ = s34r_i0 hn hdiv R.P.j; rw [R.target_index]; exact s34r_padIdx_zero hn₀ hn hdiv R.P.j,
   R.source_base, R.target_base, R.center, R.radius, R.positive_radius, R.in_parent, R.in_target, R.in_source⟩
private def s34r_projWindow {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γs γt : Type} [Fintype γs] [Fintype γt] {O1 O2 : IndependentOperatorTuple (Fin n₀)}
    {h : CalibratedAffineHom (Fin n₀) (Fin n₀)} {k : Fin n₀ → Fin n₀ → F1ZSym → F1ZSym}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => h.base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (R : H4RootedPhysicalSliceWindowV1
      (h := s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) h)
      (k := fun i j => k (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (s34r_padRootAtlas hn₀ hn hdiv Cs) (s34r_padRootAtlas hn₀ hn hdiv Ct)) :
    H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct :=
  ⟨s34r_projParent (s34r_pi_i0 hn₀ hn hdiv) R.P, R.s.1, R.t.1,
   (s34r_pi_padIdx hn₀ hdiv (Cs.index R.s.1) R.s.2).symm.trans (congrArg (s34r_pi hn₀) R.source_index),
   (s34r_pi_padIdx hn₀ hdiv (Ct.index R.t.1) R.t.2).symm.trans (congrArg (s34r_pi hn₀) R.target_index),
   R.source_base, R.target_base, R.center, R.radius, R.positive_radius, R.in_parent, R.in_target, R.in_source⟩
private lemma s34r_slitComp_lift {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γs γt : Type} [Fintype γs] [Fintype γt] {O1 O2 : IndependentOperatorTuple (Fin n₀)}
    {h : CalibratedAffineHom (Fin n₀) (Fin n₀)} {k : Fin n₀ → Fin n₀ → F1ZSym → F1ZSym}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => h.base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (FMod : Fin n₀ → Fin n₀ → OpModSec → OpModSec)
    (hSlit : h4GluedSliceWindowSlitMarkComparisonV1 R FMod) :
    h4GluedSliceWindowSlitMarkComparisonV1 (s34r_liftWindow hn₀ hn hdiv R) (fun i j => FMod (s34r_pi hn₀ i) (s34r_pi hn₀ j)) := by
  have hsec := s34r_pi_i0 hn₀ hn hdiv
  refine ⟨fun q hq => ?_, fun q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  · obtain ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8, Ls, Lt⟩ := hSlit.1 q hq
    exact ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8,
      (s34r_liftAt hsec O1 0 (hsec R.P.i) Us _).mpr Ls, (s34r_liftAt hsec O2 (h.base 0) (hsec R.P.j) Ut _).mpr Lt⟩
  · have Ls0 := (s34r_liftAt hsec O1 0 (hsec R.P.i) Us _).mp Ls
    have Lt0 := (s34r_liftAt hsec O2 (h.base 0) (hsec R.P.j) Ut _).mp Lt
    obtain ⟨hf, hEq1, hEq2⟩ := hSlit.2 q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls0 Lt0 Is It zs zt hzs hzt hps hpt hs ht v
    have hf' : opModIsAnalytic 0 (h1SymbolCone Vt)
        (FMod (s34r_pi hn₀ (s34r_i0 hn hdiv R.P.i)) (s34r_pi hn₀ (s34r_i0 hn hdiv R.P.j)) v.val) := by
      rw [hsec, hsec]; exact hf
    have hVt2 : Vt ⊆ Ct.V R.t := fun _ hx => R.in_target (hVt hx)
    have hp1 : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cs.V R.s) := ⟨(hVs hs.1).2, hs.2⟩
    have hp2 : h1RootOpMarkV1 It zt ∈ h1SymbolCone (Ct.V R.t) := ⟨R.in_target (hVt ht.1), ht.2⟩
    have hM : (Ct.line R.t).frame.line (h.base 0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))
        (opModPrincipal 0 (Ct.standard R.t (h.base 0) (FMod (s34r_pi hn₀ (s34r_i0 hn hdiv R.P.i))
          (s34r_pi hn₀ (s34r_i0 hn hdiv R.P.j)) v.val)) (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2) =
        (Ct.line R.t).frame.line (h.base 0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))
        (opModPrincipal 0 (Ct.standard R.t (h.base 0) (FMod R.P.i R.P.j v.val)) (h1RootOpMarkV1 It zt).1
          (h1RootOpMarkV1 It zt).2) := by rw [hsec, hsec]
    have hSrc := congrArg (· * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs)
      ((s34r_singleRead (s34r_padRootAtlas hn₀ hn hdiv Cs) (s34r_liftWindow hn₀ hn hdiv R).source_base
        (s34r_liftWindow hn₀ hn hdiv R).source_index (Set.mem_singleton _) _ hp1 Ls hs v (s34r_coneMono hVs)).trans
        (s34r_singleRead Cs R.source_base R.source_index (Set.mem_singleton _) _ hp1 Ls0 hs v (s34r_coneMono hVs)).symm)
    have hTgt := congrArg (· * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt)
      ((s34r_singleRead (s34r_padRootAtlas hn₀ hn hdiv Ct) (s34r_liftWindow hn₀ hn hdiv R).target_base
        (s34r_liftWindow hn₀ hn hdiv R).target_index (Set.mem_singleton _) _ hp2 Lt ht ⟨_, hf'⟩ (s34r_coneMono' hVt2)).trans
        (hM.trans (s34r_singleRead Ct R.target_base R.target_index (Set.mem_singleton _) _ hp2 Lt0 ht ⟨_, hf⟩
          (s34r_coneMono' hVt2)).symm))
    have hCF : (s34r_liftWindow hn₀ hn hdiv R).contactFactor q = R.contactFactor q :=
      s34r_cf_eq hsec O1 O2 h (hsec R.P.i) (hsec R.P.j) (R.P.angle q 0, R.P.angle q 1) (q 0, q 1)
    have hKs := congrFun (s34r_sky_eq (ι₀ := s34r_i0 hn hdiv) O1 0 (hsec R.P.i)) (h1RootOpMarkV1 Is zs).1
    have hKt := congrFun (s34r_sky_eq (ι₀ := s34r_i0 hn hdiv) O2 (h.base 0) (hsec R.P.j)) (h1RootOpMarkV1 It zt).1
    have hU := s34r_unit_eq hsec O1 h (hsec R.P.i) (hsec R.P.j) (h1RootOpMarkV1 Is zs).1
    refine ⟨hf', (congrArg (· * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs) hTgt).trans (hEq1.trans
      (congrArg₂ (fun a b => O2.coneFrame (h.base 0) / O1.coneFrame 0 * a * b * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt)
        hCF.symm hSrc.symm)), fun hS => hTgt.trans ((hEq2 (hSrc.symm.trans (hS.trans
          (congrArg (fun c => c * O1.coneFrame 0 * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs) hKs)))).trans
      (congrArg₂ (fun u c => u⁻¹ * (c * O2.coneFrame (h.base 0)) * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt)
        hU.symm hKt.symm))⟩
private lemma s34r_slitComp_proj {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γs γt : Type} [Fintype γs] [Fintype γt] {O1 O2 : IndependentOperatorTuple (Fin n₀)}
    {h : CalibratedAffineHom (Fin n₀) (Fin n₀)} {k : Fin n₀ → Fin n₀ → F1ZSym → F1ZSym}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => h.base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (R : H4RootedPhysicalSliceWindowV1
      (h := s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) h)
      (k := fun i j => k (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (s34r_padRootAtlas hn₀ hn hdiv Cs) (s34r_padRootAtlas hn₀ hn hdiv Ct))
    (FMod : Fin n₀ → Fin n₀ → OpModSec → OpModSec)
    (hSlit : h4GluedSliceWindowSlitMarkComparisonV1 R (fun i j => FMod (s34r_pi hn₀ i) (s34r_pi hn₀ j))) :
    h4GluedSliceWindowSlitMarkComparisonV1 (s34r_projWindow hn₀ hn hdiv R) FMod := by
  have hsec := s34r_pi_i0 hn₀ hn hdiv
  refine ⟨fun q hq => ?_, fun q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  · obtain ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8, Ls, Lt⟩ := hSlit.1 q hq
    exact ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8,
      (s34r_opModDomLiftsInto_iff hsec O1 0 R.P.i Us _).mp Ls, (s34r_opModDomLiftsInto_iff hsec O2 (h.base 0) R.P.j Ut _).mp Lt⟩
  · have Ls1 := (s34r_opModDomLiftsInto_iff hsec O1 0 R.P.i Us _).mpr Ls
    have Lt1 := (s34r_opModDomLiftsInto_iff hsec O2 (h.base 0) R.P.j Ut _).mpr Lt
    obtain ⟨hf, hEq1, hEq2⟩ := hSlit.2 q hq Vs Vt hVso hVs hVto hVt hM1 hM2 Us Ut Ls1 Lt1 Is It zs zt hzs hzt hps hpt hs ht v
    have hVt2 : Vt ⊆ Ct.V R.t.1 := fun _ hx => R.in_target (hVt hx)
    have hp1 : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cs.V R.s.1) := ⟨(hVs hs.1).2, hs.2⟩
    have hp2 : h1RootOpMarkV1 It zt ∈ h1SymbolCone (Ct.V R.t.1) := ⟨R.in_target (hVt ht.1), ht.2⟩
    have hSrc := congrArg (· * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs)
      ((s34r_singleRead (s34r_padRootAtlas hn₀ hn hdiv Cs) R.source_base R.source_index (Set.mem_singleton _) _ hp1
        Ls1 hs v (s34r_coneMono hVs)).trans
        (s34r_singleRead Cs (s34r_projWindow hn₀ hn hdiv R).source_base (s34r_projWindow hn₀ hn hdiv R).source_index
          (Set.mem_singleton _) _ hp1 Ls hs v (s34r_coneMono hVs)).symm)
    have hTgt := congrArg (· * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt)
      ((s34r_singleRead (s34r_padRootAtlas hn₀ hn hdiv Ct) R.target_base R.target_index (Set.mem_singleton _) _ hp2
        Lt1 ht ⟨_, hf⟩ (s34r_coneMono' hVt2)).trans
        (s34r_singleRead Ct (s34r_projWindow hn₀ hn hdiv R).target_base (s34r_projWindow hn₀ hn hdiv R).target_index
          (Set.mem_singleton _) _ hp2 Lt ht ⟨_, hf⟩ (s34r_coneMono' hVt2)).symm)
    have hCF : R.contactFactor q = (s34r_projWindow hn₀ hn hdiv R).contactFactor q :=
      s34r_cf_eq hsec O1 O2 h (i := R.P.i) (j := R.P.j) rfl rfl (R.P.angle q 0, R.P.angle q 1) (q 0, q 1)
    have hU := s34r_unit_eq hsec O1 h (i := R.P.i) (j := R.P.j) rfl rfl (h1RootOpMarkV1 Is zs).1
    refine ⟨hf, (congrArg (· * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs) hTgt.symm).trans (hEq1.trans
      (congrArg₂ (fun a b => O2.coneFrame (h.base 0) / O1.coneFrame 0 * a * b * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt)
        hCF hSrc)), fun hS => hTgt.symm.trans ((hEq2 (hSrc.trans hS)).trans
      (congrArg (fun u => u⁻¹ * (O2.skyFrame (h.base 0) (s34r_pi hn₀ R.P.j) (h1RootOpMarkV1 It zt).1 *
        O2.coneFrame (h.base 0)) * h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt) hU))⟩

/-! ### Section 3: Rooted Physical Comparison and Real Structure Padding -/

/-! Field-level unfolding of the padded tuple (used only after the transport lemmas fire). -/

private lemma s34r_pt_phiY {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34r_padTuple π ι₀ O).phiY i j = O.phiY (π i) (π j) := rfl

private lemma s34r_pt_cY {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34r_padTuple π ι₀ O).cY i j = O.cY (π i) (π j) := rfl

private lemma s34r_pt_phiOp {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j : α) :
    (s34r_padTuple π ι₀ O).phiOp i j = O.phiOp (π i) (π j) := rfl

private lemma s34r_pt_COp {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i j k : α) :
    (s34r_padTuple π ι₀ O).COp i j k = O.COp (π i) (π j) (π k) := rfl

private lemma s34r_pt_modPatch {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (i : α) :
    (s34r_padTuple π ι₀ O).modPatch i = O.modPatch (π i) := rfl

private lemma s34r_pt_modAct {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (x : MPt) (i : α) :
    (s34r_padTuple π ι₀ O).modAct x i = O.modAct x (π i) := rfl

private lemma s34r_pt_tauMod {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (O : IndependentOperatorTuple α₀) (x : MPt) (i j : α) :
    (s34r_padTuple π ι₀ O).tauMod x i j = O.tauMod x (π i) (π j) := rfl

private lemma s34r_pad_isRootedPhysComp {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1) {γs γt : Type} [Fintype γs] [Fintype γt]
    {O1 O2 : IndependentOperatorTuple (Fin n₀)} {comp : OpPhysicalComparison (Fin n₀) (Fin n₀)}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => comp.affHom.base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (hC : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ : Point => (1 : Matrix Index Index ℂ)) id id comp Cs Ct) :
    IsRootedOpPhysicalComparisonV1 (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O1)
      (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O2) 1 (fun _ : Point => (1 : Matrix Index Index ℂ)) id id
      (s34r_padComp (s34r_pi hn₀) (s34r_i0 hn hdiv) comp) (s34r_padRootAtlas hn₀ hn hdiv Cs) (s34r_padRootAtlas hn₀ hn hdiv Ct) := by
  have hsec := s34r_pi_i0 hn₀ hn hdiv
  have hCA : (s34r_padComp (s34r_pi hn₀) (s34r_i0 hn hdiv) comp).affHom =
      s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) comp.affHom := rfl
  refine ⟨hPad.2.2.2.2.1 (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) hsec hsec O1 O2 1 _ id id comp.affHom comp.spin hC.1,
    hPad.2.1 (s34r_pi hn₀) (s34r_i0 hn hdiv) hsec O2 _ hC.2.1,
    fun a b z i hi => by
      rw [s34r_atlasCoord_Q hsec]; exact hC.2.2.1 a b z (s34r_pi hn₀ i) ((s34r_atlasInChart_Q hsec O1 0 a b z i).mp hi),
    fun a b z j hj => by
      rw [s34r_atlasCoord_Q hsec]; exact hC.2.2.2.1 a b z (s34r_pi hn₀ j) ((s34r_atlasInChart_Q hsec O2 _ a b z j).mp hj),
    fun i j => by
      rw [hCA, s34r_opCompDtgt_eq hsec, s34r_opCompPhaseMap_eq hsec]; exact hC.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j),
    fun i1 i2 j1 j2 => by
      rw [hCA, s34r_opCompDov_eq hsec, s34r_opCompPhaseMap_eq hsec]
      exact hC.2.2.2.2.2.1 (s34r_pi hn₀ i1) (s34r_pi hn₀ i2) (s34r_pi hn₀ j1) (s34r_pi hn₀ j2),
    fun i1 i2 i3 j1 j2 j3 => by
      rw [hCA, s34r_opCompD3_eq hsec]
      exact hC.2.2.2.2.2.2.1 (s34r_pi hn₀ i1) (s34r_pi hn₀ i2) (s34r_pi hn₀ i3) (s34r_pi hn₀ j1) (s34r_pi hn₀ j2) (s34r_pi hn₀ j3),
    fun i j =>
      ⟨fun Ws Wt hP => (hC.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j)).1 Ws Wt ((s34r_opCompModPair_iff hsec hsec O1 O2 comp.affHom i j Ws Wt).mp hP),
       let ⟨inv, hI⟩ := (hC.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j)).2.1
       ⟨inv, fun Ws Wt hB => hI Ws Wt ((s34r_opCompModBiPair_iff hsec hsec O1 O2 comp.affHom i j Ws Wt).mp hB)⟩,
       fun Us Ut Ws Wt hP hL1 hL2 hU hMp => (hC.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j)).2.2 Us Ut Ws Wt
         ((s34r_opCompModPair_iff hsec hsec O1 O2 comp.affHom i j Ws Wt).mp hP)
         ((s34r_opModDomLiftsInto_iff hsec O1 0 i Us Ws).mp hL1) ((s34r_opModDomLiftsInto_iff hsec O2 _ j Ut Wt).mp hL2)
         (by rw [hCA, s34r_opCompDtgt_eq hsec] at hU; exact hU)
         (by rw [hCA, s34r_opCompPhaseMap_eq hsec] at hMp; exact hMp)⟩,
    fun i1 i2 j1 j2 Ws Wov hWs hWsSub hWov hWovSub hMp =>
      hC.2.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i1) (s34r_pi hn₀ i2) (s34r_pi hn₀ j1) (s34r_pi hn₀ j2) Ws Wov hWs
        (by rw [hCA, s34r_opCompModDsrcV2_eq hsec hsec, s34r_opModDomOv_eq hsec] at hWsSub; exact hWsSub) hWov
        (by rw [hCA, s34r_opCompModDovV2_eq hsec hsec] at hWovSub; exact hWovSub)
        (fun pt' hpt' q1 hA => hMp pt' hpt' q1 ((s34r_mapsToQQ hsec hsec O1 O2 comp.affHom _ _ _ _ _ _ _ _).mpr hA)),
    hC.2.2.2.2.2.2.2.2.2.1, ?_⟩
  classical
  obtain ⟨cov, hCov, hSl⟩ := hC.2.2.2.2.2.2.2.2.2.2
  refine ⟨cov.image (s34r_liftWindow hn₀ hn hdiv), fun a b z => ?_, fun R' hR' => ?_⟩
  · obtain ⟨R, hRm, w, hP, hw⟩ := hCov a b z
    exact ⟨s34r_liftWindow hn₀ hn hdiv R, Finset.mem_image_of_mem _ hRm, w,
      (congrArg (fun m => P1P1Same a b z m.1 m.2 w) (s34r_padPatch hsec O2 R.P.j)).mpr hP, hw⟩
  · rcases Finset.mem_image.mp hR' with ⟨R, hRm, rfl⟩
    exact s34r_slitComp_lift hn₀ hn hdiv R comp.FMod (hSl R hRm)

private lemma s34r_pad_isRootedReal_fwd {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1) {γb γ : Type} [Fintype γb] [Fintype γ]
    {O : IndependentOperatorTuple (Fin n₀)} {J_aff : CalibratedAffineHom (Fin n₀) (Fin n₀)}
    {sw : Fin n₀ → Fin n₀} {JOp : Fin n₀ → F1ZSym → F1ZSym} {TOp : Fin n₀ → Fin n₀ → F1ZSym}
    {ZOp : Fin n₀ → F1ZSym} {jMod : Fin n₀ → OpModSec → OpModSec}
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γb) (fun _ : MPt => conjOpTuple O) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 c)}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (conjCalibratedAffineHom J_aff).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)}
    (hR : IsRootedOpRealStructureV1 O J_aff sw JOp TOp ZOp jMod Cbar C) :
    IsRootedOpRealStructureV1 (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O)
      (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff)
      (s34r_padSwap hn₀ hdiv sw) (fun i => JOp (s34r_pi hn₀ i)) (fun i j => TOp (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (fun i => ZOp (s34r_pi hn₀ i)) (fun i => jMod (s34r_pi hn₀ i))
      (s34r_padRootAtlas hn₀ hn hdiv Cbar) (s34r_padRootAtlas hn₀ hn hdiv C) := by
  have hsec := s34r_pi_i0 hn₀ hn hdiv; have hsw := s34r_pi_padSwap hn₀ hdiv sw
  have hCjO : conjOpTuple (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O) = s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) (conjOpTuple O) := rfl
  have hCjJ : conjCalibratedAffineHom (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff) = s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) (conjCalibratedAffineHom J_aff) := rfl
  refine ⟨hPad.2.2.2.2.2.1 (s34r_pi hn₀) (s34r_i0 hn hdiv) hsec O J_aff hR.1, s34r_padSwap_comp hn₀ hdiv sw sw hR.2.1,
    fun a b z i hi => by
      rw [hCjO, s34r_atlasCoord_Q hsec]
      exact hR.2.2.1 a b z (s34r_pi hn₀ i) ((s34r_atlasInChart_Q hsec (conjOpTuple O) 0 a b z i).mp hi),
    fun a b z j hj => by
      rw [s34r_atlasCoord_Q hsec]; exact hR.2.2.2.1 a b z (s34r_pi hn₀ j) ((s34r_atlasInChart_Q hsec O 0 a b z j).mp hj),
    fun a b z t ht => let ⟨i₀, hi₀, hq⟩ := hR.2.2.2.2.1 a b z t ht
      ⟨s34r_i0 hn hdiv i₀, (s34r_atlasInChart_Q hsec O 0 a b z _).mpr (by rw [hsec]; exact hi₀),
        by simp only [s34r_opRealDsq_eq hsec O J_aff hsw, s34r_atlasCoord_Q hsec, hsec]; exact hq⟩,
    fun i => by
      simp only [hCjO, hCjJ, s34r_opCompDtgt_eq hsec, s34r_opCompPhaseMap_eq hsec, s34r_opRealDsq_eq hsec O J_aff hsw, hsw]
      exact hR.2.2.2.2.2.1 (s34r_pi hn₀ i),
    fun i j => by
      simp only [hCjO, hCjJ, s34r_opCompDov_eq hsec, s34r_opCompPhaseMap_eq hsec, s34r_pt_phiY, s34r_pt_cY, s34r_pt_phiOp, hsw]
      exact hR.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j),
    fun i j k => by
      simp only [hCjO, hCjJ, s34r_opCompD3_eq hsec, s34r_pt_phiOp, s34r_pt_COp, hsw]
      exact hR.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j) (s34r_pi hn₀ k),
    fun i => by
      simp only [hCjO, hCjJ, s34r_opCompModPair_iff hsec hsec, s34r_opCompModBiPair_iff hsec hsec,
        s34r_opModDomLiftsInto_iff hsec, s34r_opCompDtgt_eq hsec, s34r_opCompPhaseMap_eq hsec, s34r_pt_modAct,
        s34r_opRealDmodSq_eq hsec O J_aff hsw, hsw]
      exact hR.2.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i),
    fun i j => by
      simp only [hCjO, hCjJ, s34r_opCompModDsrcV2_eq hsec hsec, s34r_opModDomOv_eq hsec, s34r_opCompModDovV2_eq hsec hsec,
        s34r_mapsToQQ hsec hsec, s34r_pt_modPatch, s34r_pt_modAct, s34r_pt_tauMod, hsw]
      exact hR.2.2.2.2.2.2.2.2.2.1 (s34r_pi hn₀ i) (s34r_pi hn₀ j),
    hR.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  classical
  obtain ⟨cov, hSwCov, hCov, hSl⟩ := hR.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨cov.image (s34r_liftWindow hn₀ hn hdiv), ?_, ?_, ?_⟩
  · intro R' hR'; rcases Finset.mem_image.mp hR' with ⟨R, hRm, rfl⟩
    change s34r_i0 hn hdiv R.P.j = s34r_padSwap hn₀ hdiv sw (s34r_i0 hn hdiv R.P.i)
    rw [s34r_padSwap_i0 hn₀ hn hdiv sw R.P.i, hSwCov R hRm]
  · intro a b z; obtain ⟨R, hRm, w, hP, hw⟩ := hCov a b z
    exact ⟨s34r_liftWindow hn₀ hn hdiv R, Finset.mem_image_of_mem _ hRm, w,
      (congrArg (fun m => P1P1Same a b z m.1 m.2 w) (s34r_padPatch hsec O R.P.j)).mpr hP, hw⟩
  · intro R' hR'; rcases Finset.mem_image.mp hR' with ⟨R, hRm, rfl⟩
    exact s34r_slitComp_lift hn₀ hn hdiv R (fun i _ => jMod i) (hSl R hRm)

private lemma s34r_pad_isRootedReal_bwd {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    {γb γ : Type} [Fintype γb] [Fintype γ] {O : IndependentOperatorTuple (Fin n₀)}
    {J_aff : CalibratedAffineHom (Fin n₀) (Fin n₀)} {sw : Fin n₀ → Fin n₀}
    {JOp : Fin n₀ → F1ZSym → F1ZSym} {TOp : Fin n₀ → Fin n₀ → F1ZSym}
    {ZOp : Fin n₀ → F1ZSym} {jMod : Fin n₀ → OpModSec → OpModSec}
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γb) (fun _ : MPt => conjOpTuple O) (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 c)}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (conjCalibratedAffineHom J_aff).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)}
    (hR0 : IsRootedOpRealStructureV1 O J_aff sw JOp TOp ZOp jMod Cbar C) (s : ℂ)
    (hRp : IsRootedOpRealStructureV1 (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O)
      (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff)
      (s34r_padSwap hn₀ hdiv sw) (fun i => JOp (s34r_pi hn₀ i)) (fun i j => TOp (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (fun i => ZOp (s34r_pi hn₀ i)) (fun i v => opModSmul s (jMod (s34r_pi hn₀ i) v))
      (s34r_padRootAtlas hn₀ hn hdiv Cbar) (s34r_padRootAtlas hn₀ hn hdiv C)) :
    IsRootedOpRealStructureV1 O J_aff sw JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C := by
  have hsec := s34r_pi_i0 hn₀ hn hdiv; have hsw := s34r_pi_padSwap hn₀ hdiv sw
  have hCjO : conjOpTuple (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O) = s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) (conjOpTuple O) := rfl
  have hCjJ : conjCalibratedAffineHom (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff) = s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) (conjCalibratedAffineHom J_aff) := rfl
  refine ⟨hR0.1, hR0.2.1, hR0.2.2.1, hR0.2.2.2.1, hR0.2.2.2.2.1, hR0.2.2.2.2.2.1, hR0.2.2.2.2.2.2.1, hR0.2.2.2.2.2.2.2.1,
    fun i₀ => by
      have h := hRp.2.2.2.2.2.2.2.2.1 (s34r_i0 hn hdiv i₀)
      simp only [hCjO, hCjJ, s34r_opCompModPair_iff hsec hsec, s34r_opCompModBiPair_iff hsec hsec,
        s34r_opModDomLiftsInto_iff hsec, s34r_opCompDtgt_eq hsec, s34r_opCompPhaseMap_eq hsec, s34r_pt_modAct,
        s34r_opRealDmodSq_eq hsec O J_aff hsw, hsw, hsec] at h
      exact h,
    fun i₀ j₀ => by
      have h := hRp.2.2.2.2.2.2.2.2.2.1 (s34r_i0 hn hdiv i₀) (s34r_i0 hn hdiv j₀)
      simp only [hCjO, hCjJ, s34r_opCompModDsrcV2_eq hsec hsec, s34r_opModDomOv_eq hsec, s34r_opCompModDovV2_eq hsec hsec,
        s34r_mapsToQQ hsec hsec, s34r_pt_modPatch, s34r_pt_modAct, s34r_pt_tauMod, hsw, hsec] at h
      exact h,
    hR0.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  classical
  obtain ⟨cov, hSwCov, hCov, hSl⟩ := hRp.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨cov.image (s34r_projWindow hn₀ hn hdiv (h := conjCalibratedAffineHom J_aff) (k := fun i _ => JOp i)), ?_, ?_, ?_⟩
  · intro R' hR'; rcases Finset.mem_image.mp hR' with ⟨R, hRm, rfl⟩
    change s34r_pi hn₀ R.P.j = sw (s34r_pi hn₀ R.P.i); rw [hSwCov R hRm, hsw]
  · intro a b z; obtain ⟨R, hRm, w, hP, hw⟩ := hCov a b z
    exact ⟨s34r_projWindow hn₀ hn hdiv (h := conjCalibratedAffineHom J_aff) (k := fun i _ => JOp i) R,
      Finset.mem_image_of_mem _ hRm, w, hP, hw⟩
  · intro R' hR'; rcases Finset.mem_image.mp hR' with ⟨R, hRm, rfl⟩
    exact s34r_slitComp_proj hn₀ hn hdiv (h := conjCalibratedAffineHom J_aff) (k := fun i _ => JOp i) R
      (fun i _ v => opModSmul s (jMod i v)) (hSl R hRm)

/-! ### Section 4: Main Theorem (`S_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1_v1`) -/

private lemma s34r_bwdPad {α₀ α : Type} {π : α → α₀} {ι₀ : α₀ → α} (hsec : ∀ a, π (ι₀ a) = a)
    (O : IndependentOperatorTuple α₀) (y : MPt) {i : α} {k : α₀} (e : π i = k) (p : (ℂ × ℂ) × ℂ)
    (Ub : Set F1PhasePt) (Wb : Set ((ℂ × ℂ) × ℂ)) (r : OpModSec) (X : H1RootGermV1 O y k p)
    (H : ∃ (L : OpModDomLiftsInto O y k (Ub ∩ O.UOp k) (Wb ∩ O.modDom y k)) (hW : p ∈ Wb ∩ O.modDom y k)
      (hv : opModIsAnalytic 0 (Wb ∩ O.modDom y k) r), X = Quot.mk _ ⟨_, _, L, hW, ⟨r, hv⟩⟩) :
    ∃ (L : OpModDomLiftsInto (s34r_padTuple π ι₀ O) y i (Ub ∩ (s34r_padTuple π ι₀ O).UOp i)
        (Wb ∩ (s34r_padTuple π ι₀ O).modDom y i)) (hW : p ∈ Wb ∩ (s34r_padTuple π ι₀ O).modDom y i)
      (hv : opModIsAnalytic 0 (Wb ∩ (s34r_padTuple π ι₀ O).modDom y i) r),
      (s34r_rootGermEquiv hsec O y e p).symm X = Quot.mk _ ⟨_, _, L, hW, ⟨r, hv⟩⟩ := by
  subst e
  obtain ⟨L, hW, hv, hX⟩ := H
  exact ⟨(s34r_liftAt hsec O y rfl _ _).mpr L, hW, hv, by rw [hX]; rfl⟩

private lemma s34r_physX {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1) {γs γt : Type} [Fintype γs] [Fintype γt]
    {O1 O2 : IndependentOperatorTuple (Fin n₀)} {comp : OpPhysicalComparison (Fin n₀) (Fin n₀)}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γs) (fun _ : MPt => O1) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 c)} {x0 : MPt} (e : x0 = comp.affHom.base 0)
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2) (fun _ : MPt => x0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)}
    (hC : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ : Point => (1 : Matrix Index Index ℂ)) id id comp Cs
      (Eq.rec (motive := fun (x : MPt) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γt) (fun _ : MPt => O2)
        (fun _ : MPt => x) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 c)) C e)) :
    IsRootedOpPhysicalComparisonV1 (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O1)
      (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O2) 1 (fun _ : Point => (1 : Matrix Index Index ℂ)) id id
      (s34r_padComp (s34r_pi hn₀) (s34r_i0 hn hdiv) comp) (s34r_padRootAtlas hn₀ hn hdiv Cs)
      (Eq.rec (motive := fun (x : MPt) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γt × Fin (n / n₀))
        (fun _ : MPt => s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O2) (fun _ : MPt => x)
        (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O2).modDom 0 c))
        (s34r_padRootAtlas hn₀ hn hdiv C) e) := by
  subst e; exact s34r_pad_isRootedPhysComp hn₀ hn hdiv hPad hC

private lemma s34r_realX {n₀ n : ℕ} (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1) {γb γ : Type} [Fintype γb] [Fintype γ]
    {T1 O : IndependentOperatorTuple (Fin n₀)} {H1 J_aff : CalibratedAffineHom (Fin n₀) (Fin n₀)}
    {sw : Fin n₀ → Fin n₀} {JOp : Fin n₀ → F1ZSym → F1ZSym} {TOp : Fin n₀ → Fin n₀ → F1ZSym}
    {ZOp : Fin n₀ → F1ZSym} {jMod : Fin n₀ → OpModSec → OpModSec} (e0 : T1 = O) (eH : H1 = J_aff)
    (e : s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) T1 = s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O)
    (eh : s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) H1 =
      s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γb) (fun _ : MPt => conjOpTuple T1) (fun _ : MPt => (0 : MPt))
      (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T1).modDom 0 c))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (conjCalibratedAffineHom H1).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c))
    (hR : IsRootedOpRealStructureV1 O J_aff sw JOp TOp ZOp jMod
      (Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n₀)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γb)
        (fun _ : MPt => conjOpTuple T) (fun _ : MPt => (0 : MPt))
        (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c)) Cbar e0)
      (Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n₀) (Fin n₀)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ)
        (fun _ : MPt => O) (fun _ : MPt => (conjCalibratedAffineHom H).base 0)
        (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) C eH)) :
    let PT := s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) O
    let Cb' := @Eq.rec _ (s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) T1)
      (fun (T : IndependentOperatorTuple (Fin n)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γb × Fin (n / n₀))
        (fun _ : MPt => conjOpTuple T) (fun _ : MPt => (0 : MPt))
        (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c)) (s34r_padRootAtlas hn₀ hn hdiv Cbar) _ e
    let C' := @Eq.rec _ (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) H1)
      (fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ × Fin (n / n₀))
        (fun _ : MPt => PT) (fun _ : MPt => (conjCalibratedAffineHom H).base 0)
        (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ PT.modDom 0 c)) (s34r_padRootAtlas hn₀ hn hdiv C) _ eh
    IsRootedOpRealStructureV1 PT (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff)
      (s34r_padSwap hn₀ hdiv sw) (fun i => JOp (s34r_pi hn₀ i)) (fun i j => TOp (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (fun i => ZOp (s34r_pi hn₀ i)) (fun i => jMod (s34r_pi hn₀ i)) Cb' C' ∧
    ∀ s : ℂ, IsRootedOpRealStructureV1 PT (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) J_aff)
      (s34r_padSwap hn₀ hdiv sw) (fun i => JOp (s34r_pi hn₀ i)) (fun i j => TOp (s34r_pi hn₀ i) (s34r_pi hn₀ j))
      (fun i => ZOp (s34r_pi hn₀ i)) (fun i v => opModSmul s (jMod (s34r_pi hn₀ i) v)) Cb' C' →
    IsRootedOpRealStructureV1 O J_aff sw JOp TOp ZOp (fun i v => opModSmul s (jMod i v))
      (Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n₀)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γb)
        (fun _ : MPt => conjOpTuple T) (fun _ : MPt => (0 : MPt))
        (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c)) Cbar e0)
      (Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n₀) (Fin n₀)) _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ)
        (fun _ : MPt => O) (fun _ : MPt => (conjCalibratedAffineHom H).base 0)
        (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) C eH) := by
  subst e0 eH
  exact ⟨s34r_pad_isRootedReal_fwd hn₀ hn hdiv hPad hR, fun s hS => s34r_pad_isRootedReal_bwd hn₀ hn hdiv hR s hS⟩

theorem S_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1_v1
    (hPad : T_h_4c2d_lorentz_family_pad_op_aff_v1) :
    T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ n₀ n hn₀ hn hdiv
    ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar JOp JOp_bar TOp ZOp ZOp_bar
    jMod jMod_bar comp p π' ι₀' pS pT pA pC pbar kP kPB kP' kPB' h5p
  have hsec := s34r_pi_i0 hn₀ hn hdiv
  have hsw := s34r_pi_padSwap hn₀ hdiv chartSwap (n := n)
  have hswb := s34r_pi_padSwap hn₀ hdiv chartSwapBar (n := n)
  rcases h5p with ⟨K_ep, K_epBar, γ, γBar, fγ, fγBar, C_p, Cbar_p, old_p, oldBar_p,
    hKep, hKepBar, hStdC, hStdCb, hOldIdx, hSameSlice, hLineC, hOldBar, hLineCb, hStdCbEq,
    hAngCb, hFlatC, hFlatCb, hCompAff, hCompSpin, hCompKF, hCompT, hPhys, hReal⟩
  refine ⟨K_ep, K_epBar, γ × Fin (n / n₀), γBar × Fin (n / n₀), inferInstance, inferInstance,
    s34r_padRootAtlas hn₀ hn hdiv C_p, s34r_padRootAtlas hn₀ hn hdiv Cbar_p, fun cb => old_p cb.1, fun cb => oldBar_p cb.1,
    hKep, hKepBar, fun cb => hStdC cb.1, fun cb => hStdCb cb.1,
    fun cb => ⟨(hOldIdx cb.1).1.trans (congrArg ref (s34r_pi_padIdx hn₀ hdiv (C_p.index cb.1) cb.2).symm), (hOldIdx cb.1).2⟩,
    ?_, fun cb s q => hLineC cb.1 s q,
    fun cb => ⟨(hOldBar cb.1).1.trans (congrArg refBar (s34r_pi_padIdx hn₀ hdiv (Cbar_p.index cb.1) cb.2).symm),
      (hOldBar cb.1).2⟩,
    fun cb q => hLineCb cb.1 q, fun cb => hStdCbEq cb.1,
    fun cb s hs pt hpt v hv => hAngCb cb.1 s hs pt hpt ⟨v.U, v.W, (s34r_liftAt hsec (conjOpTuple (R_bar pbar)) 0
      (s34r_pi_padIdx hn₀ hdiv (Cbar_p.index cb.1) cb.2) v.U v.W).mp v.lift, v.at_point, v.rep⟩ hv,
    hFlatC, hFlatCb,
    congrArg (s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv)) hCompAff, hCompSpin,
    fun i => ⟨(congrArg ((comp p).kOp (s34r_pi hn₀ i)) (hsw i)).trans (hCompKF (s34r_pi hn₀ i)).1,
      (congrArg ((comp p).FMod (s34r_pi hn₀ i)) (hsw i)).trans (hCompKF (s34r_pi hn₀ i)).2⟩,
    fun i₁ i₂ => (congrArg₂ ((comp p).TOp (s34r_pi hn₀ i₁) (s34r_pi hn₀ i₂)) (hsw i₁) (hsw i₂)).trans
      (hCompT (s34r_pi hn₀ i₁) (s34r_pi hn₀ i₂)),
    fun h_eq => ?_, fun hpReal h_R h_J hSwp hJOpp hZOpp hjModp => ?_⟩
  · refine ⟨fun cb => hSameSlice.1 cb.1, fun cb => hSameSlice.2.1 cb.1,
      fun cb s q => hSameSlice.2.2.1 cb.1 s q, fun cb s => hSameSlice.2.2.2.1 cb.1 s,
      fun cb s hs pt hpt => ?_⟩
    obtain ⟨hs₀, hp₀, e0, heRead, heFwd, heBwd⟩ := hSameSlice.2.2.2.2 cb.1 s hs pt hpt
    have h1 := s34r_pi_padIdx hn₀ hdiv (C_p.index cb.1) cb.2
    refine ⟨hs₀, hp₀, (s34r_rootGermEquiv hsec (R p) _ h1 pt).trans e0,
      fun q => Quot.inductionOn q fun r => heRead (Quot.mk _ ⟨r.U, r.W,
        (s34r_liftAt hsec (R p) _ h1 r.U r.W).mp r.lift, r.at_point, r.rep⟩),
      fun v => heFwd ⟨v.U, v.W, (s34r_liftAt hsec (R p) _ h1 v.U v.W).mp v.lift, v.at_point, v.rep⟩,
      fun v => s34r_bwdPad hsec (R p) _ h1 pt v.U v.W v.rep.val _ (heBwd v)⟩
  · exact s34r_physX hn₀ hn hdiv hPad h_eq.symm (hPhys h_eq)
  · have hR0 : R_bar pbar = R p := by
      have h1 : ∀ {T1 T2 : IndependentOperatorTuple (Fin n₀)}, s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) T1 =
          s34r_padTuple (s34r_pi hn₀) (s34r_i0 hn hdiv) T2 → T1 = T2 := by
        intro T1 T2 hEq; cases T1; cases T2; simp only [s34r_padTuple, IndependentOperatorTuple.mk.injEq] at hEq ⊢
        have f1 : ∀ {X : Type} {f g : Fin n₀ → X}, (fun i => f (s34r_pi hn₀ i)) = (fun i => g (s34r_pi hn₀ i)) → f = g := fun h => funext fun a => by simpa only [hsec] using congrFun h (s34r_i0 hn hdiv a)
        have f2 : ∀ {X : Type} {f g : Fin n₀ → Fin n₀ → X}, (fun i j => f (s34r_pi hn₀ i) (s34r_pi hn₀ j)) = (fun i j => g (s34r_pi hn₀ i) (s34r_pi hn₀ j)) → f = g := fun h => funext fun a => funext fun b => by simpa only [hsec] using congrFun (congrFun h (s34r_i0 hn hdiv a)) (s34r_i0 hn hdiv b)
        have f3 : ∀ {X : Type} {f g : Fin n₀ → Fin n₀ → Fin n₀ → X}, (fun i j k => f (s34r_pi hn₀ i) (s34r_pi hn₀ j) (s34r_pi hn₀ k)) = (fun i j k => g (s34r_pi hn₀ i) (s34r_pi hn₀ j) (s34r_pi hn₀ k)) → f = g := fun h => funext fun a => funext fun b => funext fun c => by simpa only [hsec] using congrFun (congrFun (congrFun h (s34r_i0 hn hdiv a)) (s34r_i0 hn hdiv b)) (s34r_i0 hn hdiv c)
        have f4 : ∀ {X : Type} {f g : Fin n₀ → Fin n₀ → Fin n₀ → Fin n₀ → X}, (fun i j k l => f (s34r_pi hn₀ i) (s34r_pi hn₀ j) (s34r_pi hn₀ k) (s34r_pi hn₀ l)) = (fun i j k l => g (s34r_pi hn₀ i) (s34r_pi hn₀ j) (s34r_pi hn₀ k) (s34r_pi hn₀ l)) → f = g := fun h => funext fun a => funext fun b => funext fun c => funext fun d => by simpa only [hsec] using congrFun (congrFun (congrFun (congrFun h (s34r_i0 hn hdiv a)) (s34r_i0 hn hdiv b)) (s34r_i0 hn hdiv c)) (s34r_i0 hn hdiv d)
        refine ⟨f1 hEq.1, f2 hEq.2.1, f3 hEq.2.2.1, f4 hEq.2.2.2.1, f2 hEq.2.2.2.2.1, f3 hEq.2.2.2.2.2.1,
          f1 hEq.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.2.1, f1 hEq.2.2.2.2.2.2.2.2.2.1,
          f2 hEq.2.2.2.2.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.2.2.2.2.2.1,
          funext fun x => funext fun a => funext fun b => funext fun z => by
            have hq := congrFun (congrFun (congrFun (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x) a) b) z
            exact Prod.ext (by simpa only [hsec] using congrArg (fun p => s34r_pi hn₀ p.1) hq) (congrArg Prod.snd hq :),
          funext fun x => funext fun a => funext fun b => funext fun z => f1 (congrFun (congrFun (congrFun (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x) a) b) z),
          hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, f1 hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          funext fun x => f1 (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x),
          funext fun x => f1 (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x),
          funext fun x => f2 (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x),
          f2 hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          f2 hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, f2 hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          funext fun x => funext fun a => by
            simpa only [hsec] using congrFun (congrFun hEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x) (s34r_i0 hn hdiv a)⟩
      exact h1 h_R
    have hJ0 : J_aff_bar pbar = J_aff p := by
      have h1 : ∀ {H1 H2 : CalibratedAffineHom (Fin n₀) (Fin n₀)}, s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) H1 = s34r_padAff (s34r_pi hn₀) (s34r_i0 hn hdiv) (s34r_pi hn₀) (s34r_i0 hn hdiv) H2 → H1 = H2 := by
        intro H1 H2 hEq; cases H1; cases H2; simp only [s34r_padAff, CalibratedAffineHom.mk.injEq] at hEq ⊢
        refine ⟨hEq.1, funext fun a => by simpa only [hsec] using congrFun hEq.2.1 (s34r_i0 hn hdiv a),
          funext fun a => by simpa only [hsec] using congrFun hEq.2.2.1 (s34r_i0 hn hdiv a),
          funext fun ⟨a, y⟩ => by have hq := congrFun hEq.2.2.2.1 (s34r_i0 hn hdiv a, y); exact Prod.ext (by simpa only [hsec] using congrArg (fun p => s34r_pi hn₀ p.1) hq) (by simpa only [hsec] using congrArg Prod.snd hq),
          funext fun ⟨a, y⟩ => by have hq := congrFun hEq.2.2.2.2.1 (s34r_i0 hn hdiv a, y); exact Prod.ext (by simpa only [hsec] using congrArg (fun p => s34r_pi hn₀ p.1) hq) (by simpa only [hsec] using congrArg Prod.snd hq),
          funext fun a => funext fun b => by simpa only [hsec] using congrFun (congrFun hEq.2.2.2.2.2.1 (s34r_i0 hn hdiv a)) (s34r_i0 hn hdiv b),
          funext fun a => funext fun b => by simpa only [hsec] using congrFun (congrFun hEq.2.2.2.2.2.2 (s34r_i0 hn hdiv a)) (s34r_i0 hn hdiv b)⟩
      exact h1 h_J

    have hSwp' : s34r_padSwap hn₀ hdiv chartSwapBar = s34r_padSwap hn₀ hdiv chartSwap := hSwp
    have hJOpp' : (fun i => JOp_bar p (s34r_pi hn₀ i)) = fun i => JOp p (s34r_pi hn₀ i) := hJOpp
    have hZOpp' : (fun i => ZOp_bar p (s34r_pi hn₀ i)) = fun i => ZOp p (s34r_pi hn₀ i) := hZOpp
    have hjModp' : (fun i => jMod_bar p (s34r_pi hn₀ i)) = fun i => jMod p (s34r_pi hn₀ i) := hjModp
    have hReal0 := hReal hpReal hR0 hJ0
      (funext fun a => by simpa only [hswb, hsw, hsec] using congrArg (fun f => s34r_pi hn₀ (f (s34r_i0 hn hdiv a))) hSwp')
      (funext fun a => by simpa only [hsec] using congrFun hJOpp' (s34r_i0 hn hdiv a))
      (funext fun a => by simpa only [hsec] using congrFun hZOpp' (s34r_i0 hn hdiv a))
      (funext fun a => by simpa only [hsec] using congrFun hjModp' (s34r_i0 hn hdiv a))
    have hX := s34r_realX hn₀ hn hdiv hPad hR0 hJ0 h_R h_J Cbar_p C_p hReal0.1
    exact ⟨hX.1, fun s hs hS => hReal0.2 s hs (hX.2 s hS)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
