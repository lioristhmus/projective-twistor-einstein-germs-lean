module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_core_first
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_optics_first
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit

/-!
# Proof card: analytic optics facts of replaced normalizer from core and physical graph (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators Classical

private def an49fcfPhysSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (x : MPt) (a b : Bool) (u : ℂ × ℂ) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)

private theorem an49fcf_ite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49fcf_ite_neg {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem an49fcf_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49fcf_pulledSkyRep_spec {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (x : MPt) (a b : Bool) (u : ℂ × ℂ)
    (hex : ∃ k, (an49fcfPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49fcfPhysSky Y Q₀ x a b u).1 k ∧
      φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 k (an49fcfPhysSky Y Q₀ x a b u).2 ∈
        storedMoser Y k false '' V k) :
    ∃ k p, p ∈ storedMoser Y k false '' V k ∧
      an49PulledSkyRep Y V O₀ φ₀ Q₀ x a b u = (k, storedMoser Y k true p) ∧
      ((k = (an49fcfPhysSky Y Q₀ x a b u).1 ∧ p = (an49fcfPhysSky Y Q₀ x a b u).2) ∨
        ((an49fcfPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49fcfPhysSky Y Q₀ x a b u).1 k ∧
          p = φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 k (an49fcfPhysSky Y Q₀ x a b u).2)) := by
  by_cases h1 : (an49fcfPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49fcfPhysSky Y Q₀ x a b u).1 false ''
        V (an49fcfPhysSky Y Q₀ x a b u).1
  · exact ⟨_, _, h1, an49fcf_ite_pos h1, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨hex.choose, _, hex.choose_spec.2, ?_, Or.inr ⟨hex.choose_spec.1, rfl⟩⟩
    exact (an49fcf_ite_neg h1).trans (an49fcf_dite_pos hex)

private theorem an49fcf_rep_read {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    (s1 : K5Chart) (s2 : P9Pt) (k j : K5Chart) (p : P9Pt)
    (hp : p ∈ storedMoser Y k false '' V k)
    (hcase : (k = s1 ∧ p = s2) ∨ (s2 ∈ O₀ s1 k ∧ p = φ₀ s1 k s2))
    (hj : s2 ∈ O₀ s1 j) (himg : φ₀ s1 j s2 ∈ storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀) (k, storedMoser Y k true p) j ∧
      atlasCoord (launchConjugateTransition Y φ₀) (k, storedMoser Y k true p) j =
        storedMoser Y j true (φ₀ s1 j s2) := by
  obtain ⟨v, hv, hMv⟩ := hp
  have hMi : storedMoser Y k true p = v := by
    rw [← hMv]
    exact left k v hv
  have hback : storedMoser Y k false (storedMoser Y k true p) = p := by
    rw [hMi, hMv]
  have hkj : p ∈ O₀ k j ∧ φ₀ k j p = φ₀ s1 j s2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
    · exact ⟨hj, rfl⟩
    · have hmap : φ₀ s1 k s2 ∈ O₀ k s1 := hatlas.2.2.2.2.1 s1 k hk
      have hinv : φ₀ k s1 (φ₀ s1 k s2) = s2 := hatlas.2.2.2.2.2.1 s1 k s2 hk
      have hco := hatlas.2.2.2.2.2.2.1 k s1 j (φ₀ s1 k s2) hmap (by rw [hinv]; exact hj)
      rw [hinv] at hco
      exact ⟨hco.1, hco.2.symm⟩
  refine ⟨?_, ?_⟩
  · show storedMoser Y k true p ∈ launchConjugateOverlap Y V O₀ φ₀ k j
    refine ⟨?_, ?_, ?_⟩
    · show storedMoser Y k true p ∈ V k
      rw [hMi]
      exact hv
    · show storedMoser Y k false (storedMoser Y k true p) ∈ O₀ k j
      rw [hback]
      exact hkj.1
    · show φ₀ k j (storedMoser Y k false (storedMoser Y k true p)) ∈
        storedMoser Y j false '' V j
      rw [hback, hkj.2]
      exact himg
  · show storedMoser Y j true (φ₀ k j (storedMoser Y k false (storedMoser Y k true p))) =
      storedMoser Y j true (φ₀ s1 j s2)
    rw [hback, hkj.2]

private theorem an49fcf_pulledSky_read {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (j : K5Chart)
    (hin : x ∈ Metric.ball (0 : MPt) r → (an49fcfPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49fcfPhysSky Y Q₀ x a b u).1 false '' V (an49fcfPhysSky Y Q₀ x a b u).1)
    (hj : (an49fcfPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49fcfPhysSky Y Q₀ x a b u).1 j)
    (himg : φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 j (an49fcfPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
        storedMoser Y j true
          (φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 j (an49fcfPhysSky Y Q₀ x a b u).2) := by
  by_cases hx : x ∈ Metric.ball (0 : MPt) r
  · have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        ((an49fcfPhysSky Y Q₀ x a b u).1,
          storedMoser Y (an49fcfPhysSky Y Q₀ x a b u).1 true (an49fcfPhysSky Y Q₀ x a b u).2) :=
      an49fcf_ite_pos hx
    rw [e]
    exact an49fcf_rep_read hatlas left _ _ _ j _ (hin hx) (Or.inl ⟨rfl, rfl⟩) hj himg
  · obtain ⟨k, p, hp, heq, hcase⟩ :=
      an49fcf_pulledSkyRep_spec (V := V) (O₀ := O₀) (φ₀ := φ₀) x a b u ⟨j, hj, himg⟩
    have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        (k, storedMoser Y k true p) :=
      (an49fcf_ite_neg hx).trans heq
    rw [e]
    exact an49fcf_rep_read hatlas left _ _ k j p hp hcase hj himg

private theorem an49fcf_hit_contact {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ launchConjugateOverlap Y V O₀ φ₀ i j)
    (hin : x ∈ Metric.ball (0 : MPt) r → (an49fcfPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49fcfPhysSky Y Q₀ x a b u).1 false '' V (an49fcfPhysSky Y Q₀ x a b u).1)
    (hi : (an49fcfPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49fcfPhysSky Y Q₀ x a b u).1 i)
    (hval : φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 i (an49fcfPhysSky Y Q₀ x a b u).2 =
      storedMoser Y i false z)
    (hφ : launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z) :
    ∀ s, Y (.contact i j s) z =
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j s := by
  obtain ⟨_, hzO, hzimg⟩ := hz
  have hco := hatlas.2.2.2.2.2.2.1 (an49fcfPhysSky Y Q₀ x a b u).1 i j
    (an49fcfPhysSky Y Q₀ x a b u).2 hi (by rw [hval]; exact hzO)
  rw [hval] at hco
  have himg : φ₀ (an49fcfPhysSky Y Q₀ x a b u).1 j (an49fcfPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j := by
    rw [← hco.2]
    exact hzimg
  have h2 : atlasCoord (launchConjugateTransition Y φ₀)
      (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
      launchConjugateTransition Y φ₀ i j z := by
    have h := (an49fcf_pulledSky_read (r := r) hatlas left j hin hco.1 himg).2
    refine h.trans ?_
    show storedMoser Y j true _ = storedMoser Y j true (φ₀ i j (storedMoser Y i false z))
    rw [hco.2]
  rw [hφ] at h2
  intro s
  exact (congrFun h2 s).symm

private theorem an49fcf_tsg_mono {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {j : ι} {zc : Fin 5 → ℂ} {a b : Bool}
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → (Fin 5 → ℂ)} {U V : Set ℂ}
    {S : ℂ → Fin 2 → Fin 2 → ℂ} (h : IsTangentSkyGraph O φ α Q j zc a b x w e f U S)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsTangentSkyGraph O φ α Q j zc a b x w e f V S := by
  obtain ⟨h1, h2, _, hx, hw, hS, h7⟩ := h
  exact ⟨h1, h2, hV, hx.mono hVU, hw.mono hVU, hS.mono hVU, fun u hu => h7 u (hVU hu)⟩

private theorem an49fcf_fund_mono {U V : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) (hVU : V ⊆ U) :
    IsOpticalFundamentalOn V κ F := by
  obtain ⟨_, _, hF0, hd⟩ := h
  exact ⟨hV, h0, hF0, fun t ht => hd t (hVU ht)⟩

private theorem an49fcf_opticsFacts_of_parts {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {g : MetricField}
    {U₀ : K5Chart → Set P9Pt} {O : K5Chart → K5Chart → Set P9Pt}
    {φ : K5Chart → K5Chart → P9Pt → P9Pt} {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    {c : K5Chart → K5Chart → P9Pt → ℂ} {Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    {t₁ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {t₂ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {t₃ t₄ t₅ : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (h : ∀ i j, ∀ z ∈ O i j,
      ∃ (A B : Bool) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt) (Ub : Set ℂ)
        (G : ℂ → Fin 2 → Fin 2 → ℂ),
        IsTangentSkyGraph O φ α Q i z A B (X i z) w e f Ub G ∧
        IsOpticalFundamentalOn Ub (opticalPotential G) (Fm i j z) ∧
        Convex ℝ Ub ∧ τ i j z ∈ Ub ∧
        storedEval Y true (X i z 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        storedEval Y true (X i z (τ i j z)) =
          hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
        (∀ t ∈ Ub, ∀ v : MPt,
          metricPair (generationAuxMetric Y g (X i z t)) (deriv (X i z) t) v =
            skyKod φ α Q (X i z t) v A B (w t) i) ∧
        (cu i j z : ℂ) = c i j z ∧
        (∀ s, Y (.contact i j s) z =
          atlasCoord φ (Q (X i z (τ i j z)) A B (w (τ i j z))) j s) ∧
        φ i j z = storedPoint Y i j z ∧
        Y (.density false) (X i z 0) ≠ 0 ∧ Y (.density false) (X j (φ i j z) 0) ≠ 0 ∧
        (‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
            D.pointRadius / 2 →
          ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)))‖ <
            D.pointRadius / 2 →
          ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧ τ i j z ∈ U' ∧
            ∀ u ∈ U', X i z u ∈ Metric.ball (0 : MPt) D.pointRadius)) :
    AN17OpticsAnalyticFacts P D Y X τ Fm cu (U₀, O, φ, α, c, Q, t₁, t₂, t₃, t₄, t₅) g := by
  intro i j z hz
  obtain ⟨A, B, w, e, f, Ub, G, h1, h4, hconv, hτ, h5, h6, h7, h8, h9, hφ, hσi, hσj, h16⟩ :=
    h i j z hz
  have hUb : IsOpen Ub := h1.2.2.1
  have h0 : (0 : ℂ) ∈ Ub := h4.2.1
  by_cases hsmall :
      ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
          D.pointRadius / 2 ∧
        ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)))‖ <
          D.pointRadius / 2
  · obtain ⟨U', hU', hconv', h0', hτ', hin'⟩ := h16 hsmall.1 hsmall.2
    have hV : IsOpen (Ub ∩ U') := hUb.inter hU'
    have hVc : Convex ℝ (Ub ∩ U') := hconv.inter hconv'
    refine ⟨A, B, w, e, f, Ub ∩ U', G, an49fcf_tsg_mono h1 hV Set.inter_subset_left, ⟨hτ, hτ'⟩,
      hVc.isPreconnected, an49fcf_fund_mono h4 hV ⟨h0, h0'⟩ Set.inter_subset_left, h5, h6,
      fun t ht v => h7 t ht.1 v, h8, h9, hφ, hσi, hσj, fun _ _ => ⟨hVc, fun u hu => hin' u hu.2⟩⟩
  · refine ⟨A, B, w, e, f, Ub, G, h1, hτ, hconv.isPreconnected, h4, h5, h6, h7, h8, h9, hφ, hσi,
      hσj, fun ha hb => absurd ⟨ha, hb⟩ hsmall⟩

private theorem an49fcf_left_of_prescribed {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) :
    ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v := by
  obtain ⟨_, _, hPj⟩ := hP
  exact fun k v hv => (hPj k v hv).2.2.1

private theorem an49fcf_hatlas_of_witness {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    IsHoloAtlas 5 (fun i => canonChart W.chartRadius (P.physicalChart i))
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart) := by
  obtain ⟨-, -, -, -, -, hall⟩ := hW
  obtain ⟨-, -, -, -, -, -, hray, -, hobj, -⟩ := hall p hp ε hε
  rw [hray] at hobj
  exact hobj.1.1.1

private theorem an49fcf_hitPhys {ι : Type} {O₀ : ι → ι → Set (Fin 5 → ℂ)}
    {φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α₀ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {i : ι} {zc : Fin 5 → ℂ}
    {A B : Bool} {x₀ : ℂ → MPt} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → (Fin 5 → ℂ)} {Dp : Set ℂ}
    {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ i zc A B x₀ w₀ e₀ f₀ Dp M) {t : ℂ} (ht : t ∈ Dp)
    (Y : StoredRayTuple ℂ) (x : MPt) (wl : ℂ × ℂ) (hev : storedEval Y true x = x₀ t)
    (hww : w₀ t = -wl) :
    (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).2 ∈
        O₀ (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).1 i ∧
      φ₀ (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).1 i
        (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).2 = zc := by
  obtain ⟨h1, h2, -⟩ := hphys.2.2.2.2.2.2 t ht
  rw [hww] at h1 h2
  rw [hev]
  exact ⟨h1, h2⟩

private theorem an49fcf_hin_of_same {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₁ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₁ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    (old : K5Chart × P9Pt) (j : K5Chart) (z : P9Pt)
    (hold : AtlasInChart O₀ old j) (hco : atlasCoord φ₀ old j = storedMoser Y j false z)
    (hsame : AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2) (j, z)) :
    old.2 ∈ storedMoser Y old.1 false '' V old.1 := by
  have h1 : storedMoser Y old.1 true old.2 ∈ V old.1 ∧
      storedMoser Y old.1 false (storedMoser Y old.1 true old.2) ∈ O₀ old.1 j ∧
      φ₀ old.1 j (storedMoser Y old.1 false (storedMoser Y old.1 true old.2)) ∈
        storedMoser Y j false '' V j := hsame.1
  have h2 : storedMoser Y j true (φ₀ old.1 j (storedMoser Y old.1 false
      (storedMoser Y old.1 true old.2))) = z := hsame.2
  obtain ⟨hv, hMv, z'', hz'', hz''eq⟩ := h1
  have hzz : z'' = z := by
    rw [← hz''eq, left j z'' hz''] at h2
    exact h2
  have hφ : φ₀ old.1 j (storedMoser Y old.1 false (storedMoser Y old.1 true old.2)) =
      φ₀ old.1 j old.2 := by
    rw [← hz''eq, hzz]
    exact hco.symm
  have hold' : old.2 ∈ O₀ old.1 j := hold
  have hback := congrArg (φ₀ j old.1) hφ
  rw [hatlas.2.2.2.2.2.1 old.1 j _ hMv, hatlas.2.2.2.2.2.1 old.1 j _ hold'] at hback
  exact ⟨_, hv, hback⟩

private theorem an49fcf_hin_of_pushed {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {U₀ U₁ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    {c₀ c₁ : K5Chart → K5Chart → P9Pt → ℂ} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    {G₀ G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H₀ H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {I₀ X₀ T₀ I X T : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (hatlas : IsHoloAtlas 5 U₁ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v)
    (hpush : IsPushedForwardSkies D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₁ Q₀ G H I X T)) :
    ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (an49fcfPhysSky Y Q₀ x a b u).2 ∈ storedMoser Y (an49fcfPhysSky Y Q₀ x a b u).1 false ''
        D.chart (an49fcfPhysSky Y Q₀ x a b u).1 := by
  unfold IsPushedForwardSkies an49NormalizedRay at hpush
  intro x hx a b u
  obtain ⟨j, z, _, hold, hco, hsame⟩ := hpush x hx a b u
  exact an49fcf_hin_of_same hatlas left (an49fcfPhysSky Y Q₀ x a b u) j z hold hco hsame

private theorem an49fcf_param {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (core : AN49LaunchCore P a W B) {p : GenerationParam k} (hp : p ∈ B.nearby) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc) :
    p ∈ a.base ∧ ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by
  refine ⟨core.1.2.2 hp, ?_⟩
  rw [Metric.mem_closedBall] at hε ⊢
  exact hε.trans core.2.2.2.1.le

private theorem an49fcf_hin_of_core {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hW : IsCartanGenerationWitness P a W) (core : AN49LaunchCore P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc)
    {c₁ : K5Chart → K5Chart → P9Pt → ℂ} {G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I X T : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (hray : B.ray p ε = an49NormalizedRay B.D (B.Y p ε)
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
      c₁ (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
      G H I X T) :
    ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (an49fcfPhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius P.physicalChart) x a b u).2 ∈
        storedMoser (B.Y p ε) (an49fcfPhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
          W.timeRadius W.chartRadius P.physicalChart) x a b u).1 false ''
          B.D.chart (an49fcfPhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
            W.timeRadius W.chartRadius P.physicalChart) x a b u).1 := by
  obtain ⟨hpb, hεW⟩ := an49fcf_param core hp hε
  have hP := (core.2.2.2.2.2 p hp ε hε).2.1
  have hpush := (core.2.2.2.2.2 p hp ε hε).2.2.2.2.2.1
  have hWray := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.2.2.2.1
  rw [hWray, hray] at hpush
  exact an49fcf_hin_of_pushed (an49fcf_hatlas_of_witness hW hpb hεW)
    (an49fcf_left_of_prescribed hP) hpush

private theorem an49fcf_swapRay_eq {k : ℕ} (B : AnalyticGenerationNormalization k)
    (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (p : GenerationParam k) (ε : ℂ) {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {c₁ : K5Chart → K5Chart → P9Pt → ℂ}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    {G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I X T : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (hray : B.ray p ε = an49NormalizedRay B.D (B.Y p ε) O₀ φ₀ c₁ Q₀ G H I X T)
    (hQout : Qout p ε = an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀) :
    (an49SwapSky B Qout).ray p ε =
      (B.D.chart, launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀,
        launchConjugateTransition (B.Y p ε) φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier (B.Y p ε) φ₀ c₁,
        an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
          (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀), G, H, I, X, T) := by
  show an49ReplaceSky (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) = _
  rw [hray, hQout]
  rfl

private theorem an49fcf_facts_chart {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {g : MetricField}
    {U₀ U₁ : K5Chart → Set P9Pt} {O : K5Chart → K5Chart → Set P9Pt}
    {φ : K5Chart → K5Chart → P9Pt → P9Pt} {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    {c : K5Chart → K5Chart → P9Pt → ℂ} {Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    {t₁ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {t₂ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {t₃ t₄ t₅ : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (h : AN17OpticsAnalyticFacts P D Y X τ Fm cu (U₀, O, φ, α, c, Q, t₁, t₂, t₃, t₄, t₅) g) :
    AN17OpticsAnalyticFacts P D Y X τ Fm cu (U₁, O, φ, α, c, Q, t₁, t₂, t₃, t₄, t₅) g := by
  unfold AN17OpticsAnalyticFacts at h ⊢
  exact h

private theorem an49fcf_hin_shift {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt} {x₀ : ℂ → MPt} {time : ℂ → ℂ}
    {U : Set ℂ} {x : ℂ → MPt} (A Bb : Bool)
    (hev : ∀ u ∈ U, storedEval Y true (x u) = x₀ (time u))
    (hin0 : ∀ y ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (an49fcfPhysSky Y Q₀ y a b u).2 ∈ storedMoser Y (an49fcfPhysSky Y Q₀ y a b u).1 false ''
        D.chart (an49fcfPhysSky Y Q₀ y a b u).1) :
    ∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius → ∀ w' : ℂ × ℂ,
      (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).2 ∈
        storedMoser Y (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).1 false ''
          D.chart (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).1 := by
  intro u hu hb w'
  have h1 := hin0 (x u) hb A Bb w'
  have e : an49fcfPhysSky Y Q₀ (x u) A Bb w' = Q₀ (x₀ (time u)) (!A) (!Bb) (-w') := by
    show Q₀ (storedEval Y true (x u)) (!A) (!Bb) (-w'.1, -w'.2) = _
    rw [hev u hu]
    rfl
  rw [e] at h1
  exact h1

theorem S_6_2_an49_facts_core_first_v1 :
    T_6_2_an49_optics_first → T_6_2_an35_sky_hit → T_6_2_an49_facts_core_first := by
  intro hOF hSkyHit k P a W B hW core p hp ε hε O₀ φ₀ Q₀ hO hφ hQ c₁ G₁ H₁ I₁ X₁ T₁ hray
    Qout hQout X τ Fm cu g h
  unfold T_6_2_an49_optics_first at hOF
  unfold T_6_2_an35_sky_hit at hSkyHit
  rw [an49fcf_swapRay_eq B Qout p ε hray hQout]
  subst hO hφ hQ
  obtain ⟨hpb, hεW⟩ := an49fcf_param core hp hε
  have hP := (core.2.2.2.2.2 p hp ε hε).2.1
  have hin := an49fcf_hin_of_core hW core hp hε hray
  have hatlas := an49fcf_hatlas_of_witness hW hpb hεW
  have hleft := an49fcf_left_of_prescribed hP
  have hflow := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.1
  refine an49fcf_facts_chart (U₀ := fun i => canonChart W.chartRadius (P.physicalChart i)) ?_
  refine an49fcf_opticsFacts_of_parts ?_
  intro i j z hz
  have hzc : z ∈ B.D.chart i := by
    obtain ⟨h0, -⟩ := hz
    exact h0
  obtain ⟨A, Bb, w, Ub, x₀, w₀, e₀, f₀, Dp, M, time, σX, m, he, hphys, hκ, hU, h0U, hmap, hdiff,
    hne, hm, htime0, hσ0, hclock, hopen, hMfA, hMiA, hμd, hα₀, hx, hw, hev, hww, hxr, hlab, hFm,
    hconv, hτ, c5, c6, c7, c8, c10, c11, c12, c13⟩ := h i j z hz
  have hjin : ∀ u ∈ Ub, ∀ᶠ w' in 𝓝 (w u),
      (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
          (x₀ (time u)) (!A) (!Bb) (-w')).2 ∈
        hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          (P.physicalChart (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart (x₀ (time u)) (!A) (!Bb) (-w')).1)
          (P.physicalChart i) :=
    fun u hu => hSkyHit.2.2.1 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
      (O₀ := fun k' l' => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart k') (P.physicalChart l'))
      (fun _ _ => rfl) i (!A) (!Bb) he (hxr u hu) (hlab u hu).1 (hlab u hu).2
  obtain ⟨h1, h4⟩ := hOF hP _ _ _ hatlas _ i z A Bb x₀ w₀ e₀ f₀ Dp M hphys hκ time Ub hU h0U
    hmap hdiff hne σX hm htime0 hσ0 hclock (X i z) w hzc hopen hMfA hMiA hμd hα₀ hx hw hev hww
    (an49fcf_hin_shift A Bb hev hin) hjin
  rw [← hFm] at h4
  obtain ⟨hi, hval⟩ := an49fcf_hitPhys hphys (hmap hτ) (B.Y p ε) (X i z (τ i j z)) (w (τ i j z))
    (hev _ hτ) (hww _ hτ)
  exact ⟨A, Bb, w, _, _, Ub, M ∘ time, h1, h4, hconv, hτ, c5, c6, c7, c8,
    an49fcf_hit_contact hatlas hleft i j z hz (fun hb => hin _ hb A Bb (w (τ i j z))) hi hval c10,
    c10, c11, c12, c13⟩

end ProjectiveTwistorEinsteinGerms.Cards
