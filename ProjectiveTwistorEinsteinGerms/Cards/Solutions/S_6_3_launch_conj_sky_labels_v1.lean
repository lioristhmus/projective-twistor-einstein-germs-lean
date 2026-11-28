module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_conj_sky_labels

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

open scoped Topology

private theorem k1cAtlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  obtain ⟨-, -, -, -, maps, inv, -, -⟩ := h
  obtain ⟨hp, hq⟩ := hpq
  refine ⟨?_, ?_⟩
  · rw [← hq]
    exact maps p.1 q.1 hp
  · rw [← hq]
    exact inv p.1 q.1 p.2 hp

private theorem k1cAtlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q)
    (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨-, -, -, -, -, -, cocycle, -⟩ := h
  obtain ⟨hp, hq⟩ := hpq
  obtain ⟨hq', hr⟩ := hqr
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by
    rw [hq]
    exact hq'
  obtain ⟨hpr, heq⟩ := cocycle p.1 q.1 r.1 p.2 hp hmem
  refine ⟨hpr, ?_⟩
  rw [← heq, hq, hr]

private theorem k1cP1Same_neg (a : Bool) (z : ℂ) (a' : Bool) (z' : ℂ) :
    P1Same (!a) (-z) (!a') (-z') ↔ P1Same a z a' z' := by
  unfold P1Same
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨by cases a <;> cases a' <;> simp_all, neg_inj.mp h2⟩
    · refine Or.inr ⟨by cases a <;> cases a' <;> simp_all, fun h => h2 (by rw [h, neg_zero]), ?_⟩
      rw [inv_neg] at h3
      exact neg_inj.mp h3
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · refine Or.inr ⟨by cases a <;> cases a' <;> simp_all, neg_ne_zero.mpr h2, ?_⟩
      rw [h3, inv_neg]

private theorem k1cP1P1Same_neg (a b : Bool) (u : ℂ × ℂ) (a' b' : Bool) (u' : ℂ × ℂ) :
    P1P1Same (!a) (!b) (-u.1, -u.2) (!a') (!b') (-u'.1, -u'.2) ↔
      P1P1Same a b u a' b' u' :=
  and_congr (k1cP1Same_neg a u.1 a' u'.1) (k1cP1Same_neg b u.2 b' u'.2)

/-- K1 from the conjugated overlaps: compatibility and label injectivity pass from the
physical sky at `E⁻¹x` to the normalized sky at `x`. -/
private theorem launchConjSkyLabels {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {physical normalized : RayTuple K5Chart}
    (push : IsPushedForwardSkies D Y physical normalized)
    (stored : IsLaunchChartNormalization P D Y physical normalized)
    (conj : IsConjugateNormalizedOverlaps D Y physical normalized)
    (leftInv : ∀ j, ∀ z ∈ D.chart j, storedMoser Y j true (storedMoser Y j false z) = z) :
    match physical, normalized with
    | (U₀, O₀, φ₀, _, _, Q₀, _, _, _, _, _), (U, O, φ, _, _, Q, _, _, _, _, _) =>
      IsHoloAtlas 5 U₀ O₀ φ₀ → IsHoloAtlas 5 U O φ →
      ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
        (IsSkyChartCompatible O₀ φ₀ (Q₀ (storedEval Y true x)) →
          IsSkyChartCompatible O φ (Q x)) ∧
        ((∀ a b u a' b' u',
            AtlasSame O₀ φ₀ (Q₀ (storedEval Y true x) a b u)
              (Q₀ (storedEval Y true x) a' b' u') → P1P1Same a b u a' b' u') →
          ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
            P1P1Same a b u a' b' u') := by
  obtain ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, _, _, _, _, _⟩ := physical
  obtain ⟨U, O, φ, α, c, Q, _, _, _, _, _⟩ := normalized
  obtain ⟨-, over, -⟩ := stored
  intro hA₀ hA x hx
  have rep : ∀ (a b : Bool) (u : ℂ × ℂ), ∃ j, ∃ z ∈ D.chart j,
      AtlasSame O₀ φ₀ (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2))
        (j, storedMoser Y j false z) ∧ AtlasSame O φ (Q x a b u) (j, z) := by
    intro a b u
    obtain ⟨j, z, hz, hin, hco, hs⟩ := push x hx a b u
    exact ⟨j, z, hz, ⟨hin, hco⟩, hs⟩
  refine ⟨fun compat₀ => ?_, fun inj₀ => ?_⟩
  · intro a b u a' b' u' hsame
    obtain ⟨j, z, hz, h0, h1⟩ := rep a b u
    obtain ⟨j', z', hz', h0', h1'⟩ := rep a' b' u'
    have hold := compat₀ _ _ _ _ _ _ ((k1cP1P1Same_neg a b u a' b' u').2 hsame)
    have hphys : AtlasSame O₀ φ₀ (j, storedMoser Y j false z) (j', storedMoser Y j' false z') :=
      k1cAtlasSame_trans hA₀ (k1cAtlasSame_trans hA₀ (k1cAtlasSame_symm hA₀ h0) hold) h0'
    obtain ⟨hw, hφw⟩ := hphys
    change φ₀ j j' (storedMoser Y j false z) = storedMoser Y j' false z' at hφw
    have hzO : z ∈ O j j' := by
      rw [conj j j']
      exact ⟨hz, hw, z', hz', hφw.symm⟩
    obtain ⟨-, -, hφ, -⟩ := over j j' z hzO
    have hjj : AtlasSame O φ (j, z) (j', z') := by
      refine ⟨hzO, ?_⟩
      change φ j j' z = z'
      rw [hφ, hφw, leftInv j' z' hz']
    exact k1cAtlasSame_trans hA (k1cAtlasSame_trans hA h1 hjj) (k1cAtlasSame_symm hA h1')
  · intro a b u a' b' u' hsame
    obtain ⟨j, z, hz, h0, h1⟩ := rep a b u
    obtain ⟨j', z', hz', h0', h1'⟩ := rep a' b' u'
    have hjj : AtlasSame O φ (j, z) (j', z') :=
      k1cAtlasSame_trans hA (k1cAtlasSame_trans hA (k1cAtlasSame_symm hA h1) hsame) h1'
    obtain ⟨hzO, hφz⟩ := hjj
    change φ j j' z = z' at hφz
    have hzO' := hzO
    rw [conj j j'] at hzO'
    obtain ⟨-, -, v, hv, hMv⟩ := hzO'
    obtain ⟨hw, -, hφ, -⟩ := over j j' z hzO
    have hzv : z' = v := by
      rw [← hφz, hφ, ← hMv, leftInv j' v hv]
    have hphys : AtlasSame O₀ φ₀ (j, storedMoser Y j false z) (j', storedMoser Y j' false z') := by
      refine ⟨hw, ?_⟩
      change φ₀ j j' (storedMoser Y j false z) = storedMoser Y j' false z'
      rw [hzv, hMv]
    have hold :=
      k1cAtlasSame_trans hA₀ (k1cAtlasSame_trans hA₀ h0 hphys) (k1cAtlasSame_symm hA₀ h0')
    exact (k1cP1P1Same_neg a b u a' b' u').1 (inj₀ _ _ _ _ _ _ hold)

/-- The card `T_6_3_launch_conj_sky_labels`. -/
theorem S_6_3_launch_conj_sky_labels_v1 :
    T_6_3_launch_conj_sky_labels := by
  unfold T_6_3_launch_conj_sky_labels
  intro P D Y physical normalized push stored conj leftInv
  exact @launchConjSkyLabels P D Y physical normalized push stored conj leftInv

end ProjectiveTwistorEinsteinGerms.Cards
