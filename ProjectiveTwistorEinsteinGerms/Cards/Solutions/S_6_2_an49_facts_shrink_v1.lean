module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_shrink
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_geom_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_conf_group
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an49_facts_shrink` (Section 6.2, Supplier #11)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem an17_state_col (v : Fin 2 → ℂ) (h : v 0 ≠ 0) : p57Column (an17State v) = v := by
  funext q
  fin_cases q
  · simp [p57Column, an17State, h]
  · simp [p57Column, an17State]

private theorem an17_optics_storedOpticalFalse (Y : StoredRayTuple ℂ)
    (X : K5Chart → P9Pt → ℂ → MPt) (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ) (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (i j : K5Chart) :
    storedOptical (an17Optics Y X τ Fm cu) i j false = an17OpticalMatrix τ Fm cu i j :=
  funext fun _ => Matrix.ext fun _ _ => rfl

private theorem an17_optics_opticalHit (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (z : P9Pt) :
    storedOptical (an17Optics Y X τ Fm cu) i j false z =
      opticalHitMatrix (fun _ : P9Pt => cu i j z)
        (fun _ => an17Optics Y X τ Fm cu (.hitTime i j) z) (fun t _ => Fm i j z t) z :=
  Matrix.ext fun _ _ => rfl

private theorem an17_optics_cauchy (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i : K5Chart) (z : P9Pt)
    (hσ : Y (.density false) (X i z 0) ≠ 0) :
    p57Column (an17State (an17Jet Y X i z)) = opticalCauchyJet (Y (.density false) ∘ X i z) 0 ∧
    p57Column (an17State (an17Jet Y X i z)) = fun q => an17Optics Y X τ Fm cu (.cauchy i q) z := by
  have h : p57Column (an17State (an17Jet Y X i z)) =
      opticalCauchyJet (Y (.density false) ∘ X i z) 0 :=
    an17_state_col (an17Jet Y X i z) hσ
  exact ⟨h, h⟩

private theorem an17_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem an17_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [an17_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]
  ring

private theorem an17_optics_adapt01 (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (si sj : P9Pt → P57State ℂ) (i j : K5Chart) (z : P9Pt) :
    (p57Adapt (φ i j) sj si (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1 =
      generationAffineDisplacement (Fm i j z (τ i j z)) (si z).1 (sj (φ i j z)).1 := by
  rw [an17_optics_storedOpticalFalse]
  exact an17_adapt01 (si z) (sj (φ i j z)) (cu i j z) (Fm i j z (τ i j z))

private theorem an17_optics_affine (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (i j : K5Chart) (z : P9Pt) (hφ : φ i j z = storedPoint Y i j z) (t : ℂ) :
    (∀ q : Fin 5, an17Optics Y X τ Fm cu (.affine i j q.castSucc) (z, t) =
      (p57AffineMap (φ i j) (fun _ => cu i j z) (fun _ => p57Translation
        ((p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
          (fun w => an17State (an17Jet Y X i w))
          (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1) (cu i j z)) (z, t)).1 q) ∧
    an17Optics Y X τ Fm cu (.affine i j (Fin.last 5)) (z, t) =
      (p57AffineMap (φ i j) (fun _ => cu i j z) (fun _ => p57Translation
        ((p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
          (fun w => an17State (an17Jet Y X i w))
          (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1) (cu i j z)) (z, t)).2 := by
  have hA : p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
      (fun w => an17State (an17Jet Y X i w))
      (storedOptical (an17Optics Y X τ Fm cu) i j false) z =
      p57Adapt (storedPoint Y i j) (fun w => an17State (an17Jet Y X j w))
        (fun w => an17State (an17Jet Y X i w)) (an17OpticalMatrix τ Fm cu i j) z := by
    rw [an17_optics_storedOpticalFalse]
    show (p57Frame (an17State (an17Jet Y X j (φ i j z))))⁻¹ * an17OpticalMatrix τ Fm cu i j z *
        p57Frame (an17State (an17Jet Y X i z)) =
      (p57Frame (an17State (an17Jet Y X j (storedPoint Y i j z))))⁻¹ *
        an17OpticalMatrix τ Fm cu i j z * p57Frame (an17State (an17Jet Y X i z))
    rw [hφ]
  have hP : ∀ (c : P9Pt → ℂˣ) (b : P9Pt → ℂ),
      p57AffineMap (φ i j) c b (z, t) = p57AffineMap (storedPoint Y i j) c b (z, t) := by
    intro c b
    show (φ i j z, (↑(c z)⁻¹ : ℂ) * t + b z) = (storedPoint Y i j z, (↑(c z)⁻¹ : ℂ) * t + b z)
    rw [hφ]
  rw [hA, hP]
  have hval : ∀ q : Fin 6, an17Optics Y X τ Fm cu (.affine i j q) (z, t) =
      an17AffineValue Y X τ Fm cu i j q (z, t) := fun _ => rfl
  refine ⟨fun q => ?_, ?_⟩
  · rw [hval]
    simp [an17AffineValue]
  · rw [hval]
    simp [an17AffineValue]

private theorem an17_freshOptics_of_facts {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {S : RayTuple K5Chart} {g : MetricField}
    (h : AN17OpticsAnalyticFacts P D Y X τ Fm cu S g) :
    IsLaunchFreshStoredOptics P D (an17Optics Y X τ Fm cu) S g := by
  obtain ⟨U₀, O, φ, α, c, Q, t₁, t₂, t₃, t₄, t₅⟩ := S
  unfold IsLaunchFreshStoredOptics
  intro i j z hz
  obtain ⟨A, B, w, e, f, U, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, hφ, hσi, hσj, h16⟩ :=
    h i j z hz
  obtain ⟨c11, c12⟩ := an17_optics_cauchy Y X τ Fm cu i z hσi
  obtain ⟨-, c13⟩ := an17_optics_cauchy Y X τ Fm cu j (φ i j z) hσj
  exact ⟨A, B, X i z, w, e, f, U, G, Fm i j z, cu i j z,
    fun z => an17State (an17Jet Y X i z), fun z => an17State (an17Jet Y X j z),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, an17_optics_opticalHit Y X τ Fm cu i j z, c11, c12, c13,
    an17_optics_adapt01 Y X τ Fm cu φ _ _ i j z,
    fun t _ => an17_optics_affine Y X τ Fm cu φ i j z hφ t, h16⟩

private theorem an49b_facts_shrink_of_conf {P : GenerationPresentation}
    {D₁ D₂ : GenerationDomains} (hDle : D₂.pointRadius ≤ D₁.pointRadius)
    {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {S : RayTuple K5Chart} {g : MetricField}
    (hF : AN17OpticsAnalyticFacts P D₁ Y X τ Fm cu S g)
    (hconf2 : ∀ i j, ∀ z ∈ S.2.1 i j,
      ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
          D₂.pointRadius / 2 →
        ‖storedEval Y false (hitBase (P.physicalChart j)
            (storedMoser Y j false (S.2.2.1 i j z)))‖ < D₂.pointRadius / 2 →
        ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧ τ i j z ∈ U' ∧
          ∀ u ∈ U', X i z u ∈ Metric.ball (0 : MPt) D₂.pointRadius) :
    AN17OpticsAnalyticFacts P D₂ Y X τ Fm cu S g := by
  obtain ⟨U_S, O_S, φ_S, α_S, c_S, Q_S, t₁, t₂, t₃, t₄, t₅⟩ := S
  unfold AN17OpticsAnalyticFacts at hF ⊢
  intro i j z hz
  obtain ⟨A, B', w, e, f, U, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, hφ, hσi, hσj, h16⟩ :=
    hF i j z hz
  by_cases hE :
      ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
          D₂.pointRadius / 2 ∧
      ‖storedEval Y false (hitBase (P.physicalChart j)
          (storedMoser Y j false (φ_S i j z)))‖ < D₂.pointRadius / 2
  · obtain ⟨h0, h1'⟩ := hE
    have h0₁ : ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
        D₁.pointRadius / 2 := by linarith
    have h1₁ : ‖storedEval Y false (hitBase (P.physicalChart j)
        (storedMoser Y j false (φ_S i j z)))‖ < D₁.pointRadius / 2 := by linarith
    have hUc : Convex ℝ U := (h16 h0₁ h1₁).1
    obtain ⟨U', hU'o, hU'c, h0U', hτU', hU'ball⟩ := hconf2 i j z hz h0 h1'
    let U₁ : Set ℂ := U ∩ U'
    have hsub : U₁ ⊆ U := Set.inter_subset_left
    have hU₁o : IsOpen U₁ := h1.2.2.1.inter hU'o
    have hU₁c : Convex ℝ U₁ := hUc.inter hU'c
    refine ⟨A, B', w, e, f, U₁, G,
      ⟨h1.1, h1.2.1, hU₁o, h1.2.2.2.1.mono hsub, h1.2.2.2.2.1.mono hsub,
        h1.2.2.2.2.2.1.mono hsub, fun u hu => h1.2.2.2.2.2.2 u hu.1⟩,
      ⟨h2, hτU'⟩, hU₁c.isPreconnected,
      ⟨hU₁o, ⟨h4.2.1, h0U'⟩, h4.2.2.1, fun t ht => h4.2.2.2 t ht.1⟩,
      h5, h6, fun t ht => h7 t ht.1, h8, h9, hφ, hσi, hσj,
      fun _ _ => ⟨hU₁c, fun u hu => hU'ball u hu.2⟩⟩
  · exact ⟨A, B', w, e, f, U, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, hφ, hσi, hσj,
      fun h0 h1' => absurd ⟨h0, h1'⟩ hE⟩

/-- Proof of `T_6_2_an49_facts_shrink` from `T_6_2_an39_geom_group`, `T_6_2_an49_density_group`,
and `T_6_2_an39_conf_group`. -/
theorem S_6_2_an49_facts_shrink_v1
    (hG1 : T_6_2_an39_geom_group)
    (hG2 : T_6_2_an49_density_group)
    (hG13 : T_6_2_an39_conf_group) :
    T_6_2_an49_facts_shrink := by
  unfold T_6_2_an39_geom_group at hG1
  unfold T_6_2_an49_density_group at hG2
  unfold T_6_2_an39_conf_group at hG13
  unfold T_6_2_an49_facts_shrink
  intro k P a W hW p hpa ε hεW D₁ Y S O₀ φ₀ hO hφ hOeq hφeq ρX ρ δ₁ δ R₁ ρE Fm cu g
    hV hcanon hμV hIE hDens hEd hconf hEv hIv hcap left hwit
  dsimp only
  intro hF D _ hDle
  subst hO hφ
  obtain ⟨hδ₁, hR₁, hδR, h4, h4δ, h18, h18E, h5, hρT, hρXT, h2E, h600⟩ := hcap
  obtain ⟨E4, dens, tr, Sd, hev, hY, hda, hσS, htb, hSN, hEa, hE2⟩ := hDens
  have hFD : AN17OpticsAnalyticFacts P D Y
      (fun i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) Y ρX i z)
      (fun i j z => an20ChartUnit Y i z *
        an20Clock1 (an20Rate Y
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
          (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
            an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
              (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0))
      Fm cu S g := by
    refine an49b_facts_shrink_of_conf hDle hF ?_
    intro i j z hz h0 h1'
    rw [hOeq] at hz
    rw [hφeq] at h1'
    have h4pos : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * δ₁) := Metric.mem_ball_self (by linarith)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, htube, hμ, hIEi, hΓ0, ht₀, hΓ1, -⟩ :=
      hG1 hW hpa hεW Y D₁.chart hV hcanon hδR hR₁ left hμV hwit h4δ h18 hIE h18E h5
        hρT i j hz
    have hd := hG2 hW hpa hεW Y hcanon hδR hR₁ hρXT h2E (p, ε) E4 dens tr hev hY hda
      hσS htb hSN hEa hE2 i htube
    have ht₀4 : (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
        Metric.ball (0 : ℂ) (4 * δ₁) := Metric.ball_subset_ball (by linarith) ht₀
    exact hG13 hW hpa hεW Y hδ₁ h4 hcanon hδR hR₁ hρXT h600 hEd hconf
      (fun y hy => hEv y (lt_of_lt_of_le hy hDle)) (fun y hy => hIv y (lt_of_lt_of_le hy hDle))
      i j htube hμ (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
      hΓ0 (hIEi 0 h4pos) ht₀ hΓ1 (hIEi _ ht₀4) h0 h1'
  exact ⟨hFD, an17_freshOptics_of_facts hFD⟩

end ProjectiveTwistorEinsteinGerms.Cards
