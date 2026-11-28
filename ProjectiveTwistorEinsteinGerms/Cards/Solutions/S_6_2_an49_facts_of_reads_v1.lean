module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_of_reads
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_concrete
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_geom_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_ray_clock_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_conf_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_moser_local
public import Mathlib.Tactic.Linarith

/-!
# Proof card: concrete analytic optics facts from core reads (Section 6.2, Supplier #10)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

theorem S_6_2_an49_facts_of_reads_v1 :
    T_6_2_an49_concrete → T_6_2_an39_geom_group → T_6_2_an49_density_group →
    T_6_2_an39_ray_clock_group → T_6_2_an39_conf_group → T_6_2_an39_moser_local →
      T_6_2_an49_facts_of_reads := by
  intro hC hG1 hG2 hGx hG13 hGm
  unfold T_6_2_an49_concrete at hC
  unfold T_6_2_an39_geom_group at hG1
  unfold T_6_2_an49_density_group at hG2
  unfold T_6_2_an39_ray_clock_group at hGx
  unfold T_6_2_an39_conf_group at hG13
  unfold T_6_2_an39_moser_local at hGm
  intro k P a W B hW core p hp ε hε hpa hεW
    O₀ φ₀ Q₀ hO hφ hQ c₁ G₁ H₁ I₁ X₁ T₁ hray Qout hQout ρX ρ δ₁ δ R₁ ρE cu g
    hcontact hcu hV hcanon hμV hIE hDens hEd hconf hEv hIv hcap left hwit
    hopen hAn hpar hH h7
  obtain ⟨E4, dens, tr, S, hev, hY, hda, hσS, htb, hSN, hEa, hE2⟩ := hDens
  obtain ⟨hδ, hR₁, hδR, h4, h4δ, h18, h18E, h5, hρT, hρXT, h2E, h600⟩ := hcap
  subst hO hφ hQ
  refine hC hW core hp hε rfl rfl rfl hray Qout hQout
    hδ h4 rfl rfl rfl hcontact hcu ?_
  intro i j z hz
  have h4pos : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * δ₁) := Metric.mem_ball_self (by linarith)
  obtain ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hw₀, hlab, hxr, -, htube, hμ, hIEi, hΓ0, ht₀,
    hΓ1, hz'V, hμj, hΓ0j, hIEj⟩ :=
    hG1 hW hpa hεW (B.Y p ε) B.D.chart hV hcanon hδR hR₁ left hμV hwit h4δ h18 hIE h18E h5
      hρT i j hz
  have hd := hG2 hW hpa hεW (B.Y p ε) hcanon hδR hR₁ hρXT h2E (p, ε) E4 dens tr hev hY hda
    hσS htb hSN hEa hE2 i htube
  have hdj := hG2 hW hpa hεW (B.Y p ε) hcanon hδR hR₁ hρXT h2E (p, ε) E4 dens tr hev hY hda
    hσS htb hSN hEa hE2 j (hV j _ hz'V)
  have hΦ : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => (B.Y p ε) (.density false) (storedEval (B.Y p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s))) t :=
    fun t ht => (hd t ht).1
  have hb : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      ‖(B.Y p ε) (.density false) (storedEval (B.Y p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t)) ^ 2 - 1‖ ≤
        1 / 2 :=
    fun t ht => (hd t ht).2
  have ht₀4 : (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      Metric.ball (0 : ℂ) (4 * δ₁) :=
    Metric.ball_subset_ball (by linarith) ht₀
  obtain ⟨hx, hevx⟩ := hGx hW hpa hεW (B.Y p ε) hδ h4 hcanon hδR hR₁ hρXT h2E
    hEd i htube hμ hΦ hb hIEi
  have h13 := hG13 hW hpa hεW (B.Y p ε) hδ h4 hcanon hδR hR₁ hρXT h600 hEd
    hconf hEv hIv i j htube hμ hΦ hb hΓ0 (hIEi 0 h4pos) ht₀ hΓ1 (hIEi _ ht₀4)
  obtain ⟨hzf, hzi, hzμ⟩ := hpar i j z hz
  obtain ⟨hMfA, hMiA, hμd, hα₀⟩ :=
    hGm hW hpa hεW hAn hp hε i hzf hzi hzμ (hH i _ htube)
  have hfj : DifferentiableOn ℂ (an20Rate (B.Y p ε) (an20PhysRay P.physicalChart (W.frame p ε)
      (W.geodesic p ε) (B.Y p ε) j (launchConjugateTransition (B.Y p ε)
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart) i j z)))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => (((hdj t ht).1).differentiableAt.pow 2).differentiableWithinAt
  have h7' := h7 i j z hz A Bb w₀ e₀ f₀ M he hphys hlab
  rw [hQout] at h7'
  unfold AN49PointBundle
  exact ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hΦ, hb, hμ, hopen i, hMfA, hMiA, hμd, hα₀, hw₀,
    hlab, hxr, hx, hevx, h7', hΓ0, hIEi 0 h4pos, ht₀, hΓ1, hIEi _ ht₀4, hfj,
    fun t ht => (hdj t ht).2, hμj, hΓ0j, hIEj 0 h4pos, h13⟩

end ProjectiveTwistorEinsteinGerms.Cards
