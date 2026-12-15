module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_jacobi_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_screen_ricci

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_metric_jacobi_potential_v1 (graph : T_5_3_jacobi_graph_curvature)
    (ricci : T_5_3_metric_screen_ricci) : T_5_3_metric_jacobi_potential := by
  intro g x F Y Z u hg hd hs hf hframe hY hZ hdet hw k E hode
  exact (graph Y Z (opticalScreenCurvature g x k E) u hY hZ hdet hw hode).2.2.2.trans
    (congrArg ((1/2 : ℂ) * ·) (ricci g x F hg hd hs hf hframe))

end ProjectiveTwistorEinsteinGerms.Cards
