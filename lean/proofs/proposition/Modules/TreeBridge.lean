import Mathlib

namespace CubicSharpness

open SimpleGraph

theorem reachable_respects_cut {V : Type*} {G : SimpleGraph V} {α : Type*} (label : V → α)
    (preserves : ∀ u v, G.Adj u v → label u = label v)
    {u v : V} (reachable : G.Reachable u v) : label u = label v := by
  obtain ⟨path⟩ := reachable
  induction path with
  | nil => rfl
  | cons edge _ inductionHypothesis => exact (preserves _ _ edge).trans inductionHypothesis

theorem bridge_of_cut {V : Type*} {G : SimpleGraph V} {α : Type*} (label : V → α)
    {x y : V} (separated : label x ≠ label y)
    (crosses : ∀ u v, G.Adj u v → label u ≠ label v → s(u,v) = s(x,y)) :
    G.IsBridge s(x,y) := by
  rw [SimpleGraph.isBridge_iff]
  intro reach
  apply separated
  refine reachable_respects_cut label (fun u v h => ?_) reach
  by_contra different
  obtain ⟨edge, avoids⟩ := h
  have hef := crosses u v edge different
  exact avoids ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hef, G.ne_of_adj edge⟩)

end CubicSharpness
