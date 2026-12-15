import Mathlib

namespace CubicSharpness

open SimpleGraph

def subdividedAdj {V : Type*} (G : SimpleGraph V) (x y : V) : Option V → Option V → Prop
  | some u, some v => G.Adj u v ∧ s(u,v) ≠ s(x,y)
  | none, some v => v = x ∨ v = y
  | some u, none => u = x ∨ u = y
  | none, none => False

def subdivide {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj := subdividedAdj G x y
  symm := by
    constructor
    rintro (_|u) (_|v) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by simpa only [Sym2.eq_swap (a:=v) (b:=u)] using h.2⟩
  loopless := by
    constructor
    rintro (_|v) h
    · exact h
    · exact G.loopless.irrefl v h.1

theorem subdivide_mono {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (x y : V) :
    subdivide G x y ≤ subdivide H x y := by
  rintro (_|u) (_|v) hedge
  · exact hedge
  · exact hedge
  · exact hedge
  · exact ⟨h hedge.1, hedge.2⟩

theorem reachable_after_subdivision {V : Type*} {G : SimpleGraph V} (x y : V) {u v : V}
    (hp : G.Reachable u v) : (subdivide G x y).Reachable (some u) (some v) := by
  obtain ⟨path⟩ := hp
  induction path with
  | nil => exact Reachable.refl _
  | @cons u v w edge _ ih =>
    apply Reachable.trans _ ih
    by_cases h : s(u,v) = s(x,y)
    · have hx : u = x ∨ u = y := by
        have he : u ∈ s(x,y) := h ▸ (show u ∈ s(u,v) by simp)
        simpa using he
      have hy : v = x ∨ v = y := by
        have he : v ∈ s(x,y) := h ▸ (show v ∈ s(u,v) by simp)
        simpa using he
      exact ((show (subdivide G x y).Adj (some u) none from hx).reachable).trans
        ((show (subdivide G x y).Adj none (some v) from hy).reachable)
    · exact (show (subdivide G x y).Adj (some u) (some v) from ⟨edge,h⟩).reachable

theorem connected_after_subdivision {V : Type*} {G : SimpleGraph V} (x y : V)
    (hc : G.Connected) : (subdivide G x y).Connected := by
  have reach : ∀ v : Option V, (subdivide G x y).Reachable (some x) v := by
    rintro (_|v)
    · exact (show (subdivide G x y).Adj (some x) none from Or.inl rfl).reachable
    · exact reachable_after_subdivision x y (hc x v)
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem subdivision_vertex_degree {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) : ((subdivide G x y).neighborSet none).ncard = 2 := by
  have hs : (subdivide G x y).neighborSet none = {some x, some y} := by
    ext v
    cases v <;> simp [SimpleGraph.neighborSet, subdivide, subdividedAdj]
  rw [hs]
  simp [Set.ncard_insert_of_notMem, G.ne_of_adj hxy]

theorem old_degree_after_subdivision {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (u : V) :
    ((subdivide G x y).neighborSet (some u)).ncard = (G.neighborSet u).ncard := by
  classical
  by_cases hx : u = x
  · subst u
    have hs : (subdivide G x y).neighborSet (some x) =
        insert none (some '' (G.neighborSet x \ {y})) := by
      ext v
      cases v with
      | none => simp [SimpleGraph.neighborSet, subdivide, subdividedAdj]
      | some v =>
        simp [SimpleGraph.neighborSet, subdivide, subdividedAdj,
          G.ne_of_adj hxy]
    rw [hs, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (Option.some_injective V)]
    exact Set.ncard_sdiff_singleton_add_one (show y ∈ G.neighborSet x from hxy)
  · by_cases hy : u = y
    · subst u
      have hs : (subdivide G x y).neighborSet (some y) =
          insert none (some '' (G.neighborSet y \ {x})) := by
        ext v
        cases v with
        | none => simp [SimpleGraph.neighborSet, subdivide, subdividedAdj]
        | some v =>
          simp [SimpleGraph.neighborSet, subdivide, subdividedAdj, hx]
      rw [hs, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (Option.some_injective V)]
      exact Set.ncard_sdiff_singleton_add_one (show x ∈ G.neighborSet y from hxy.symm)
    · have hs : (subdivide G x y).neighborSet (some u) = some '' G.neighborSet u := by
        ext v
        cases v <;> simp [SimpleGraph.neighborSet, subdivide, subdividedAdj, hx, hy]
      rw [hs, Set.ncard_image_of_injective _ (Option.some_injective V)]

end CubicSharpness
