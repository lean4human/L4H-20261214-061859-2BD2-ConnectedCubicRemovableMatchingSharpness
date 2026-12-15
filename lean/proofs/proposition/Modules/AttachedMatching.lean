import AttachPieces
import SubdivideEdge
import HamiltonianPieces

namespace CubicSharpness

open SimpleGraph

def addSome {V : Type*} : V ↪ Option V := ⟨Option.some, Option.some_injective _⟩

theorem mapped_matching {V W : Type*} (f : V ↪ W) (M : Finset (Sym2 V))
    (hM : ∀ a ∈ M, ∀ b ∈ M, ∀ v : V, v ∈ a → v ∈ b → a = b) :
    ∀ a ∈ M.map f.sym2Map, ∀ b ∈ M.map f.sym2Map, ∀ v : W, v ∈ a → v ∈ b → a = b := by
  intro a ha b hb v hva hvb
  obtain ⟨a, haM, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hbM, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨x, hxa, hfx⟩ := Sym2.mem_map.mp hva
  obtain ⟨y, hyb, hfy⟩ := Sym2.mem_map.mp hvb
  have hxy := f.injective (hfx.trans hfy.symm)
  subst y
  exact congrArg f.sym2Map (hM a haM b hbM x hxa hyb)

theorem some_edge_mem_map {V : Type*} (M : Finset (Sym2 V)) (a b : V) :
    s(some a, some b) ∈ M.map (addSome (V:=V)).sym2Map ↔ s(a,b) ∈ M := by
  have h : (addSome (V:=V)).sym2Map s(a,b) = s(some a, some b) := rfl
  rw [← h, Finset.mem_map]
  simp only [Function.Embedding.apply_eq_iff_eq, exists_eq_right]

theorem none_not_in_map {V : Type*} (M : Finset (Sym2 V)) {e : Sym2 (Option V)}
    (hnone : none ∈ e) : e ∉ M.map (addSome (V:=V)).sym2Map := by
  intro he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨v, hv, h⟩ := Sym2.mem_map.mp hnone
  change some v = none at h
  cases h

theorem subdivision_matching_edges {V : Type*} (G : SimpleGraph V)
    (x y : V) (M : Finset (Sym2 V))
    (hM : (M : Set _) ⊆ G.edgeSet) (hbase : s(x,y) ∉ M) :
    (↑(M.map (addSome (V:=V)).sym2Map) : Set _) ⊆ (subdivide G x y).edgeSet := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  induction a using Sym2.inductionOn with
  | hf a b =>
    exact (subdivide G x y).mem_edgeSet.mpr
      ⟨G.mem_edgeSet.mp (hM ha), fun h => hbase (h ▸ ha)⟩

theorem subdivision_delete_connected {V : Type*} (G : SimpleGraph V) (x y : V)
    (M : Finset (Sym2 V)) (h : (G.deleteEdges (M : Set _)).Connected) :
    ((subdivide G x y).deleteEdges (↑(M.map (addSome (V:=V)).sym2Map) : Set _)).Connected := by
  apply (connected_after_subdivision x y h).mono
  rintro (_|a) (_|b) hab
  · exact hab.elim
  · exact ⟨hab, fun he => none_not_in_map M (by simp) ((SimpleGraph.fromEdgeSet_adj _).mp he).1⟩
  · exact ⟨hab, fun he => none_not_in_map M (by simp) ((SimpleGraph.fromEdgeSet_adj _).mp he).1⟩
  · refine ⟨⟨hab.1.1, hab.2⟩, fun he => hab.1.2 ?_⟩
    exact (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨(some_edge_mem_map M a b).mp ((SimpleGraph.fromEdgeSet_adj _).mp he).1,
        G.ne_of_adj hab.1.1⟩

end CubicSharpness
