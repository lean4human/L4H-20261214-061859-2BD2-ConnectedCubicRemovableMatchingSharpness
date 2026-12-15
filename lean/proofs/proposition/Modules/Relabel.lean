import AttachedMatching

namespace CubicSharpness

open SimpleGraph

theorem map_edge_mem_iff {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (a : Sym2 V) :
    e.toEmbedding.sym2Map a ∈ (G.map e.toEmbedding).edgeSet ↔ a ∈ G.edgeSet := by
  induction a using Sym2.inductionOn with
  | hf u v =>
    change s(e u,e v) ∈ (G.map e.toEmbedding).edgeSet ↔ s(u,v) ∈ G.edgeSet
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    exact SimpleGraph.map_adj_apply

theorem map_match_edges {V W : Type*} (e : V ≃ W) (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (hM : (M : Set _) ⊆ G.edgeSet) :
    (↑(M.map e.toEmbedding.sym2Map) : Set _) ⊆ (G.map e.toEmbedding).edgeSet := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  exact (map_edge_mem_iff e G b).mpr (hM hb)

theorem mapped_edge_mem_iff {V W : Type*} (e : V ≃ W)
    (M : Finset (Sym2 V)) (a : Sym2 V) :
    e.toEmbedding.sym2Map a ∈ M.map e.toEmbedding.sym2Map ↔ a ∈ M := by
  rw [Finset.mem_map]
  simp only [Function.Embedding.apply_eq_iff_eq, exists_eq_right]

def deleteMapIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    G.deleteEdges (M : Set _) ≃g (G.map e.toEmbedding).deleteEdges (↑(M.map e.toEmbedding.sym2Map) : Set _) where
  __ := e
  map_rel_iff' {u v} := by
    change ((G.map e.toEmbedding).Adj (e u) (e v) ∧
      ¬ (SimpleGraph.fromEdgeSet (↑(M.map e.toEmbedding.sym2Map) : Set _)).Adj (e u) (e v)) ↔
      G.Adj u v ∧ ¬ (SimpleGraph.fromEdgeSet (M : Set _)).Adj u v
    rw [show (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v from SimpleGraph.map_adj_apply]
    rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
    have hm := mapped_edge_mem_iff e M s(u,v)
    change s(e u,e v) ∈ M.map e.toEmbedding.sym2Map ↔ s(u,v) ∈ M at hm
    rw [show s(e u,e v) ∈ (↑(M.map e.toEmbedding.sym2Map) : Set _) ↔ s(u,v) ∈ (M : Set _) from hm]
    simp

theorem preimage_mapped_edge {V W : Type*} (e : V ≃ W) (a : Sym2 W) :
    e.toEmbedding.sym2Map (e.symm.toEmbedding.sym2Map a) = a := by
  induction a using Sym2.inductionOn with
  | hf u v =>
    change s(e (e.symm u), e (e.symm v)) = s(u,v)
    simp

theorem map_inverse_finset {V W : Type*} (e : V ≃ W) (M : Finset (Sym2 W)) :
    (M.map e.symm.toEmbedding.sym2Map).map e.toEmbedding.sym2Map = M := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    simpa only [preimage_mapped_edge] using hc
  · intro ha
    exact Finset.mem_map.mpr ⟨e.symm.toEmbedding.sym2Map a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      preimage_mapped_edge e a⟩

end CubicSharpness
