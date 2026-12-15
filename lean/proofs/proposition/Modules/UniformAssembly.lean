import UniformPieces
import Relabel

namespace CubicSharpness

open SimpleGraph

theorem uniform_order_solution (s : ℕ) (d : Fin 3) :
    let n := 6*s + 10 + 2*d.val
    ∃ G : SimpleGraph (Fin n), graphCubic G ∧ G.Connected ∧
      ∀ f ∈ G.edgeSet, removableMaximum G 1 f ((n+4)/3) := by
  classical
  let n := 6*s + 10 + 2*d.val
  have hn : 1 < n := by dsimp [n]; omega
  let e : UniformVertex s d ≃ Fin n := Fintype.equivFinOfCardEq (uniform_order s d)
  let H := uniformGraph s d
  let G := H.map e.toEmbedding
  have hroot : (skeleton s).Connected := skeleton_connected s
  have hH : H.Connected := Attached.connected _ _ hroot (attached_piece_connected d)
  refine ⟨G, ?_, (SimpleGraph.Iso.map e H).connected_iff.mp hH, fun f hf => ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    change ((H.map e.toEmbedding).neighborSet (e.toEmbedding u)).ncard = 3
    rw [SimpleGraph.neighborSet_map, Set.ncard_image_of_injective _ e.toEmbedding.injective]
    exact uniform_degree s d u
  refine ⟨?_, ?_⟩
  · let f' := e.symm.toEmbedding.sym2Map f
    have hf' : e.toEmbedding.sym2Map f' = f := preimage_mapped_edge e f
    obtain ⟨M, hmEdges, hmMatch, hmSize, hmAvoid, hmConn⟩ :=
      Attached.removable_witness (skeleton s) (attachedPiece d) hroot (attached_piece_witness d) f'
    let N := M.map e.toEmbedding.sym2Map
    refine ⟨N, ⟨⟨map_match_edges e H M hmEdges, mapped_matching e.toEmbedding M hmMatch⟩,
      (one_connected hn _).mpr ((deleteMapIso e H M).connected_iff.mp hmConn)⟩, ?_, ?_⟩
    · rw [← hf']
      exact fun h => hmAvoid ((mapped_edge_mem_iff e M f').mp h)
    · rw [Finset.card_map, hmSize, uniform_bound]
  · intro m hm
    obtain ⟨N, ⟨⟨hNEdges,hNMatch⟩, hNConn⟩, _, rfl⟩ := hm
    let M := N.map e.symm.toEmbedding.sym2Map
    have hMN : M.map e.toEmbedding.sym2Map = N := map_inverse_finset e N
    have hMEdges : (M : Set _) ⊆ H.edgeSet := by
      intro a ha
      apply (map_edge_mem_iff e H a).mp
      apply hNEdges
      rw [← hMN]
      exact (mapped_edge_mem_iff e M a).mpr ha
    have hMMatch := mapped_matching e.symm.toEmbedding N hNMatch
    have hMConn : (H.deleteEdges (M : Set _)).Connected := by
      apply (deleteMapIso e H M).connected_iff.mpr
      change (G.deleteEdges (↑(M.map e.toEmbedding.sym2Map) : Set _)).Connected
      rw [hMN]
      exact (one_connected hn _).mp hNConn
    have hUpper := Attached.removable_upper (skeleton s) (attachedPiece d)
      (skeleton_bridge s) M hMEdges hMMatch hMConn
    rw [uniform_bound] at hUpper
    simpa only [M, Finset.card_map] using hUpper

end CubicSharpness
