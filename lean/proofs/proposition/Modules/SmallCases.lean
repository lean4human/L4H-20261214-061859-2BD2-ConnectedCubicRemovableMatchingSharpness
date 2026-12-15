import Target
import HamiltonianPieces

namespace CubicSharpness

open SimpleGraph HamiltonianPieces

theorem one_connected {n : ℕ} (hn : 1 < n) (G : SimpleGraph (Fin n)) :
    graphKConnected G 1 ↔ G.Connected := by
  have hwhole : ((↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by
    ext v
    simp
  constructor
  · intro h
    have hc := h.2 ∅ (by simp)
    rw [hwhole] at hc
    exact (G.induceUnivIso.connected_iff).mp hc
  · intro h
    refine ⟨hn, fun S hs => ?_⟩
    have hz : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    rw [hwhole]
    exact (G.induceUnivIso.connected_iff).mpr h

theorem certify_small {n : ℕ} [Nonempty (Fin n)] (hn : 1 < n)
    (E : Finset (Sym2 (Fin n))) (base : Sym2 (Fin n)) (cycles : List (List (Fin n)))
    (hbase : base ∈ E) (hnd : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v, (Finset.univ.filter ((piece E).Adj v)).card = 3)
    (hdata : matchingAvoidsEdge E base cycles) (hnumeric : n/2 = (n+4)/3) :
    ∃ G : SimpleGraph (Fin n), graphCubic G ∧ G.Connected ∧
      ∀ f ∈ G.edgeSet, removableMaximum G 1 f ((n+4)/3) := by
  let G := piece E
  have hEdges : G.edgeSet = (E : Set (Sym2 (Fin n))) := by
    change (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun h => h.1, fun h => ⟨h, hnd e h⟩⟩
  have hCubic : graphCubic G := by
    intro v
    have hf : (G.neighborFinset v).card = 3 := by
      change ((piece E).neighborFinset v).card = 3
      rw [SimpleGraph.neighborFinset_eq_filter]
      exact hdeg v
    rwa [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨M, _, _, _, _, _, hConnected⟩ := piece_matching E base base cycles hdata hbase
  refine ⟨G, hCubic, hConnected.mono (SimpleGraph.deleteEdges_le _), fun f hf => ⟨?_, ?_⟩⟩
  · have hf' : f ∈ E := by rw [hEdges] at hf; exact hf
    obtain ⟨M, hsub, hmatch, hsize, _, havoid, hconn⟩ := piece_matching E base f cycles hdata hf'
    refine ⟨M, ⟨⟨?_, hmatch⟩, (one_connected hn _).mpr hconn⟩, havoid, ?_⟩
    · rw [hEdges]
      exact hsub
    · exact hnumeric.symm.trans hsize.symm
  · intro k hk
    obtain ⟨M, hM, _, rfl⟩ := hk
    rw [←hnumeric]
    have hb := matching_card_bound M (Finset.univ : Finset (Fin n))
      (fun e he => G.not_isDiag_of_mem_edgeSet (hM.1.1 he)) hM.1.2
      (fun _ _ => Finset.subset_univ _)
    simpa using hb

theorem order_four :
    ∃ G : SimpleGraph (Fin 4), graphCubic G ∧ G.Connected ∧
      ∀ f ∈ G.edgeSet, removableMaximum G 1 f 2 := by
  exact certify_small (by decide) graph4 s(0,1) cycles4 (by decide) (by decide +kernel)
    (by decide +kernel) certified4 (by decide)

theorem order_six :
    ∃ G : SimpleGraph (Fin 6), graphCubic G ∧ G.Connected ∧
      ∀ f ∈ G.edgeSet, removableMaximum G 1 f 3 := by
  exact certify_small (by decide) graph6 s(0,1) cycles6 (by decide) (by decide +kernel)
    (by decide +kernel) certified6 (by decide)

theorem order_eight :
    ∃ G : SimpleGraph (Fin 8), graphCubic G ∧ G.Connected ∧
      ∀ f ∈ G.edgeSet, removableMaximum G 1 f 4 := by
  exact certify_small (by decide) graph8 s(0,1) cycles8 (by decide) (by decide +kernel)
    (by decide +kernel) certified8 (by decide)

end CubicSharpness
