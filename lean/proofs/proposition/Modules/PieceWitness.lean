import AttachedBounds

namespace CubicSharpness

open SimpleGraph HamiltonianPieces

theorem piece_witness {n : ℕ} [Nonempty (Fin n)] (E : Finset (Sym2 (Fin n)))
    (x y : Fin n) (cycles : List (List (Fin n)))
    (hbase : s(x,y) ∈ E) (hnd : ∀ e ∈ E, ¬ e.IsDiag) (hdata : matchingAvoidsEdge E s(x,y) cycles)
    (avoid : Sym2 (Option (Fin n))) :
    ∃ M : Finset (Sym2 (Option (Fin n))), (M : Set _) ⊆ (subdivide (piece E) x y).edgeSet ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v : Option (Fin n), v ∈ e → v ∈ f → e = f) ∧
      M.card = n/2 ∧ avoid ∉ M ∧
      ((subdivide (piece E) x y).deleteEdges (M : Set _)).Connected := by
  have construct (a : Sym2 (Fin n)) (ha : a ∈ E) :
      ∃ M : Finset (Sym2 (Fin n)), M ⊆ E ∧ matching M ∧ M.card = n/2 ∧
        s(x,y) ∉ M ∧ a ∉ M ∧ ((piece E).deleteEdges (M : Set _)).Connected :=
    piece_matching E s(x,y) a cycles hdata ha
  have hcert (a : Sym2 (Fin n)) (ha : a ∈ E)
      (havoid : ∀ M : Finset (Sym2 (Fin n)), M ⊆ E → a ∉ M →
        avoid ∉ M.map (addSome (V:=Fin n)).sym2Map) :
    ∃ M : Finset (Sym2 (Option (Fin n))), (M : Set _) ⊆ (subdivide (piece E) x y).edgeSet ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v : Option (Fin n), v ∈ e → v ∈ f → e = f) ∧
      M.card = n/2 ∧ avoid ∉ M ∧
      ((subdivide (piece E) x y).deleteEdges (M : Set _)).Connected := by
    obtain ⟨M, hME, hMmatch, hMcard, hMbase, hMa, hMconn⟩ := construct a ha
    let lift := M.map (addSome (V:=Fin n)).sym2Map
    have hMsub : (M : Set _) ⊆ (piece E).edgeSet := by
      intro e he
      change e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨hME he, hnd e (hME he)⟩
    exact ⟨lift, subdivision_matching_edges (piece E) x y M hMsub hMbase,
      mapped_matching addSome M hMmatch, (Finset.card_map _).trans hMcard,
      havoid M hME hMa, subdivision_delete_connected (piece E) x y M hMconn⟩
  induction avoid using Sym2.inductionOn with
  | hf a b =>
    rcases a with _ | a
    · exact hcert s(x,y) hbase (fun M _ _ => none_not_in_map M (by simp))
    rcases b with _ | b
    · exact hcert s(x,y) hbase (fun M _ _ => none_not_in_map M (by simp))
    by_cases hb : s(a,b) ∈ E
    · exact hcert s(a,b) hb (fun M _ h => h ∘ (some_edge_mem_map M a b).mp)
    · exact hcert s(x,y) hbase (fun M hME _ h => hb (hME ((some_edge_mem_map M a b).mp h)))

end CubicSharpness
