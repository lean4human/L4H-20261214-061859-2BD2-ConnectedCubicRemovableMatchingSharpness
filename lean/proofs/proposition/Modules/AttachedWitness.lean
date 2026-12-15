import PieceWitness

namespace CubicSharpness.Attached

open SimpleGraph

theorem removable_witness {S L : Type*} [Fintype L] {P : L → Type*}
    [∀ i, Fintype (P i)] (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (hroot : root.Connected)
    (chooseLocal : ∀ i (avoid : Sym2 (Option (P i))),
      ∃ M : Finset (Sym2 (Option (P i))), (M : Set _) ⊆ (pieces i).edgeSet ∧
        (∀ e ∈ M, ∀ f ∈ M, ∀ v : Option (P i), v ∈ e → v ∈ f → e = f) ∧
        M.card = (Fintype.card (P i) + 1) / 2 ∧ avoid ∉ M ∧
        ((pieces i).deleteEdges (M : Set _)).Connected)
    (avoid : Sym2 (Vertex S L P)) :
    ∃ M : Finset (Sym2 (Vertex S L P)), (M : Set _) ⊆ (graph root pieces).edgeSet ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v : Vertex S L P, v ∈ e → v ∈ f → e = f) ∧
      M.card = ∑ i, (Fintype.card (P i) + 1) / 2 ∧ avoid ∉ M ∧
      ((graph root pieces).deleteEdges (M : Set _)).Connected := by
  classical
  let localAvoid (i : L) : Sym2 (Option (P i)) :=
    if h : ∃ e, Sym2.map (piece (S:=S) i) e = avoid then h.choose else s(none, none)
  have hlocal (i : L) (e : Sym2 (Option (P i))) (h : Sym2.map (piece (S:=S) i) e = avoid) :
      localAvoid i = e := by
    let H : ∃ e, Sym2.map (piece (S:=S) i) e = avoid := ⟨e, h⟩
    simp only [localAvoid, dif_pos H]
    apply (piece (S:=S) i).sym2Map.injective
    exact H.choose_spec.trans h.symm
  choose M hM using fun i => chooseLocal i (localAvoid i)
  refine ⟨unionMatching M, unionMatching_edges root pieces M (fun i => (hM i).1),
    unionMatching_isMatching M (fun i => (hM i).2.1), ?_, ?_,
    delete_unionMatching_connected root pieces M hroot (fun i => (hM i).2.2.2.2)⟩
  · rw [unionMatching_card]
    exact Finset.sum_congr rfl fun i _ => (hM i).2.2.1
  · intro h
    obtain ⟨i, e, he, hmap⟩ := (mem_unionMatching M avoid).mp h
    exact (hM i).2.2.2.1 ((hlocal i e hmap).symm ▸ he)

end CubicSharpness.Attached
