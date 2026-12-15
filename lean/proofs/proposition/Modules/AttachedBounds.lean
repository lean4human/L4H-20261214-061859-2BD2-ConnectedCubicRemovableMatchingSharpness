import AttachedMatching

namespace CubicSharpness.Attached

open SimpleGraph HamiltonianPieces

theorem removable_upper {S L : Type*} [Fintype S] [Fintype L]
    {P : L → Type*} [∀ i, Fintype (P i)]
    (root : SimpleGraph (S ⊕ L)) (pieces : ∀ i, SimpleGraph (Option (P i)))
    (hroot : ∀ e ∈ root.edgeSet, root.IsBridge e)
    (M : Finset (Sym2 (Vertex S L P))) (hsub : (M : Set _) ⊆ (graph root pieces).edgeSet)
    (hmatching : ∀ e ∈ M, ∀ f ∈ M, ∀ v : Vertex S L P, v ∈ e → v ∈ f → e = f)
    (hconn : ((graph root pieces).deleteEdges (M : Set _)).Connected) :
    M.card ≤ ∑ i, (Fintype.card (P i) + 1) / 2 := by
  classical
  let blocks (i : L) := (Finset.univ : Finset (Option (P i))).map (piece (S:=S) i)
  have hblock (i : L) (v : Vertex S L P) :
      v ∈ blocks i ↔ ∃ w : Option (P i), piece i w = v := by simp [blocks]
  have hdis (i j : L) (hne : i ≠ j) : Disjoint (blocks i) (blocks j) := by
    refine Finset.disjoint_left.mpr fun v hi hj => ?_
    obtain ⟨a, ha⟩ := (hblock i v).mp hi
    obtain ⟨b, hb⟩ := (hblock j v).mp hj
    exact hne (by simpa using congrArg collapse (ha.trans hb.symm))
  have hcover (e : Sym2 (Vertex S L P)) (he : e ∈ M) :
      ∃ i, e.toFinset ⊆ blocks i := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hadj := (graph root pieces).mem_edgeSet.mp (hsub he)
      rcases hadj with hr | hp
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj anchor root _ _).mp hr
        have hb := root_bridge root pieces (hroot s(a,b) (root.mem_edgeSet.mpr hab))
        exact (bridge_not_removable hconn s(anchor a, anchor b) hb he).elim
      · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hp
        obtain ⟨a,b,_,rfl,rfl⟩ := (SimpleGraph.map_adj (piece i) (pieces i) _ _).mp hi
        refine ⟨i, fun w hw => (hblock i w).mpr ?_⟩
        have hw' : w = piece i a ∨ w = piece i b := by simpa using hw
        rcases hw' with rfl | rfl
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
  have hbound := sum_of_block_bounds M blocks
    (fun e he => (graph root pieces).not_isDiag_of_mem_edgeSet (hsub he))
    hmatching hdis hcover
  simpa [blocks] using hbound

end CubicSharpness.Attached
