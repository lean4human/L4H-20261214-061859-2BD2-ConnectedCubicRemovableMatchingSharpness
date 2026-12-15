import Skeleton
import AttachedWitness
import SmallCases

namespace CubicSharpness

open SimpleGraph HamiltonianPieces

structure PieceData (n : ℕ) where
  edges : Finset (Sym2 (Fin n))
  cycles : List (List (Fin n))
  x : Fin n
  y : Fin n
  base : s(x,y) ∈ edges
  proper : ∀ e ∈ edges, ¬ e.IsDiag
  cubic : ∀ v, (Finset.univ.filter ((piece edges).Adj v)).card = 3
  certified : matchingAvoidsEdge edges s(x,y) cycles

noncomputable def piecesBySize (d : Fin 3) : PieceData (4 + 2*d.val) := by
  by_cases h0 : d = 0
  · subst d
    exact ⟨graph4, cycles4, 0, 1, by decide, by decide +kernel, by decide +kernel, certified4⟩
  by_cases h1 : d = 1
  · subst d
    exact ⟨graph6, cycles6, 0, 1, by decide, by decide +kernel, by decide +kernel, certified6⟩
  have h2 : d = 2 := by
    apply Fin.ext
    have hd := d.isLt
    have hval0 : d.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hval1 : d.val ≠ 1 := fun h => h1 (Fin.ext h)
    change d.val = 2
    omega
  subst d
  exact ⟨graph8, cycles8, 0, 1, by decide, by decide +kernel, by decide +kernel, certified8⟩

def pieceTag {s : ℕ} (d : Fin 3) (i : Fin (s+2)) : Fin 3 :=
  if i = 0 then d else 0

abbrev pieceSize {s : ℕ} (d : Fin 3) (i : Fin (s+2)) := 4 + 2*(pieceTag d i).val

noncomputable def attachedPiece {s : ℕ} (d : Fin 3) (i : Fin (s+2)) :
    SimpleGraph (Option (Fin (pieceSize d i))) :=
  let B := piecesBySize (pieceTag d i)
  subdivide (piece B.edges) B.x B.y

theorem PieceData.adjacent {n : ℕ} (B : PieceData n) : (piece B.edges).Adj B.x B.y := by
  apply (SimpleGraph.fromEdgeSet_adj _).mpr
  exact ⟨B.base, by simpa using B.proper _ B.base⟩

theorem PieceData.degree {n : ℕ} (B : PieceData n) (v : Fin n) :
    ((piece B.edges).neighborSet v).ncard = 3 := by
  have h : ((piece B.edges).neighborFinset v).card = 3 := by
    rw [SimpleGraph.neighborFinset_eq_filter]
    exact B.cubic v
  rwa [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]

theorem attached_piece_witness {s : ℕ} (d : Fin 3) (i : Fin (s+2))
    (avoid : Sym2 (Option (Fin (pieceSize d i)))) :
    ∃ M : Finset (Sym2 (Option (Fin (pieceSize d i)))), (M : Set _) ⊆ (attachedPiece d i).edgeSet ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v : Option (Fin (pieceSize d i)), v ∈ e → v ∈ f → e = f) ∧
      M.card = (Fintype.card (Fin (pieceSize d i)) + 1) / 2 ∧ avoid ∉ M ∧
      ((attachedPiece d i).deleteEdges (M : Set _)).Connected := by
  let B := piecesBySize (pieceTag d i)
  have : Nonempty (Fin (pieceSize d i)) := ⟨⟨0, by change 0 < 4 + 2*(pieceTag d i).val; omega⟩⟩
  obtain ⟨M, hsub, hmatch, hcard, havoid, hconn⟩ :=
    piece_witness B.edges B.x B.y B.cycles B.base B.proper B.certified avoid
  refine ⟨M, hsub, hmatch, ?_, havoid, hconn⟩
  rw [hcard, Fintype.card_fin]
  change (4 + 2*(pieceTag d i).val) / 2 = (4 + 2*(pieceTag d i).val + 1) / 2
  omega

theorem attached_piece_connected {s : ℕ} (d : Fin 3) (i : Fin (s+2)) :
    (attachedPiece d i).Connected := by
  obtain ⟨M, _, _, _, _, hc⟩ := attached_piece_witness d i s(none,none)
  exact hc.mono (SimpleGraph.deleteEdges_le _)

open Attached in
abbrev UniformVertex (s : ℕ) (d : Fin 3) := Vertex (Fin s) (Fin (s+2)) (fun i => Fin (pieceSize d i))

noncomputable def uniformGraph (s : ℕ) (d : Fin 3) : SimpleGraph (UniformVertex s d) :=
  Attached.graph (skeleton s) (attachedPiece d)

theorem uniform_degree (s : ℕ) (d : Fin 3) (v : UniformVertex s d) :
    ((uniformGraph s d).neighborSet v).ncard = 3 := by
  rcases v with v | ⟨i, _|v⟩
  · rw [uniformGraph, Attached.spine_degree, skeleton_spine]
  · change ((uniformGraph s d).neighborSet (Attached.piece i none)).ncard = _
    rw [uniformGraph, Attached.piece_none_degree, skeleton_leaf]
    let B := piecesBySize (pieceTag d i)
    rw [show ((attachedPiece d i).neighborSet none).ncard = 2 from subdivision_vertex_degree B.adjacent]
  · change ((uniformGraph s d).neighborSet (Attached.piece i (some v))).ncard = _
    rw [uniformGraph, Attached.piece_some_degree]
    let B := piecesBySize (pieceTag d i)
    exact (old_degree_after_subdivision B.adjacent v).trans (B.degree v)

theorem sum_pieces (s : ℕ) (d : Fin 3) (q : Fin 3 → ℕ) :
    (∑ i : Fin (s+2), q (pieceTag d i)) = q d + (s+1)*q 0 := by
  rw [Fin.sum_univ_succ]
  simp [pieceTag]

theorem uniform_order (s : ℕ) (d : Fin 3) :
    Fintype.card (UniformVertex s d) = 6*s + 10 + 2*d.val := by
  change Fintype.card (Fin s ⊕ (Σ i : Fin (s+2), Option (Fin (pieceSize d i)))) = _
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_option]
  change s + (∑ i : Fin (s+2), (fun t : Fin 3 => 4 + 2*t.val + 1) (pieceTag d i)) = _
  rw [sum_pieces s d (fun t => 4 + 2*t.val + 1)]
  simp
  omega

theorem uniform_bound (s : ℕ) (d : Fin 3) :
    (∑ i : Fin (s+2), (Fintype.card (Fin (pieceSize d i)) + 1) / 2) =
      (6*s + 10 + 2*d.val + 4) / 3 := by
  simp only [Fintype.card_fin]
  change (∑ i : Fin (s+2), (fun t : Fin 3 => (4 + 2*t.val + 1)/2) (pieceTag d i)) = _
  rw [sum_pieces s d (fun t => (4 + 2*t.val + 1)/2)]
  simp
  omega

end CubicSharpness
