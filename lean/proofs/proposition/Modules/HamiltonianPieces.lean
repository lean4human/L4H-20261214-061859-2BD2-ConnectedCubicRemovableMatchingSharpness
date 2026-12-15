import Mathlib

namespace HamiltonianPieces

open SimpleGraph

def graph4 : Finset (Sym2 (Fin 4)) :=
  {s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)}

def graph6 : Finset (Sym2 (Fin 6)) :=
  {s(0,1),s(0,2),s(1,2),s(3,4),s(3,5),s(4,5),s(0,3),s(1,4),s(2,5)}

def graph8 : Finset (Sym2 (Fin 8)) :=
  {s(0,1),s(0,2),s(0,4),s(1,3),s(1,5),s(2,3),s(2,6),s(3,7),s(4,5),s(4,6),s(5,7),s(6,7)}

def cycles4 : List (List (Fin 4)) := [[0,1,2,3],[0,1,3,2]]

def cycles6 : List (List (Fin 6)) := [[0,1,2,5,4,3],[0,1,4,3,5,2]]

def cycles8 : List (List (Fin 8)) :=
  [[0,1,3,2,6,7,5,4],[0,1,3,7,5,4,6,2],[0,1,5,4,6,7,3,2]]

def cycleEdges {n : ℕ} (cycle : List (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((cycle.zip (cycle.drop 1 ++ cycle.take 1)).map fun (a,b) => s(a,b)).toFinset

def piece {n : ℕ} (edges : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (edges : Set _)

instance {n : ℕ} (edges : Finset (Sym2 (Fin n))) : DecidableRel (piece edges).Adj :=
  fun u v => decidable_of_iff (s(u, v) ∈ edges ∧ u ≠ v) (SimpleGraph.fromEdgeSet_adj _).symm

def matching {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) : Decidable (matching E) := by
  unfold matching
  infer_instance

def validCertificate {n : ℕ} (E : Finset (Sym2 (Fin n))) (base avoid : Sym2 (Fin n))
    (cycle : List (Fin n)) : Prop :=
  let C := cycleEdges cycle
  cycle.Nodup ∧ cycle.toFinset = Finset.univ ∧ C ⊆ E ∧ base ∈ C ∧ avoid ∈ C ∧
    matching (E \ C) ∧ (E \ C).card = n/2 ∧ cycle.IsChain (piece C).Adj

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) (base avoid : Sym2 (Fin n))
    (cycle : List (Fin n)) : Decidable (validCertificate E base avoid cycle) := by
  unfold validCertificate
  infer_instance

def matchingAvoidsEdge {n : ℕ} (E : Finset (Sym2 (Fin n))) (base : Sym2 (Fin n))
    (cycles : List (List (Fin n))) : Prop :=
  ∀ e ∈ E, cycles.any (fun C => decide (validCertificate E base e C)) = true

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) (base : Sym2 (Fin n))
    (cycles : List (List (Fin n))) : Decidable (matchingAvoidsEdge E base cycles) := by
  unfold matchingAvoidsEdge
  infer_instance

theorem certified4 : matchingAvoidsEdge graph4 s(0,1) cycles4 := by decide +kernel
theorem certified6 : matchingAvoidsEdge graph6 s(0,1) cycles6 := by decide +kernel
theorem certified8 : matchingAvoidsEdge graph8 s(0,1) cycles8 := by decide +kernel

theorem matching_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) (S : Finset V)
    (hdiag : ∀ e ∈ M, ¬ e.IsDiag)
    (hmatching : ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e → v ∈ f → e = f)
    (hsub : ∀ e ∈ M, e.toFinset ⊆ S) : M.card ≤ S.card / 2 := by
  have hd : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun v hv hw =>
      hne (hmatching e he f hf v (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hw))
  have hcount : (M.biUnion Sym2.toFinset).card = 2 * M.card := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _e ∈ M, (2 : ℕ) := Finset.sum_congr rfl fun e he =>
        Sym2.card_toFinset_of_not_isDiag e (hdiag e he)
      _ = _ := by simp [Nat.mul_comm]
  have hbounded : (M.biUnion Sym2.toFinset).card ≤ S.card :=
    Finset.card_le_card (fun _ hv => by
      obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
      exact hsub e he hv)
  omega

theorem bridge_not_removable {V : Type*} {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hconnected : (G.deleteEdges M).Connected) (e : Sym2 V) (he : G.IsBridge e) : e ∉ M := by
  intro hm
  have hs : ({e} : Set (Sym2 V)) ⊆ M := Set.singleton_subset_iff.mpr hm
  have hm' : G.deleteEdges M ≤ G.deleteEdges {e} := by
    intro x y hxy
    refine ⟨hxy.1, fun hx => hxy.2 ?_⟩
    obtain ⟨hxmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hx
    exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hs hxmem, hne⟩
  have hc := hconnected.mono hm'
  induction e using Sym2.inductionOn with
  | hf x y => exact (SimpleGraph.isBridge_iff.mp he) (hc x y)

theorem connected_of_spanning_chain {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (vertices : List V) (hchain : vertices.IsChain G.Adj)
    (hcover : ∀ v, v ∈ vertices) : G.Connected := by
  classical
  have hn : vertices ≠ [] := by
    intro he
    have h := hcover (Classical.choice (inferInstance : Nonempty V))
    simp [he] at h
  let p := SimpleGraph.Walk.ofSupport vertices hn hchain
  have all (v : V) : v ∈ p.support := by
    simpa [p, SimpleGraph.Walk.support_ofSupport] using hcover v
  refine ⟨fun u v => ?_⟩
  have hu : G.Reachable (vertices.head hn) u := ⟨p.takeUntil u (all u)⟩
  have hv : G.Reachable (vertices.head hn) v := ⟨p.takeUntil v (all v)⟩
  exact hu.symm.trans hv

theorem piece_matching {n : ℕ} [Nonempty (Fin n)] (E : Finset (Sym2 (Fin n)))
    (base avoid : Sym2 (Fin n)) (cycles : List (List (Fin n)))
    (hdata : matchingAvoidsEdge E base cycles) (havoid : avoid ∈ E) :
    ∃ M : Finset (Sym2 (Fin n)), M ⊆ E ∧ matching M ∧ M.card = n/2 ∧
      base ∉ M ∧ avoid ∉ M ∧ ((piece E).deleteEdges (M : Set (Sym2 (Fin n)))).Connected := by
  obtain ⟨cycle, _, hcert⟩ := List.any_eq_true.mp (hdata avoid havoid)
  have hvalid : validCertificate E base avoid cycle := of_decide_eq_true hcert
  obtain ⟨_, hcover, hsub, hbase, havoidC, hm, hsize, hchain⟩ := hvalid
  let C := cycleEdges cycle
  let M := E \ C
  have hconnected : (piece C).Connected := connected_of_spanning_chain _ _ hchain (fun v => by
    have h : v ∈ cycle.toFinset := hcover ▸ Finset.mem_univ v
    exact List.mem_toFinset.mp h)
  have hs : piece C ≤ (piece E).deleteEdges (M : Set (Sym2 (Fin n))) := by
    intro x y hxy
    obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj (C : Set (Sym2 (Fin n)))).mp hxy
    refine ⟨(SimpleGraph.fromEdgeSet_adj (E : Set (Sym2 (Fin n)))).mpr ⟨hsub hmem, hne⟩, ?_⟩
    intro hxM
    exact (Finset.mem_sdiff.mp (SimpleGraph.fromEdgeSet_adj (M : Set (Sym2 (Fin n)))|>.mp hxM).1).2 hmem
  exact ⟨M, Finset.sdiff_subset, hm, hsize,
    fun h => (Finset.mem_sdiff.mp h).2 hbase,
    fun h => (Finset.mem_sdiff.mp h).2 havoidC, hconnected.mono hs⟩

theorem sum_of_block_bounds {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (M : Finset (Sym2 V)) (blocks : I → Finset V)
    (hdiag : ∀ e ∈ M, ¬ e.IsDiag)
    (hmatching : ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e → v ∈ f → e = f)
    (hdis : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (hcover : ∀ e ∈ M, ∃ i, e.toFinset ⊆ blocks i) :
    M.card ≤ ∑ i, (blocks i).card / 2 := by
  classical
  let parts (i : I) := M.filter fun e => e.toFinset ⊆ blocks i
  have heq : Finset.univ.biUnion parts = M := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).1
    · intro he
      obtain ⟨i, hi⟩ := hcover e he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
  have hp : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint parts := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e hei hej => ?_
    have hi := (Finset.mem_filter.mp hei).2
    have hj := (Finset.mem_filter.mp hej).2
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hm : u ∈ s(u,v).toFinset := Sym2.mem_toFinset.mpr (by simp)
      exact Finset.disjoint_left.mp (hdis i j hij) (hi hm) (hj hm)
  rw [← heq, Finset.card_biUnion hp]
  refine Finset.sum_le_sum fun i _ => matching_card_bound (parts i) (blocks i) ?_ ?_ ?_
  · exact fun e he => hdiag e (Finset.mem_filter.mp he).1
  · exact fun e he f hf => hmatching e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
  · exact fun _ he => (Finset.mem_filter.mp he).2

end HamiltonianPieces
