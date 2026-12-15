import TreeBridge

namespace CubicSharpness.Attached

open SimpleGraph

abbrev Vertex (S L : Type*) (P : L → Type*) := S ⊕ (Σ i : L, Option (P i))

def anchor {S L : Type*} {P : L → Type*} : S ⊕ L ↪ Vertex S L P where
  toFun
    | .inl s => .inl s
    | .inr i => .inr ⟨i, none⟩
  inj' := by
    rintro (s | i) (t | j) h
    · simpa using h
    · simp at h
    · simp at h
    · simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
      exact congrArg Sum.inr h.1

def piece {S L : Type*} {P : L → Type*} (i : L) : Option (P i) ↪ Vertex S L P where
  toFun v := .inr ⟨i,v⟩
  inj' := by intro u v h; simpa using h

def collapse {S L : Type*} {P : L → Type*} : Vertex S L P → S ⊕ L
  | .inl s => .inl s
  | .inr ⟨i,_⟩ => .inr i

@[simp] theorem collapse_anchor {S L : Type*} {P : L → Type*} (u : S ⊕ L) :
    collapse (anchor (P:=P) u) = u := by cases u <;> rfl

@[simp] theorem collapse_piece {S L : Type*} {P : L → Type*} (i : L) (v : Option (P i)) :
    collapse (piece (S:=S) i v) = Sum.inr i := rfl

def graph {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) : SimpleGraph (Vertex S L P) :=
  root.map (anchor (P:=P)) ⊔ ⨆ i, (pieces i).map (piece (S:=S) i)

def rootHom {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) : root →g graph root pieces where
  toFun := anchor
  map_rel' {_ _} h := Or.inl (SimpleGraph.map_adj_apply.mpr h)

def localHom {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (i : L) : pieces i →g graph root pieces where
  toFun := piece i
  map_rel' {_ _} h := Or.inr (SimpleGraph.iSup_adj.mpr ⟨i, SimpleGraph.map_adj_apply.mpr h⟩)

theorem connected {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (hr : root.Connected)
    (hp : ∀ i, (pieces i).Connected) : (graph root pieces).Connected := by
  have hreach : ∀ v : Vertex S L P, (graph root pieces).Reachable v (anchor (collapse v)) := by
    rintro (s | ⟨i, v⟩)
    · exact Reachable.refl _
    · exact ((hp i) v none).map (localHom root pieces i)
  have : Nonempty (Vertex S L P) := hr.nonempty.map (anchor (P:=P))
  exact ⟨fun u v => (hreach u).trans (((hr _ _).map (rootHom root pieces)).trans (hreach v).symm)⟩

theorem root_bridge {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) {u v : S ⊕ L}
    (hb : root.IsBridge s(u,v)) : (graph root pieces).IsBridge s(anchor u,anchor v) := by
  let cut (w : S ⊕ L) : Prop := (root.deleteEdges {s(u,v)}).Reachable u w
  have outside : ¬ cut v := SimpleGraph.isBridge_iff.mp hb
  apply bridge_of_cut (fun w => cut (collapse w))
  · simp only [collapse_anchor]
    exact fun eq => outside (eq ▸ (show cut u from Reachable.refl _))
  · intro x y hxy differs
    rcases hxy with hr | hp
    · obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj anchor root _ _).mp hr
      simp only [collapse_anchor] at differs
      by_contra unequal
      have hab' : (root.deleteEdges {s(u,v)}).Adj a b := by
        refine ⟨hab, ?_⟩
        intro h
        have hEq : s(a,b) = s(u,v) := (SimpleGraph.fromEdgeSet_adj _).mp h |>.1
        exact unequal (congrArg (Sym2.map (anchor (P:=P))) hEq)
      have hc : cut a ↔ cut b := ⟨fun h => h.trans hab'.reachable,
        fun h => h.trans hab'.symm.reachable⟩
      exact differs (propext hc)
    · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hp
      obtain ⟨a,b,_,rfl,rfl⟩ := (SimpleGraph.map_adj (piece (S:=S) i) (pieces i) _ _).mp hi
      simp at differs

noncomputable def unionMatching {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i)))) : Finset (Sym2 (Vertex S L P)) := by
  classical
  exact Finset.univ.biUnion fun i => (M i).map (piece (S:=S) i).sym2Map

theorem mem_unionMatching {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i)))) (e : Sym2 (Vertex S L P)) :
    e ∈ unionMatching M ↔ ∃ i edge, edge ∈ M i ∧ Sym2.map (piece (S:=S) i) edge = e := by
  classical
  simp [unionMatching]

private theorem edge_has_vertex {V : Type*} (e : Sym2 V) : ∃ v, v ∈ e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact ⟨u, by simp⟩

private theorem distinct_piece_edges {S L : Type*} {P : L → Type*} {i j : L}
    (e : Sym2 (Option (P i))) (f : Sym2 (Option (P j)))
    (h : Sym2.map (piece (S:=S) i) e = Sym2.map (piece (S:=S) j) f) : i = j := by
  obtain ⟨u,hu⟩ := edge_has_vertex e
  have hmem : piece (S:=S) i u ∈ Sym2.map (piece (S:=S) i) e :=
    Sym2.mem_map.mpr ⟨u, hu, rfl⟩
  rw [h] at hmem
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hmem
  have he := congrArg collapse hv
  simpa using he.symm

theorem unionMatching_card {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i)))) :
    (unionMatching (S:=S) M).card = ∑ i, (M i).card := by
  classical
  unfold unionMatching
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ h
    refine Finset.disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hj
    exact h (distinct_piece_edges a b (ha.trans hb.symm))

theorem unionMatching_isMatching {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i))))
    (hM : ∀ i, ∀ e ∈ M i, ∀ f ∈ M i, ∀ v : Option (P i), v ∈ e → v ∈ f → e = f) :
    ∀ e ∈ unionMatching (S:=S) M, ∀ f ∈ unionMatching (S:=S) M,
      ∀ v : Vertex S L P, v ∈ e → v ∈ f → e = f := by
  intro e he f hf v hv hw
  obtain ⟨i,a,ha,rfl⟩ := (mem_unionMatching M e).mp he
  obtain ⟨j,b,hb,rfl⟩ := (mem_unionMatching M f).mp hf
  obtain ⟨u,hu,huv⟩ := Sym2.mem_map.mp hv
  obtain ⟨w,hw,hwv⟩ := Sym2.mem_map.mp hw
  have hij : i = j := by
    have h := congrArg collapse (huv.trans hwv.symm)
    simpa using h
  subst j
  have hu' : u = w := (piece i).injective (huv.trans hwv.symm)
  subst w
  rw [hM i a ha b hb u hu hw]

private theorem collapse_edge_piece {S L : Type*} {P : L → Type*} (i : L)
    (edge : Sym2 (Option (P i))) :
    Sym2.map collapse (Sym2.map (piece (S:=S) i) edge) = s(Sum.inr i, Sum.inr i) := by
  induction edge using Sym2.inductionOn with
  | hf u v => rfl

theorem root_edge_not_in_matching {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i)))) {u v : S ⊕ L} (hne : u ≠ v) :
    s(anchor u, anchor v) ∉ unionMatching (S:=S) M := by
  intro hm
  obtain ⟨i, edge, _, he⟩ := (mem_unionMatching M _).mp hm
  have hp := congrArg (Sym2.map collapse) he
  rw [collapse_edge_piece] at hp
  simp only [Sym2.map_mk, collapse_anchor] at hp
  exact hne (by simpa using congrArg Sym2.IsDiag hp.symm)

theorem local_edge_mem_matching {S L : Type*} [Fintype L] {P : L → Type*}
    (M : ∀ i, Finset (Sym2 (Option (P i)))) (i : L) (edge : Sym2 (Option (P i))) :
    Sym2.map (piece (S:=S) i) edge ∈ unionMatching (S:=S) M ↔ edge ∈ M i := by
  constructor
  · intro he
    obtain ⟨j, f, hf, hmap⟩ := (mem_unionMatching M _).mp he
    have hij : j = i := distinct_piece_edges f edge hmap
    subst j
    exact (Function.Embedding.injective (piece (S:=S) i).sym2Map hmap) ▸ hf
  · intro h
    exact (mem_unionMatching M _).mpr ⟨i,edge,h,rfl⟩

theorem unionMatching_edges {S L : Type*} [Fintype L] {P : L → Type*}
    (root : SimpleGraph (S ⊕ L)) (pieces : ∀ i, SimpleGraph (Option (P i)))
    (M : ∀ i, Finset (Sym2 (Option (P i)))) (hM : ∀ i, (M i : Set _) ⊆ (pieces i).edgeSet) :
    (unionMatching (S:=S) M : Set _) ⊆ (graph root pieces).edgeSet := by
  intro e he
  obtain ⟨i, f, hf, rfl⟩ := (mem_unionMatching M e).mp he
  induction f using Sym2.inductionOn with
  | hf a b =>
    exact (graph root pieces).mem_edgeSet.mpr
      ((localHom root pieces i).map_adj ((pieces i).mem_edgeSet.mp (hM i hf)))

theorem delete_unionMatching_connected {S L : Type*} [Fintype L] {P : L → Type*}
    (root : SimpleGraph (S ⊕ L)) (pieces : ∀ i, SimpleGraph (Option (P i)))
    (M : ∀ i, Finset (Sym2 (Option (P i)))) (hr : root.Connected)
    (hp : ∀ i, ((pieces i).deleteEdges (M i : Set _)).Connected) :
    ((graph root pieces).deleteEdges (unionMatching (S:=S) M : Set _)).Connected := by
  let keep (i : L) := (pieces i).deleteEdges (M i : Set _)
  apply (connected root keep hr hp).mono
  intro a b hab
  rcases hab with hall | hlocal
  · obtain ⟨u,v,huv,rfl,rfl⟩ := (SimpleGraph.map_adj anchor root _ _).mp hall
    exact ⟨(rootHom root pieces).map_adj huv, fun h =>
      root_edge_not_in_matching M (root.ne_of_adj huv) ((SimpleGraph.fromEdgeSet_adj _).mp h).1⟩
  · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hlocal
    obtain ⟨u,v,huv,rfl,rfl⟩ := (SimpleGraph.map_adj (piece i) (keep i) _ _).mp hi
    refine ⟨(localHom root pieces i).map_adj huv.1, fun h => huv.2 ?_⟩
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    exact ⟨(local_edge_mem_matching (S:=S) M i s(u,v)).mp ((SimpleGraph.fromEdgeSet_adj _).mp h).1,
      (pieces i).ne_of_adj huv.1⟩

theorem root_neighbors {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (u : S ⊕ L) : (root.map (anchor (P:=P))).neighborSet (anchor u) = anchor '' root.neighborSet u := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,b,hab,ha,rfl⟩ := (SimpleGraph.map_adj anchor root _ _).mp hv
    have h : a = u := anchor.injective ha
    subst a
    exact ⟨b,hab,rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact SimpleGraph.map_adj_apply.mpr hb

theorem piece_neighbors {S L : Type*} {P : L → Type*}
    (pieces : ∀ i, SimpleGraph (Option (P i))) (i : L) (u : Option (P i)) :
    (⨆ j, (pieces j).map (piece (S:=S) j)).neighborSet (piece i u) =
      piece (S:=S) i '' (pieces i).neighborSet u := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := SimpleGraph.iSup_adj.mp hv
    obtain ⟨a,b,hab,ha,rfl⟩ := (SimpleGraph.map_adj (piece j) (pieces j) _ _).mp hj
    have hji : j = i := by simpa using congrArg collapse ha
    subst j
    have hau : a = u := (piece i).injective ha
    subst a
    exact ⟨b,hab,rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact SimpleGraph.iSup_adj.mpr ⟨i,SimpleGraph.map_adj_apply.mpr hb⟩

theorem spine_degree {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (s : S) :
    ((graph root pieces).neighborSet (.inl s)).ncard = (root.neighborSet (.inl s)).ncard := by
  have h : (graph root pieces).neighborSet (.inl s) = anchor '' root.neighborSet (.inl s) := by
    ext v
    constructor
    · intro hv
      rcases hv with hr | hp
      · exact (Set.ext_iff.mp (root_neighbors root (.inl s)) v).mp hr
      · obtain ⟨i,hi⟩ := SimpleGraph.iSup_adj.mp hp
        obtain ⟨a,b,hab,ha,_⟩ := (SimpleGraph.map_adj (piece i) (pieces i) _ _).mp hi
        change (Sum.inr ⟨i,a⟩ : Vertex S L P) = Sum.inl s at ha
        cases ha
    · intro hv
      exact Or.inl ((Set.ext_iff.mp (root_neighbors root (.inl s)) v).mpr hv)
  rw [h, Set.ncard_image_of_injective _ anchor.injective]

private theorem piece_some_not_anchor {S L : Type*} {P : L → Type*}
    (i : L) (v : P i) (a : S ⊕ L) : anchor (P:=P) a ≠ piece i (some v) := by
  intro h
  have hcollapse : a = Sum.inr i := by simpa using congrArg collapse h
  subst a
  have h' : (none : Option (P i)) = some v := (piece i).injective h
  cases h'

theorem piece_some_degree {S L : Type*} {P : L → Type*} (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (i : L) (u : P i) :
    ((graph root pieces).neighborSet (piece (S:=S) i (some u))).ncard =
      ((pieces i).neighborSet (some u)).ncard := by
  have heq : (graph root pieces).neighborSet (piece i (some u)) =
      piece (S:=S) i '' (pieces i).neighborSet (some u) := by
    ext v
    constructor
    · intro h
      rcases h with hroot | hpiece
      · obtain ⟨a, b, _, ha, _⟩ := (SimpleGraph.map_adj anchor root _ _).mp hroot
        exact (piece_some_not_anchor i u a ha).elim
      · exact (Set.ext_iff.mp (piece_neighbors pieces i (some u)) v).mp hpiece
    · intro h
      exact Or.inr ((Set.ext_iff.mp (piece_neighbors pieces i (some u)) v).mpr h)
  rw [heq, Set.ncard_image_of_injective _ (piece i).injective]

theorem piece_none_degree {S L : Type*} [Finite S] [Finite L] {P : L → Type*}
    [∀ i, Finite (P i)] (root : SimpleGraph (S ⊕ L))
    (pieces : ∀ i, SimpleGraph (Option (P i))) (i : L) :
    ((graph root pieces).neighborSet (piece (S:=S) i none)).ncard =
      (root.neighborSet (Sum.inr i)).ncard + ((pieces i).neighborSet none).ncard := by
  let A : Set (Vertex S L P) := anchor '' root.neighborSet (Sum.inr i)
  let B : Set (Vertex S L P) := piece i '' (pieces i).neighborSet none
  have heq : (graph root pieces).neighborSet (piece i none) = A ∪ B := by
    ext v
    change ((root.map (anchor (P:=P))).neighborSet (anchor (Sum.inr i)) v ∨
      (⨆ j, (pieces j).map (piece (S:=S) j)).neighborSet (piece i none) v) ↔ v ∈ A ∪ B
    rw [root_neighbors, piece_neighbors]
    rfl
  have hdis : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro v hvA hvB
    obtain ⟨u, hu, hAu⟩ := hvA
    obtain ⟨w, _, hBw⟩ := hvB
    have hu' : u = Sum.inr i := by
      have hcollapse := congrArg collapse (hAu.trans hBw.symm)
      simpa using hcollapse
    rw [hu'] at hu
    exact root.loopless.irrefl _ hu
  rw [heq, Set.ncard_union_eq hdis]
  simp only [A, B, Set.ncard_image_of_injective _ anchor.injective,
    Set.ncard_image_of_injective _ (piece i).injective]

end CubicSharpness.Attached
