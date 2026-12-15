import TreeBridge

namespace CubicSharpness.Backbone

open SimpleGraph

abbrev Vertex (k : ℕ) := Fin (k+1) ⊕ Fin (k+3)

def owner {k : ℕ} (leaf : Fin (k+3)) : Fin (k+1) :=
  ⟨min (leaf.val - 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

def adjacent {k : ℕ} : Vertex k → Vertex k → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr f => i = owner f
  | .inr f, .inl i => i = owner f
  | .inr _, .inr _ => False

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := adjacent
  symm := by
    constructor

    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor

    rintro (v | v)
    · simp [adjacent]
    · simp [adjacent]

theorem reach_spine_from_first (k : ℕ) (j : Fin (k+1)) :
    (graph k).Reachable (.inl 0) (.inl j) := by
  suffices h : ∀ v (hv : v < k+1), (graph k).Reachable (.inl 0) (.inl ⟨v,hv⟩) from h j.val j.isLt
  intro v
  induction v with
  | zero => intro hv; exact Reachable.refl _
  | succ v ih =>
    intro hv
    have hv' : v < k+1 := by omega
    have edge : (graph k).Adj (.inl ⟨v,hv'⟩) (.inl ⟨v+1,hv⟩) := Or.inl rfl
    exact (ih hv').trans edge.reachable

theorem connected (k : ℕ) : (graph k).Connected := by
  have reach : ∀ v : Vertex k, (graph k).Reachable (.inl 0) v := by
    rintro (i | f)
    · exact reach_spine_from_first k i
    · have h : (graph k).Adj (.inl (owner f)) (.inr f) := rfl
      exact (reach_spine_from_first k (owner f)).trans h.reachable
  refine ⟨fun u v => (reach u).symm.trans (reach v)⟩

def coordinate {k : ℕ} : Vertex k → ℕ
  | .inl i => i.val
  | .inr f => (owner f).val

theorem leaf_bridge {k : ℕ} (f : Fin (k+3)) :
    (graph k).IsBridge s(Sum.inl (owner f), Sum.inr f) := by
  classical
  let side : Vertex k → Prop := fun v => v = Sum.inr f
  apply bridge_of_cut side (show side (.inl (owner f)) ≠ side (.inr f) by intro h; simp [side] at h)
  rintro (i | g) (j | h) hAdj hside
  · exact (hside (by simp [side])).elim
  · have hj : h = f := by
      by_contra hj
      exact hside (by simp [side, hj])
    subst h
    change i = owner f at hAdj
    subst i
    rfl
  · have gi : g = f := by
      by_contra gi
      exact hside (by simp [side, gi])
    subst g
    change j = owner f at hAdj
    subst j
    exact Sym2.eq_swap
  · exact hAdj.elim

theorem spine_bridge {k : ℕ} (i j : Fin (k+1)) (hs : i.val+1 = j.val) :
    (graph k).IsBridge s(Sum.inl i, Sum.inl j) := by
  let side : Vertex k → Prop := fun v => coordinate v ≤ i.val
  apply bridge_of_cut side (show side (.inl i) ≠ side (.inl j) by
    have hleft : side (.inl i) := le_rfl
    have hright : ¬ side (.inl j) := by simp [side,coordinate]; omega
    exact fun h => hright (h ▸ hleft))
  rintro (u | f) (v | g) hAdj hside
  · change u.val+1 = v.val ∨ v.val+1 = u.val at hAdj
    have horder : ¬ (u.val ≤ i.val ↔ v.val ≤ i.val) := fun h => hside (propext h)
    rcases hAdj with h | h
    · have hu : u = i := Fin.ext (by omega)
      have hv : v = j := Fin.ext (by omega)
      rw [hu,hv]
    · have hu : u = j := Fin.ext (by omega)
      have hv : v = i := Fin.ext (by omega)
      rw [hu,hv,Sym2.eq_swap]
  · change u = owner g at hAdj
    exact (hside (by simp [side,coordinate,hAdj])).elim
  · change v = owner f at hAdj
    exact (hside (by simp [side,coordinate,hAdj])).elim
  · exact hAdj.elim

theorem owner_eq_iff {k : ℕ} (i : Fin (k+1)) (f : Fin (k+3)) :
    i = owner f ↔ f.val = i.val+1 ∨ (i.val = 0 ∧ f.val = 0) ∨ (i.val = k ∧ f.val = k+2) := by
  rw [Fin.ext_iff]
  change i.val = min (f.val - 1) k ↔ _
  simp only [Nat.min_def]
  split <;> omega

def middle {k : ℕ} (i : Fin (k+1)) : Vertex k := .inr ⟨i.val+1, by omega⟩

def left {k : ℕ} (i : Fin (k+1)) : Vertex k :=
  if i.val = 0 then .inr 0 else .inl ⟨i.val - 1, by omega⟩

def right {k : ℕ} (i : Fin (k+1)) : Vertex k :=
  if h : i.val < k then .inl ⟨i.val+1, by omega⟩ else .inr ⟨k+2, by omega⟩

theorem spine_neighbors {k : ℕ} (i : Fin (k+1)) (v : Vertex k) :
    (graph k).Adj (.inl i) v ↔ v = left i ∨ v = middle i ∨ v = right i := by
  rcases v with j | f
  · change i.val+1 = j.val ∨ j.val+1 = i.val ↔ _
    by_cases hi : i.val = 0 <;> by_cases hik : i.val < k <;>
      (try simp only [hi] at hik) <;>
      simp [-Fin.val_eq_zero_iff, left, middle, right, hi, hik, Fin.ext_iff] <;> omega
  · change i = owner f ↔ _
    rw [owner_eq_iff]
    by_cases hi : i.val = 0 <;> by_cases hik : i.val < k <;>
      (try simp only [hi] at hik) <;>
      simp [-Fin.val_eq_zero_iff, left, middle, right, hi, hik, Fin.ext_iff] <;> omega

theorem spine_degree {k : ℕ} (i : Fin (k+1)) : ((graph k).neighborSet (.inl i)).ncard = 3 := by
  classical
  have hneighbors : (graph k).neighborSet (.inl i) = {left i, middle i, right i} := by
    ext v
    exact spine_neighbors i v
  have hdistinct : left i ≠ middle i ∧ left i ≠ right i ∧ middle i ≠ right i := by
    by_cases hi : i.val = 0 <;> by_cases hik : i.val < k <;>
      (try simp only [hi] at hik) <;>
      simp [-Fin.val_eq_zero_iff, left, middle, right, hi, hik, Fin.ext_iff] <;> omega
  rw [hneighbors]
  simp [Set.ncard_insert_of_notMem, hdistinct.1, hdistinct.2.1, hdistinct.2.2]

theorem leaf_degree {k : ℕ} (f : Fin (k+3)) : ((graph k).neighborSet (.inr f)).ncard = 1 := by
  have hset : (graph k).neighborSet (.inr f) = {Sum.inl (owner f)} := by
    ext v
    rcases v with i | g
    · change i = owner f ↔ Sum.inl i ∈ ({Sum.inl (owner f)} : Set (Vertex k))
      simp
    · change False ↔ Sum.inr g ∈ ({Sum.inl (owner f)} : Set (Vertex k))
      simp
  simp [hset]

end CubicSharpness.Backbone
