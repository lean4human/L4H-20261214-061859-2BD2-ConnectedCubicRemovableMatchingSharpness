import Backbone

namespace CubicSharpness

open SimpleGraph

def skeleton : (s : ℕ) → SimpleGraph (Fin s ⊕ Fin (s+2))
  | 0 => ⊤
  | k+1 => Backbone.graph k

theorem skeleton_connected (s : ℕ) : (skeleton s).Connected := by
  cases s with
  | zero =>
    refine ⟨fun x y => ?_⟩
    by_cases h : x = y
    · subst y
      exact Reachable.refl _
    · exact (show (skeleton 0).Adj x y from h).reachable
  | succ k => exact Backbone.connected k

theorem skeleton_spine (s : ℕ) (v : Fin s) :
    ((skeleton s).neighborSet (.inl v)).ncard = 3 := by
  cases s with
  | zero => exact v.elim0
  | succ k => exact Backbone.spine_degree v

theorem skeleton_leaf (s : ℕ) (v : Fin (s+2)) :
    ((skeleton s).neighborSet (.inr v)).ncard = 1 := by
  cases s with
  | zero =>
    change ({w | Sum.inr v ≠ w} : Set (Fin 0 ⊕ Fin 2)).ncard = 1
    have heq : ({w | Sum.inr v ≠ w} : Set (Fin 0 ⊕ Fin 2)) = ({Sum.inr v} : Set _)ᶜ := by
      ext w
      simp [ne_comm]
    rw [heq, Set.ncard_compl]
    simp
  | succ k => exact Backbone.leaf_degree v

theorem skeleton_bridge (s : ℕ) (e : Sym2 (Fin s ⊕ Fin (s+2)))
    (he : e ∈ (skeleton s).edgeSet) : (skeleton s).IsBridge e := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hadj := (skeleton s).mem_edgeSet.mp he
    cases s with
    | zero =>
      rcases a with a | a
      · exact a.elim0
      rcases b with b | b
      · exact b.elim0
      fin_cases a <;> fin_cases b
      · exact (hadj rfl).elim
      · apply bridge_of_cut (fun v => v = Sum.inr 0) (by simp)
        rintro (u|u) (v|v) h _
        · exact u.elim0
        · exact u.elim0
        · exact v.elim0
        · fin_cases u <;> fin_cases v
          · exact (h rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (h rfl).elim
      · rw [Sym2.eq_swap]
        apply bridge_of_cut (fun v => v = Sum.inr 0) (by simp)
        rintro (u|u) (v|v) h _
        · exact u.elim0
        · exact u.elim0
        · exact v.elim0
        · fin_cases u <;> fin_cases v
          · exact (h rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (h rfl).elim
      · exact (hadj rfl).elim
    | succ k =>
      rcases a with a|a <;> rcases b with b|b
      · change a.val+1 = b.val ∨ b.val+1 = a.val at hadj
        rcases hadj with h|h
        · exact Backbone.spine_bridge a b h
        · rw [Sym2.eq_swap]
          exact Backbone.spine_bridge b a h
      · change a = Backbone.owner b at hadj
        subst a
        exact Backbone.leaf_bridge b
      · change b = Backbone.owner a at hadj
        subst b
        rw [Sym2.eq_swap]
        exact Backbone.leaf_bridge a
      · exact hadj.elim

end CubicSharpness
