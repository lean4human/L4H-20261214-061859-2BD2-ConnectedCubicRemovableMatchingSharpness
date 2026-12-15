import Target
import UniformAssembly

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn he
  obtain ⟨k,hk⟩ := he
  by_cases hsmall : n < 10
  · have hcase : n = 4 ∨ n = 6 ∨ n = 8 := by omega
    rcases hcase with rfl|rfl|rfl
    · exact CubicSharpness.order_four
    · exact CubicSharpness.order_six
    · exact CubicSharpness.order_eight
  let s := (n-10)/6
  let d : Fin 3 := ⟨(n-10)%6/2, by omega⟩
  have horder : n = 6*s+10+2*d.val := by dsimp [s,d]; omega
  rw [horder]
  exact CubicSharpness.uniform_order_solution s d
