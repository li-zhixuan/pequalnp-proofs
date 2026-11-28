import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59182_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_59182_aux

theorem PEqualNP.Outside.L_meta_59182 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650170 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59182_aux.witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_59182_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
