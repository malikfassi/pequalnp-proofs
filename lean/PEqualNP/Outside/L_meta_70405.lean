import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70405 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998049 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 13]⟩,
    ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide
  · decide
