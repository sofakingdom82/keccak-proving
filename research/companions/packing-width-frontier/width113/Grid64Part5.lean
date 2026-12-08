import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list5_0 : List Certificate := [r2,r2,r79,r4,r4,r38,r132,r3,r3,r28,r17,r17,r18,r8,r8,r65,r5,r5]
private theorem match5_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_0.getD (c.val*1+z.val) r0).p) (minimum 5 0 c.val z.val) := by decide +kernel

private def list5_1 : List Certificate := [r2,r98,r46,r4,r38,r6,r6,r3,r56,r56,r17,r54,r89,r8,r10,r86,r5,r34]
private theorem match5_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_1.getD (c.val*1+z.val) r0).p) (minimum 5 1 c.val z.val) := by decide +kernel

private def list5_2 : List Certificate := [r12,r12,r46,r9,r140,r6,r22,r22,r56,r39,r76,r31,r31,r47,r96,r43,r0,r0]
private theorem match5_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_2.getD (c.val*1+z.val) r0).p) (minimum 5 2 c.val z.val) := by decide +kernel

private def list5_3 : List Certificate := [r12,r7,r141,r9,r44,r44,r22,r22,r56,r63,r142,r31,r77,r96,r19,r43,r0,r0]
private theorem match5_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_3.getD (c.val*1+z.val) r0).p) (minimum 5 3 c.val z.val) := by decide +kernel

private def list5_4 : List Certificate := [r68,r7,r51,r51,r44,r44,r22,r64,r143,r63,r67,r92,r144,r60,r78,r43,r0,r0]
private theorem match5_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_4.getD (c.val*1+z.val) r0).p) (minimum 5 4 c.val z.val) := by decide +kernel

private def list5_5 : List Certificate := [r68,r36,r51,r51,r13,r55,r145,r64,r14,r93,r146,r61,r41,r94,r1,r1,r0,r0]
private theorem match5_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_5.getD (c.val*1+z.val) r0).p) (minimum 5 5 c.val z.val) := by decide +kernel

private def list5_6 : List Certificate := [r136,r36,r15,r62,r137,r55,r16,r69,r147,r49,r42,r95,r148,r35,r1,r1,r0,r0]
private theorem match5_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list5_6.getD (c.val*1+z.val) r0).p) (minimum 5 6 c.val z.val) := by decide +kernel

theorem case5 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match5_0 c z⟩
  · exact ⟨_,match5_1 c z⟩
  · exact ⟨_,match5_2 c z⟩
  · exact ⟨_,match5_3 c z⟩
  · exact ⟨_,match5_4 c z⟩
  · exact ⟨_,match5_5 c z⟩
  · exact ⟨_,match5_6 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound
  · simp at bound
end
end Grid64
