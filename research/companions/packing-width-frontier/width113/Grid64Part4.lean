import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list4_0 : List Certificate := [r2,r2,r2,r4,r4,r38,r38,r3,r3,r28,r17,r17,r18,r8,r8,r65,r5,r5]
private theorem match4_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_0.getD (c.val*1+z.val) r0).p) (minimum 4 0 c.val z.val) := by decide +kernel

private def list4_1 : List Certificate := [r2,r2,r46,r4,r38,r6,r6,r3,r56,r28,r17,r54,r89,r8,r10,r10,r5,r34]
private theorem match4_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_1.getD (c.val*1+z.val) r0).p) (minimum 4 1 c.val z.val) := by decide +kernel

private def list4_2 : List Certificate := [r2,r12,r46,r9,r9,r6,r22,r22,r22,r39,r76,r31,r31,r47,r10,r43,r0,r0]
private theorem match4_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_2.getD (c.val*1+z.val) r0).p) (minimum 4 2 c.val z.val) := by decide +kernel

private def list4_3 : List Certificate := [r12,r7,r7,r9,r44,r44,r22,r22,r56,r63,r23,r31,r77,r47,r19,r43,r0,r0]
private theorem match4_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_3.getD (c.val*1+z.val) r0).p) (minimum 4 3 c.val z.val) := by decide +kernel

private def list4_4 : List Certificate := [r12,r7,r51,r51,r44,r44,r22,r64,r32,r63,r67,r92,r24,r60,r78,r43,r0,r0]
private theorem match4_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_4.getD (c.val*1+z.val) r0).p) (minimum 4 4 c.val z.val) := by decide +kernel

private def list4_5 : List Certificate := [r68,r36,r36,r51,r13,r55,r22,r64,r14,r93,r26,r61,r41,r94,r1,r1,r0,r0]
private theorem match4_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_5.getD (c.val*1+z.val) r0).p) (minimum 4 5 c.val z.val) := by decide +kernel

private def list4_6 : List Certificate := [r45,r36,r15,r62,r13,r55,r16,r69,r14,r49,r42,r95,r41,r35,r1,r1,r0,r0]
private theorem match4_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_6.getD (c.val*1+z.val) r0).p) (minimum 4 6 c.val z.val) := by decide +kernel

private def list4_7 : List Certificate := [r21,r131,r15,r62,r29,r138,r16,r69,r90,r139,r42,r30,r91,r35,r1,r1,r0,r0]
private theorem match4_7 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list4_7.getD (c.val*1+z.val) r0).p) (minimum 4 7 c.val z.val) := by decide +kernel

theorem case4 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match4_0 c z⟩
  · exact ⟨_,match4_1 c z⟩
  · exact ⟨_,match4_2 c z⟩
  · exact ⟨_,match4_3 c z⟩
  · exact ⟨_,match4_4 c z⟩
  · exact ⟨_,match4_5 c z⟩
  · exact ⟨_,match4_6 c z⟩
  · exact ⟨_,match4_7 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound
end
end Grid64
