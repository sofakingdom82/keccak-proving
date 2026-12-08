import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list3_0 : List Certificate := [r2,r2,r2,r4,r4,r4,r38,r3,r3,r3,r17,r17,r18,r8,r8,r65,r5,r5]
private theorem match3_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_0.getD (c.val*1+z.val) r0).p) (minimum 3 0 c.val z.val) := by decide +kernel

private def list3_1 : List Certificate := [r2,r2,r46,r4,r4,r6,r6,r3,r3,r28,r17,r54,r18,r8,r10,r10,r5,r5]
private theorem match3_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_1.getD (c.val*1+z.val) r0).p) (minimum 3 1 c.val z.val) := by decide +kernel

private def list3_2 : List Certificate := [r2,r12,r46,r4,r9,r6,r133,r3,r75,r39,r76,r31,r31,r47,r10,r43,r0,r0]
private theorem match3_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_2.getD (c.val*1+z.val) r0).p) (minimum 3 2 c.val z.val) := by decide +kernel

private def list3_3 : List Certificate := [r12,r7,r7,r9,r134,r6,r59,r48,r129,r39,r23,r31,r77,r47,r19,r19,r0,r0]
private theorem match3_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_3.getD (c.val*1+z.val) r0).p) (minimum 3 3 c.val z.val) := by decide +kernel

private def list3_4 : List Certificate := [r12,r7,r135,r9,r57,r87,r130,r48,r32,r63,r67,r31,r24,r60,r19,r43,r0,r0]
private theorem match3_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_4.getD (c.val*1+z.val) r0).p) (minimum 3 4 c.val z.val) := by decide +kernel

private def list3_5 : List Certificate := [r68,r7,r36,r88,r13,r13,r37,r64,r14,r14,r26,r61,r41,r41,r1,r1,r0,r0]
private theorem match3_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_5.getD (c.val*1+z.val) r0).p) (minimum 3 5 c.val z.val) := by decide +kernel

private def list3_6 : List Certificate := [r45,r36,r15,r15,r13,r55,r16,r16,r14,r49,r42,r42,r41,r35,r1,r1,r0,r0]
private theorem match3_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_6.getD (c.val*1+z.val) r0).p) (minimum 3 6 c.val z.val) := by decide +kernel

private def list3_7 : List Certificate := [r21,r21,r15,r62,r29,r29,r16,r69,r90,r49,r42,r30,r91,r35,r1,r1,r0,r0]
private theorem match3_7 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_7.getD (c.val*1+z.val) r0).p) (minimum 3 7 c.val z.val) := by decide +kernel

private def list3_8 : List Certificate := [r21,r27,r40,r40,r29,r25,r50,r50,r66,r20,r128,r30,r11,r11,r1,r1,r0,r0]
private theorem match3_8 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list3_8.getD (c.val*1+z.val) r0).p) (minimum 3 8 c.val z.val) := by decide +kernel

theorem case3 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match3_0 c z⟩
  · exact ⟨_,match3_1 c z⟩
  · exact ⟨_,match3_2 c z⟩
  · exact ⟨_,match3_3 c z⟩
  · exact ⟨_,match3_4 c z⟩
  · exact ⟨_,match3_5 c z⟩
  · exact ⟨_,match3_6 c z⟩
  · exact ⟨_,match3_7 c z⟩
  · exact ⟨_,match3_8 c z⟩
  · simp at bound
  · simp at bound
end
end Grid64
