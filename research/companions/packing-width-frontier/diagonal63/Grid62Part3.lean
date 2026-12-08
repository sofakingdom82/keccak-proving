import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list3_0 : List Certificate := [r14,r3,r3,r20,r76,r4,r4,r28,r74,r2,r2,r22,r22,r67,r7,r7,r29]
private theorem match3_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_0.getD (c.val*1+z.val) r0).p) (minimum 3 0 c.val z.val) := by decide +kernel

private def list3_1 : List Certificate := [r14,r3,r20,r9,r9,r4,r28,r8,r8,r2,r113,r22,r13,r13,r7,r29,r1]
private theorem match3_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_1.getD (c.val*1+z.val) r0).p) (minimum 3 1 c.val z.val) := by decide +kernel

private def list3_2 : List Certificate := [r53,r3,r20,r9,r108,r4,r11,r8,r114,r2,r43,r61,r13,r69,r15,r15,r1]
private theorem match3_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_2.getD (c.val*1+z.val) r0).p) (minimum 3 2 c.val z.val) := by decide +kernel

private def list3_3 : List Certificate := [r10,r10,r60,r9,r12,r11,r115,r8,r48,r62,r116,r51,r23,r63,r15,r55,r1]
private theorem match3_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_3.getD (c.val*1+z.val) r0).p) (minimum 3 3 c.val z.val) := by decide +kernel

private def list3_4 : List Certificate := [r10,r5,r5,r12,r117,r11,r54,r81,r118,r52,r33,r51,r32,r32,r0,r0,r0]
private theorem match3_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_4.getD (c.val*1+z.val) r0).p) (minimum 3 4 c.val z.val) := by decide +kernel

private def list3_5 : List Certificate := [r10,r5,r46,r12,r64,r82,r16,r16,r38,r52,r17,r17,r32,r30,r0,r0,r0]
private theorem match3_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_5.getD (c.val*1+z.val) r0).p) (minimum 3 5 c.val z.val) := by decide +kernel

private def list3_6 : List Certificate := [r65,r5,r46,r24,r18,r18,r16,r50,r19,r19,r17,r39,r73,r30,r0,r0,r0]
private theorem match3_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_6.getD (c.val*1+z.val) r0).p) (minimum 3 6 c.val z.val) := by decide +kernel

private def list3_7 : List Certificate := [r34,r21,r75,r24,r18,r56,r31,r31,r19,r66,r84,r39,r6,r6,r0,r0,r0]
private theorem match3_7 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_7.getD (c.val*1+z.val) r0).p) (minimum 3 7 c.val z.val) := by decide +kernel

private def list3_8 : List Certificate := [r112,r21,r44,r35,r40,r40,r31,r26,r41,r41,r27,r45,r6,r6,r0,r0,r0]
private theorem match3_8 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list3_8.getD (c.val*1+z.val) r0).p) (minimum 3 8 c.val z.val) := by decide +kernel

theorem case3 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val) := by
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
end Grid62
