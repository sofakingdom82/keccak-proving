import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list3_0 : List Certificate := [r14,r2,r2,r16,r16,r3,r3,r27,r27,r4,r4,r15,r15,r49,r5,r5]
private theorem match3_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_0.getD (c.val*1+z.val) r0).p) (minimum 3 0 c.val z.val) := by decide +kernel

private def list3_1 : List Certificate := [r14,r2,r16,r6,r6,r3,r27,r7,r7,r4,r129,r15,r13,r13,r5,r18]
private theorem match3_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_1.getD (c.val*1+z.val) r0).p) (minimum 3 1 c.val z.val) := by decide +kernel

private def list3_2 : List Certificate := [r42,r50,r16,r6,r55,r11,r11,r7,r87,r133,r35,r67,r13,r17,r0,r0]
private theorem match3_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_2.getD (c.val*1+z.val) r0).p) (minimum 3 2 c.val z.val) := by decide +kernel

private def list3_3 : List Certificate := [r9,r9,r45,r12,r12,r11,r88,r134,r43,r56,r33,r33,r17,r28,r0,r0]
private theorem match3_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_3.getD (c.val*1+z.val) r0).p) (minimum 3 3 c.val z.val) := by decide +kernel

private def list3_4 : List Certificate := [r9,r8,r8,r12,r89,r135,r51,r68,r90,r58,r33,r46,r70,r28,r0,r0]
private theorem match3_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_4.getD (c.val*1+z.val) r0).p) (minimum 3 4 c.val z.val) := by decide +kernel

private def list3_5 : List Certificate := [r9,r8,r36,r57,r57,r69,r19,r34,r34,r58,r20,r73,r1,r1,r0,r0]
private theorem match3_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_5.getD (c.val*1+z.val) r0).p) (minimum 3 5 c.val z.val) := by decide +kernel

private def list3_6 : List Certificate := [r32,r71,r36,r25,r21,r47,r19,r34,r22,r59,r20,r29,r1,r1,r0,r0]
private theorem match3_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_6.getD (c.val*1+z.val) r0).p) (minimum 3 6 c.val z.val) := by decide +kernel

private def list3_7 : List Certificate := [r32,r23,r37,r91,r21,r47,r30,r97,r22,r59,r72,r29,r1,r1,r0,r0]
private theorem match3_7 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_7.getD (c.val*1+z.val) r0).p) (minimum 3 7 c.val z.val) := by decide +kernel

private def list3_8 : List Certificate := [r86,r130,r37,r31,r38,r131,r30,r26,r39,r132,r10,r10,r1,r1,r0,r0]
private theorem match3_8 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list3_8.getD (c.val*1+z.val) r0).p) (minimum 3 8 c.val z.val) := by decide +kernel

theorem case3 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val) := by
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
end Grid57
