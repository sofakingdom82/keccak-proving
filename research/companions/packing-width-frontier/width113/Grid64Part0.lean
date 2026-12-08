import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list0_0 : List Certificate := [r2,r2,r2,r2,r4,r4,r4,r3,r3,r3,r3,r97,r18,r18,r18,r65,r5,r5]
private theorem match0_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_0.getD (c.val*1+z.val) r0).p) (minimum 0 0 c.val z.val) := by decide +kernel

private def list0_1 : List Certificate := [r2,r2,r2,r4,r4,r4,r6,r3,r3,r3,r70,r70,r18,r18,r10,r10,r5,r5]
private theorem match0_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_1.getD (c.val*1+z.val) r0).p) (minimum 0 1 c.val z.val) := by decide +kernel

private def list0_2 : List Certificate := [r2,r2,r79,r4,r4,r6,r6,r3,r3,r99,r70,r100,r18,r52,r10,r10,r0,r0]
private theorem match0_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_2.getD (c.val*1+z.val) r0).p) (minimum 0 2 c.val z.val) := by decide +kernel

private def list0_3 : List Certificate := [r2,r7,r7,r4,r9,r6,r6,r3,r101,r102,r23,r23,r52,r103,r10,r19,r0,r0]
private theorem match0_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_3.getD (c.val*1+z.val) r0).p) (minimum 0 3 c.val z.val) := by decide +kernel

private def list0_4 : List Certificate := [r2,r7,r7,r9,r9,r6,r105,r106,r32,r32,r23,r80,r24,r24,r19,r19,r0,r0]
private theorem match0_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_4.getD (c.val*1+z.val) r0).p) (minimum 0 4 c.val z.val) := by decide +kernel

private def list0_5 : List Certificate := [r104,r7,r7,r9,r57,r108,r37,r37,r32,r81,r23,r26,r24,r109,r1,r1,r0,r0]
private theorem match0_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_5.getD (c.val*1+z.val) r0).p) (minimum 0 5 c.val z.val) := by decide +kernel

private def list0_6 : List Certificate := [r45,r7,r71,r82,r57,r72,r37,r83,r32,r81,r26,r84,r24,r73,r1,r1,r0,r0]
private theorem match0_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_6.getD (c.val*1+z.val) r0).p) (minimum 0 6 c.val z.val) := by decide +kernel

private def list0_7 : List Certificate := [r45,r110,r71,r82,r72,r112,r37,r83,r111,r113,r26,r84,r73,r115,r1,r1,r0,r0]
private theorem match0_7 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_7.getD (c.val*1+z.val) r0).p) (minimum 0 7 c.val z.val) := by decide +kernel

private def list0_8 : List Certificate := [r45,r27,r27,r116,r72,r25,r25,r117,r66,r20,r20,r118,r11,r11,r1,r1,r0,r0]
private theorem match0_8 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_8.getD (c.val*1+z.val) r0).p) (minimum 0 8 c.val z.val) := by decide +kernel

private def list0_9 : List Certificate := [r85,r27,r27,r53,r53,r25,r25,r33,r33,r20,r20,r58,r11,r11,r1,r1,r0,r0]
private theorem match0_9 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_9.getD (c.val*1+z.val) r0).p) (minimum 0 9 c.val z.val) := by decide +kernel

private def list0_10 : List Certificate := [r85,r27,r119,r53,r53,r25,r120,r33,r33,r20,r58,r74,r11,r11,r1,r1,r0,r0]
private theorem match0_10 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list0_10.getD (c.val*1+z.val) r0).p) (minimum 0 10 c.val z.val) := by decide +kernel

theorem case0 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match0_0 c z⟩
  · exact ⟨_,match0_1 c z⟩
  · exact ⟨_,match0_2 c z⟩
  · exact ⟨_,match0_3 c z⟩
  · exact ⟨_,match0_4 c z⟩
  · exact ⟨_,match0_5 c z⟩
  · exact ⟨_,match0_6 c z⟩
  · exact ⟨_,match0_7 c z⟩
  · exact ⟨_,match0_8 c z⟩
  · exact ⟨_,match0_9 c z⟩
  · exact ⟨_,match0_10 c z⟩
end
end Grid64
