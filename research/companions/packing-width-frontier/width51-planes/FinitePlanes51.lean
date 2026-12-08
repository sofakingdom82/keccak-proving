
import Width51Plane5Part0
import Width51Plane5Part1
import Width51Plane5Part2
import Width51Plane5Part3
import Width51Plane5Part4
import Width51Plane5Part5
import Width51Plane5Part6
import Width51Plane5Part7
import Width51Plane6Part0
import Width51Plane6Part1
import Width51Plane6Part2
import Width51Plane6Part3
import Width51Plane6Part4
import Width51Plane6Part5
import Width51Plane6Part6
import Width51Plane6Part7

namespace FinitePlanes51
open FrontierPlane51

def Complete (m : Nat) := ∀ a : Fin (2^(m+1)),FrontierPlane51.check m a=true

private theorem stitch {m n : ℕ} (pos : 0<n) (size : 2^(m+1)=8*n)
    (parts : ∀ s : Fin 8,∀ i : Fin n,check m (n*s.val+i.val)=true) : Complete m := by
  intro a
  have bound : a.val<8*n := size ▸ a.isLt
  let s : Fin 8 := ⟨a.val/n,(Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  let i : Fin n := ⟨a.val%n,Nat.mod_lt _ pos⟩
  have step := parts s i
  change check m (n*(a.val/n)+a.val%n)=true at step
  rwa [Nat.div_add_mod] at step

theorem complete5 : Complete 5 := by
  apply stitch (n:=8) (by decide) (by decide)
  intro s; fin_cases s
  · exact check5_0
  · exact check5_1
  · exact check5_2
  · exact check5_3
  · exact check5_4
  · exact check5_5
  · exact check5_6
  · exact check5_7

theorem complete6 : Complete 6 := by
  apply stitch (n:=16) (by decide) (by decide)
  intro s; fin_cases s
  · exact check6_0
  · exact check6_1
  · exact check6_2
  · exact check6_3
  · exact check6_4
  · exact check6_5
  · exact check6_6
  · exact check6_7

theorem complete (m : Nat) (h : m=5 ∨ m=6) : Complete m := by
  rcases h with rfl|rfl
  · exact complete5
  · exact complete6

#print axioms complete
end FinitePlanes51
