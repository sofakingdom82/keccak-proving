import Witnesses50Part0
import Witnesses50Part1
import Witnesses50Part2
import Witnesses50Part3
import Witnesses50Part4
import Witnesses50Part5
import Witnesses50Part6
import Witnesses50Part7
import Witnesses50Part8
import Witnesses50Part9
import Witnesses50Part10
import Witnesses50Part11
import Witnesses50Part12
import Witnesses50Part13
import Witnesses50Part14
import Witnesses50Part15
import Witnesses50Part16
import Witnesses50Part17
import Witnesses50Part18
import Witnesses50Part19
import Witnesses50Part20
import Witnesses50Part21
import Witnesses50Part22
import Witnesses50Part23
import Witnesses50Part24
import Witnesses50Part25
import Witnesses50Part26
import Witnesses50Part27
import Witnesses50Part28
import Witnesses50Part29
import Witnesses50Part30
import Witnesses50Part31
import Witnesses50Part32
import Witnesses50Part33
import Witnesses50Part34
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem all_valid (i : Fin 2205) : Valid (bad i) := by
  let q : Fin 35 := ⟨i.val/64,by have := i.isLt; omega⟩
  let r : Fin 64 := ⟨i.val%64,Nat.mod_lt _ (by decide)⟩
  have split : 64*q.val+r.val=i.val := by dsimp [q,r]; omega
  have valid (q : Fin 35) (r : Fin 64) : 64*q.val+r.val<2205 → Valid (entry (64*q.val+r.val)) := by
    fin_cases q
    · exact valid_part0 r
    · exact valid_part1 r
    · exact valid_part2 r
    · exact valid_part3 r
    · exact valid_part4 r
    · exact valid_part5 r
    · exact valid_part6 r
    · exact valid_part7 r
    · exact valid_part8 r
    · exact valid_part9 r
    · exact valid_part10 r
    · exact valid_part11 r
    · exact valid_part12 r
    · exact valid_part13 r
    · exact valid_part14 r
    · exact valid_part15 r
    · exact valid_part16 r
    · exact valid_part17 r
    · exact valid_part18 r
    · exact valid_part19 r
    · exact valid_part20 r
    · exact valid_part21 r
    · exact valid_part22 r
    · exact valid_part23 r
    · exact valid_part24 r
    · exact valid_part25 r
    · exact valid_part26 r
    · exact valid_part27 r
    · exact valid_part28 r
    · exact valid_part29 r
    · exact valid_part30 r
    · exact valid_part31 r
    · exact valid_part32 r
    · exact valid_part33 r
    · exact valid_part34 r
  have g := valid q r
  rw [split] at g
  exact g i.isLt
end Exhaustive50
