import Witnesses51Part0
import Witnesses51Part1
import Witnesses51Part2
import Witnesses51Part3
import Witnesses51Part4
import Witnesses51Part5
import Witnesses51Part6
import Witnesses51Part7
import Witnesses51Part8
import Witnesses51Part9
import Witnesses51Part10
import Witnesses51Part11
import Witnesses51Part12
import Witnesses51Part13
import Witnesses51Part14
import Witnesses51Part15
import Witnesses51Part16
import Witnesses51Part17
import Witnesses51Part18
import Witnesses51Part19
import Witnesses51Part20
import Witnesses51Part21
import Witnesses51Part22
import Witnesses51Part23
import Witnesses51Part24
import Witnesses51Part25
import Witnesses51Part26
import Witnesses51Part27
import Witnesses51Part28
import Witnesses51Part29
import Witnesses51Part30
import Witnesses51Part31
import Witnesses51Part32
import Witnesses51Part33
import Witnesses51Part34
import Witnesses51Part35
import Witnesses51Part36
import Witnesses51Part37
import Witnesses51Part38
import Witnesses51Part39
import Witnesses51Part40
import Witnesses51Part41
import Witnesses51Part42
import Witnesses51Part43
import Witnesses51Part44
import Witnesses51Part45
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem all_valid (i : Fin 2893) : Valid (bad i) := by
  let q : Fin 46 := ⟨i.val/64,by have := i.isLt; omega⟩
  let r : Fin 64 := ⟨i.val%64,Nat.mod_lt _ (by decide)⟩
  have split : 64*q.val+r.val=i.val := by dsimp [q,r]; omega
  have valid (q : Fin 46) (r : Fin 64) : 64*q.val+r.val<2893 → Valid (entry (64*q.val+r.val)) := by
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
    · exact valid_part35 r
    · exact valid_part36 r
    · exact valid_part37 r
    · exact valid_part38 r
    · exact valid_part39 r
    · exact valid_part40 r
    · exact valid_part41 r
    · exact valid_part42 r
    · exact valid_part43 r
    · exact valid_part44 r
    · exact valid_part45 r
  have g := valid q r
  rw [split] at g
  exact g i.isLt
end Exhaustive51
