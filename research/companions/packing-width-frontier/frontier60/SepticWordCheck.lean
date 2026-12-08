import PlaceMaskModel

namespace SepticWordCheck
open HomogeneousWords
abbrev Key := Fin 8
abbrev Line := Fin 7
def key : Key→Nat := ![35,37,41,47,49,55,59,61]
def row : Line→List Nat := ![[0,1,2,3],[0,1,4,5],[0,1,6,7],[0,2,4,6],[0,2,5,7],[0,3,4,7],[0,3,5,6]]
def mult (i : Key) (u : Nat) := carry 6 (key i) u
def pencil (i : Key) (j : Line) := (row j).map (mult i)
def grid (a b : Key) (l r : Line) := (pencil a l).flatMap fun x=>(pencil b r).map fun y=>x^^^y
def listed (W : List Nat) (a : Key) : Bool := (List.finRange 7).any fun l=>(pencil a l).all fun x=>W.contains x
def keys (W : List Nat) := (List.finRange 8).filter (listed W)
def siteCount (x : Nat) := ((List.finRange 11).filter (PlaceMaskModel.divides 7 x)).length
def simple (x : Nat) := (77583406654898011038498710421461898059912032421068849530115617931485889691778 : Nat).testBit x
def available (a b : Key) (l r : Line) := ((grid a b l r).filter fun x=>
  !(pencil a l).contains x && !(pencil b r).contains x && simple x).eraseDups

def test (a b : Key) (l r : Line) : Bool :=
  let W := grid a b l r
  let n := (keys W).toFinset.card
  decide (W.toFinset.card=16 ∧ n≤3 ∧ (n<3 ∨ (available a b l r).toFinset.card<5))

theorem key_inj : Function.Injective key := by decide +kernel
theorem key_small (k : Key) : key k<64 := by revert k; decide +kernel
theorem row_small (l : Line) : ∀ t∈row l,t<8 := by fin_cases l <;> decide +kernel
theorem pts (x y : Fin 8) (xn : x≠0) (yn : y≠0) (xy : x≠y) :
    ∃ l : Line,∀ u∈row l,u=0 ∨ u=x.val ∨ u=y.val ∨ u=x.val^^^y.val := by
  revert x y; decide +kernel

theorem classify (x : Fin 64) (free : ∀ j : Fin 3,PlaceMaskModel.divides 5 x ⟨j.val,by omega⟩=false) :
    ∃ i : Key,key i=x.val := by
  revert x; decide +kernel

end SepticWordCheck
