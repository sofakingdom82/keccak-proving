import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace PlaneWords49

/-- The eleven bits correspond in order to the three rational, two cubic
and six quintic projective places in the ETHPQ catalogue. A bit is set
when a divisor of the indicated weight has exactly that mark. -/
def masks53 : Array Nat := #[
0,4,4,4,4,4,4,4,1,6,0,8,0,16,5,2,
1,2,7,0,0,4,8,16,1,0,16,6,5,8,2,0,
1,0,2,16,3,0,0,8,1,0,1,0,8,2,16,0,
1,8,0,2,16,0,3,0,1,16,8,0,2,0,0,2,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def masks55 : Array Nat := #[
0,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,
0,0,0,4,0,4,0,0,0,4,0,0,0,0,0,4,
1,2,0,16,0,32,1,0,0,64,1,2,0,2,0,128,
0,8,1,2,0,2,0,256,1,0,0,512,0,1024,1,2,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def masks63 : Array Nat := #[
0,4,4,4,4,4,4,4,5,6,4,12,4,20,5,6,
1,2,7,0,0,4,8,16,1,0,16,6,5,8,2,0,
1,0,2,20,7,0,0,8,1,0,5,0,8,6,16,0,
1,12,0,2,16,0,7,0,5,16,8,0,2,0,0,6,
1,2,0,0,2,8,17,0,3,0,0,18,0,0,8,0,
1,16,0,10,1,2,0,0,9,0,3,0,16,0,0,0,
1,0,9,0,0,18,2,0,17,10,0,0,3,0,0,0,
1,0,16,0,8,0,0,2,3,0,0,0,0,0,3,24]

def masks65 : Array Nat := #[
0,4,4,4,0,0,0,4,0,4,0,0,0,0,4,0,
0,0,0,4,0,4,0,0,0,4,0,0,0,0,0,4,
1,6,0,16,0,32,5,0,0,64,5,6,0,2,0,128,
0,8,5,2,0,6,0,256,1,0,0,512,0,1024,5,6,
1,2,3,0,0,0,16,1024,1,0,32,0,1,512,0,0,
0,0,64,8,1,2,3,0,0,256,2,0,0,0,128,2,
1,0,8,2,1,16,2,0,0,0,3,0,0,0,256,32,
1,128,0,0,0,0,512,2,0,0,1024,64,1,2,3,0]


def mask (m d x : Nat) : Nat :=
  if m=5 then (if d=3 then masks53 else masks55)[x]! else (if d=3 then masks63 else masks65)[x]!

def points (a b c : Nat) := [a,b,c,a^^^b,a^^^c,b^^^c,(a^^^b)^^^c]

/-- Accumulate the sites attained at least once, twice and three times. -/
def seen (f : Nat→Nat) (xs : List Nat) : Nat × Nat × Nat :=
  xs.foldl (fun acc x =>
    let m := f x
    (acc.1 ||| m, acc.2.1 ||| (acc.1 &&& m), acc.2.2 ||| (acc.2.1 &&& m))) (0,0,0)

def eligible (m a b c : Nat) : Nat×Nat :=
  let xs := points a b c
  ((seen (mask m 3) xs).2.2,(seen (mask m 5) xs).1)

def bits (x : Nat) := (BitVec.ofNat 11 x).cpop.toNat

def admits (eligible : Nat×Nat) (cubics quintics : Nat) : Bool :=
  cubics ≤ bits eligible.1 && quintics ≤ bits eligible.2 && cubics+quintics ≤ bits (eligible.1 ||| eligible.2)

def viable (m a b c : Nat) : Bool :=
  let e := eligible m a b c
  if m=5 then admits e 0 5 || admits e 1 4
  else admits e 0 7 || admits e 2 4 || admits e 3 3

def firstPair (a b : Nat) : Bool := 0<a && a<b && b<(a^^^b)
def lastPoint (a b c : Nat) : Bool :=
  b<c && c<(a^^^c) && c<(b^^^c) && c<((a^^^b)^^^c)

def check (m a : Nat) : Bool :=
  (List.range (2^(m+1))).all fun b =>
    !firstPair a b || (List.range (2^(m+1))).all fun c => !lastPoint a b c || !viable m a b c

theorem checked {m a b c : Nat} (ok : check m a=true) (bb : b<2^(m+1)) (cc : c<2^(m+1))
    (first : firstPair a b=true) (last : lastPoint a b c=true) : viable m a b c=false := by
  have rows := (List.all_eq_true.mp ok) b (List.mem_range.mpr bb)
  simp only [first,Bool.not_true,Bool.false_or] at rows
  have col := List.all_eq_true.mp rows c (List.mem_range.mpr cc)
  simpa [last] using col

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

end PlaneWords49
