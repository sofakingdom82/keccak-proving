import PlaneWords50
namespace FrontierPlane51
open PlaneWords49 (firstPair lastPoint bits)
open PlaneWords50 (eligible permitted)

def key (a b c : Nat) := 16384*a+128*b+c
def p5_0_4_2 (a b c : Nat) : Bool := ([99619,99633,100649,101411,101417,166181,166435,166437,198949,199203,199205] : List Nat).contains (key a b c)
def p5_0_4_1 (a b c : Nat) : Bool := ([100649,166181,198949] : List Nat).contains (key a b c)
def p6_0_6_1 (a b c : Nat) : Bool := ([21086,21574,23372,24146,103641,105930,119129,120906,168391,168659,170176,170950,201173,201427,202962,203718,300231,300992,316490,317386,398022,398535,399306,399309,414407,414791,414919,415680,496076,496320,496327,496845,512333,512461,512586,513101] : List Nat).contains (key a b c)
def p5_1_3_3 (a b c : Nat) : Bool := ([18724,33321,33337,49833,49848,117800,117922,133157,133159,149792,149797,149798,182564,182946,215332,215717,231713,231717,231719,247973,247974] : List Nat).contains (key a b c)
def p6_3_2_3 (a b c : Nat) : Bool := ([18724,182564,215332,299584,299591,299594,299595,299596,299597] : List Nat).contains (key a b c)

def criterion (u v t q i j h : Nat) : Bool := 6≤q+1+h && i≤u && j≤v && i+j≤t
theorem equivalent (e : Nat×Nat) (i j h : Nat) :
    criterion (bits e.1) (bits e.2) (bits (e.1 ||| e.2)) (bits (e.2 &&& 2016)) i j h=permitted e i j h := by
  simp [criterion,permitted,PlaneWords49.admits,Bool.and_assoc]

def test (m a b c : Nat) : Bool :=
  let e := eligible m a b c
  let pass := criterion (bits e.1) (bits e.2) (bits (e.1 ||| e.2)) (bits (e.2 &&& 2016))
  if m=5 then
    (pass 0 4 2 && !p5_0_4_2 a b c) ||
    (pass 0 4 1 && !p5_0_4_1 a b c) ||
    pass 0 5 3 ||
    pass 0 5 2 ||
    pass 0 5 1 ||
    (pass 1 3 3 && !p5_1_3_3 a b c) ||
    pass 1 3 2 ||
    pass 1 4 4 ||
    pass 1 4 3 ||
    pass 1 4 2 ||
    pass 1 4 1
  else
    pass 0 5 0 ||
    (pass 0 6 1 && !p6_0_6_1 a b c) ||
    pass 0 7 2 ||
    pass 0 7 1 ||
    pass 1 4 1 ||
    pass 2 3 2 ||
    pass 2 4 3 ||
    pass 2 4 2 ||
    pass 2 4 1 ||
    (pass 3 2 3 && !p6_3_2_3 a b c) ||
    pass 3 3 4 ||
    pass 3 3 3 ||
    pass 3 3 2 ||
    pass 4 1 4
def check (m a : Nat) : Bool :=
  (List.range (2^(m+1))).all fun b =>
    !firstPair a b || (List.range (2^(m+1))).all fun c => !lastPoint a b c || !test m a b c

theorem checked {m a b c : Nat} (ok : check m a=true) (bb : b<2^(m+1)) (cc : c<2^(m+1))
    (first : firstPair a b=true) (last : lastPoint a b c=true) : test m a b c=false := by
  have rows := (List.all_eq_true.mp ok) b (List.mem_range.mpr bb)
  simp only [first,Bool.not_true,Bool.false_or] at rows
  have col := List.all_eq_true.mp rows c (List.mem_range.mpr cc)
  simpa [last] using col
end FrontierPlane51
